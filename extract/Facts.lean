/-
Reports facts about Lean names as JSON. `digest.py` runs this file; it is not meant to be
run by hand.

The file named by the environment variable `FACTS_IN` holds `{"names": [...], "follow": [...]}`.
Names in `follow` are reported together with the theorems used in their proofs. The result goes
to the file named by `FACTS_OUT`: one entry for each name, or `null` if the name does not exist.

This is deliberately an ordinary file and not a `module`: a module would see theorems from
other modules without their proofs.
-/
import Mathlib

open Lean Meta Elab Command

namespace Facts

/-- The kind of declaration, in the words a reader of the source would use. -/
def kindOf (n : Name) (c : ConstantInfo) : CoreM String := do
  let env ← getEnv
  if ← isInstance n then return "instance"
  if (← getProjectionFnInfo? n).isSome then return "field"
  match c with
  | .thmInfo _ => return "theorem"
  | .defnInfo _ => return "def"
  | .axiomInfo _ => return "axiom"
  | .opaqueInfo _ => return "opaque"
  | .quotInfo _ => return "quotient"
  | .ctorInfo _ => return "constructor"
  | .recInfo _ => return "recursor"
  | .inductInfo _ =>
    if isClass env n then return "class"
    if isStructure env n then return "structure"
    return "inductive"

/-- Lean writes some helpers itself while it checks a proof. Their contents belong to the proof. -/
def isHelper (env : Environment) (n : Name) : Bool :=
  (n.isInternalDetail && !isPrivateName n) || (privateToUserName n).isInternalDetail
    || isMatcherCore env n

/-- Why a theorem found in a proof is not reported, or `none` if it is. -/
def reasonToSkip (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  if ← isInstance n then return some "instance"
  if [`Lean, `Mathlib.Tactic, `Mathlib.Meta, `Aesop].any (·.isPrefixOf n) then
    return some "part of a tactic"
  if (← isEqnThm? n).isSome then return some "equation of a definition"
  if isAuxRecursor env n || isNoConfusion env n then return some "generated"
  let last := (privateToUserName n).getString!
  if last ∈ ["injEq", "inj", "sizeOf_spec", "congr_simp", "eta", "induct", "fun_cases",
      "mutual_induct", "induct_unfolding", "fun_cases_unfolding"]
      || last.startsWith "hcongr" then return some "generated"
  return none

/-- The constants in an expression, looking inside helpers. -/
partial def constantsIn (self : Name) (e : Expr) : StateT NameSet CoreM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for n in e.getUsedConstants do
    if n == self || (← get).contains n then continue
    modify (·.insert n)
    if isHelper env n then
      if let some v := (env.find? n).bind (·.value? (allowOpaque := true)) then
        out := out ++ (← constantsIn self v)
    else
      out := out.push n
  return out

def sorted (a : Array Name) : Json :=
  toJson ((a.map (·.toString (escape := true))).qsort (· < ·))

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => toString env.header.moduleNames[i]!
  | none => ""

def factsFor (n : Name) : MetaM Json := do
  let env ← getEnv
  let some c := env.find? n | return .null
  let value := c.value? (allowOpaque := true)
  let mut theorems := #[]
  let mut skipped : Array (String × Json) := #[]
  let mut all := #[]
  if let some v := value then
    all ← (constantsIn n v).run' {}
    for m in all do
      let some (.thmInfo _) := env.find? m | continue
      match ← reasonToSkip m with
      | some why => skipped := skipped.push (m.toString, .str why)
      | none => theorems := theorems.push m
  let statement ← withOptions (pp.universes.set · false) do
    return (← PrettyPrinter.ppSignature n).fmt.pretty 100
  return Json.mkObj [
    ("kind", .str (← kindOf n c)),
    ("module", .str (moduleOf env n)),
    ("statement", .str statement),
    ("doc", match ← findDocString? env n with | some d => .str d | none => .null),
    ("typeConstants", sorted c.type.getUsedConstants),
    ("proofConstants", sorted all),
    ("proofTheorems", sorted theorems),
    ("skipped", Json.mkObj skipped.toList)]

def main : CommandElabM Unit := do
  let some input ← IO.getEnv "FACTS_IN" | return
  let some output ← IO.getEnv "FACTS_OUT" | throwError "FACTS_OUT is not set"
  let request ← ofExcept (Json.parse (← IO.FS.readFile input))
  let names ← ofExcept (request.getObjValAs? (Array String) "names")
  let follow ← ofExcept (request.getObjValAs? (Array String) "follow")
  let mut out : Array (String × Json) := #[]
  let mut seen : Std.HashSet String := {}
  let mut more : Array String := #[]
  for s in names ++ follow do
    if seen.contains s then continue
    seen := seen.insert s
    let facts ← liftTermElabM (factsFor s.toName)
    out := out.push (s, facts)
    if follow.contains s then
      more := more ++ (facts.getObjValAs? (Array String) "proofTheorems").toOption.getD #[]
  for s in more do
    if seen.contains s then continue
    seen := seen.insert s
    out := out.push (s, ← liftTermElabM (factsFor s.toName))
  IO.FS.writeFile output (Json.mkObj out.toList).compress

end Facts

run_cmd Facts.main
