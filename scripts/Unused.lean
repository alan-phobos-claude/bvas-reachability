
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut seen : NameHashSet := {}
  let mut todo : Array Name := #[`OMA.solution]
  while 0 < todo.size do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut cs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
    match ci with
    | .inductInfo i => cs := cs ++ i.ctors.toArray ++ i.all.toArray
    | .ctorInfo c => cs := cs.push c.induct
    | .recInfo r => cs := cs ++ r.all.toArray
    | _ => pure ()
    for c in cs do
      if !seen.contains c then todo := todo.push c
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₂.toList do
    if let some r ← findDeclarationRanges? n then
      let tag := if seen.contains n then "USED" else "UNUSED"
      out := out.push s!"{tag} {r.range.pos.line} {r.range.pos.column} {r.range.endPos.line} {r.range.endPos.column} {n}"
  logInfo (String.intercalate "\n" out.toList)
