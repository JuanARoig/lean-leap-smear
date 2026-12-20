import LeapSmear

open LeapSmear

private def usage : String :=
  "Usage\n  smear <positive|negative> <forward|inverse|offset> <seconds>\n\n" ++
  "Use seconds from the first noon. Enter an integer, decimal, or fraction.\n" ++
  "forward   Elapsed SI time to smeared reading\n" ++
  "inverse   Smeared reading to elapsed SI time\n" ++
  "offset    Smeared reading minus ordinary UTC label at an elapsed SI time\n\n" ++
  "Example  smear positive forward 43200.5"

/-- Parse an unsigned integer, fixed-point number or fraction without using floats. -/
private def magnitude? (text : String) : Option Rat := do
  match text.splitOn "/" with
  | [num, den] =>
    let a ← num.toNat?
    let b ← den.toNat?
    guard (b != 0)
    return (a : Rat) / b
  | [s] =>
    match s.splitOn "." with
    | [n] => return (← n.toNat? : Nat)
    | [whole, fraction] =>
      let w ← whole.toNat?
      let f ← fraction.toNat?
      return (w : Rat) + (f : Rat) / ((10 ^ fraction.length : Nat) : Rat)
    | _ => none
  | _ => none

private def seconds? (text : String) : Option Rat :=
  match text.dropPrefix? "-" with
  | some rest => (magnitude? rest.toString).map fun value => -value
  | none => magnitude? text

private def query (args : List String) : Except String String := do
  let [kind, op, input] := args | throw usage
  let event ← match kind with
    | "positive" => pure Leap.positive
    | "negative" => pure Leap.negative
    | _ => throw "Select positive or negative."
  let some t := seconds? input | throw "Expected seconds such as -1, 43200.5 or 1/3."
  match op with
  | "forward" => return toString (smear event t)
  | "inverse" => return toString (unsmear event t)
  | "offset" =>
    match offset event t with
    | some d => return toString d
    | none => return "inserted second (23:59:60 UTC)"
  | _ => throw "Select forward, inverse or offset."

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  match query args with
  | .ok answer =>
    IO.println answer
    return 0
  | .error message =>
    IO.eprintln message
    return 2
