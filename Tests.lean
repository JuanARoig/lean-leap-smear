import LeapSmear

open LeapSmear LeapSmear.Leap

-- The UTC label jumps over one second on deletion and gains a distinct label on insertion.
example : ordinaryUTC negative 43198 = some 43198 := by simp only [ordinaryUTC]; grind
example : ordinaryUTC negative 43199 = some 43200 := by simp only [ordinaryUTC]; grind
example : ordinaryUTC positive (86401 / 2) = none := by rw [extra_label_iff]; grind
example : ordinaryUTC positive 43201 = some 43200 := by simp only [ordinaryUTC]; grind

private def requireEq {α : Type} [BEq α] [Repr α] (name : String) (t : Rat) (got want : α) : IO Unit := do
  if got != want then
    throw <| IO.userError s!"{name} at {t} s expected {repr want}, got {repr got}"

/-- A second formulation accumulates a clamped, signed one-second correction.
The two constants here come from the lengths of the physical days. -/
private def reference (event : Leap) (t : Rat) : Rat :=
  let duration : Rat := if event == positive then 86401 else 86399
  let progress := max 0 (min 1 (t / duration))
  if event == positive then t - progress else t + progress

private def sample (event : Leap) (t : Rat) : IO Unit := do
  let s := smear event t
  requireEq "forward" t s (reference event t)
  requireEq "inverse after forward" t (unsmear event s) t
  requireEq "forward after inverse" t (smear event (unsmear event t)) t
  if let some d := offset event t then
    unless d.abs ≤ peak event do
      throw <| IO.userError s!"UTC offset out of bounds at {t} s"

/-- Check every half-second from one second before the window to one second
after it, then probe both sides of the joins and UTC transitions at 1 ns. -/
private def sweep (event : Leap) (length : Nat) : IO Nat := do
  let count := 2 * length + 5
  let mut previous : Rat := -2
  for i in [:count] do
    let t : Rat := (i : Rat) / 2 - 1
    sample event t
    let current := smear event t
    unless previous < current do
      throw <| IO.userError s!"Nonincreasing reading at {t} s"
    previous := current
  let ns : Rat := 1 / 1000000000
  let boundaries : List Rat := [0, 43199, 43200, 43201, span event]
  for t in boundaries do
    sample event (t - ns)
    sample event (t + ns)
  return count + 2 * boundaries.length

def main : IO Unit := do
  let a ← sweep positive 86401
  let b ← sweep negative 86399
  -- Check the displayed microseconds of Google's illustrative positive leap.
  requireEq "start of extra second" 43200 (ticks 1000000 (smear positive 43200)) 43199500005
  requireEq "smeared midnight" (86401/2) (smear positive (86401/2)) 43200
  requireEq "end of extra second" 43201 (ticks 1000000 (smear positive 43201)) 43200499994
  requireEq "negative midnight" 43199 (offset negative 43199) (some (-43200/86399))
  requireEq "positive midnight" 43201 (offset positive 43201) (some (43200/86401))
  IO.println s!"Checked {a + b} samples across both signs, plus midnight and boundary examples."
