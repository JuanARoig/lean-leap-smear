import Init

/-!
# A noon-to-noon linear leap smear

The origin of both coordinates is UTC noon before the event. The input counts
elapsed SI seconds on a uniform timescale. The output counts displayed seconds
on a clock whose days always have 86,400 seconds. All times are rational.
-/

namespace LeapSmear

inductive Leap where
  | positive
  | negative
  deriving Repr, DecidableEq, BEq

open Leap

/-- Change in the length of a UTC day, in SI seconds. -/
def adjustment : Leap → Rat
  | positive => 1
  | negative => -1

/-- Displayed seconds in the smear window. -/
def day : Rat := 86400

/-- SI seconds between the two UTC noons. -/
def span (event : Leap) : Rat := day + adjustment event

/-- Displayed seconds per SI second while the smear is active. -/
def rate (event : Leap) : Rat := day / span event

/-- Convert an elapsed SI time into a smeared clock reading. -/
def smear (event : Leap) (t : Rat) : Rat :=
  if t ≤ 0 then t
  else if t < span event then t * rate event
  else t - adjustment event

/-- Convert a smeared reading back into elapsed SI seconds. -/
def unsmear (event : Leap) (s : Rat) : Rat :=
  if s ≤ 0 then s
  else if s < day then s * (span event / day)
  else s + adjustment event

theorem before_start (event : Leap) {t : Rat} (h : t ≤ 0) :
    smear event t = t := by
  simp [smear, h]

theorem after_end (event : Leap) {t : Rat} (h : span event ≤ t) :
    smear event t = t - adjustment event := by
  cases event <;> simp only [smear, span, day, adjustment] at * <;> grind

/-- The interior formula agrees with both exterior formulas at the joins. -/
theorem in_window (event : Leap) {t : Rat} (lo : 0 ≤ t) (hi : t ≤ span event) :
    smear event t = t * rate event := by
  cases event <;> simp only [smear, rate, span, day, adjustment] at * <;> grind

theorem noon_to_noon (event : Leap) :
    smear event 0 = 0 ∧ smear event (span event) = day := by
  cases event <;> simp only [smear, span, day, adjustment] <;> grind

theorem midpoint (event : Leap) : smear event (span event / 2) = 43200 := by
  cases event <;> simp only [smear, rate, span, day, adjustment] <;> grind

/-- A global inverse, including instants before and after the event. -/
theorem unsmear_smear (event : Leap) (t : Rat) :
    unsmear event (smear event t) = t := by
  cases event <;> simp only [unsmear, smear, rate, span, day, adjustment] <;> grind

theorem smear_unsmear (event : Leap) (s : Rat) :
    smear event (unsmear event s) = s := by
  cases event <;> simp only [unsmear, smear, rate, span, day, adjustment] <;> grind

/-- Worst relative rate error, as a fraction of nominal clock speed. -/
def drift (event : Leap) : Rat := 1 / span event

/-- A bound on every interval, even one that straddles a join. -/
def RateBound (f : Rat → Rat) (ε : Rat) : Prop :=
  ∀ x y : Rat, x ≤ y →
    (1 - ε) * (y - x) ≤ f y - f x ∧ f y - f x ≤ (1 + ε) * (y - x)

theorem smear_rate_bound (event : Leap) : RateBound (smear event) (drift event) := by
  intro x y h
  cases event <;> simp only [smear, rate, drift, span, day, adjustment] <;> grind

theorem below_twelve_ppm (event : Leap) : drift event < 12 / 1000000 := by
  cases event <;> simp only [drift, span, day, adjustment] <;> grind

theorem strictly_increasing (event : Leap) {x y : Rat} (h : x < y) :
    smear event x < smear event y := by
  have low := (smear_rate_bound event x y (Rat.le_of_lt h)).1
  cases event <;> simp only [drift, span, day, adjustment] at low <;> grind

/-- A quantitative form of continuity on the entire rational timeline. -/
theorem lipschitz (event : Leap) (x y : Rat) :
    (smear event y - smear event x).abs ≤ (1 + drift event) * (y - x).abs := by
  have fwd := smear_rate_bound event x y
  have rev := smear_rate_bound event y x
  unfold Rat.abs
  cases event <;> simp only [drift, span, day, adjustment] at * <;> grind

/-! ## The optimal rate bound -/

/-- The two endpoint values that any competing clock must attain. -/
def Aligned (event : Leap) (f : Rat → Rat) : Prop :=
  f 0 = 0 ∧ f (span event) = day

/-- The full interval alone forces this much worst-case relative rate error. -/
theorem rate_lower_bound (event : Leap) {f : Rat → Rat} {ε : Rat}
    (anchors : Aligned event f) (bound : RateBound f ε) :
    drift event ≤ ε := by
  have pos : 0 ≤ span event := by cases event <;> simp only [span, day, adjustment] <;> grind
  have endpoints := bound 0 (span event) pos
  rw [anchors.1, anchors.2] at endpoints
  cases event <;> simp only [drift, span, day, adjustment] at endpoints ⊢ <;> grind

/-- To attain the optimum, a clock must agree with the linear smear throughout
the window. Apply the bound separately to the two intervals meeting at `t`. -/
theorem optimal_unique (event : Leap) {f : Rat → Rat}
    (anchors : Aligned event f) (bound : RateBound f (drift event))
    {t : Rat} (lo : 0 ≤ t) (hi : t ≤ span event) :
    f t = smear event t := by
  have left := bound 0 t lo
  have right := bound t (span event) hi
  rw [anchors.1] at left
  rw [anchors.2] at right
  rw [in_window event lo hi]
  cases event <;> simp only [drift, rate, span, day, adjustment] at left right ⊢ <;> grind

/-! ## Comparing ordinary UTC clock labels -/

/-- A UTC label expressed as nominal seconds since the first noon.
On insertion day the extra label 23:59:60 has no slot on this coordinate.
On deletion day the clock skips 23:59:59. -/
def ordinaryUTC : Leap → Rat → Option Rat
  | positive, t =>
    if t < 43200 then some t
    else if t < 43201 then none
    else some (t - 1)
  | negative, t =>
    if t < 43199 then some t
    else some (t + 1)

/-- The elapsed SI time at which UTC reaches the following midnight. -/
def midnight (event : Leap) : Rat := 43200 + adjustment event

/-- Positive means that the smeared clock reads ahead of the ordinary UTC label. -/
def offset (event : Leap) (t : Rat) : Option Rat :=
  (ordinaryUTC event t).map fun utc => smear event t - utc

/-- The maximum absolute difference on ordinary UTC labels, in seconds. -/
def peak (event : Leap) : Rat := 43200 / span event

theorem extra_label_iff (event : Leap) (t : Rat) :
    ordinaryUTC event t = none ↔ event = positive ∧ 43200 ≤ t ∧ t < 43201 := by
  cases event <;> simp only [ordinaryUTC] <;> grind

/-- Synchronization everywhere outside the smear, including both endpoints. -/
theorem synchronized (event : Leap) {t : Rat} (outside : t ≤ 0 ∨ span event ≤ t) :
    offset event t = some 0 := by
  cases event <;> simp only [offset, ordinaryUTC, smear, span, day, adjustment] at * <;>
    grind [Option.map]

/-- The stated bound holds wherever an ordinary UTC label exists. -/
theorem offset_bound (event : Leap) {t d : Rat} (h : offset event t = some d) :
    d.abs ≤ peak event := by
  cases event <;> simp only [offset, ordinaryUTC, peak, span, day, adjustment] at h ⊢ <;>
    simp only [smear, rate, span, day, adjustment, Rat.abs] at h ⊢ <;> grind [Option.map]

/-- At UTC midnight the bound is attained, with opposite signs for the two events. -/
theorem midnight_offset (event : Leap) :
    offset event (midnight event) = some (adjustment event * peak event) := by
  cases event <;> simp only [offset, ordinaryUTC, midnight, peak, span, day, adjustment] <;>
    simp only [smear, rate, span, day, adjustment] <;> grind [Option.map]

theorem sharp_offset (event : Leap) :
    ∃ t d, offset event t = some d ∧ d.abs = peak event := by
  refine ⟨midnight event, adjustment event * peak event, midnight_offset event, ?_⟩
  cases event <;> simp only [adjustment, peak, span, day, Rat.abs] <;> grind

theorem half_second_comparison :
    peak positive < 1 / 2 ∧ 1 / 2 < peak negative := by
  simp only [peak, span, day, adjustment]
  grind

/-! ## What survives conversion to whole ticks -/

/-- A display with a fixed number of ticks per second, rounded toward minus infinity. -/
def ticks (scale : Nat) (s : Rat) : Int := (scale * s).floor

theorem rounding_error (scale : Nat) (s : Rat) :
    0 ≤ scale * s - (ticks scale s : Rat) ∧
    scale * s - (ticks scale s : Rat) < 1 := by
  have bot := Rat.floor_le (scale * s)
  have top := Rat.lt_floor_add_one (scale * s)
  rw [Rat.intCast_add, Rat.intCast_one] at top
  unfold ticks
  grind

theorem ticks_nondecreasing (event : Leap) (scale : Nat) {x y : Rat} (h : x ≤ y) :
    ticks scale (smear event x) ≤ ticks scale (smear event y) := by
  apply Rat.floor_monotone
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  have := strictly_increasing event (x := x) (y := y)
  grind

/-- A positive leap compresses the first input nanosecond into the first
output tick. Two distinct grid points therefore display the same integer. -/
theorem nanosecond_collision :
    ticks 1000000000 (smear positive 0) =
    ticks 1000000000 (smear positive (1 / 1000000000)) := by
  have zero : ∀ s : Rat, 0 ≤ s → s < 1 → s.floor = 0 := by
    intro s lo hi
    have h₁ : 0 ≤ s.floor := Rat.le_floor_iff.mpr (by rwa [Rat.intCast_zero])
    have h₂ : s.floor < 1 := Rat.floor_lt_iff.mpr (by rwa [Rat.intCast_one])
    omega
  unfold ticks
  apply Eq.trans (b := (0 : Int))
  · apply zero <;> simp only [smear, rate, span, day, adjustment] <;> grind
  · symm
    apply zero <;> simp only [smear, rate, span, day, adjustment] <;> grind

/-- An exact inverse from floored nanoseconds cannot recover every input tick. -/
theorem no_tick_inverse :
    ¬ ∃ restore : Int → Int, ∀ n : Int,
      restore (ticks 1000000000 (smear positive (n / (1000000000 : Rat)))) = n := by
  rintro ⟨restore, ok⟩
  have h₀ := ok 0
  have h₁ := ok 1
  rw [Rat.intCast_zero, show (0 : Rat) / 1000000000 = 0 by grind, nanosecond_collision] at h₀
  rw [Rat.intCast_one] at h₁
  omega

end LeapSmear
