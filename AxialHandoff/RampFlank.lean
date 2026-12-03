import AxialHandoff.Flank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The nearly linear working flank in `Cost.ramp`. -/

namespace AxialHandoff

open Set

noncomputable section

def rampLeft (phase : ℝ) : ℝ := phase * 0.38

def rampRight (tip phase : ℝ) : ℝ := phase + (tip - phase) * 0.82

def rampCurvature (tip phase target : ℝ) : ℝ :=
  0.025 * target / (rampRight tip phase - rampLeft phase)

def rampEntryCurvature (tip phase target : ℝ) : ℝ :=
  (target - (phase - rampLeft phase) * rampCurvature tip phase target) / rampLeft phase

def rampFlank (tip phase target : ℝ) : Flank :=
  let left := rampLeft phase
  let right := rampRight tip phase
  let k := rampCurvature tip phase target
  let h := rampEntryCurvature tip phase target
  { left := left
    right := right
    tip := tip
    entryCurvature := h
    middle := fun x => tangentQuadratic (left * (left * h / 2)) (h * left) k (x - left)
    middleSlope := fun x => h * left + (x - left) * k
    middleCurvature := fun _ => k
    exitCurvature := h }

theorem ramp_flank_bounds {tip phase : ℝ} (hp : 0 < phase) (ht : phase < tip) :
    0 < rampLeft phase ∧ rampLeft phase < phase ∧
      phase < rampRight tip phase ∧ rampRight tip phase < tip := by
  unfold rampLeft rampRight
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem rampFlank_middle_curvature (tip phase target x : ℝ) :
    HasDerivAt (rampFlank tip phase target).middleSlope (rampCurvature tip phase target) x := by
  simpa [rampFlank] using
    (((hasDerivAt_id x).sub_const (rampLeft phase)).mul_const
      (rampCurvature tip phase target)).const_add
        (rampEntryCurvature tip phase target * rampLeft phase)

theorem rampFlank_valid {tip phase target : ℝ} (hp : 0 < phase) (ht : phase < tip)
    (hs : 0 < target) : (rampFlank tip phase target).Valid := by
  obtain ⟨hl, hlp, hpr, hr⟩ := ramp_flank_bounds hp ht
  have hw := sub_pos.mpr (hlp.trans hpr)
  have hk : 0 < rampCurvature tip phase target := by
    unfold rampCurvature
    positivity
  have hwidth : (phase - rampLeft phase) * rampCurvature tip phase target <
      0.025 * target := by
    calc
      _ < (rampRight tip phase - rampLeft phase) * rampCurvature tip phase target :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right hpr _) hk
      _ = _ := by unfold rampCurvature; field_simp [hw.ne']
  have hh : 0 < rampEntryCurvature tip phase target := by
    exact div_pos (by linarith) hl
  refine ⟨hl, hlp.trans hpr, hr, hh, hh, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rampFlank, Flank.entry, tangentQuadratic]
  · simp [rampFlank, mul_comm]
  · intro x _
    exact hasDerivAt_tangentQuadratic _ _ _ _ _
  · intro x _
    exact rampFlank_middle_curvature tip phase target x
  · intro _ _
    exact hk

theorem rampFlank_valid_of_angle {tip phase ell angle : ℝ} (hp : 0 < phase)
    (ht : phase < tip) (he : 0 < ell) (ha : 0 < angle) (ha' : angle < Real.pi / 2) :
    (rampFlank tip phase (ell / Real.tan angle)).Valid :=
  rampFlank_valid hp ht (div_pos he (Real.tan_pos_of_pos_of_lt_pi_div_two ha ha'))

/-- The working phase is on the middle segment, where the slope is the requested target. -/
theorem rampFlank_working_slope {tip phase target : ℝ} (hp : 0 < phase) (ht : phase < tip) :
    (rampFlank tip phase target).slope phase = target := by
  obtain ⟨hl, hlp, hpr, _⟩ := ramp_flank_bounds hp ht
  rw [Flank.slope_middle (rampFlank tip phase target) hlp hpr.le]
  dsimp [rampFlank, rampEntryCurvature]
  field_simp [hl.ne']
  ring

theorem rampFlank_working_curvature {tip phase target : ℝ} (hp : 0 < phase) (ht : phase < tip)
    (hs : 0 < target) :
    HasDerivAt (rampFlank tip phase target).slope (rampCurvature tip phase target) phase := by
  obtain ⟨_, hl, hr, _⟩ := ramp_flank_bounds hp ht
  exact (rampFlank tip phase target).hasDerivAt_slope_middle (rampFlank_valid hp ht hs) hl hr

/-- This is the min/max form used by `Cost.at` past the entry, including the exact right join. -/
theorem rampFlank_at {tip phase target x : ℝ}
    (hx : rampLeft phase < x) :
    let f := rampFlank tip phase target
    let dx := min x f.right - f.left
    let s0 := f.entryCurvature * f.left
    let tail := max 0 (x - f.right)
    let s := s0 + dx * rampCurvature tip phase target
    f.cost x = s0 * f.left / 2 + dx * (s0 + dx * rampCurvature tip phase target / 2) +
      tail * (s + tail * f.entryCurvature / 2) ∧
    f.slope x = s + tail * f.entryCurvature ∧
    f.second x = (if tail = 0 then rampCurvature tip phase target else f.entryCurvature) := by
  dsimp only
  by_cases hr : x ≤ rampRight tip phase
  · rw [Flank.cost_middle _ hx hr, Flank.slope_middle _ hx hr, Flank.second_middle _ hx hr]
    simp only [rampFlank, min_eq_left hr, max_eq_left (sub_nonpos.mpr hr), zero_mul, add_zero,
      tangentQuadratic, if_true, and_self]
    constructor
    · ring
    · trivial
  · have hr' : rampRight tip phase < x := lt_of_not_ge hr
    rw [Flank.cost_exit _ hr', Flank.slope_exit _ hr', Flank.second_exit _ hr']
    simp only [Flank.exit, rampFlank, min_eq_right hr'.le, max_eq_right (sub_nonneg.mpr hr'.le),
      tangentQuadratic, if_neg (sub_ne_zero.mpr hr'.ne'), and_self]
    constructor
    · ring
    · trivial

end

end AxialHandoff
