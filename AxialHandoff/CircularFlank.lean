import AxialHandoff.Flank
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The cancellation-resistant circular working flank in `Cost.arc`. -/

namespace AxialHandoff

open Filter Set
open scoped Topology

noncomputable section

def circleY (ell radius center x : ℝ) : ℝ := ell * (x - center) / radius

def circleZ (ell radius center x : ℝ) : ℝ :=
  let y := circleY ell radius center x
  Real.sqrt ((1 - y) * (1 + y))

def circleValue (ell radius center origin x : ℝ) : ℝ :=
  radius * ((circleY ell radius center x) ^ 2 / (1 + circleZ ell radius center x)) + origin

def circleSlope (ell radius center x : ℝ) : ℝ :=
  ell * circleY ell radius center x / circleZ ell radius center x

def circleCurvature (ell radius center x : ℝ) : ℝ :=
  (ell ^ 2 / radius) / (circleZ ell radius center x) ^ 3

private theorem circle_radicand_pos {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    0 < (1 - y) * (1 + y) :=
  mul_pos (sub_pos.mpr hy.2) (by linarith [hy.1])

private theorem circleZ_pos {ell radius center x : ℝ}
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    0 < circleZ ell radius center x :=
  Real.sqrt_pos.2 (circle_radicand_pos hy)

private theorem circle_unit {ell radius center x : ℝ}
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    circleZ ell radius center x ^ 2 + circleY ell radius center x ^ 2 = 1 := by
  unfold circleZ
  rw [Real.sq_sqrt (circle_radicand_pos hy).le]
  ring

private theorem hasDerivAt_circleY (ell radius center x : ℝ) :
    HasDerivAt (circleY ell radius center) (ell / radius) x := by
  change HasDerivAt (fun t => ell * (t - center) / radius) (ell / radius) x
  simpa only [mul_one, id_eq] using!
    (((hasDerivAt_id x).sub_const center).const_mul ell).div_const radius

private theorem hasDerivAt_circleZ {ell radius center x : ℝ}
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (circleZ ell radius center)
      (-(circleY ell radius center x * (ell / radius)) / circleZ ell radius center x) x := by
  have h := hasDerivAt_circleY ell radius center x
  have hd := ((h.const_sub 1).mul (h.const_add 1)).sqrt (circle_radicand_pos hy).ne'
  change HasDerivAt (circleZ ell radius center) _ x at hd
  apply hd.congr_deriv
  change ((-(ell / radius)) * (1 + circleY ell radius center x) +
      (1 - circleY ell radius center x) * (ell / radius)) /
      (2 * circleZ ell radius center x) = _
  rw [show (-(ell / radius)) * (1 + circleY ell radius center x) +
      (1 - circleY ell radius center x) * (ell / radius) =
      2 * (-(circleY ell radius center x * (ell / radius))) by ring]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem circleValue_eq_sagitta {ell radius center x : ℝ} (origin : ℝ)
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    circleValue ell radius center origin x = radius * (1 - circleZ ell radius center x) + origin := by
  have hz := circleZ_pos hy
  have h := circle_unit hy
  unfold circleValue
  rw [show circleY ell radius center x ^ 2 / (1 + circleZ ell radius center x) =
    1 - circleZ ell radius center x by
      apply (div_eq_iff (by positivity)).2
      nlinarith only [h]]

theorem hasDerivAt_circleValue {ell radius center x : ℝ} (origin : ℝ) (hr : 0 < radius)
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (circleValue ell radius center origin) (circleSlope ell radius center x) x := by
  have h := ((hasDerivAt_circleZ hy).const_sub 1).const_mul radius |>.add_const origin
  have he : radius * - (-(circleY ell radius center x * (ell / radius)) / circleZ ell radius center x) =
      circleSlope ell radius center x := by
    unfold circleSlope
    field_simp [hr.ne', (circleZ_pos hy).ne']
  apply (h.congr_deriv he).congr_of_eventuallyEq
  have hnear := (hasDerivAt_circleY ell radius center x).continuousAt
    (isOpen_Ioo.mem_nhds hy)
  filter_upwards [hnear] with t ht
  exact circleValue_eq_sagitta origin ht

theorem hasDerivAt_circleSlope {ell radius center x : ℝ} (hr : 0 < radius)
    (hy : circleY ell radius center x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (circleSlope ell radius center) (circleCurvature ell radius center x) x := by
  have hz := circleZ_pos hy
  have h := ((hasDerivAt_circleY ell radius center x).const_mul ell).div
    (hasDerivAt_circleZ hy) hz.ne'
  change HasDerivAt (circleSlope ell radius center) _ x at h
  apply h.congr_deriv
  let y := circleY ell radius center x
  let z := circleZ ell radius center x
  change (ell * (ell / radius) * z - (ell * y) * (-(y * (ell / radius)) / z)) /
    z ^ 2 = (ell ^ 2 / radius) / z ^ 3
  have hsum : z ^ 2 + y ^ 2 = 1 := circle_unit hy
  calc
    _ = (ell ^ 2 / radius) / z ^ 3 * (z ^ 2 + y ^ 2) := by
      field_simp [hr.ne', hz.ne']
      ring
    _ = _ := by rw [hsum, mul_one]

def circularLeft (ell radius phase angle : ℝ) : ℝ :=
  phase - min (phase * 0.65) (radius / ell * Real.cos angle * 0.6)

def circularRight (tip ell radius phase angle : ℝ) : ℝ :=
  phase + min ((tip - phase) * 0.8) (radius / ell * (1 - Real.cos angle) * 0.65)

def circularCenter (ell radius phase angle : ℝ) : ℝ :=
  phase - radius / ell * Real.cos angle

def circularFlank (tip ell radius phase angle : ℝ) : Flank :=
  let left := circularLeft ell radius phase angle
  let right := circularRight tip ell radius phase angle
  let center := circularCenter ell radius phase angle
  let h := circleSlope ell radius center left / left
  let origin := left * (left * h / 2) - circleValue ell radius center 0 left
  { left := left
    right := right
    tip := tip
    entryCurvature := h
    middle := circleValue ell radius center origin
    middleSlope := circleSlope ell radius center
    middleCurvature := circleCurvature ell radius center
    exitCurvature := circleCurvature ell radius center right }

private theorem cos_bounds {angle : ℝ} (ha : 0 < angle) (hat : angle < Real.pi / 2) :
    0 < Real.cos angle ∧ Real.cos angle < 1 := by
  constructor
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hat⟩
  · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hat.le ha

theorem circularFlank_bounds {tip ell radius phase angle : ℝ}
    (he : 0 < ell) (hr : 0 < radius) (hp : 0 < phase) (ht : phase < tip)
    (ha : 0 < angle) (hat : angle < Real.pi / 2) :
    let f := circularFlank tip ell radius phase angle
    0 < f.left ∧ f.left < phase ∧ phase < f.right ∧ f.right < tip := by
  obtain ⟨hc, hc'⟩ := cos_bounds ha hat
  dsimp [circularFlank, circularLeft, circularRight]
  have hleft : 0 < min (phase * 0.65) (radius / ell * Real.cos angle * 0.6) := by
    exact lt_min (by positivity) (by positivity)
  have hright : 0 < min ((tip - phase) * 0.8) (radius / ell * (1 - Real.cos angle) * 0.65) := by
    have hw := sub_pos.mpr ht
    have hcos := sub_pos.mpr hc'
    exact lt_min (by positivity) (by positivity)
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · linarith only [hp, min_le_left (phase * 0.65) (radius / ell * Real.cos angle * 0.6)]
  · linarith only [ht,
      min_le_left ((tip - phase) * 0.8) (radius / ell * (1 - Real.cos angle) * 0.65)]

/-- The circular segment stays strictly inside the domain of the square root and its derivatives. -/
theorem circularFlank_arc_domain {tip ell radius phase angle x : ℝ}
    (he : 0 < ell) (hr : 0 < radius) (ha : 0 < angle) (hat : angle < Real.pi / 2)
    (hx : x ∈ Icc (circularLeft ell radius phase angle) (circularRight tip ell radius phase angle)) :
    circleY ell radius (circularCenter ell radius phase angle) x ∈ Ioo 0 1 := by
  obtain ⟨hc, hc'⟩ := cos_bounds ha hat
  let ρ := radius / ell
  have hρ : 0 < ρ := div_pos hr he
  have h0 : 0 < ρ * Real.cos angle := mul_pos hρ hc
  have h1 : 0 < ρ * (1 - Real.cos angle) := mul_pos hρ (sub_pos.mpr hc')
  have hl : phase - min (phase * 0.65) (ρ * Real.cos angle * 0.6) ≤ x := hx.1
  have hu : x ≤ phase + min ((tip - phase) * 0.8) (ρ * (1 - Real.cos angle) * 0.65) := hx.2
  have hy : circleY ell radius (circularCenter ell radius phase angle) x =
      (x - (phase - ρ * Real.cos angle)) / ρ := by
    unfold circleY circularCenter ρ
    rw [div_div_eq_mul_div, mul_comm ell]
  rw [hy]
  refine ⟨div_pos ?_ hρ, (div_lt_iff₀ hρ).2 ?_⟩
  · linarith only [hl, h0, min_le_right (phase * 0.65) (ρ * Real.cos angle * 0.6)]
  · linarith only [hu, h1,
      min_le_right ((tip - phase) * 0.8) (ρ * (1 - Real.cos angle) * 0.65)]

private theorem circleY_mem_deriv_domain {ell radius center x : ℝ}
    (hx : circleY ell radius center x ∈ Ioo 0 1) :
    circleY ell radius center x ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], hx.2⟩

theorem circularFlank_valid {tip ell radius phase angle : ℝ}
    (he : 0 < ell) (hr : 0 < radius) (hp : 0 < phase) (ht : phase < tip)
    (ha : 0 < angle) (hat : angle < Real.pi / 2) :
    (circularFlank tip ell radius phase angle).Valid := by
  let f := circularFlank tip ell radius phase angle
  obtain ⟨hl, hlp, hpr, hrt⟩ := circularFlank_bounds he hr hp ht ha hat
  have hlr : f.left < f.right := hlp.trans hpr
  have arc {x : ℝ} (hx : x ∈ Icc f.left f.right) :=
    circularFlank_arc_domain he hr ha hat hx
  have hyl := arc (show f.left ∈ Icc f.left f.right from ⟨le_rfl, hlr.le⟩)
  have hyr := arc (show f.right ∈ Icc f.left f.right from ⟨hlr.le, le_rfl⟩)
  have hzL := circleZ_pos (circleY_mem_deriv_domain hyl)
  have hzR := circleZ_pos (circleY_mem_deriv_domain hyr)
  refine ⟨hl, hlr, hrt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos (div_pos (mul_pos he hyl.1) hzL) hl
  · exact div_pos (div_pos (pow_pos he _) hr) (pow_pos hzR _)
  · simp [circularFlank, circleValue, Flank.entry, tangentQuadratic]
  · change f.middleSlope f.left = f.left * (f.middleSlope f.left / f.left)
    exact (mul_div_cancel₀ _ hl.ne').symm
  · intro x hx
    exact hasDerivAt_circleValue _ hr (circleY_mem_deriv_domain (arc hx))
  · intro x hx
    exact hasDerivAt_circleSlope hr (circleY_mem_deriv_domain (arc hx))
  · intro x hx
    exact div_pos (div_pos (pow_pos he _) hr)
      (pow_pos (circleZ_pos (circleY_mem_deriv_domain (arc hx))) _)

/-- The pressure angle sets the exact working slope and circular curvature. -/
theorem circularFlank_working_jet {tip ell radius phase angle : ℝ}
    (he : 0 < ell) (hr : 0 < radius) (hp : 0 < phase) (ht : phase < tip)
    (ha : 0 < angle) (hat : angle < Real.pi / 2) :
    let f := circularFlank tip ell radius phase angle
    f.slope phase = ell / Real.tan angle ∧
    HasDerivAt f.slope ((ell ^ 2 / radius) / Real.sin angle ^ 3) phase := by
  let f := circularFlank tip ell radius phase angle
  let center := circularCenter ell radius phase angle
  obtain ⟨_, hl, hh, _⟩ := circularFlank_bounds he hr hp ht ha hat
  obtain ⟨hc, _⟩ := cos_bounds ha hat
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hy : circleY ell radius center phase = Real.cos angle := by
    dsimp [circleY, center, circularCenter]
    field_simp [he.ne', hr.ne']
    ring
  have hz : circleZ ell radius center phase = Real.sin angle := by
    dsimp only [circleZ]
    rw [hy, show (1 - Real.cos angle) * (1 + Real.cos angle) = Real.sin angle ^ 2 by
      nlinarith only [Real.sin_sq_add_cos_sq angle], Real.sqrt_sq hs.le]
  change f.slope phase = _ ∧ _
  constructor
  · rw [f.slope_middle hl hh.le]
    change circleSlope ell radius center phase = _
    rw [circleSlope, hy, hz, Real.tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne']
  · have hd := f.hasDerivAt_slope_middle (circularFlank_valid he hr hp ht ha hat) hl hh
    change HasDerivAt f.slope (circleCurvature ell radius center phase) phase at hd
    rwa [circleCurvature, hz] at hd

end

end AxialHandoff
