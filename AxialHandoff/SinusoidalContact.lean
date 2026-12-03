import AxialHandoff.Sinusoidal
import AxialHandoff.Registration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Exact sinusoidal contact branches and a geometric coverage certificate. -/

noncomputable section

namespace AxialHandoff

open Real Set

/-- The residual has precisely two branches modulo a tooth period. The
height condition of the contact test is automatic on the central wave lobe. -/
theorem sine_contact_branches {a b u v : ℝ} (hb : 0 < b) (hab : b < a)
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    (a * sin u = b * sin v ∧ 0 < a * cos u + b * cos v) ↔
      (|(a / b) * sin u| ≤ 1 ∧
        ∃ j : ℤ, v = 2 * (j : ℝ) * π + arcsin ((a / b) * sin u) ∨
          v = (2 * (j : ℝ) + 1) * π - arcsin ((a / b) * sin u)) := by
  have ha := hb.trans hab
  have hphase : a * sin u = b * sin v ↔ (a / b) * sin u = sin v := by
    rw [div_mul_eq_mul_div, div_eq_iff hb.ne']
    rw [mul_comm (sin v) b]
  have hheight (hres : a * sin u = b * sin v) : 0 < a * cos u + b * cos v := by
    have hp : 0 < a * cos u := mul_pos ha (cos_pos_of_mem_Ioo hu)
    have hsq : (a * cos u) ^ 2 - (b * cos v) ^ 2 = a ^ 2 - b ^ 2 := by
      calc
        _ = a ^ 2 - b ^ 2 - ((a * sin u) ^ 2 - (b * sin v) ^ 2) := by
          linear_combination a ^ 2 * cos_sq_add_sin_sq u - b ^ 2 * cos_sq_add_sin_sq v
        _ = _ := by rw [hres, sub_self, sub_zero]
    by_contra! hn
    have hle : a * cos u ≤ -(b * cos v) := by linarith
    have hs := pow_le_pow_left₀ hp.le hle 2
    have hd := pow_lt_pow_left₀ hab hb.le (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hsq, hd, hs]
  constructor
  · rintro ⟨hs, _⟩
    have he := hphase.mp hs
    have hbound : |(a / b) * sin u| ≤ 1 := by
      rw [he]
      exact abs_sin_le_one v
    have hs' : sin (arcsin ((a / b) * sin u)) = sin v := by
      rw [sin_arcsin (abs_le.mp hbound).1 (abs_le.mp hbound).2, he]
    exact ⟨hbound, sin_eq_sin_iff.mp hs'⟩
  · rintro ⟨hbound, hj⟩
    have hh := sin_eq_sin_iff.mpr hj
    rw [sin_arcsin (abs_le.mp hbound).1 (abs_le.mp hbound).2] at hh
    exact ⟨hphase.mpr hh, hheight (hphase.mpr hh)⟩

/-- In the interior of the wave lobe the inverse-sine branches have the
stated slopes. The minus branch strictly descends when the count ratio is positive. -/
theorem sine_branch_derivatives {ratio k u : ℝ} (hr : 0 < ratio) (hk : 0 < k)
    (hu : u ∈ Ioo (-(π / 2)) (π / 2)) (hs : |ratio * sin u| < 1) :
    let g := ratio * cos u / √(1 - (ratio * sin u) ^ 2)
    HasDerivAt (fun x => arcsin (ratio * sin x) - k * x) (g - k) u ∧
      HasDerivAt (fun x => π - arcsin (ratio * sin x) - k * x) (-g - k) u ∧
      -g - k < 0 := by
  have hg : 0 < ratio * cos u / √(1 - (ratio * sin u) ^ 2) := by
    apply div_pos (mul_pos hr (cos_pos_of_mem_Ioo hu)) (sqrt_pos.2 _)
    nlinarith only [sq_lt_sq.mpr (by simpa using hs : |ratio * sin u| < |(1 : ℝ)|)]
  have hd := (hasDerivAt_arcsin (abs_lt.mp hs).1.ne' (abs_lt.mp hs).2.ne).comp u
    ((hasDerivAt_sin u).const_mul ratio)
  have he : (1 / √(1 - (ratio * sin u) ^ 2)) * (ratio * cos u) =
      ratio * cos u / √(1 - (ratio * sin u) ^ 2) := by ring
  rw [he] at hd
  have hlin : HasDerivAt (fun x : ℝ => k * x) k u := by
    simpa only [mul_one, id_eq] using! (hasDerivAt_id u).const_mul k
  exact ⟨hd.sub hlin, (hd.const_sub π).sub hlin, by linarith⟩

/-- The plus-branch slope changes sign according to a polynomial in
`sin u ^ 2`. In particular a critical point in the interior of a
lobe has this exact squared sine. -/
theorem sine_plus_critical {ratio k u : ℝ}
    (hr : 1 < ratio) (hk : 1 < k) (hu : u ∈ Ioo (-(π / 2)) (π / 2))
    (hs : |ratio * sin u| < 1) :
    ratio * cos u / √(1 - (ratio * sin u) ^ 2) = k ↔
      sin u ^ 2 = (k ^ 2 - ratio ^ 2) / (ratio ^ 2 * (k ^ 2 - 1)) := by
  have hs' : 0 < 1 - (ratio * sin u) ^ 2 := by
    nlinarith only [sq_lt_sq.mpr (by simpa using hs : |ratio * sin u| < |(1 : ℝ)|)]
  let z := √(1 - (ratio * sin u) ^ 2)
  have hz : 0 < z := sqrt_pos.2 hs'
  have hz' : z ^ 2 = 1 - (ratio * sin u) ^ 2 := sq_sqrt hs'.le
  have hpos : 0 < ratio ^ 2 * (k ^ 2 - 1) := by
    have : 0 < k ^ 2 - 1 := by nlinarith
    positivity
  have hdiff : (ratio * cos u) ^ 2 - (k * z) ^ 2 =
      ratio ^ 2 - k ^ 2 + ratio ^ 2 * (k ^ 2 - 1) * sin u ^ 2 := by
    linear_combination ratio ^ 2 * cos_sq_add_sin_sq u - k ^ 2 * hz'
  change ratio * cos u / z = k ↔ _
  rw [div_eq_iff hz.ne', eq_div_iff hpos.ne']
  constructor
  · intro h
    rw [h, sub_self] at hdiff
    linarith only [hdiff]
  · intro h
    have he : (ratio * cos u) ^ 2 = (k * z) ^ 2 := by linarith only [hdiff, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · have h₁ := mul_pos (show 0 < ratio by linarith) (cos_pos_of_mem_Ioo hu)
      have h₂ := mul_pos (show 0 < k by linarith) hz
      linarith

/-- Any registration strictly between the chosen plus-branch value and
`π` has a positive-phase contact. Choosing the plus-branch minimum
gives the band used in the ideal-model coverage test. -/
theorem sine_positive_contact_band {ratio k u₀ umin target : ℝ}
    (hu : 0 < u₀) (hmin : umin ∈ Icc 0 u₀) (hend : ratio * sin u₀ = 1)
    (hlo : arcsin (ratio * sin umin) - k * umin < target) (hhi : target < π) :
    ∃ u ∈ Ioc 0 u₀,
      target = arcsin (ratio * sin u) - k * u ∨
        target = π - arcsin (ratio * sin u) - k * u := by
  let plus := fun u => arcsin (ratio * sin u) - k * u
  let minus := fun u => π - arcsin (ratio * sin u) - k * u
  have hc : Continuous fun u => arcsin (ratio * sin u) :=
    continuous_arcsin.comp (continuous_sin.const_mul ratio)
  have hp : Continuous plus := hc.sub (continuous_id.const_mul k)
  have hm : Continuous minus := (continuous_const.sub hc).sub (continuous_id.const_mul k)
  have hjoin : plus u₀ = minus u₀ := by
    simp [plus, minus, hend, arcsin_one]
    ring
  have hcrest : minus 0 = π := by simp [minus]
  by_cases ht : target ≤ plus u₀
  · obtain ⟨u, hx, he⟩ := intermediate_value_Icc hmin.2 hp.continuousOn
      (show target ∈ Icc (plus umin) (plus u₀) from ⟨hlo.le, ht⟩)
    have hx' : umin < u := lt_of_le_of_ne hx.1 (by rintro rfl; exact hlo.ne he)
    exact ⟨u, ⟨hmin.1.trans_lt hx', hx.2⟩, Or.inl he.symm⟩
  · obtain ⟨u, hx, he⟩ := intermediate_value_Icc' hu.le hm.continuousOn
      (show target ∈ Icc (minus u₀) (minus 0) from by rw [← hjoin, hcrest]; exact ⟨le_of_not_ge ht, hhi.le⟩)
    have hx' : 0 < u := lt_of_le_of_ne hx.1 (by rintro rfl; exact hhi.ne (he.symm.trans hcrest))
    exact ⟨u, ⟨hx', hx.2⟩, Or.inr he.symm⟩

/-- For an affine lobe registration lattice, a useful phase band wider
than one pitch is encountered at every input registration. -/
theorem sine_coverage_from_band {origin lo hi pitch : ℝ} {useful : ℝ → Prop}
    (hp : 0 < pitch) (hw : pitch < hi - lo)
    (hband : ∀ x ∈ Ioo lo hi, useful x) :
    ∃ j : ℤ, useful (origin + (j : ℝ) * pitch) := by
  obtain ⟨j, hj⟩ := strict_registration_overlap origin lo hi pitch 1 hp (by simpa using hw)
  exact ⟨j, hband _ (by simpa using hj (0 : Fin 1))⟩

/-- If the useful band is wider than the registration pitch, every
registration has exact contacts on both torque flanks. The opposite
signs of their wave sines give opposite gap sensitivities. -/
theorem sine_two_sided_lobe_coverage {ratio k u₀ umin origin pitch : ℝ}
    (hr : 0 < ratio) (hu : 0 < u₀) (hu' : u₀ < π / 2)
    (hmin : umin ∈ Icc 0 u₀) (hend : ratio * sin u₀ = 1)
    (hp : 0 < pitch)
    (hw : pitch < π - (arcsin (ratio * sin umin) - k * umin)) :
    (∃ j : ℤ, ∃ u ∈ Ioo 0 (π / 2),
      ratio * sin u = sin (origin + (j : ℝ) * pitch + k * u) ∧ 0 < sin u) ∧
    (∃ j : ℤ, ∃ u ∈ Ioo (-(π / 2)) 0,
      ratio * sin u = sin (origin + (j : ℝ) * pitch + k * u) ∧ sin u < 0) := by
  have positive (base : ℝ) : ∃ j : ℤ, ∃ u ∈ Ioo 0 (π / 2),
      ratio * sin u = sin (base + (j : ℝ) * pitch + k * u) ∧ 0 < sin u := by
    have hband (t : ℝ) (ht : t ∈ Ioo (arcsin (ratio * sin umin) - k * umin) π) :
        ∃ u ∈ Ioo 0 (π / 2), ratio * sin u = sin (t + k * u) ∧ 0 < sin u := by
      obtain ⟨u, huB, h⟩ := sine_positive_contact_band hu hmin hend ht.1 ht.2
      have huP : u < π / 2 := huB.2.trans_lt hu'
      have hsin : 0 < sin u := sin_pos_of_pos_of_lt_pi huB.1 (by linarith [pi_pos])
      have hsin' : ratio * sin u ≤ 1 := by
        rw [← hend]
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact strictMonoOn_sin.monotoneOn ⟨by linarith [huB.1, pi_pos], huP.le⟩
          ⟨by linarith [hu, pi_pos], hu'.le⟩ huB.2
      have he := sin_arcsin ((neg_nonpos.mpr zero_le_one).trans (mul_pos hr hsin).le) hsin'
      refine ⟨u, ⟨huB.1, huP⟩, ?_, hsin⟩
      rcases h with h | h
      · have h' : t + k * u = arcsin (ratio * sin u) := by linarith
        rw [h', he]
      · have h' : t + k * u = π - arcsin (ratio * sin u) := by linarith
        rw [h', sin_pi_sub, he]
    exact sine_coverage_from_band hp hw hband
  refine ⟨positive origin, ?_⟩
  obtain ⟨j, u, huB, he, hs⟩ := positive (-origin)
  refine ⟨-j, -u, ⟨by linarith [huB.2], by linarith [huB.1]⟩, ?_, by simpa using hs⟩
  push_cast
  rw [sin_neg, show origin + -(j : ℝ) * pitch + k * -u =
    -(-origin + (j : ℝ) * pitch + k * u) by ring, sin_neg, ← he]
  ring

end AxialHandoff
