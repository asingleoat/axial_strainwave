import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spiral handoff §§4 and 7. Relief leaves the working shoulder
tangent. A relative spiral shift makes the retained contact move in
radius and gives the gap Hessian two positive directions. -/

noncomputable section

namespace AxialHandoff
open Real

/-- A fixed radial wave and logarithmic tooth trace, spiral handoff (18).
The radius must still lie inside the active annulus. -/
theorem logarithmic_contact_radius (r r₀ twist γ offset : ℝ)
    (hr : 0 < r) (hr₀ : 0 < r₀) (ht : twist ≠ 0) :
    γ = twist * log (r / r₀) + offset ↔ r = r₀ * exp ((γ - offset) / twist) := by
  constructor
  · intro h
    have hlog : log (r / r₀) = (γ - offset) / twist := (eq_div_iff ht).2 (by linarith)
    calc
      r = r₀ * (r / r₀) := by field_simp
      _ = r₀ * exp (log (r / r₀)) := by rw [exp_log (div_pos hr hr₀)]
      _ = _ := by rw [hlog]
  · intro h
    have hquot : r / r₀ = exp ((γ - offset) / twist) :=
      (div_eq_iff hr₀.ne').2 (by rw [h]; ring)
    rw [hquot, log_exp]
    field_simp
    ring

/-- The logarithmic registration slope. Its reciprocal gives the
radial progression per unit input angle. -/
theorem logarithmic_registration_derivative {r r₀ twist : ℝ} (hr : r ≠ 0) (hr₀ : r₀ ≠ 0) :
    HasDerivAt (fun x => twist * log (x / r₀)) (twist / r) r := by
  have h := ((hasDerivAt_log (div_ne_zero hr hr₀)).comp r ((hasDerivAt_id r).div_const r₀)).const_mul twist
  have he : twist * ((r / r₀)⁻¹ * (1 / r₀)) = twist / r := by
    rw [inv_div]
    field_simp
  simpa only [he, Function.comp_def, id_eq] using h

/-- The periodic phase relief in spiral handoff (15). -/
def spiralRelief (k shoulder phase : ℝ) : ℝ :=
  k / (2 * sin shoulder ^ 2) * (cos phase - cos shoulder) ^ 2

private def reliefSlope (k shoulder phase : ℝ) : ℝ :=
  (-k / sin shoulder ^ 2) * ((cos phase - cos shoulder) * sin phase)

theorem spiralRelief_nonnegative {k : ℝ} (hk : 0 ≤ k) (shoulder phase : ℝ) :
    0 ≤ spiralRelief k shoulder phase := by
  unfold spiralRelief
  positivity

private theorem spiralRelief_derivative (k shoulder phase : ℝ) :
    HasDerivAt (spiralRelief k shoulder) (reliefSlope k shoulder phase) phase := by
  have h := (((hasDerivAt_cos phase).sub_const (cos shoulder)).pow 2).const_mul
    (k / (2 * sin shoulder ^ 2))
  change HasDerivAt (spiralRelief k shoulder)
    (k / (2 * sin shoulder ^ 2) * (2 * (cos phase - cos shoulder) ^ (2 - 1) * -sin phase))
    phase at h
  have he : k / (2 * sin shoulder ^ 2) * (2 * (cos phase - cos shoulder) ^ (2 - 1) * -sin phase) =
      reliefSlope k shoulder phase := by
    unfold reliefSlope
    rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
    by_cases hs : sin shoulder = 0
    · simp [hs]
    · field_simp
  simpa only [he] using h

theorem hasDerivAt_spiralRelief (k shoulder phase : ℝ) :
    HasDerivAt (spiralRelief k shoulder) (deriv (spiralRelief k shoulder) phase) phase := by
  have h := spiralRelief_derivative k shoulder phase
  rw [h.deriv]
  exact h

/-- At either working shoulder the relief has zero height and zero
slope, and its second derivative is the requested phase curvature. -/
theorem spiralRelief_shoulder {k shoulder phase : ℝ}
    (hs : sin shoulder ≠ 0) (hc : cos phase = cos shoulder) :
    spiralRelief k shoulder phase = 0 ∧
      HasDerivAt (spiralRelief k shoulder) 0 phase ∧
      HasDerivAt (deriv (spiralRelief k shoulder)) k phase := by
  refine ⟨by simp [spiralRelief, hc], ?_, ?_⟩
  · simpa [reliefSlope, hc] using spiralRelief_derivative k shoulder phase
  · have hf : deriv (spiralRelief k shoulder) = reliefSlope k shoulder :=
      funext fun t => (spiralRelief_derivative k shoulder t).deriv
    rw [hf]
    have ht : sin phase ^ 2 = sin shoulder ^ 2 := by
      nlinarith only [cos_sq_add_sin_sq phase, cos_sq_add_sin_sq shoulder, congrArg (· ^ 2) hc]
    have h := (((hasDerivAt_cos phase).sub_const (cos shoulder)).mul (hasDerivAt_sin phase)).const_mul
      (-k / sin shoulder ^ 2)
    change HasDerivAt (reliefSlope k shoulder)
      (-k / sin shoulder ^ 2 * (-sin phase * sin phase + (cos phase - cos shoulder) * cos phase))
      phase at h
    rw [hc, sub_self, zero_mul, add_zero,
      show -sin phase * sin phase = -(sin phase ^ 2) by ring, ht] at h
    have he : -k / sin shoulder ^ 2 * (-(sin shoulder ^ 2)) = k := by field_simp
    simpa only [he] using h

/-- The determinant of the sum of the two rank-one terms in (26). -/
theorem rank_two_determinant (a₁ a₂ b₁ b₂ envelope relief : ℝ) :
    (envelope * a₁ ^ 2 + relief * b₁ ^ 2) * (envelope * a₂ ^ 2 + relief * b₂ ^ 2) -
      (envelope * a₁ * a₂ + relief * b₁ * b₂) ^ 2 =
        envelope * relief * (a₁ * b₂ - a₂ * b₁) ^ 2 := by
  ring

/-- The two directions in (26) are independent precisely when the
relative registration has nonzero slope. This is the factor in (27)
before squaring. -/
theorem spiral_hessian_cross (nc m r lam waveSlope outputSlope : ℝ)
    (hnc : nc ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) :
    (lam * outputSlope - waveSlope) * (nc / r) -
      (nc * (m / nc - lam) / r) * (-outputSlope) =
      nc * m * (outputSlope / nc - waveSlope / m) / r := by
  field_simp
  ring

/-- Positive envelope and relief weights and a nonzero cross product
give strictly positive quadratic gap in every nonzero direction. -/
theorem spiral_gap_positive {a₁ a₂ b₁ b₂ envelope relief x y : ℝ}
    (he : 0 < envelope) (hr : 0 < relief) (hcross : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < envelope * (a₁ * x + a₂ * y) ^ 2 + relief * (b₁ * x + b₂ * y) ^ 2 := by
  by_cases ha : a₁ * x + a₂ * y = 0
  · have hb : b₁ * x + b₂ * y ≠ 0 := by
      intro hb
      have hx : (a₁ * b₂ - a₂ * b₁) * x = 0 := by linear_combination b₂ * ha - a₂ * hb
      have hy : (a₁ * b₂ - a₂ * b₁) * y = 0 := by linear_combination a₁ * hb - b₁ * ha
      rcases hxy with h | h
      · exact h ((mul_eq_zero.mp hx).resolve_left hcross)
      · exact h ((mul_eq_zero.mp hy).resolve_left hcross)
    rw [ha]
    simpa using mul_pos hr (sq_pos_of_ne_zero hb)
  · exact add_pos_of_pos_of_nonneg (mul_pos he (sq_pos_of_ne_zero ha))
      (mul_nonneg hr.le (sq_nonneg _))

/-- With proportional amplitudes and a logarithmic trace, both components
of the common tangent slope are constant along the working shoulder. -/
theorem spiral_constant_slopes {G : ℝ → ℝ} {r ref nc twist datumSlope phase slope : ℝ}
    (hr : 0 < r) (href : 0 < ref) (hg : HasDerivAt G slope phase) :
    nc * (r / ref * slope) / r = nc * slope / ref ∧
      HasDerivAt
        (fun x => datumSlope * x +
          x / ref * G (phase + twist * log (r / ref) - twist * log (x / ref)))
        (datumSlope + (G phase - twist * slope) / ref) r := by
  constructor
  · field_simp [hr.ne', href.ne']
  · have htrace := (logarithmic_registration_derivative (twist := twist) hr.ne' href.ne').const_sub
      (phase + twist * log (r / ref))
    have he : phase + twist * log (r / ref) - twist * log (r / ref) = phase := by ring
    have h := HasDerivAt.comp_of_eq r hg htrace he.symm
    have hprod := ((hasDerivAt_id r).div_const ref).mul h
    have hdatum : HasDerivAt (fun x : ℝ => datumSlope * x) datumSlope r := by
      simpa only [mul_one, id_eq] using! (hasDerivAt_id r).const_mul datumSlope
    have hh := hdatum.add hprod
    apply hh.congr_deriv
    change datumSlope + (1 / ref * G (phase + twist * log (r / ref) - twist * log (r / ref)) +
      r / ref * (slope * -(twist / r))) = _
    rw [he]
    field_simp [hr.ne', href.ne']
    ring

/-- Positive-radius logarithmic traces sweep this exact registration span. -/
theorem logarithmic_registration_span {inner outer ref twist : ℝ}
    (hi : 0 < inner) (ho : inner ≤ outer) (hr : 0 < ref) :
    |twist * log (outer / ref) - twist * log (inner / ref)| =
      |twist| * log (outer / inner) := by
  have hout := hi.trans_le ho
  rw [← mul_sub, abs_mul, log_div hout.ne' hr.ne', log_div hi.ne' hr.ne',
    show log outer - log ref - (log inner - log ref) = log outer - log inner by ring,
    ← log_div hout.ne' hi.ne', abs_of_nonneg (log_nonneg ((le_div_iff₀ hi).2 (by simpa using ho)))]

/-- The wave-following material velocity is tangent to the nominal
overlap surface, even when the contact center moves radially. -/
theorem material_velocity_tangent {nc r slope normal beta : ℝ} (hr : r ≠ 0) :
    (-(nc * slope / r) / normal) * (beta * r) +
      (1 / normal) * (beta * (nc * slope)) = 0 := by
  field_simp [hr]
  ring

end AxialHandoff
