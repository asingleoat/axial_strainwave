import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! CAD handoff §§5 and 8. The exact sinusoidal envelope is attained at
every output phase. The two gap formulae describe the same geometry. -/

noncomputable section

namespace AxialHandoff
open Real

/-- The displaced flexible height at fixed radius, without the datum. -/
def sineHeight (a b ψ u : ℝ) : ℝ := a * cos u + b * cos (ψ - u)

/-- The stationarity residual, with the sign of the handoff's `D`. -/
def sineResidual (a b ψ u : ℝ) : ℝ := a * sin u - b * sin (ψ - u)

/-- The lowest rigid height that clears the sinusoidal pair. -/
def sineEnvelope (a b ψ : ℝ) : ℝ := √(a ^ 2 + b ^ 2 + 2 * a * b * cos ψ)

/-- The maximizing phase is atan2 with a positive second argument. -/
def sinePeak (a b ψ : ℝ) : ℝ := arctan (b * sin ψ / (a + b * cos ψ))

/-- CAD handoff (29) before taking the square root. -/
theorem sine_stable_radicand (a b ψ : ℝ) :
    a ^ 2 + b ^ 2 + 2 * a * b * cos ψ =
      (a - b) ^ 2 + 4 * a * b * cos (ψ / 2) ^ 2 := by
  conv_lhs => rw [show cos ψ = cos (2 * (ψ / 2)) by congr 1; ring]
  rw [cos_two_mul]
  ring

/-- CAD handoff (30) gives the positive component of the vector whose
angle selects the maximizing phase. -/
theorem sine_peak_x_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    0 < a + b * cos ψ := by
  have h := mul_le_mul_of_nonneg_left (neg_one_le_cos ψ) hb.le
  linarith

theorem sineEnvelope_pos {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    0 < sineEnvelope a b ψ := by
  unfold sineEnvelope
  rw [sine_stable_radicand]
  exact sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (sub_pos.mpr hab) _)
    (by have ha := hb.trans hab; positivity))

/-- The stable `hypot` expression of CAD handoff (29). -/
theorem sineEnvelope_hypot {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (ψ : ℝ) :
    sineEnvelope a b ψ = √((a - b) ^ 2 + (2 * √a * √b * cos (ψ / 2)) ^ 2) := by
  unfold sineEnvelope
  rw [sine_stable_radicand]
  congr 1
  simp only [mul_pow, sq_sqrt hb, sq_sqrt ha]
  ring

private theorem coefficients_norm (a b ψ : ℝ) :
    (a + b * cos ψ) ^ 2 + (b * sin ψ) ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * cos ψ := by
  linear_combination b ^ 2 * cos_sq_add_sin_sq ψ

theorem sine_norm (a b ψ u : ℝ) :
    sineHeight a b ψ u ^ 2 + sineResidual a b ψ u ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * cos ψ := by
  simp only [sineHeight, sineResidual, cos_sub, sin_sub]
  calc
    _ = ((a + b * cos ψ) ^ 2 + (b * sin ψ) ^ 2) *
          (cos u ^ 2 + sin u ^ 2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq, mul_one, coefficients_norm]

private theorem sineEnvelope_sq (a b ψ : ℝ) :
    sineEnvelope a b ψ ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos ψ := by
  unfold sineEnvelope
  apply sq_sqrt
  rw [← coefficients_norm]
  positivity

/-- The two trigonometric values at the selected maximizing phase. -/
theorem sinePeak_components {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    cos (sinePeak a b ψ) = (a + b * cos ψ) / sineEnvelope a b ψ ∧
    sin (sinePeak a b ψ) = b * sin ψ / sineEnvelope a b ψ := by
  let x := a + b * cos ψ
  let y := b * sin ψ
  let g := sineEnvelope a b ψ
  have hx : 0 < x := sine_peak_x_pos hb hab ψ
  have hg : 0 < g := sineEnvelope_pos hb hab ψ
  have hnorm : g ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [g, x, y]
    rw [sineEnvelope_sq a b, coefficients_norm]
  have hsqrt : √(1 + (y / x) ^ 2) = g / x := by
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    field_simp
    linear_combination -hnorm
  change cos (arctan (y / x)) = x / g ∧ sin (arctan (y / x)) = y / g
  constructor
  · rw [cos_arctan, hsqrt]
    field_simp
  · rw [sin_arctan, hsqrt]
    field_simp

theorem sineHeight_eq_peak_cos {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ u : ℝ) :
    sineHeight a b ψ u = sineEnvelope a b ψ * cos (u - sinePeak a b ψ) := by
  obtain ⟨hc, hs⟩ := sinePeak_components hb hab ψ
  have hg := sineEnvelope_pos hb hab ψ
  rw [sineHeight, cos_sub, cos_sub, hc, hs]
  field_simp
  ring

/-- CAD handoff (10)–(11), including a witness attaining the bound. -/
theorem sine_envelope {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    IsGreatest (Set.range (sineHeight a b ψ)) (sineEnvelope a b ψ) := by
  constructor
  · refine ⟨sinePeak a b ψ, ?_⟩
    rw [sineHeight_eq_peak_cos hb hab, sub_self, cos_zero, mul_one]
  · rintro _ ⟨u, rfl⟩
    rw [sineHeight_eq_peak_cos hb hab]
    exact mul_le_of_le_one_right (sineEnvelope_pos hb hab ψ).le (cos_le_one _)

/-- CAD handoff (31). Nonnegative clearance gives a nonnegative gap for
every pair of spatial and input angles. -/
theorem sine_halfAngle_gap {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ u clearance : ℝ) :
    sineEnvelope a b ψ - sineHeight a b ψ u + clearance =
      2 * sineEnvelope a b ψ * sin ((u - sinePeak a b ψ) / 2) ^ 2 + clearance := by
  let t := (u - sinePeak a b ψ) / 2
  have ht : u - sinePeak a b ψ = 2 * t := by dsimp [t]; ring
  have hc : cos (u - sinePeak a b ψ) = 1 - 2 * sin t ^ 2 := by
    calc
      cos (u - sinePeak a b ψ) = cos (2 * t) := congrArg cos ht
      _ = _ := cos_two_mul_eq_one_sub _
  rw [sineHeight_eq_peak_cos hb hab, hc]
  change _ = 2 * sineEnvelope a b ψ * sin t ^ 2 + clearance
  ring

theorem sine_nonpenetration {a b clearance : ℝ} (hb : 0 < b) (hab : b < a)
    (hc : 0 ≤ clearance) (ψ u : ℝ) :
    0 ≤ sineEnvelope a b ψ - sineHeight a b ψ u + clearance := by
  rw [sine_halfAngle_gap hb hab]
  have hg := sineEnvelope_pos hb hab ψ
  positivity

/-- CAD handoff (32), using the positive denominator near contact. -/
theorem sine_stable_gap {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ u clearance : ℝ)
    (hs : 0 ≤ sineHeight a b ψ u) :
    sineEnvelope a b ψ - sineHeight a b ψ u + clearance =
      sineResidual a b ψ u ^ 2 / (sineEnvelope a b ψ + sineHeight a b ψ u) + clearance := by
  have hsum := add_pos_of_pos_of_nonneg (sineEnvelope_pos hb hab ψ) hs
  congr 1
  apply (eq_div_iff hsum.ne').2
  linear_combination sineEnvelope_sq a b ψ - sine_norm a b ψ u

/-- CAD handoff (33). The sign of the height rejects the stationary
minimum. Positive clearance rules out either branch. -/
theorem sine_contact_iff {a b clearance : ℝ} (hb : 0 < b) (hab : b < a)
    (hc : 0 ≤ clearance) (ψ u : ℝ) :
    sineEnvelope a b ψ - sineHeight a b ψ u + clearance = 0 ↔
      clearance = 0 ∧ sineResidual a b ψ u = 0 ∧ 0 < sineHeight a b ψ u := by
  have hpos := sineEnvelope_pos hb hab ψ
  have hnorm := (sineEnvelope_sq a b ψ).trans (sine_norm a b ψ u).symm
  constructor
  · intro h
    have hle := (sine_envelope hb hab ψ).2 (Set.mem_range_self u)
    have he : sineHeight a b ψ u = sineEnvelope a b ψ := by linarith
    rw [he] at hnorm
    exact ⟨by linarith, by nlinarith [sq_nonneg (sineResidual a b ψ u)], he.symm ▸ hpos⟩
  · rintro ⟨rfl, hd, hs⟩
    rw [hd, zero_pow (by decide), add_zero] at hnorm
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hnorm with h | h
    · rw [h, sub_self, add_zero]
    · linarith

/-- CAD handoff (18), the rigid flank slope in phase coordinates. -/
theorem sineEnvelope_derivative {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    HasDerivAt (sineEnvelope a b) (-(a * b * sin ψ) / sineEnvelope a b ψ) ψ := by
  have hs := sineEnvelope_pos hb hab ψ
  have hrad : a ^ 2 + b ^ 2 + 2 * a * b * cos ψ ≠ 0 := by
    rw [← sineEnvelope_sq]
    exact pow_ne_zero _ hs.ne'
  have hr := ((hasDerivAt_cos ψ).const_mul (2 * a * b)).const_add (a ^ 2 + b ^ 2)
  have h := (hasDerivAt_sqrt hrad).comp ψ hr
  change HasDerivAt (sineEnvelope a b)
    (1 / (2 * sineEnvelope a b ψ) * (2 * a * b * -sin ψ)) ψ at h
  have he : 1 / (2 * sineEnvelope a b ψ) * (2 * a * b * -sin ψ) =
      -(a * b * sin ψ) / sineEnvelope a b ψ := by field_simp
  simpa only [he] using h

/-- CAD handoff (19), the second circumferential phase derivative. -/
theorem sineEnvelope_second_derivative {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    HasDerivAt (deriv (sineEnvelope a b))
      (-(a * b * cos ψ) / sineEnvelope a b ψ -
        a ^ 2 * b ^ 2 * sin ψ ^ 2 / sineEnvelope a b ψ ^ 3) ψ := by
  have hd := sineEnvelope_derivative hb hab
  have hg := (sineEnvelope_pos hb hab ψ).ne'
  rw [show deriv (sineEnvelope a b) = fun t => -(a * b * sin t) / sineEnvelope a b t
    from funext (fun t => (hd t).deriv)]
  have hn : HasDerivAt (fun t => -(a * b * sin t)) (-(a * b * cos ψ)) ψ :=
    ((hasDerivAt_sin ψ).const_mul (a * b)).neg
  have h := hn.div (hd ψ) hg
  have he :
      (-(a * b * cos ψ) * sineEnvelope a b ψ -
          -(a * b * sin ψ) * (-(a * b * sin ψ) / sineEnvelope a b ψ)) /
            sineEnvelope a b ψ ^ 2 =
        -(a * b * cos ψ) / sineEnvelope a b ψ -
          a ^ 2 * b ^ 2 * sin ψ ^ 2 / sineEnvelope a b ψ ^ 3 := by
    field_simp
  have hfun : (fun t => -(a * b * sin t) / sineEnvelope a b t) =
      (fun t => -(a * b * sin t)) / sineEnvelope a b := rfl
  rw [hfun, ← he]
  exact h

/-- The positive term in (37) bounds the magnitude of the working
slope by the tooth amplitude. -/
theorem sine_slope_margin {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    b ^ 2 - deriv (sineEnvelope a b) ψ ^ 2 =
      b ^ 2 * (a * cos ψ + b) ^ 2 / sineEnvelope a b ψ ^ 2 := by
  have hg := (sineEnvelope_pos hb hab ψ).ne'
  have hm : deriv (sineEnvelope a b) ψ ^ 2 * sineEnvelope a b ψ ^ 2 = (a * b * sin ψ) ^ 2 := by
    rw [(sineEnvelope_derivative hb hab ψ).deriv, div_pow, neg_sq]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hg)
  apply (eq_div_iff (pow_ne_zero _ hg)).2
  rw [sub_mul, hm]
  linear_combination b ^ 2 * sineEnvelope_sq a b ψ -
    a ^ 2 * b ^ 2 * (cos_sq_add_sin_sq ψ)

/-- The steepest slope is actually attained, at `cos ψ = -B/A`. -/
theorem sine_slope_maximum {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    IsGreatest (Set.range (fun ψ => |deriv (sineEnvelope a b) ψ|)) b := by
  have ha := hb.trans hab
  constructor
  · let ψ := arccos (-(b / a))
    have hcos : cos ψ = -(b / a) := cos_arccos
      (by have h : b / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using hab.le); linarith)
      (by have h := div_nonneg hb.le ha.le; linarith)
    have hz : a * cos ψ + b = 0 := by rw [hcos]; field_simp; ring
    have hm := sine_slope_margin hb hab ψ
    rw [hz, zero_pow (by decide), mul_zero, zero_div] at hm
    refine ⟨ψ, ?_⟩
    change |deriv (sineEnvelope a b) ψ| = b
    rw [← sqrt_sq_eq_abs, show deriv (sineEnvelope a b) ψ ^ 2 = b ^ 2 by linarith,
      sqrt_sq_eq_abs, abs_of_pos hb]
  · rintro _ ⟨ψ, rfl⟩
    have hn : 0 ≤ b ^ 2 * (a * cos ψ + b) ^ 2 / sineEnvelope a b ψ ^ 2 := by positivity
    have hsq : deriv (sineEnvelope a b) ψ ^ 2 ≤ b ^ 2 := by
      linarith only [sine_slope_margin hb hab ψ, hn]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hb.le)

/-- The maximizing wave phase lies inside the engagement window (34).
This is a bound on possible contact, independent of how many distinct
teeth happen to be registered. -/
theorem sine_contact_window {a b : ℝ} (hb : 0 < b) (hab : b < a) (ψ : ℝ) :
    |sinePeak a b ψ| ≤ arcsin (b / a) := by
  let u := sinePeak a b ψ
  have ha := hb.trans hab
  have hc : sineEnvelope a b ψ - sineHeight a b ψ u + 0 = 0 := by
    rw [sineHeight_eq_peak_cos hb hab]
    simp [u]
  have hd := ((sine_contact_iff hb hab (by norm_num) ψ u).1 hc).2.1
  have he : a * sin u = b * sin (ψ - u) := sub_eq_zero.mp hd
  have habs : |sin u| ≤ b / a := by
    apply (le_div_iff₀ ha).2
    have ht := congrArg abs he
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb] at ht
    rw [mul_comm, ht]
    simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one _) hb.le
  have hphase : arcsin (sin u) = u := arcsin_sin
    (neg_pi_div_two_lt_arctan _).le (arctan_lt_pi_div_two _).le
  change |u| ≤ arcsin (b / a)
  rw [← hphase]
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  exact abs_le.mpr ⟨by simpa only [arcsin_neg] using arcsin_le_arcsin hl, arcsin_le_arcsin hr⟩

/-- Scaling both amplitudes by the same positive radial factor leaves
the selected phase unchanged. -/
theorem sinePeak_scale (a b ψ scale : ℝ) (hk : 0 < scale) :
    sinePeak (scale * a) (scale * b) ψ = sinePeak a b ψ := by
  unfold sinePeak
  congr 1
  rw [show scale * a + scale * b * cos ψ = scale * (a + b * cos ψ) by ring,
    show scale * b * sin ψ = scale * (b * sin ψ) by ring]
  exact mul_div_mul_left _ _ hk.ne'

/-- CAD handoff (20)–(21). The derivative of the total rigid height
includes the tooth-amplitude datum `B` as well as the envelope. -/
theorem rigid_radial_derivative {A B : ℝ → ℝ} {r da db : ℝ}
    (hA : HasDerivAt A da r) (hB : HasDerivAt B db r)
    (hb : 0 < B r) (hab : B r < A r) (ψ clearance : ℝ) :
    HasDerivAt (fun x => B x + sineEnvelope (A x) (B x) ψ + clearance)
      (db + ((A r + B r * cos ψ) * da + (B r + A r * cos ψ) * db) /
        sineEnvelope (A r) (B r) ψ) r := by
  have hg := (sineEnvelope_pos hb hab ψ).ne'
  have hrad : A r ^ 2 + B r ^ 2 + 2 * A r * B r * cos ψ ≠ 0 := by
    rw [← sineEnvelope_sq]
    exact pow_ne_zero _ hg
  have hr : HasDerivAt (fun x => A x ^ 2 + B x ^ 2 + 2 * A x * B x * cos ψ)
      (2 * A r * da + 2 * B r * db + (2 * da * B r + 2 * A r * db) * cos ψ) r := by
    have h := ((hA.pow 2).add (hB.pow 2)).add (((hA.const_mul 2).mul hB).mul_const (cos ψ))
    convert! h using 1
    ring
  have hroot := (hasDerivAt_sqrt hrad).comp r hr
  have he : 1 / (2 * sineEnvelope (A r) (B r) ψ) *
          (2 * A r * da + 2 * B r * db + (2 * da * B r + 2 * A r * db) * cos ψ) =
        ((A r + B r * cos ψ) * da + (B r + A r * cos ψ) * db) /
          sineEnvelope (A r) (B r) ψ := by
    field_simp
    ring
  change HasDerivAt (fun x => sineEnvelope (A x) (B x) ψ)
    (1 / (2 * sineEnvelope (A r) (B r) ψ) *
      (2 * A r * da + 2 * B r * db + (2 * da * B r + 2 * A r * db) * cos ψ)) r at hroot
  rw [he] at hroot
  have htotal := (hB.add hroot).add_const clearance
  exact htotal

end AxialHandoff
