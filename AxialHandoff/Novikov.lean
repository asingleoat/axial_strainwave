import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Novikov handoff §§3–5. Differentiate along a regular stationary
branch, then include the wave in the flexspline's working curvature. -/

noncomputable section

namespace AxialHandoff
open Filter
open scoped Topology

/-- The envelope slope equals the common wave and tooth slope along a
differentiable branch. The global-maximum requirement is separate. -/
theorem envelope_slope {W F u : ℝ → ℝ} {ψ lam slope : ℝ}
    (hu : HasDerivAt u lam ψ)
    (hW : HasDerivAt W slope (u ψ)) (hF : HasDerivAt F slope (ψ - u ψ)) :
    HasDerivAt (fun t => W (u t) + F (t - u t)) slope ψ := by
  have hv := (hasDerivAt_id ψ).sub hu
  have h := (hW.comp ψ hu).add (hF.comp ψ hv)
  have he : slope * lam + slope * (1 - lam) = slope := by ring
  have hf : (fun t => W (u t) + F (t - u t)) = (W ∘ u) + (F ∘ (id - u)) := rfl
  rw [hf, ← he]
  exact h

/-- Novikov handoff (4) and (8). If stationarity persists along the
local branch, its derivative forces the phase allocation and gives
the derivative of the common slope. -/
theorem stationary_curvature {waveSlope flexSlope u : ℝ → ℝ} {ψ lam a b : ℝ}
    (hu : HasDerivAt u lam ψ)
    (hw : HasDerivAt waveSlope a (u ψ))
    (hf : HasDerivAt flexSlope b (ψ - u ψ))
    (hstat : (fun t => waveSlope (u t)) =ᶠ[𝓝 ψ] (fun t => flexSlope (t - u t)))
    (hmax : a + b < 0) :
    lam = b / (a + b) ∧
      HasDerivAt (fun t => flexSlope (t - u t)) (a * b / (a + b)) ψ := by
  have hv := (hasDerivAt_id ψ).sub hu
  have hright := hf.comp ψ hv
  have hleft := (hw.comp ψ hu).congr_of_eventuallyEq hstat.symm
  have hbalance : a * lam = b * (1 - lam) := hleft.unique hright
  have halloc : lam = b / (a + b) := (eq_div_iff hmax.ne).2 (by
    linear_combination hbalance)
  have he : b * (1 - lam) = a * b / (a + b) := by
    rw [halloc]
    field_simp [hmax.ne]
    ring
  exact ⟨halloc, by simpa only [he, Function.comp_def, Pi.sub_apply, id_eq] using hright⟩

/-- Novikov handoff (5). The wave contributes `m² a` to the flexspline's
working curvature. The sign of the stationary maximum forces a
nonnegative circumferential gap curvature. -/
theorem novikov_gap_curvature (nf m a b : ℝ) (hmax : a + b < 0) :
    let g := (nf + m) ^ 2 * (a * b / (a + b)) - (m ^ 2 * a + nf ^ 2 * b)
    g = -(m * a - nf * b) ^ 2 / (a + b) ∧ 0 ≤ g := by
  have h : (nf + m) ^ 2 * (a * b / (a + b)) - (m ^ 2 * a + nf ^ 2 * b) =
      -(m * a - nf * b) ^ 2 / (a + b) := by
    field_simp [hmax.ne]
    ring
  refine ⟨h, ?_⟩
  rw [h, neg_div, ← div_neg]
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- Novikov handoff (10). The common normal-section conversion cancels
in the ratio of the deformed bulge curvature to the groove curvature. -/
theorem novikov_mismatch (h lam q : ℝ) (hh : 0 < h) (hlam : 0 < lam) (hrest : lam < 1) :
    (q ^ 2 * (h / lam) + (1 - q) ^ 2 * (h / (1 - lam))) / h - 1 =
      (lam - q) ^ 2 / (lam * (1 - lam)) := by
  have hb : 1 - lam ≠ 0 := (sub_pos.mpr hrest).ne'
  field_simp
  ring

/-- The effective transverse Hertz radius in (11), with a strictly
smaller convex radius. -/
theorem transverse_hertz_radius (groove bulge : ℝ)
    (hb : 0 < bulge) (hgap : bulge < groove) :
    (1 / bulge - 1 / groove)⁻¹ = groove * bulge / (groove - bulge) := by
  have hg := hb.trans hgap
  have hn := (sub_pos.mpr hgap).ne'
  rw [show 1 / bulge - 1 / groove = (groove - bulge) / (groove * bulge) by
    field_simp]
  rw [inv_div]

/-- The discriminant of the allocation equation, Novikov handoff (12). -/
def allocationDisc (q eta : ℝ) : ℝ := eta ^ 2 + 4 * eta * q * (1 - q)

/-- Both branches solve the allocation equation, and these are its
only solutions. The discriminant hypothesis handles either sign of
the tooth difference. -/
theorem allocation_roots (q eta lam : ℝ) (heta : 0 ≤ eta)
    (hd : 0 ≤ allocationDisc q eta) :
    (lam - q) ^ 2 = eta * lam * (1 - lam) ↔
      lam = (2 * q + eta - √(allocationDisc q eta)) / (2 * (1 + eta)) ∨
      lam = (2 * q + eta + √(allocationDisc q eta)) / (2 * (1 + eta)) := by
  have hcoef : 0 < 2 * (1 + eta) := by positivity
  have hD := Real.sq_sqrt hd
  have hcomplete :
      (2 * (1 + eta) * lam - (2 * q + eta)) ^ 2 - allocationDisc q eta =
        4 * (1 + eta) * ((lam - q) ^ 2 - eta * lam * (1 - lam)) := by
    unfold allocationDisc
    ring
  have hfactor : 4 * (1 + eta) ≠ 0 := ne_of_gt (by positivity)
  constructor
  · intro h
    have hs : (2 * (1 + eta) * lam - (2 * q + eta)) ^ 2 =
        (√(allocationDisc q eta)) ^ 2 := by
      rw [h, sub_self, mul_zero] at hcomplete
      rw [hD]
      exact sub_eq_zero.mp hcomplete
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hm
    · exact Or.inr ((eq_div_iff hcoef.ne').2 (by linarith))
    · exact Or.inl ((eq_div_iff hcoef.ne').2 (by linarith))
  · intro h
    have hs : (2 * (1 + eta) * lam - (2 * q + eta)) ^ 2 =
        allocationDisc q eta := by
      rcases h with hm | hp
      · have he := (eq_div_iff hcoef.ne').1 hm
        have hm' : 2 * (1 + eta) * lam - (2 * q + eta) =
            -√(allocationDisc q eta) := by linarith
        rw [hm', neg_sq, hD]
      · have he := (eq_div_iff hcoef.ne').1 hp
        have hp' : 2 * (1 + eta) * lam - (2 * q + eta) =
            √(allocationDisc q eta) := by linarith
        rw [hp', hD]
    rw [hs, sub_self, eq_comm] at hcomplete
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomplete).resolve_left hfactor)

/-- The product of the roots justifies recovering the smaller root
by division instead of cancellation-prone subtraction. -/
theorem allocation_root_product (q eta : ℝ) (heta : 0 ≤ eta) (hd : 0 ≤ allocationDisc q eta) :
    let root := √(allocationDisc q eta)
    let lo := (2 * q + eta - root) / (2 * (1 + eta))
    let hi := (2 * q + eta + root) / (2 * (1 + eta))
    lo * hi = q ^ 2 / (1 + eta) := by
  have hden : 1 + eta ≠ 0 := ne_of_gt (by positivity)
  have hv : (2 * q + eta) ^ 2 - √(allocationDisc q eta) ^ 2 = 4 * (1 + eta) * q ^ 2 := by
    rw [Real.sq_sqrt hd, allocationDisc]
    ring
  dsimp
  field_simp
  linear_combination hv

/-- With positive mismatch the signed tooth difference is admissible
in the discriminant exactly above this lower bound. For negative
`q`, the bound is positive. -/
theorem allocation_discriminant_iff (q eta : ℝ) (heta : 0 < eta) :
    0 ≤ allocationDisc q eta ↔ -4 * q * (1 - q) ≤ eta := by
  rw [show allocationDisc q eta = eta * (eta + 4 * q * (1 - q)) by unfold allocationDisc; ring]
  constructor
  · intro h
    by_contra! hbad
    have hn : eta + 4 * q * (1 - q) < 0 := by linarith
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg heta hn)
  · intro h
    exact mul_nonneg heta.le (by linarith)

/-- The inverse flank construction (13)–(14) preserves the working
slope and divides its phase curvature by the allocation scale. Use
the wave allocation for `W` and its complement for `F`. -/
theorem inverse_flank_derivatives {G Gprime : ℝ → ℝ} {ψ anchor phase datum base scale second : ℝ}
    (hs : scale ≠ 0) (hG : ∀ t, HasDerivAt G (Gprime t) t)
    (hsecond : HasDerivAt Gprime second ψ) :
    let x := phase + scale * (ψ - anchor)
    let flank := fun t => datum + scale * (G (anchor + (t - phase) / scale) - base)
    HasDerivAt flank (Gprime ψ) x ∧ HasDerivAt (deriv flank) (second / scale) x := by
  let x := phase + scale * (ψ - anchor)
  let phaseMap := fun t => anchor + (t - phase) / scale
  let flank := fun t => datum + scale * (G (phaseMap t) - base)
  change HasDerivAt flank (Gprime ψ) x ∧ HasDerivAt (deriv flank) (second / scale) x
  have hmap (t : ℝ) : HasDerivAt phaseMap (1 / scale) t :=
    (((hasDerivAt_id t).sub_const phase).div_const scale).const_add anchor
  have hx : phaseMap x = ψ := by dsimp [phaseMap, x]; field_simp; ring
  have hflank (t : ℝ) : HasDerivAt flank (Gprime (phaseMap t)) t := by
    have h := ((((hG (phaseMap t)).comp t (hmap t)).sub_const base).const_mul scale).const_add datum
    have he : scale * (Gprime (phaseMap t) * (1 / scale)) = Gprime (phaseMap t) := by field_simp
    rw [he] at h
    exact h
  refine ⟨by simpa only [hx] using hflank x, ?_⟩
  have hsecond' : HasDerivAt Gprime second (phaseMap x) := by rwa [hx]
  have h := hsecond'.comp x (hmap x)
  rw [show deriv flank = Gprime ∘ phaseMap from funext fun t => (hflank t).deriv]
  simpa only [div_eq_mul_inv, one_mul] using h

/-- Positive mismatch and nonzero tooth counts force each real root to
lie in the physical allocation interval. -/
theorem allocation_root_interior {q eta lam : ℝ} (hη : 0 < eta)
    (hq : q ≠ 0) (hq' : q ≠ 1)
    (h : (lam - q) ^ 2 = eta * lam * (1 - lam)) :
    0 < lam ∧ lam < 1 := by
  have hprod : 0 ≤ lam * (1 - lam) := by
    apply nonneg_of_mul_nonneg_left _ hη
    rw [show lam * (1 - lam) * eta = eta * lam * (1 - lam) by ring, ← h]
    exact sq_nonneg _
  have h0 : lam ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_mul, zero_sub, neg_sq] at h
    exact hq (sq_eq_zero_iff.mp h)
  have h1 : lam ≠ 1 := by
    intro he
    rw [he, sub_self, mul_zero] at h
    exact hq' (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm
  constructor
  · by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (lt_of_le_of_ne hn h0) (by linarith))
  · by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by linarith)
      (sub_neg.mpr (lt_of_le_of_ne hn h1.symm)))

/-- For a negative tooth difference the discriminant bound is the attained,
unique minimum mismatch over physical allocations. -/
theorem minimum_signed_mismatch {q lam : ℝ} (hq : q < 0) (hl : 0 < lam) (hu : lam < 1) :
    let eta := (lam - q) ^ 2 / (lam * (1 - lam))
    (-4 * q * (1 - q) ≤ eta) ∧
      (eta = -4 * q * (1 - q) ↔ lam = -q / (1 - 2 * q)) := by
  have hden : 0 < lam * (1 - lam) := mul_pos hl (sub_pos.mpr hu)
  have hq' : 0 < 1 - 2 * q := by linarith
  have hsq : (lam - q) ^ 2 + 4 * q * (1 - q) * (lam * (1 - lam)) =
      ((1 - 2 * q) * lam + q) ^ 2 := by ring
  constructor
  · apply (le_div_iff₀ hden).2
    linarith only [hsq, sq_nonneg ((1 - 2 * q) * lam + q)]
  · rw [div_eq_iff hden.ne', eq_div_iff hq'.ne']
    constructor
    · intro h
      have hzero : ((1 - 2 * q) * lam + q) ^ 2 = 0 := by linarith only [hsq, h]
      linarith only [sq_eq_zero_iff.mp hzero]
    · intro h
      have hzero : (1 - 2 * q) * lam + q = 0 := by linarith only [h]
      rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
      linarith only [hsq]

theorem minimum_signed_mismatch_allocation {q : ℝ} (hq : q < 0) :
    0 < -q / (1 - 2 * q) ∧ -q / (1 - 2 * q) < 1 := by
  have h : 0 < 1 - 2 * q := by linarith
  exact ⟨div_pos (neg_pos.mpr hq) h, (div_lt_one h).2 (by linarith)⟩

/-- The discriminant test is necessary and sufficient for a physical
allocation with positive mismatch and nonzero signed tooth difference. -/
theorem physical_allocation_exists {q eta : ℝ} (hq : q ≠ 0) (hq' : q < 1) (he : 0 < eta) :
    (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ (lam - q) ^ 2 / (lam * (1 - lam)) = eta) ↔
      -4 * q * (1 - q) ≤ eta := by
  constructor
  · rintro ⟨lam, hl, hu, hm⟩
    by_cases hn : q < 0
    · rw [← hm]
      exact (minimum_signed_mismatch hn hl hu).1
    · have hprod : 0 ≤ q * (1 - q) := mul_nonneg (le_of_not_gt hn) (sub_nonneg.mpr hq'.le)
      linarith only [he, hprod]
  · intro h
    have hd := (allocation_discriminant_iff q eta he).2 h
    let lam := (2 * q + eta + √(allocationDisc q eta)) / (2 * (1 + eta))
    have hm := (allocation_roots q eta lam he.le hd).2 (Or.inr rfl)
    obtain ⟨hl, hu⟩ := allocation_root_interior he hq hq'.ne hm
    exact ⟨lam, hl, hu, (div_eq_iff (mul_pos hl (sub_pos.mpr hu)).ne').2 (by
      rw [hm, mul_assoc])⟩

end AxialHandoff
