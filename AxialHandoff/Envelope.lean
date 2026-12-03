import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Novikov handoff §§5 and 7 and the construction in `advanced.zig`.
The parabolic seed is one case of a convex nondecreasing cost continued
past the end of the rigid profile. We work on representatives in
`[-p,p]`, with `p = π` for radians. The sum needs at most one wrap. -/

noncomputable section

namespace AxialHandoff

/-- Centre a sum of two input phases. Either representative at a seam
has the same absolute value. -/
def wrapSum (p x : ℝ) : ℝ :=
  if p < x then x - 2 * p else if x < -p then x + 2 * p else x

theorem wrapSum_of_abs_le {p x : ℝ} (hx : |x| ≤ p) : wrapSum p x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  simp [wrapSum, not_lt.mpr hlo, not_lt.mpr hhi]

private theorem wrapSum_bounds {p x : ℝ} (hp : 0 ≤ p) (hx : |x| ≤ 2 * p) :
    |wrapSum p x| ≤ p ∧ |wrapSum p x| ≤ |x| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  unfold wrapSum
  split_ifs with h₁ h₂
  · rw [abs_of_nonpos (by linarith : x - 2 * p ≤ 0), abs_of_nonneg (hp.trans h₁.le)]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x + 2 * p),
        abs_of_nonpos (h₂.le.trans (neg_nonpos.mpr hp))]
    constructor <;> linarith
  · exact ⟨abs_le.mpr ⟨le_of_not_gt h₂, le_of_not_gt h₁⟩, le_rfl⟩

/-- The flexspline cost, the negative of its tooth height up to a datum. -/
def flexCost (cost : ℝ → ℝ) (lam v : ℝ) : ℝ :=
  (1 - lam) * cost (|v| / (1 - lam))

/-- The wave cost, the negative of its height up to a datum. For
`cost x = h * x^2 / 2`, this is the compact periodic seed (25). -/
def waveCost (cost : ℝ → ℝ) (p lam u : ℝ) : ℝ :=
  if |u| ≤ lam * p then lam * cost (|u| / lam)
  else cost p - (1 - lam) * cost ((p - |u|) / (1 - lam))

/-- Pinching two points toward the interior of a secant can only lower
their weighted cost if their weighted positions sum to the same value. -/
private theorem convex_pair_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {lo hi x y weight : ℝ} (hlo : 0 ≤ lo) (hw : 0 ≤ weight)
    (hx₁ : lo ≤ x) (hx₂ : x ≤ hi) (hy₁ : lo ≤ y) (hy₂ : y ≤ hi)
    (hbal : x + weight * y = hi + weight * lo) :
    f x + weight * f y ≤ f hi + weight * f lo := by
  rcases eq_or_lt_of_le (hx₁.trans hx₂) with heq | hlt
  · have ex : x = lo := le_antisymm (hx₂.trans heq.ge) hx₁
    have ey : y = lo := le_antisymm (hy₂.trans heq.ge) hy₁
    simp [ex, ey, ← heq]
  have secant (z : ℝ) (hz₁ : lo ≤ z) (hz₂ : z ≤ hi) :
      (hi - lo) * f z ≤ (hi - z) * f lo + (z - lo) * f hi := by
    rcases eq_or_lt_of_le hz₁ with h | h
    · simp [← h]
    rcases eq_or_lt_of_le hz₂ with hz | hz
    · simp [hz]
    exact hf.secant_mono_aux1 hlo (hlo.trans hlt.le) h hz
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  calc
    (hi - lo) * (f x + weight * f y) =
        (hi - lo) * f x + weight * ((hi - lo) * f y) := by ring
    _ ≤ (hi - x) * f lo + (x - lo) * f hi +
        weight * ((hi - y) * f lo + (y - lo) * f hi) :=
      add_le_add (secant x hx₁ hx₂) (mul_le_mul_of_nonneg_left (secant y hy₁ hy₂) hw)
    _ = (hi - lo) * (f hi + weight * f lo) := by
      linear_combination (f hi - f lo) * hbal

/-- The axial gap is nonnegative on the whole annulus of phases,
including the relieved outer portion of the compact wave. A common
positive radial scale preserves the inequality. -/
theorem compact_gap_nonnegative (cost : ℝ → ℝ) (p lam u v : ℝ)
    (hp : 0 < p) (hlam : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (hmono : MonotoneOn cost (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) cost) :
    cost (|wrapSum p (u + v)|) ≤ waveCost cost p lam u + flexCost cost lam v := by
  have hb : 0 < 1 - lam := sub_pos.mpr hrest
  have htriangle := abs_add_le u v
  have hsum : |u + v| ≤ 2 * p := by linarith
  obtain ⟨hrange, hwrap⟩ := wrapSum_bounds hp.le hsum
  have mono {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) : cost x ≤ cost y :=
    hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hxy
  unfold waveCost flexCost
  by_cases hfront : |u| ≤ lam * p
  · rw [if_pos hfront]
    have huv : lam * (|u| / lam) + (1 - lam) * (|v| / (1 - lam)) = |u| + |v| := by
      field_simp
    have hj := hconv.2
      (show |u| / lam ∈ Set.Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hlam.le)
      (show |v| / (1 - lam) ∈ Set.Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hb.le)
      hlam.le hb.le (show lam + (1 - lam) = 1 by ring)
    simp only [smul_eq_mul, huv] at hj
    exact (mono (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (hwrap.trans htriangle)).trans hj
  · rw [if_neg hfront]
    by_cases hfar : p - |u| ≤ |v|
    · have hcost := mono (div_nonneg (sub_nonneg.mpr hu) hb.le)
        (div_nonneg (abs_nonneg v) hb.le) (div_le_div_of_nonneg_right hfar hb.le)
      have hmul := mul_le_mul_of_nonneg_left hcost hb.le
      have hfold := mono (abs_nonneg _) hp.le hrange
      linarith only [hmul, hfold]
    · have hnear : |v| ≤ p - |u| := le_of_lt (not_le.mp hfar)
      have hleft : |v| / (1 - lam) ≤ |u| + |v| := by
        apply (div_le_iff₀ hb).2
        have h := mul_le_mul_of_nonneg_left hnear hlam.le
        have hwide : lam * p ≤ |u| := (not_le.mp hfront).le
        nlinarith only [h, hwide]
      have hright : (p - |u|) / (1 - lam) ≤ p := by
        apply (div_le_iff₀ hb).2
        have h := not_le.mp hfront
        nlinarith only [h]
      have hbal : |u| + |v| + (1 - lam) * ((p - |u|) / (1 - lam)) =
          p + (1 - lam) * (|v| / (1 - lam)) := by
        field_simp
        ring
      have hpair := convex_pair_le hconv (div_nonneg (abs_nonneg v) hb.le) hb.le
        hleft (by linarith only [hnear])
        (div_le_div_of_nonneg_right hnear hb.le) hright hbal
      have hfold := mono (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (hwrap.trans htriangle)
      linarith only [hpair, hfold]

/-- Every output phase attains its bound with the two apportioned phases.
Together with `compact_gap_nonnegative`, this proves that the rigid
profile is the tight envelope. -/
theorem compact_envelope_attained (cost : ℝ → ℝ) (p lam ψ : ℝ)
    (hlam : 0 < lam) (hrest : lam < 1) (hψ : |ψ| ≤ p) :
    let u := lam * ψ
    let v := (1 - lam) * ψ
    |u| ≤ p ∧ |v| ≤ p ∧
      cost (|wrapSum p (u + v)|) = waveCost cost p lam u + flexCost cost lam v := by
  have hb : 0 < 1 - lam := sub_pos.mpr hrest
  have hu : |lam * ψ| = lam * |ψ| := by rw [abs_mul, abs_of_pos hlam]
  have hv : |(1 - lam) * ψ| = (1 - lam) * |ψ| := by rw [abs_mul, abs_of_pos hb]
  have hu₁ : |lam * ψ| ≤ lam * p := by
    rw [hu]
    exact mul_le_mul_of_nonneg_left hψ hlam.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hu]
    exact (mul_le_of_le_one_left (abs_nonneg ψ) hrest.le).trans hψ
  · rw [hv]
    exact (mul_le_of_le_one_left (abs_nonneg ψ) (by linarith)).trans hψ
  · rw [show lam * ψ + (1 - lam) * ψ = ψ by ring, wrapSum_of_abs_le hψ]
    rw [waveCost, if_pos hu₁, flexCost, hu, hv,
      mul_div_cancel_left₀ _ hlam.ne', mul_div_cancel_left₀ _ hb.ne']
    ring

/-- Conversely, at each wave phase some tooth phase attains equality.
On the outer ramp it meets the rigid tip at the wrap seam. This proves
that the compact wave is as high as it can be without interference. -/
theorem compact_wave_attained (cost : ℝ → ℝ) (p lam u : ℝ)
    (hp : 0 < p) (hlam : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ p) :
    ∃ v : ℝ, |v| ≤ p ∧
      cost (|wrapSum p (u + v)|) = waveCost cost p lam u + flexCost cost lam v := by
  by_cases hfront : |u| ≤ lam * p
  · let ψ := u / lam
    have hψ : |ψ| ≤ p := by
      dsimp [ψ]
      rw [abs_div, abs_of_pos hlam]
      exact (div_le_iff₀ hlam).2 (by simpa only [mul_comm] using hfront)
    have he : lam * ψ = u := by dsimp [ψ]; field_simp
    obtain ⟨_, hbound, hgap⟩ := compact_envelope_attained cost p lam ψ hlam hrest hψ
    refine ⟨(1 - lam) * ψ, hbound, ?_⟩
    simpa only [he] using hgap
  · let b := p - |u|
    have hb₀ : 0 ≤ b := sub_nonneg.mpr hu
    have hb₁ : b ≤ p := by dsimp [b]; linarith only [abs_nonneg u]
    let v := if 0 ≤ u then b else -b
    have hv : |v| = b := by
      by_cases h : 0 ≤ u
      · rw [show v = b by simp [v, h], abs_of_nonneg hb₀]
      · rw [show v = -b by simp [v, h], abs_neg, abs_of_nonneg hb₀]
    have hsum : |u + v| = p := by
      by_cases h : 0 ≤ u
      · rw [show v = b by simp [v, h]]
        have he : u + b = p := by dsimp [b]; rw [abs_of_nonneg h]; ring
        rw [he, abs_of_pos hp]
      · rw [show v = -b by simp [v, h]]
        have he : u + -b = -p := by dsimp [b]; rw [abs_of_neg (not_le.mp h)]; ring
        rw [he, abs_neg, abs_of_pos hp]
    refine ⟨v, hv ▸ hb₁, ?_⟩
    rw [wrapSum_of_abs_le hsum.le, hsum, waveCost, if_neg hfront, flexCost, hv]
    change cost p = cost p - (1 - lam) * cost (b / (1 - lam)) + (1 - lam) * cost (b / (1 - lam))
    ring

/-- The parabolic cost used in the handoff meets the hypotheses of the
compact envelope theorem. -/
theorem quadratic_cost (h : ℝ) (hh : 0 ≤ h) :
    MonotoneOn (fun x : ℝ => h * x ^ 2 / 2) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => h * x ^ 2 / 2) := by
  constructor
  · intro x hx y _ hxy
    have hs := pow_le_pow_left₀ (show 0 ≤ x from hx) hxy 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hh) (by norm_num)
  · refine ⟨convex_Ici _, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hgap : a * (h * x ^ 2 / 2) + b * (h * y ^ 2 / 2) -
        h * (a * x + b * y) ^ 2 / 2 = h * a * b * (x - y) ^ 2 / 2 := by
      rw [show b = 1 - a by linarith]
      ring
    have hpos : 0 ≤ h * a * b * (x - y) ^ 2 / 2 := by positivity
    linarith only [hgap, hpos]

end AxialHandoff
