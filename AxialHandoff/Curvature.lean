import AxialHandoff.Spiral
import Mathlib.Analysis.Real.Sqrt

/-! The relative curvature in a common tangent frame and the support
function of the Hertz footprint, Novikov handoff §§8 and 11. -/

noncomputable section

namespace AxialHandoff

/-- The symmetric inverse square root of the graph metric. Its columns
are horizontal projections of an orthonormal tangent frame. -/
theorem tangent_frame (pr pt : ℝ) :
    let n := √(1 + pr ^ 2 + pt ^ 2)
    let c := -1 / (n * (n + 1))
    let x := 1 + c * pr ^ 2
    let y := c * pr * pt
    let z := 1 + c * pt ^ 2
    let r := pr * x + pt * y
    let t := pr * y + pt * z
    x ^ 2 + y ^ 2 + r ^ 2 = 1 ∧
      x * y + y * z + r * t = 0 ∧ y ^ 2 + z ^ 2 + t ^ 2 = 1 ∧ x * z - y ^ 2 = 1 / n := by
  let n := √(1 + pr ^ 2 + pt ^ 2)
  let c := -1 / (n * (n + 1))
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hsum : pr ^ 2 + pt ^ 2 = n ^ 2 - 1 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + pr ^ 2 + pt ^ 2 by positivity)
    change n ^ 2 = _ at h
    linarith
  have hcoef : 1 + c * (pr ^ 2 + pt ^ 2) = 1 / n := by
    rw [hsum]
    have hn' : n + 1 ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hn.ne', hn']
    ring
  have hc : 2 * c + c ^ 2 * (pr ^ 2 + pt ^ 2) + (1 / n) ^ 2 = 0 := by
    rw [hsum]
    have hn' : n + 1 ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hn.ne', hn']
    ring
  have hr : pr * (1 + c * pr ^ 2) + pt * (c * pr * pt) = pr / n := by
    linear_combination pr * hcoef
  have ht : pr * (c * pr * pt) + pt * (1 + c * pt ^ 2) = pt / n := by
    linear_combination pt * hcoef
  change (1 + c * pr ^ 2) ^ 2 + (c * pr * pt) ^ 2 +
      (pr * (1 + c * pr ^ 2) + pt * (c * pr * pt)) ^ 2 = 1 ∧
    (1 + c * pr ^ 2) * (c * pr * pt) + (c * pr * pt) * (1 + c * pt ^ 2) +
      (pr * (1 + c * pr ^ 2) + pt * (c * pr * pt)) *
        (pr * (c * pr * pt) + pt * (1 + c * pt ^ 2)) = 0 ∧
    (c * pr * pt) ^ 2 + (1 + c * pt ^ 2) ^ 2 +
      (pr * (c * pr * pt) + pt * (1 + c * pt ^ 2)) ^ 2 = 1 ∧
    (1 + c * pr ^ 2) * (1 + c * pt ^ 2) - (c * pr * pt) ^ 2 = 1 / n
  rw [hr, ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination pr ^ 2 * hc
  · linear_combination pr * pt * hc
  · linear_combination pt ^ 2 * hc
  · linear_combination hcoef

/-- The two-dimensional map (D \mapsto T^{\mathsf T}DT/N) scales the
determinant by (N^{-4}) in the orthonormal graph tangent frame. -/
theorem normal_gap_determinant (n x y z a b d : ℝ) (hn : n ≠ 0)
    (ht : x * z - y ^ 2 = 1 / n) :
    let c₁₁ := (x ^ 2 * a + 2 * x * y * b + y ^ 2 * d) / n
    let c₁₂ := (x * y * a + (x * z + y ^ 2) * b + y * z * d) / n
    let c₂₂ := (y ^ 2 * a + 2 * y * z * b + z ^ 2 * d) / n
    c₁₁ * c₂₂ - c₁₂ ^ 2 = (a * d - b ^ 2) / n ^ 4 := by
  dsimp
  calc
    _ = (x * z - y ^ 2) ^ 2 * (a * d - b ^ 2) / n ^ 2 := by
      field_simp [hn]
      ring
    _ = _ := by rw [ht]; field_simp [hn]

/-- A positive trace and determinant give two positive principal curvatures.
The smaller curvature equals determinant divided by the larger. -/
theorem principal_gap_curvatures {a b d : ℝ} (htrace : 0 < a + d) (hdet : 0 < a * d - b ^ 2) :
    let delta := √((a - d) ^ 2 + 4 * b ^ 2)
    let small := (a + d - delta) / 2
    let large := (a + d + delta) / 2
    0 < small ∧ small ≤ large ∧ small = (a * d - b ^ 2) / large ∧
      (∀ v : ℝ, v ^ 2 - (a + d) * v + (a * d - b ^ 2) = (v - small) * (v - large)) := by
  let delta := √((a - d) ^ 2 + 4 * b ^ 2)
  have hh : delta ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ delta := Real.sqrt_nonneg _
  have hsq : delta ^ 2 < (a + d) ^ 2 := by nlinarith only [hh, hdet]
  have hlt : delta < a + d := by
    by_contra! hbad
    exact (not_le_of_gt hsq) (pow_le_pow_left₀ htrace.le hbad 2)
  have hp : 0 < (a + d + delta) / 2 := by positivity
  refine ⟨by linarith, by linarith, (eq_div_iff hp.ne').2 ?_, fun v => ?_⟩
  · linear_combination -hh / 4
  · linear_combination hh / 4

/-- Among all points on the unit disk scaled by the ellipse semiaxes,
the maximum edge-normal projection is the support radius in (43). -/
theorem ellipse_edge_support (a b nx ny : ℝ) :
    let reach := √((nx * a) ^ 2 + (ny * b) ^ 2)
    (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → nx * (a * x) + ny * (b * y) ≤ reach) ∧
      ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 ∧ nx * (a * x) + ny * (b * y) = reach := by
  let u := nx * a
  let v := ny * b
  let reach := √(u ^ 2 + v ^ 2)
  have hs : reach ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hr : 0 ≤ reach := Real.sqrt_nonneg _
  change (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → nx * (a * x) + ny * (b * y) ≤ reach) ∧
    ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 ∧ nx * (a * x) + ny * (b * y) = reach
  constructor
  · intro x y hxy
    rw [show nx * (a * x) + ny * (b * y) = u * x + v * y by dsimp [u, v]; ring]
    have hsq : (u * x + v * y) ^ 2 ≤ reach ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hxy (show 0 ≤ u ^ 2 + v ^ 2 by positivity)
      nlinarith only [hs, hm, sq_nonneg (u * y - v * x)]
    by_contra! hbad
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ hbad hr (by decide : (2 : ℕ) ≠ 0))
  · by_cases hz : reach = 0
    · exact ⟨0, 0, by norm_num, by simp [hz]⟩
    refine ⟨u / reach, v / reach, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hs, div_self (pow_ne_zero _ hz)]
    · rw [show nx * (a * (u / reach)) + ny * (b * (v / reach)) =
        (u ^ 2 + v ^ 2) / reach by dsimp [u, v]; ring, ← hs]
      field_simp [hz]

/-- A linear error term shifts the positive definite quadratic-gap center to
the solution of the two equilibrium equations. -/
theorem tilt_gap_center {a b d tx ty cx cy x y : ℝ}
    (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (hx : a * cx + b * cy = -tx) (hy : b * cx + d * cy = -ty) :
    let gap := fun u v => (a * u ^ 2 + 2 * b * u * v + d * v ^ 2) / 2 + tx * u + ty * v
    gap cx cy ≤ gap x y ∧ (gap cx cy = gap x y ↔ x = cx ∧ y = cy) := by
  dsimp
  have he : (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) / 2 + tx * x + ty * y -
      ((a * cx ^ 2 + 2 * b * cx * cy + d * cy ^ 2) / 2 + tx * cx + ty * cy) =
      ((a * (x - cx) + b * (y - cy)) ^ 2 + (a * d - b ^ 2) * (y - cy) ^ 2) / (2 * a) := by
    field_simp [ha.ne']
    linear_combination 2 * a * (x - cx) * hx + 2 * a * (y - cy) * hy
  have hnonneg : 0 ≤ ((a * (x - cx) + b * (y - cy)) ^ 2 +
      (a * d - b ^ 2) * (y - cy) ^ 2) / (2 * a) := by positivity
  refine ⟨by linarith only [he, hnonneg], ⟨?_, by rintro ⟨rfl, rfl⟩; rfl⟩⟩
  intro h
  have hz : ((a * (x - cx) + b * (y - cy)) ^ 2 +
      (a * d - b ^ 2) * (y - cy) ^ 2) / (2 * a) = 0 := by linarith only [he, h]
  have hsum := (div_eq_zero_iff.mp hz).resolve_right (by positivity : (2 * a) ≠ 0)
  have hys := mul_nonneg hdet.le (sq_nonneg (y - cy))
  have h₁ : (a * (x - cx) + b * (y - cy)) ^ 2 = 0 := by
    linarith only [hsum, hys, sq_nonneg (a * (x - cx) + b * (y - cy))]
  have h₂ : (a * d - b ^ 2) * (y - cy) ^ 2 = 0 := by linarith only [h₁, hsum]
  have hyy : y = cy := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h₂).resolve_left hdet.ne'))
  have hxx := sq_eq_zero_iff.mp h₁
  rw [hyy, sub_self, mul_zero, add_zero] at hxx
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hxx).resolve_left ha.ne'), hyy⟩

end AxialHandoff
