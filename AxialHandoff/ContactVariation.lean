import AxialHandoff.Flank
import AxialHandoff.Spiral

/-! Second variation of the exact regular contact with optional phase relief. -/

noncomputable section

namespace AxialHandoff

/-- The unwrapped compact gap along a direction at a regular contact.
`du` and `dp` are the rates of wave phase and total phase. -/
def regularGap (cost : ℝ → ℝ) (lam ψ du dp x : ℝ) : ℝ :=
  lam * cost (ψ + (du / lam) * x) +
    (1 - lam) * cost (ψ + ((dp - du) / (1 - lam)) * x) - cost (ψ + dp * x)

private theorem affine_derivative {g s : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (s x) x)
    (phase rate x : ℝ) :
    HasDerivAt (fun t => g (phase + rate * t)) (s (phase + rate * x) * rate) x := by
  have h : HasDerivAt (fun t => phase + rate * t) rate x := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id x).const_mul rate).const_add phase
  exact (hg (phase + rate * x)).comp x h

/-- The base gap has zero first variation. Its second variation is the
rank-one envelope term. The phase relief contributes the square of
the total phase rate times its own curvature. -/
theorem regular_gap_variation {cost slope relief reliefSlope : ℝ → ℝ}
    {lam ψ du dp h k : ℝ} (hl : 0 < lam) (hr : lam < 1)
    (hc : ∀ x, HasDerivAt cost (slope x) x) (hs : HasDerivAt slope h ψ)
    (hrel : ∀ x, HasDerivAt relief (reliefSlope x) x)
    (hr₀ : relief ψ = 0) (hr₁ : reliefSlope ψ = 0) (hr₂ : HasDerivAt reliefSlope k ψ) :
    let gap := fun x => regularGap cost lam ψ du dp x + relief (ψ + dp * x)
    gap 0 = 0 ∧ HasDerivAt gap 0 0 ∧
      HasDerivAt (deriv gap) (h / (lam * (1 - lam)) * (du - lam * dp) ^ 2 + k * dp ^ 2) 0 := by
  let a := du / lam
  let b := (dp - du) / (1 - lam)
  let gap := fun x => regularGap cost lam ψ du dp x + relief (ψ + dp * x)
  let d := fun x => lam * (slope (ψ + a * x) * a) +
    (1 - lam) * (slope (ψ + b * x) * b) - slope (ψ + dp * x) * dp + reliefSlope (ψ + dp * x) * dp
  have hderiv (x : ℝ) : HasDerivAt gap (d x) x :=
    ((((affine_derivative hc ψ a x).const_mul lam).add
      ((affine_derivative hc ψ b x).const_mul (1 - lam))).sub
      (affine_derivative hc ψ dp x)).add (affine_derivative hrel ψ dp x)
  have hn := (sub_pos.mpr hr).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [regularGap, hr₀]
    ring
  · have he : d 0 = 0 := by
      dsimp [d, a, b]
      simp only [mul_zero, add_zero, hr₁, zero_mul]
      field_simp [hl.ne', hn]
      ring
    exact (hderiv 0).congr_deriv he
  · rw [show deriv gap = d from funext fun x => (hderiv x).deriv]
    have hmap (c : ℝ) : HasDerivAt (fun t => ψ + c * t) c 0 := by
      simpa only [mul_one, id_eq] using! ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add ψ
    have ha (c : ℝ) : HasDerivAt (fun x => slope (ψ + c * x)) (h * c) 0 := by
      apply HasDerivAt.comp (0 : ℝ) _ (hmap c)
      simpa only [mul_zero, add_zero] using hs
    have hd : HasDerivAt (fun x => reliefSlope (ψ + dp * x)) (k * dp) 0 := by
      apply HasDerivAt.comp (0 : ℝ) _ (hmap dp)
      simpa only [mul_zero, add_zero] using hr₂
    apply (((((ha a).mul_const a).const_mul lam).add
      (((ha b).mul_const b).const_mul (1 - lam))).sub ((ha dp).mul_const dp)
      |>.add (hd.mul_const dp)).congr_deriv
    dsimp [a, b]
    field_simp [hl.ne', hn]
    ring

/-- On a strictly convex working interval, the allocated phases are the
only regular contact for the given unwrapped total phase. -/
theorem regular_contact_unique {cost : ℝ → ℝ} {s : Set ℝ} {lam x y : ℝ}
    (hc : StrictConvexOn ℝ s cost) (hl : 0 < lam) (hr : lam < 1)
    (hx : x ∈ s) (hy : y ∈ s) :
    cost (lam * x + (1 - lam) * y) = lam * cost x + (1 - lam) * cost y ↔ x = y := by
  constructor
  · intro he
    by_contra! hn
    have hlt := hc.2 hx hy hn hl (sub_pos.mpr hr) (by ring : lam + (1 - lam) = 1)
    exact hlt.ne (by simpa only [smul_eq_mul] using he)
  · rintro rfl
    rw [show lam * x + (1 - lam) * x = x by ring]
    ring

/-- The stitched flank supplies a strictly convex working cost. -/
theorem Flank.strictConvexOn_cost {f : Flank} (hf : f.Valid) :
    StrictConvexOn ℝ (Set.Icc 0 f.tip) f.cost := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
  · intro x _
    exact (f.hasDerivAt_cost hf x).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    rw [(f.hasDerivAt_cost hf x).deriv, (f.hasDerivAt_cost hf y).deriv]
    exact f.strictMonoOn_slope hf (interior_subset hx) (interior_subset hy) hxy

/-- At either retained spiral shoulder the exact compact cost and
angular relief give the two terms of the relative gap Hessian. -/
theorem Flank.spiral_contact_variation {f : Flank} (hf : f.Valid) {lam ψ du dp k shoulder : ℝ}
    (hl : 0 < lam) (hr : lam < 1) (hleft : ψ ≠ f.left) (hright : ψ ≠ f.right)
    (hs : Real.sin shoulder ≠ 0) (hc : Real.cos ψ = Real.cos shoulder) :
    let gap := fun x => regularGap f.cost lam ψ du dp x + spiralRelief k shoulder (ψ + dp * x)
    gap 0 = 0 ∧ HasDerivAt gap 0 0 ∧
      HasDerivAt (deriv gap)
        (f.second ψ / (lam * (1 - lam)) * (du - lam * dp) ^ 2 + k * dp ^ 2) 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := spiralRelief_shoulder (k := k) hs hc
  exact regular_gap_variation hl hr (f.hasDerivAt_cost hf) (f.hasDerivAt_slope hf hleft hright)
    (hasDerivAt_spiralRelief k shoulder) h₀ h₁.deriv h₂

end AxialHandoff
