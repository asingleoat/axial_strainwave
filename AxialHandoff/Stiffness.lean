import AxialHandoff.Mechanics
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Loaded tangent stiffness and condensation of coupled axial modes. -/

noncomputable section

namespace AxialHandoff

open Matrix

/-- Completing the square in a symmetric internal Hessian gives the
Schur complement of the output tangent. A positive internal Hessian
makes this the minimum over the internal coordinates. -/
theorem condense_coupled_modes {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (coupling response z : ι → ℝ) (out twist : ℝ)
    (hs : D.IsSymm) (heq : D *ᵥ response = coupling) :
    let offset := z - (-twist) • response
    (out * twist ^ 2 + 2 * twist * (coupling ⬝ᵥ z) + z ⬝ᵥ (D *ᵥ z)) / 2 =
      ((out - coupling ⬝ᵥ response) * twist ^ 2 + offset ⬝ᵥ (D *ᵥ offset)) / 2 := by
  have hcross : response ⬝ᵥ (D *ᵥ z) = z ⬝ᵥ coupling := by
    rw [← heq]
    simpa only [hs.eq] using (dotProduct_transpose_mulVec (A := D) (x := z) (y := response)).symm
  dsimp
  rw [mulVec_sub, mulVec_smul, heq]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
  rw [dotProduct_comm z coupling, dotProduct_comm response coupling]
  ring

/-- The sensitivity to Hertz stiffness is the fraction of the total
compliance attributable to the contact. -/
theorem contact_stiffness_sensitivity {lever axial kn kz : ℝ}
    (hl : lever ≠ 0) (hn : 0 < kn) (hz : 0 < kz) :
    kn / torsionalStiffness lever axial kn kz *
      deriv (fun k => torsionalStiffness lever axial k kz) kn =
      1 / (1 + kn * axial ^ 2 / kz) := by
  let d := kn⁻¹ + axial ^ 2 / kz
  have hd : 0 < d := by dsimp [d]; positivity
  have hderiv := (hasDerivAt_const kn (lever ^ 2)).div
    ((hasDerivAt_inv hn.ne').add_const (axial ^ 2 / kz)) hd.ne'
  have hfun : (fun k => torsionalStiffness lever axial k kz) =
      (fun k => lever ^ 2 / (k⁻¹ + axial ^ 2 / kz)) := by
    funext k
    simp only [torsionalStiffness, one_div]
  change HasDerivAt (fun k : ℝ => lever ^ 2 / (k⁻¹ + axial ^ 2 / kz)) _ kn at hderiv
  rw [hfun, hderiv.deriv]
  have ht : torsionalStiffness lever axial kn kz = lever ^ 2 / d := by rw [torsionalStiffness, one_div]
  rw [ht]
  change kn / (lever ^ 2 / d) * ((0 * d - lever ^ 2 * (-(kn ^ 2)⁻¹)) / d ^ 2) =
    1 / (1 + kn * axial ^ 2 / kz)
  have he : kn * d = 1 + kn * axial ^ 2 / kz := by dsimp [d]; field_simp
  rw [← he]
  field_simp [hn.ne', hd.ne', hl]
  ring

/-- The target local torsional stiffness is achieved by the unique
positive normal stiffness when the required compliance is positive. -/
theorem stiffness_target_iff {lever axial kn kz target : ℝ}
    (hn : 0 < kn) (hz : 0 < kz) (ht : 0 < target) :
    torsionalStiffness lever axial kn kz = target ↔
      0 < lever ^ 2 / target - axial ^ 2 / kz ∧
        kn = (lever ^ 2 / target - axial ^ 2 / kz)⁻¹ := by
  have hc : 0 < 1 / kn + axial ^ 2 / kz := by positivity
  rw [torsionalStiffness, div_eq_iff hc.ne']
  constructor
  · intro h
    have he : lever ^ 2 / target - axial ^ 2 / kz = kn⁻¹ := by
      have h' := (div_eq_iff ht.ne').2 (by rw [h]; ring :
        lever ^ 2 = (kn⁻¹ + axial ^ 2 / kz) * target)
      rw [h']
      ring
    rw [he, inv_inv]
    exact ⟨inv_pos.mpr hn, rfl⟩
  · rintro ⟨hp, hk⟩
    have he := congrArg Inv.inv hk
    rw [inv_inv] at he
    rw [one_div, he]
    have he' : lever ^ 2 / target * target = lever ^ 2 := div_mul_cancel₀ _ ht.ne'
    linarith only [mul_comm target (lever ^ 2 / target), he']

/-- With fixed radius, Hertz stiffness, and axial support, the local
torsional stiffness decreases as the squared axial normal grows. -/
theorem stiffness_axial_fraction_antitone {radius kn kz : ℝ}
    (hr : radius ≠ 0) (hn : 0 < kn) (hz : 0 < kz) :
    StrictAntiOn (fun s : ℝ => radius ^ 2 * (1 - s) / (1 / kn + s / kz)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx.1
  have hy' : 0 ≤ y := hy.1
  have hdx : 0 < 1 / kn + x / kz := by positivity
  have hdy : 0 < 1 / kn + y / kz := by positivity
  have he : radius ^ 2 * (1 - x) * (1 / kn + y / kz) -
      radius ^ 2 * (1 - y) * (1 / kn + x / kz) =
      radius ^ 2 * (y - x) * (1 / kn + 1 / kz) := by ring
  have hpos : 0 < radius ^ 2 * (y - x) * (1 / kn + 1 / kz) := by
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hr) (sub_pos.mpr hxy)) (by positivity)
  apply (div_lt_div_iff₀ hdy hdx).2
  linarith only [he, hpos]

end AxialHandoff
