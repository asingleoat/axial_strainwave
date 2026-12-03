import AxialHandoff.Kinematics
import AxialHandoff.Spiral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Conjugacy handoff §§1–4, 6–7. The graph contact law in the
ring-fixed frame, and its conversion to the grounded-flexspline frame. -/

noncomputable section

namespace AxialHandoff

open Filter
open scoped Topology

/-- The phase defect is the output indexing error in tooth radians. -/
theorem shifted_phase_sum (nf m θ γ β waveShift flexShift : ℝ) :
    (m * (θ - γ) - waveShift) + (nf * (θ - β) - flexShift) =
      ((nf + m) * θ - (waveShift + flexShift)) - (nf * β + m * γ) := by
  ring

/-- A fixed phase defect gives a constant output angle offset and the
same derivative as the nominal gear ratio. -/
theorem output_at_phase_error {nf m E : ℝ} (hf : nf ≠ 0) {β γ : ℝ}
    (he : nf * β + m * γ = E) :
    β = -(m / nf) * γ + E / nf := by
  field_simp [hf]
  linear_combination he

/-- A ring-frame defect of `E` gives an output offset of `-E / Nc` in
the grounded-flexspline coordinates used by the sketch. -/
theorem grounded_output_at_phase_error {nf m E input output : ℝ} (hn : nf + m ≠ 0)
    (he : nf * (-output) + m * (input - output) = E) :
    output = m / (nf + m) * input - E / (nf + m) := by
  field_simp [hn]
  linear_combination -he

/-- Fixing the phase defect over a motion makes the output derivative
equal to the nominal ratio, independent of the fixed offset. -/
theorem constant_phase_error_ratio {nf m E x : ℝ} {output : ℝ → ℝ} (hf : nf ≠ 0)
    (he : ∀ γ, nf * output γ + m * γ = E) :
    HasDerivAt output (-(m / nf)) x := by
  rw [show output = (fun γ => -(m / nf) * γ + E / nf) from
    funext fun γ => output_at_phase_error hf (he γ)]
  simpa only [id_eq, mul_one] using!
    (((hasDerivAt_id x).const_mul (-(m / nf))).add_const (E / nf))

/-- The flexible material velocity projected onto the common normal.
The axial material velocity comes from the wave. -/
theorem graph_normal_velocity {nf m r norm ws fs βdot γdot : ℝ} (hr : r ≠ 0) :
    (-(m * ws + nf * fs) / (r * norm)) * (r * βdot) +
        (1 / norm) * (m * ws * (βdot - γdot)) =
      -(nf * fs * βdot + m * ws * γdot) / norm := by
  by_cases hn : norm = 0
  · simp [hn]
  · field_simp [hr, hn]
    ring

/-- The velocities of the three phases along a spatial contact path
whose radius, azimuth, input and output can all change. -/
theorem contact_phase_derivatives
    {r θ β γ waveShift flexShift : ℝ → ℝ} {t nf m dr dθ dβ dγ dw df : ℝ}
    (hr : HasDerivAt r dr t) (hθ : HasDerivAt θ dθ t)
    (hβ : HasDerivAt β dβ t) (hγ : HasDerivAt γ dγ t)
    (hw : HasDerivAt waveShift dw (r t)) (hf : HasDerivAt flexShift df (r t)) :
    HasDerivAt (fun x => m * (θ x - γ x) - waveShift (r x)) (m * (dθ - dγ) - dw * dr) t ∧
    HasDerivAt (fun x => nf * (θ x - β x) - flexShift (r x)) (nf * (dθ - dβ) - df * dr) t ∧
    HasDerivAt (fun x => (nf + m) * θ x - (waveShift (r x) + flexShift (r x)))
      ((nf + m) * dθ - (dw * dr + df * dr)) t :=
  ⟨((hθ.sub hγ).const_mul m).sub (hw.comp t hr),
   ((hθ.sub hβ).const_mul nf).sub (hf.comp t hr),
   (hθ.const_mul (nf + m)).sub ((hw.comp t hr).add (hf.comp t hr))⟩

/-- Interior circumferential and radial tangency cancel the spatial
contact velocity from the derivative of the gap. Here the heights depend
on radius through their phases. -/
theorem graph_gap_path_derivative
    {W F G u v ψ spacing : ℝ → ℝ}
    {t nf m dr dθ dβ dγ dh dw df ws fs gs : ℝ}
    (hu : HasDerivAt u (m * (dθ - dγ) - dw * dr) t)
    (hv : HasDerivAt v (nf * (dθ - dβ) - df * dr) t)
    (hψ : HasDerivAt ψ ((nf + m) * dθ - (dw * dr + df * dr)) t)
    (hW : HasDerivAt W ws (u t)) (hF : HasDerivAt F fs (v t))
    (hG : HasDerivAt G gs (ψ t)) (hh : HasDerivAt spacing dh t)
    (htheta : m * ws + nf * fs = (nf + m) * gs)
    (hradial : dw * ws + df * fs = (dw + df) * gs) :
    HasDerivAt (fun x => G (ψ x) - W (u x) - F (v x) + spacing x)
      (nf * fs * dβ + m * ws * dγ + dh) t := by
  apply ((((hG.comp t hψ).sub (hW.comp t hu)).sub (hF.comp t hv)).add hh).congr_deriv
  linear_combination -dθ * htheta + dr * hradial

/-- Maintaining a zero gap forces the graph contact law (11). -/
theorem maintained_contact_balance {gap : ℝ → ℝ} {t nf m fs ws dβ dγ dh : ℝ}
    (hgap : gap =ᶠ[𝓝 t] fun _ => 0)
    (hderiv : HasDerivAt gap (nf * fs * dβ + m * ws * dγ + dh) t) :
    nf * fs * dβ + m * ws * dγ + dh = 0 :=
  hderiv.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hgap)

/-- On a useful contact branch, equal phase slopes are precisely the
constant-spacing conjugacy condition. -/
theorem contact_ratio_iff {nf m ws fs : ℝ} (hnf : nf ≠ 0) (hm : m ≠ 0) (hf : fs ≠ 0) :
    -(m * ws) / (nf * fs) = -(m / nf) ↔ ws = fs := by
  field_simp [hnf, hm, hf]
  exact neg_inj

/-- With the input angle as parameter, variable axial spacing changes
the ratio by the stated slope-dependent amount. -/
theorem variable_spacing_ratio {nf m s rate dh : ℝ} (hnf : nf ≠ 0) (hs : s ≠ 0)
    (hcontact : nf * s * rate + m * s + dh = 0) :
    rate = -(m / nf) - dh / (nf * s) := by
  field_simp [hnf, hs]
  linear_combination hcontact

/-- At fixed input angle the local output correction for an imposed
axial-gap error follows from the same gap Jacobian. -/
theorem axial_error_sensitivity {nf s error axialError : ℝ} (hnf : nf ≠ 0) (hs : s ≠ 0)
    (h : nf * s * error + axialError = 0) : error = -axialError / (nf * s) := by
  field_simp [hnf, hs]
  linear_combination h

/-- A smooth maximizer of the nominal envelope has equal wave and
flexspline phase slopes. -/
theorem envelope_maximum_slopes {W F : ℝ → ℝ} {ψ u ws fs : ℝ}
    (hmax : IsLocalMax (fun x => W x + F (ψ - x)) u)
    (hw : HasDerivAt W ws u) (hf : HasDerivAt F fs (ψ - u)) : ws = fs := by
  have hd := hw.add (hf.comp u ((hasDerivAt_id u).const_sub ψ))
  have hz := hmax.hasDerivAt_eq_zero hd
  linarith only [hz]

/-- The radial tangency defect and the registration slope determine
the mismatch of the two phase slopes and the resulting ratio error. -/
theorem radial_ratio_defect {nf m dw df ws fs gs radialError : ℝ}
    (hnf : nf ≠ 0) (hm : m ≠ 0) (hnc : nf + m ≠ 0) (hf : fs ≠ 0)
    (hΓ : (dw + df) / (nf + m) - dw / m ≠ 0)
    (htheta : m * ws + nf * fs = (nf + m) * gs)
    (hradial : dw * ws + df * fs - (dw + df) * gs + radialError = 0) :
    let Γ := (dw + df) / (nf + m) - dw / m
    ws - fs = radialError / (m * Γ) ∧
      -(m * ws) / (nf * fs) - (-(m / nf)) = -radialError / (nf * fs * Γ) := by
  let Γ := (dw + df) / (nf + m) - dw / m
  change ws - fs = radialError / (m * Γ) ∧ _ = -radialError / (nf * fs * Γ)
  have hdet : m * Γ = (m * df - nf * dw) / (nf + m) := by
    dsimp [Γ]
    field_simp [hm, hnc]
    ring
  have hproduct : (ws - fs) * (m * Γ) = radialError := by
    rw [hdet]
    field_simp [hnc]
    linear_combination (dw + df) * htheta - (nf + m) * hradial
  refine ⟨(eq_div_iff (mul_ne_zero hm hΓ)).2 hproduct, ?_⟩
  field_simp [hnf, hf, show Γ ≠ 0 from hΓ]
  linear_combination -hproduct

/-- In a phase-only spiral, nonzero relative registration slope
enforces all three equal phase slopes at every smooth tangency. -/
theorem phase_only_tangent_slopes {nf m dw df ws fs gs : ℝ}
    (hm : m ≠ 0) (hnc : nf + m ≠ 0)
    (hΓ : (dw + df) / (nf + m) - dw / m ≠ 0)
    (htheta : m * ws + nf * fs = (nf + m) * gs)
    (hradial : dw * ws + df * fs = (dw + df) * gs) :
    ws = gs ∧ fs = gs := by
  have he : m * df - nf * dw ≠ 0 := by
    intro h
    apply hΓ
    field_simp [hm, hnc]
    linear_combination h
  have hw : (m * df - nf * dw) * (ws - gs) = 0 := by
    linear_combination df * htheta - nf * hradial
  have hf : (m * df - nf * dw) * (fs - gs) = 0 := by
    linear_combination m * hradial - dw * htheta
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left he),
    sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left he)⟩

/-- With a fixed radial wave and the logarithmic tooth trace, the
relative registration derivative is nonzero at positive radii. -/
theorem phase_only_log_registration {r ref twist nc : ℝ}
    (hr : 0 < r) (href : 0 < ref) (hc : nc ≠ 0) (ht : twist ≠ 0) :
    HasDerivAt (fun x => nc * (twist * Real.log (x / ref)) / nc) (twist / r) r ∧
      twist / r ≠ 0 := by
  have he : (fun x => nc * (twist * Real.log (x / ref)) / nc) =
      (fun x => twist * Real.log (x / ref)) := by
    funext x
    exact mul_div_cancel_left₀ _ hc
  exact ⟨he.symm ▸ logarithmic_registration_derivative hr.ne' href.ne', div_ne_zero ht hr.ne'⟩

/-- At closed contact, common height scaling contributes an explicit
radial gap derivative of `-h * a' / a`. -/
theorem scaled_radial_defect {a : ℝ → ℝ} {r da base h : ℝ}
    (ha : HasDerivAt a da r) (hne : a r ≠ 0) (hgap : a r * base + h = 0) :
    HasDerivAt (fun x => a x * base + h) (-h * da / a r) r := by
  apply ((ha.mul_const base).add_const h).congr_deriv
  field_simp [hne]
  linear_combination da * hgap

/-- Substitution for proportional heights and logarithmic registration
gives the exact ratio error (38). -/
theorem proportional_log_ratio_error {nf r ref slope twist h : ℝ}
    (hnf : nf ≠ 0) (hr : r ≠ 0) (href : ref ≠ 0) (hs : slope ≠ 0) (ht : twist ≠ 0) :
    let a := r / ref
    (-(-h * (1 / ref) / a) / (nf * (a * slope) * (twist / r)) =
      h / (nf * a * slope * twist)) := by
  dsimp
  field_simp [hnf, hr, href, hs, ht]

end AxialHandoff
