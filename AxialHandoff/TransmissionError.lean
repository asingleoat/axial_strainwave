import AxialHandoff.Stiffness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Conjugacy handoff §§1, 7–8. Exact displacement and ratio identities
for the specified contact compliance and a fixed active set. -/

noncomputable section

namespace AxialHandoff

open Matrix Set

/-- With the input angle as parameter, the slope of transmission error
is the deviation from the nominal speed ratio. -/
theorem transmission_error_derivative {β : ℝ → ℝ} {k gamma ratio : ℝ}
    (hb : HasDerivAt β ratio gamma) :
    HasDerivAt (fun x => β x - k * x) (ratio - k) gamma := by
  simpa only [mul_one, id_eq] using! hb.sub ((hasDerivAt_id gamma).const_mul k)

/-- Condensed contact stiffness for a fixed active set. The matrix
`Q` is the inverse normal compliance, and `a` is the output Jacobian. -/
def contactSetStiffness {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  a ⬝ᵥ (Q *ᵥ a)

/-- The quadratic energy of a fixed active set under a generalized load. -/
def loadedContactEnergy {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (a d : ι → ℝ) (load error : ℝ) : ℝ :=
  let x := error • a + d
  (x ⬝ᵥ (Q *ᵥ x)) / 2 - load * error

/-- The fixed active set minimizes its energy at the displacement in
(41). The energy increases by half the stiffness times squared error
from that equilibrium. -/
theorem loaded_contact_equilibrium {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (a d : ι → ℝ) (load : ℝ)
    (hk : 0 < contactSetStiffness Q a) :
    let equilibrium := (load - a ⬝ᵥ (Q *ᵥ d)) / contactSetStiffness Q a
    ∀ error : ℝ, loadedContactEnergy Q a d load error - loadedContactEnergy Q a d load equilibrium =
      contactSetStiffness Q a * (error - equilibrium) ^ 2 / 2 := by
  have hcross : d ⬝ᵥ (Q *ᵥ a) = a ⬝ᵥ (Q *ᵥ d) := by
    simpa only [hQ.eq] using (dotProduct_transpose_mulVec (A := Q) (x := d) (y := a))
  have expand (x : ℝ) : loadedContactEnergy Q a d load x =
      (x ^ 2 * contactSetStiffness Q a + 2 * x * (a ⬝ᵥ (Q *ᵥ d)) +
        d ⬝ᵥ (Q *ᵥ d)) / 2 - load * x := by
    simp only [loadedContactEnergy, contactSetStiffness, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    ring
  dsimp only
  intro error
  rw [expand error, expand]
  field_simp [hk.ne']
  ring

/-- Positive stiffness makes the loaded equilibrium unique on this
active set. -/
theorem loaded_contact_unique {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (a d : ι → ℝ) (load : ℝ)
    (hk : 0 < contactSetStiffness Q a) :
    ∃! e, ∀ x, loadedContactEnergy Q a d load e ≤ loadedContactEnergy Q a d load x := by
  let e := (load - a ⬝ᵥ (Q *ᵥ d)) / contactSetStiffness Q a
  have h := loaded_contact_equilibrium hQ a d load hk
  refine ⟨e, ?_, ?_⟩
  · intro x
    have hn : 0 ≤ contactSetStiffness Q a * (x - e) ^ 2 / 2 := by positivity
    exact sub_nonneg.mp (by rw [h]; exact hn)
  · intro x hx
    by_contra! hne
    have hd : 0 < contactSetStiffness Q a * (x - e) ^ 2 / 2 := by
      have hn := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      positivity
    have hlt : loadedContactEnergy Q a d load e < loadedContactEnergy Q a d load x :=
      sub_pos.mp (by rw [h]; exact hd)
    exact hlt.not_ge (hx e)

/-- In the scalar small-deflection model, the input derivative splits
into geometric ripple, load variation, and stiffness variation. -/
theorem scalar_loaded_error_derivative {geometric load stiffness : ℝ → ℝ} {x dg dl dk : ℝ}
    (hg : HasDerivAt geometric dg x) (hl : HasDerivAt load dl x)
    (hk : HasDerivAt stiffness dk x) (hK : stiffness x ≠ 0) :
    HasDerivAt (fun t => geometric t + load t / stiffness t)
      (dg + dl / stiffness x - load x * dk / (stiffness x) ^ 2) x := by
  apply (hg.add (hl.div hk hK)).congr_deriv
  field_simp [hK]
  ring

/-- Integrating reciprocal tangent stiffness along a stable branch gives
the finite change in error between two loads. -/
theorem integrate_tangent_compliance {error stiffness : ℝ → ℝ} {lo hi : ℝ}
    (hk : ContinuousOn stiffness (uIcc lo hi))
    (hpos : ∀ t ∈ uIcc lo hi, 0 < stiffness t)
    (he : ∀ t ∈ uIcc lo hi, HasDerivAt error (1 / stiffness t) t) :
    error hi - error lo = ∫ t in lo..hi, 1 / stiffness t := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt he
  exact (continuousOn_const.div hk fun t ht => (hpos t ht).ne').intervalIntegrable

/-- Peak-to-peak error is the supremum of pairwise differences. For a
bounded error attaining its extremes this is the maximum minus minimum. -/
def peakToPeak {ι : Type*} (error : ι → ℝ) : ℝ :=
  sSup (range fun p : ι × ι => error p.1 - error p.2)

theorem peakToPeak_eq_of_extrema {ι : Type*} (error : ι → ℝ) {lo hi : ι}
    (hlo : ∀ x, error lo ≤ error x) (hhi : ∀ x, error x ≤ error hi) :
    peakToPeak error = error hi - error lo := by
  have h : IsGreatest (range fun p : ι × ι => error p.1 - error p.2) (error hi - error lo) := by
    refine ⟨mem_range_self (hi, lo), ?_⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact sub_le_sub (hhi x) (hlo y)
  exact h.isLUB.csSup_eq ⟨_, h.1⟩

/-- Constant indexing offsets cancel from peak-to-peak error, even if
the fixed offset differs from one setup to another. -/
theorem peakToPeak_add_const {ι : Type*} (error : ι → ℝ) (offset : ℝ) :
    peakToPeak (fun t => error t + offset) = peakToPeak error := by
  unfold peakToPeak
  congr 1
  ext p
  simp only [mem_range, add_sub_add_right_eq_sub]

/-- A constant indexing offset also cancels from a sampled speed-ratio
error over any input increment. -/
theorem ratio_sample_add_const (e₀ e₁ offset step k : ℝ) :
    |((e₁ + offset) - (e₀ + offset)) / (step * k)| = |(e₁ - e₀) / (step * k)| := by
  rw [add_sub_add_right_eq_sub]

/-- Arbitrarily small bounded displacement error can have arbitrarily
large derivative at a point when there is no frequency bound. -/
theorem bounded_error_large_derivative {amplitude rate : ℝ} (ha : 0 < amplitude) :
    ∃ error : ℝ → ℝ, (∀ x, |error x| ≤ amplitude) ∧
      HasDerivAt error (rate + 1) 0 := by
  let w := (rate + 1) / amplitude
  refine ⟨fun x => amplitude * Real.sin (w * x), ?_, ?_⟩
  · intro x
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _)
  · have hw : HasDerivAt (fun x => w * x) w (0 : ℝ) := by
      simpa only [id_eq, mul_one] using! (hasDerivAt_id (0 : ℝ)).const_mul w
    have hd := ((Real.hasDerivAt_sin (w * 0)).comp 0 hw).const_mul amplitude
    have he : amplitude * (Real.cos (w * 0) * w) = rate + 1 := by
      simp only [mul_zero, Real.cos_zero, one_mul, w]
      field_simp [ha.ne']
    exact hd.congr_deriv he

end AxialHandoff
