import AxialHandoff.Mechanics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The exact Hertz aspect-ratio equation from the Novikov handoff.
The Carlson integral kernels use a squared integration variable to
remove the singular factor at the origin. -/

noncomputable section

namespace AxialHandoff

open Real Set MeasureTheory Filter

private def hertzRoot (a x : ℝ) : ℝ := √(x ^ 2 + a ^ 2)

private theorem hertzRoot_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < hertzRoot a x := sqrt_pos.2 (by positivity)

private theorem le_hertzRoot {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    hertzRoot a x ≤ hertzRoot b x :=
  sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ ha hab 2) _)

private theorem hertzRoot_scale {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    hertzRoot (s * a) (s * x) = s * hertzRoot a x := by
  unfold hertzRoot
  rw [show (s * x) ^ 2 + (s * a) ^ 2 = s ^ 2 * (x ^ 2 + a ^ 2) by ring,
    sqrt_mul (sq_nonneg s), sqrt_sq hs.le]

private def rdKernel (a b x : ℝ) : ℝ :=
  (hertzRoot b x * (x ^ 2 + a ^ 2) * hertzRoot a x)⁻¹

private def rfKernel (a b x : ℝ) : ℝ := (hertzRoot a x * hertzRoot b x)⁻¹

/-- Carlson `R_D(0,b²,a²)` for semiaxes `a,b`. -/
def hertzRD (a b : ℝ) : ℝ := 3 * ∫ x in Ioi (0 : ℝ), rdKernel a b x

/-- Carlson `R_F(0,a²,b²)` for semiaxes `a,b`. -/
def hertzRF (a b : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), rfKernel a b x

/-- The squared-variable kernels equal the defining Carlson integrals
at zero first argument, including their normalization factors. -/
theorem hertz_carlson_integrals (a b : ℝ) :
    hertzRD a b = 3 / 2 * ∫ s in Ioi (0 : ℝ),
      (√s * √(s + b ^ 2) * (s + a ^ 2) * √(s + a ^ 2))⁻¹ ∧
    hertzRF a b = 1 / 2 * ∫ s in Ioi (0 : ℝ),
      (√s * √(s + a ^ 2) * √(s + b ^ 2))⁻¹ := by
  let rd := fun s : ℝ => (√s * √(s + b ^ 2) * (s + a ^ 2) * √(s + a ^ 2))⁻¹
  let rf := fun s : ℝ => (√s * √(s + a ^ 2) * √(s + b ^ 2))⁻¹
  have eqn (g f : ℝ → ℝ)
      (hf : ∀ x : ℝ, 0 < x → 2 * x * g (x ^ 2) = 2 * f x) :
      (∫ s in Ioi (0 : ℝ), g s) = 2 * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2)]
    simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => hf x hx)
  have eRD : (∫ s in Ioi (0 : ℝ), rd s) = 2 * ∫ x in Ioi (0 : ℝ), rdKernel a b x := by
    apply eqn
    intro x hx
    dsimp [rd, rdKernel, hertzRoot]
    rw [sqrt_sq hx.le]
    have he : x * √(x ^ 2 + b ^ 2) * (x ^ 2 + a ^ 2) * √(x ^ 2 + a ^ 2) =
        x * (√(x ^ 2 + b ^ 2) * (x ^ 2 + a ^ 2) * √(x ^ 2 + a ^ 2)) := by ring
    rw [he, mul_inv]
    calc
      _ = 2 * (x * x⁻¹) * (√(x ^ 2 + b ^ 2) * (x ^ 2 + a ^ 2) * √(x ^ 2 + a ^ 2))⁻¹ := by ring
      _ = _ := by simp [hx.ne']
  have eRF : (∫ s in Ioi (0 : ℝ), rf s) = 2 * ∫ x in Ioi (0 : ℝ), rfKernel a b x := by
    apply eqn
    intro x hx
    dsimp [rf, rfKernel, hertzRoot]
    rw [sqrt_sq hx.le, mul_assoc x, mul_inv]
    calc
      _ = 2 * (x * x⁻¹) * (√(x ^ 2 + a ^ 2) * √(x ^ 2 + b ^ 2))⁻¹ := by ring
      _ = _ := by simp [hx.ne']
  change hertzRD a b = 3 / 2 * (∫ s in Ioi (0 : ℝ), rd s) ∧
    hertzRF a b = 1 / 2 * (∫ s in Ioi (0 : ℝ), rf s)
  rw [eRD, eRF, hertzRD, hertzRF]
  constructor <;> ring

private def unitWeight (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹ * (hertzRoot 1 x)⁻¹

private def majorKernel (t x : ℝ) : ℝ := (t ^ 2 / hertzRoot t x) * unitWeight x

private def minorKernel (t x : ℝ) : ℝ := (hertzRoot 1 (t * x))⁻¹ * unitWeight x

private theorem majorKernel_eq (t x : ℝ) :
    majorKernel t x = t ^ 2 * rdKernel 1 t x := by
  have h := (hertzRoot_pos zero_lt_one x).ne'
  dsimp only [majorKernel, rdKernel, unitWeight]
  by_cases hz : hertzRoot t x = 0
  · simp [hz]
  · field_simp [h, hz, show x ^ 2 + (1 : ℝ) ^ 2 ≠ 0 by positivity, show 1 + x ^ 2 ≠ 0 by positivity]
    ring

private theorem root_one_ge_one (x : ℝ) : 1 ≤ hertzRoot 1 x := by
  calc
    (1 : ℝ) = √1 := sqrt_one.symm
    _ ≤ _ := sqrt_le_sqrt (by nlinarith)

private theorem unitWeight_pos (x : ℝ) : 0 < unitWeight x := by
  unfold unitWeight
  have := hertzRoot_pos zero_lt_one x
  positivity

private theorem unitWeight_bound (x : ℝ) : unitWeight x ≤ (1 + x ^ 2)⁻¹ :=
  mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (root_one_ge_one x))

private theorem majorKernel_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ‖majorKernel t x‖ ≤ (1 + x ^ 2)⁻¹ := by
  by_cases h : t = 0
  · simp [h, majorKernel]
    positivity
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
  have hroot : t ≤ hertzRoot t x := by
    calc
      t = √(t ^ 2) := (sqrt_sq ht'.le).symm
      _ ≤ _ := sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))
  have hquot : t ^ 2 / hertzRoot t x ≤ 1 := by
    apply (div_le_iff₀ (hertzRoot_pos ht' x)).2
    have hsq := mul_le_mul_of_nonneg_left ht.2 ht'.le
    nlinarith only [hroot, hsq]
  unfold majorKernel
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    have := hertzRoot_pos ht' x
    have := unitWeight_pos x
    positivity)]
  exact (mul_le_of_le_one_left (unitWeight_pos x).le hquot).trans (unitWeight_bound x)

private theorem minorKernel_bound (t x : ℝ) : ‖minorKernel t x‖ ≤ (1 + x ^ 2)⁻¹ := by
  have h := hertzRoot_pos zero_lt_one (t * x)
  have hw := unitWeight_pos x
  rw [minorKernel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left hw.le (inv_le_one_of_one_le₀ (root_one_ge_one _))).trans
    (unitWeight_bound x)

private theorem ae_pos_on_halfline : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x :=
  ae_restrict_mem measurableSet_Ioi

private theorem majorKernel_measurable (t : ℝ) : Measurable (majorKernel t) := by
  unfold majorKernel unitWeight hertzRoot
  fun_prop

private theorem minorKernel_measurable (t : ℝ) : Measurable (minorKernel t) := by
  unfold minorKernel unitWeight hertzRoot
  fun_prop

private theorem majorKernel_integrable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (majorKernel t) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono' (majorKernel_measurable t).aestronglyMeasurable
    (Eventually.of_forall (majorKernel_bound ht))

private theorem minorKernel_integrable (t : ℝ) : IntegrableOn (minorKernel t) (Ioi 0) :=
  integrable_inv_one_add_sq.integrableOn.mono' (minorKernel_measurable t).aestronglyMeasurable
    (Eventually.of_forall (minorKernel_bound t))

private def majorIntegral (t : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), majorKernel t x
private def minorIntegral (t : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), minorKernel t x

private theorem minorKernel_pos (t x : ℝ) : 0 < minorKernel t x :=
  mul_pos (inv_pos.mpr (hertzRoot_pos zero_lt_one _)) (unitWeight_pos _)

private theorem minorIntegral_pos (t : ℝ) : 0 < minorIntegral t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => (minorKernel_pos t x).le) (minorKernel_integrable t)).2
  have he : Function.support (minorKernel t) = univ := by
    ext x
    simp [(minorKernel_pos t x).ne']
  rw [he, univ_inter, Real.volume_Ioi]
  exact WithTop.top_pos

private theorem majorIntegral_mono : StrictMonoOn majorIntegral (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hb' : 0 < b := ha.1.trans_lt hab
  have hlt : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), majorKernel a x < majorKernel b x := by
    filter_upwards [ae_pos_on_halfline] with x hx
    unfold majorKernel
    apply mul_lt_mul_of_pos_right _ (unitWeight_pos x)
    have hroot_a : 0 < hertzRoot a x := sqrt_pos.2 (by positivity : 0 < x ^ 2 + a ^ 2)
    have hroot_b := hertzRoot_pos hb' x
    have h₁ : a * hertzRoot b x ≤ b * hertzRoot a x := by
      have hf : (a * hertzRoot b x) ^ 2 ≤ (b * hertzRoot a x) ^ 2 := by
        rw [mul_pow, mul_pow]
        unfold hertzRoot
        rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
        have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 hab.le 2) (sq_nonneg x)
        nlinarith only [he]
      by_contra! hbad
      exact (not_lt_of_ge hf) (pow_lt_pow_left₀ hbad (by positivity) (by decide : (2 : ℕ) ≠ 0))
    apply (div_lt_div_iff₀ hroot_a hroot_b).2
    have h₂ := mul_le_mul_of_nonneg_left h₁ ha.1
    have h₃ := mul_lt_mul_of_pos_right hab (mul_pos hb' hroot_a)
    nlinarith only [h₂, h₃]
  have ha' := majorKernel_integrable ha
  have hb'' := majorKernel_integrable hb
  apply lt_of_le_of_ne (integral_mono_ae ha' hb'' (hlt.mono fun _ hx => hx.le))
  intro he
  have he' := (integral_eq_iff_of_ae_le ha' hb'' (hlt.mono fun _ hx => hx.le)).mp he
  have hfalse : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), False := by
    filter_upwards [hlt, he'] with x hx heq using hx.ne heq
  have hn : volume.restrict (Ioi (0 : ℝ)) univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hn
  exact ENNReal.top_ne_zero hn

private theorem minorIntegral_antitone : AntitoneOn minorIntegral (Icc (0 : ℝ) 1) := by
  intro a ha b _ hab
  apply integral_mono_ae (minorKernel_integrable b) (minorKernel_integrable a)
  filter_upwards [ae_pos_on_halfline] with x hx
  unfold minorKernel
  apply mul_le_mul_of_nonneg_right _ (unitWeight_pos x).le
  apply inv_anti₀ (hertzRoot_pos zero_lt_one (a * x))
  unfold hertzRoot
  apply sqrt_le_sqrt
  exact add_le_add_left (pow_le_pow_left₀ (mul_nonneg ha.1 hx.le)
    (mul_le_mul_of_nonneg_right hab hx.le) 2) _

private theorem majorIntegral_cont : ContinuousOn majorIntegral (Icc (0 : ℝ) 1) := by
  apply continuousOn_of_dominated (bound := fun x : ℝ => (1 + x ^ 2)⁻¹)
  · exact fun t _ => (majorKernel_measurable t).aestronglyMeasurable
  · exact fun t ht => Eventually.of_forall (majorKernel_bound ht)
  · exact integrable_inv_one_add_sq.integrableOn
  · filter_upwards [ae_pos_on_halfline] with x hx
    apply Continuous.continuousOn
    unfold majorKernel hertzRoot
    have hne (t : ℝ) : √(x ^ 2 + t ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    exact ((continuous_id.pow 2).div ((continuous_const.add (continuous_id.pow 2)).sqrt) hne
      |>.mul continuous_const)

private theorem minorIntegral_cont : Continuous minorIntegral := by
  apply continuous_of_dominated (bound := fun x : ℝ => (1 + x ^ 2)⁻¹)
  · exact fun t => (minorKernel_measurable t).aestronglyMeasurable
  · exact fun t => Eventually.of_forall (minorKernel_bound t)
  · exact integrable_inv_one_add_sq.integrableOn
  · apply Eventually.of_forall
    intro x
    unfold minorKernel hertzRoot
    have hne (t : ℝ) : √((t * x) ^ 2 + 1 ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    exact ((((continuous_id.mul continuous_const).pow 2).add continuous_const).sqrt.inv₀ hne) |>.mul continuous_const

private theorem majorIntegral_zero : majorIntegral 0 = 0 := by
  simp [majorIntegral, majorKernel]

private theorem aspect_one : majorIntegral 1 = minorIntegral 1 := by
  unfold majorIntegral minorIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp [majorKernel, minorKernel, one_div]

/-- The exact ratio of the two elliptic curvature integrals. The
rescaled form extends continuously to zero aspect ratio. -/
def hertzAspectRatio (t : ℝ) : ℝ := majorIntegral t / minorIntegral t

theorem hertzAspectRatio_strictMono : StrictMonoOn hertzAspectRatio (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hpos : 0 ≤ majorIntegral a := by
    rw [← majorIntegral_zero]
    exact majorIntegral_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ha ha.1
  calc
    _ ≤ majorIntegral a / minorIntegral b :=
      div_le_div_of_nonneg_left hpos (minorIntegral_pos b) (minorIntegral_antitone ha hb hab.le)
    _ < _ := div_lt_div_of_pos_right (majorIntegral_mono ha hb hab) (minorIntegral_pos b)

theorem hertzAspectRatio_continuous : ContinuousOn hertzAspectRatio (Icc (0 : ℝ) 1) :=
  majorIntegral_cont.div minorIntegral_cont.continuousOn fun t _ => (minorIntegral_pos t).ne'

/-- Every strictly positive sorted curvature ratio has one and only
one positive minor-to-major semiaxis ratio. -/
theorem hertz_aspect_unique {ratio : ℝ} (h : ratio ∈ Ioc (0 : ℝ) 1) :
    ∃! t, t ∈ Ioc (0 : ℝ) 1 ∧ hertzAspectRatio t = ratio := by
  have hzero : hertzAspectRatio 0 = 0 := by simp [hertzAspectRatio, majorIntegral_zero]
  have hone : hertzAspectRatio 1 = 1 := by
    rw [hertzAspectRatio, aspect_one, div_self (minorIntegral_pos 1).ne']
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hertzAspectRatio_continuous
    (show ratio ∈ Icc (hertzAspectRatio 0) (hertzAspectRatio 1) from by
      rw [hzero, hone]; exact ⟨h.1.le, h.2⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact h.1.ne' (he.symm.trans hzero))
  refine ⟨t, ⟨⟨ht', ht.2⟩, he⟩, ?_⟩
  intro s hs
  exact hertzAspectRatio_strictMono.injOn ⟨hs.1.1.le, hs.1.2⟩ ht (hs.2.trans he.symm)

private theorem rdKernel_scale {s : ℝ} (hs : 0 < s) (a b x : ℝ) :
    rdKernel (s * a) (s * b) (s * x) = rdKernel a b x / s ^ 4 := by
  unfold rdKernel
  rw [hertzRoot_scale hs, hertzRoot_scale hs,
    show (s * x) ^ 2 + (s * a) ^ 2 = s ^ 2 * (x ^ 2 + a ^ 2) by ring]
  rw [show s * hertzRoot b x * (s ^ 2 * (x ^ 2 + a ^ 2)) * (s * hertzRoot a x) =
    (hertzRoot b x * (x ^ 2 + a ^ 2) * hertzRoot a x) * s ^ 4 by ring]
  rw [mul_inv, div_eq_mul_inv]

private theorem rfKernel_scale {s : ℝ} (hs : 0 < s) (a b x : ℝ) :
    rfKernel (s * a) (s * b) (s * x) = rfKernel a b x / s ^ 2 := by
  unfold rfKernel
  rw [hertzRoot_scale hs, hertzRoot_scale hs,
    show s * hertzRoot a x * (s * hertzRoot b x) =
      (hertzRoot a x * hertzRoot b x) * s ^ 2 by ring, mul_inv, div_eq_mul_inv]

/-- Carlson's homogeneity gives inverse-cubic curvature integrals and
an inverse-linear approach integral when both semiaxes are scaled. -/
theorem hertz_integral_scale {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    hertzRD (s * a) (s * b) = hertzRD a b / s ^ 3 ∧
      hertzRF (s * a) (s * b) = hertzRF a b / s := by
  have hrd := integral_comp_mul_left_Ioi' (rdKernel (s * a) (s * b)) 0 hs
  have hrf := integral_comp_mul_left_Ioi' (rfKernel (s * a) (s * b)) 0 hs
  simp only [rdKernel_scale hs, rfKernel_scale hs, mul_zero, smul_eq_mul, div_eq_mul_inv,
    integral_mul_const] at hrd hrf
  unfold hertzRD hertzRF
  rw [← hrd, ← hrf]
  constructor <;> field_simp [hs.ne']

private theorem minorKernel_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    rdKernel t 1 (t * x) = minorKernel t x / t ^ 3 := by
  have h := (hertzRoot_pos zero_lt_one x).ne'
  have h' := (hertzRoot_pos zero_lt_one (t * x)).ne'
  have hr : hertzRoot t (t * x) = t * hertzRoot 1 x := by
    simpa only [mul_one] using hertzRoot_scale ht 1 x
  rw [rdKernel, minorKernel, unitWeight, hr]
  field_simp [ht.ne', h, h', show 1 + x ^ 2 ≠ 0 by positivity]
  ring

/-- The continuous aspect function equals the ratio in the Hertz
equation at every positive aspect ratio in the physical range. -/
theorem hertzAspectRatio_eq {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    hertzAspectRatio t = hertzRD 1 t / hertzRD t 1 := by
  have hmajor : majorIntegral t = t ^ 2 * (∫ x in Ioi (0 : ℝ), rdKernel 1 t x) := by
    simp only [majorIntegral, majorKernel_eq, integral_const_mul]
  have hminor := integral_comp_mul_left_Ioi' (rdKernel t 1) 0 ht.1
  simp only [minorKernel_eq ht.1, mul_zero, smul_eq_mul, div_eq_mul_inv, integral_mul_const] at hminor
  unfold hertzAspectRatio hertzRD
  rw [hmajor, ← hminor]
  change (t ^ 2 * _) / minorIntegral t = _ / (3 * (t * (minorIntegral t * (t ^ 3)⁻¹)))
  field_simp [ht.1.ne', (minorIntegral_pos t).ne']

private theorem hertzRD_unit_pos {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    0 < hertzRD 1 t ∧ 0 < hertzRD t 1 := by
  have hmajor : 0 < majorIntegral t := by
    rw [← majorIntegral_zero]
    exact majorIntegral_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have he : majorIntegral t = t ^ 2 * (∫ x in Ioi (0 : ℝ), rdKernel 1 t x) := by
    simp only [majorIntegral, majorKernel_eq, integral_const_mul]
  rw [he] at hmajor
  have h₁ := pos_of_mul_pos_right hmajor (sq_nonneg t)
  have hs := integral_comp_mul_left_Ioi' (rdKernel t 1) 0 ht.1
  simp only [minorKernel_eq ht.1, mul_zero, smul_eq_mul, div_eq_mul_inv, integral_mul_const] at hs
  change t * (minorIntegral t * (t ^ 3)⁻¹) = _ at hs
  have h₂ := minorIntegral_pos t
  have ht₀ := ht.1
  unfold hertzRD
  rw [← hs]
  exact ⟨by positivity, by positivity⟩

/-- Positive sorted curvatures and positive load and modulus determine
one positive ellipse with its major axis assigned to the smaller curvature. -/
theorem exact_hertz_ellipse {load modulus small large : ℝ}
    (hl : 0 < load) (he : 0 < modulus) (hk : 0 < small) (hord : small ≤ large) :
    ∃! axes : ℝ × ℝ, 0 < axes.2 ∧ axes.2 ≤ axes.1 ∧
      small = load * hertzRD axes.1 axes.2 / (π * modulus) ∧
      large = load * hertzRD axes.2 axes.1 / (π * modulus) := by
  have hk' := hk.trans_le hord
  have hπ := mul_pos Real.pi_pos he
  obtain ⟨t, ⟨ht, hratio⟩, huniq⟩ := hertz_aspect_unique
    (show small / large ∈ Ioc (0 : ℝ) 1 from
      ⟨div_pos hk hk', (div_le_one hk').2 hord⟩)
  obtain ⟨hRD₁, hRD₂⟩ := hertzRD_unit_pos ht
  have hratio' : hertzRD 1 t * large = small * hertzRD t 1 := by
    rw [hertzAspectRatio_eq ht] at hratio
    exact (div_eq_div_iff hRD₂.ne' hk'.ne').1 hratio
  let cube := load * hertzRD 1 t / (π * modulus * small)
  have hc : 0 < cube := by dsimp [cube]; positivity
  let a := cube ^ ((1 : ℝ) / 3)
  have ha : 0 < a := rpow_pos_of_pos hc _
  have ha3 : a ^ 3 = cube := by
    dsimp only [a]
    rw [← rpow_natCast _ 3, ← rpow_mul hc.le]
    norm_num
  have hscaled₁ : hertzRD a (a * t) = hertzRD 1 t / a ^ 3 := by
    simpa only [mul_one] using (hertz_integral_scale ha 1 t).1
  have hscaled₂ : hertzRD (a * t) a = hertzRD t 1 / a ^ 3 := by
    simpa only [mul_one] using (hertz_integral_scale ha t 1).1
  refine ⟨(a, a * t), ⟨mul_pos ha ht.1, mul_le_of_le_one_right ha.le ht.2, ?_, ?_⟩, ?_⟩
  · simp only
    rw [hscaled₁, ha3]
    dsimp [cube]
    field_simp [hπ.ne', Real.pi_ne_zero, he.ne', hl.ne', hk.ne', hRD₁.ne']
  · simp only
    rw [hscaled₂, ha3]
    dsimp [cube]
    field_simp [hπ.ne', Real.pi_ne_zero, he.ne', hl.ne', hk.ne', hRD₁.ne']
    linear_combination hratio'
  · rintro ⟨x, y⟩ ⟨hy, hyx, h₁, h₂⟩
    have hx := hy.trans_le hyx
    let s := y / x
    have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hy hx, (div_le_one hx).2 hyx⟩
    obtain ⟨hr₁, hr₂⟩ := hertzRD_unit_pos hs
    have hy' : x * s = y := mul_div_cancel₀ _ hx.ne'
    change small = load * hertzRD x y / (π * modulus) at h₁
    change large = load * hertzRD y x / (π * modulus) at h₂
    rw [← hy'] at h₁ h₂
    rw [show hertzRD x (x * s) = hertzRD 1 s / x ^ 3 by
      simpa only [mul_one] using (hertz_integral_scale hx 1 s).1] at h₁
    rw [show hertzRD (x * s) x = hertzRD s 1 / x ^ 3 by
      simpa only [mul_one] using (hertz_integral_scale hx s 1).1] at h₂
    have hrat : hertzAspectRatio s = small / large := by
      rw [hertzAspectRatio_eq hs, h₁, h₂]
      field_simp [hπ.ne', hx.ne', hr₂.ne', hl.ne', he.ne', Real.pi_ne_zero]
    have hst := huniq s ⟨hs, hrat⟩
    rw [hst] at h₁
    have hcube : x ^ 3 = cube := by
      have hc' := (eq_div_iff hπ.ne').1 h₁
      have hc'' := (eq_div_iff (pow_ne_zero 3 hx.ne')).1
        (show small * (π * modulus) / load = hertzRD 1 t / x ^ 3 by
          apply (div_eq_iff hl.ne').2
          linear_combination hc')
      dsimp [cube]
      field_simp [hπ.ne', Real.pi_ne_zero, he.ne', hl.ne', hk.ne'] at hc'' ⊢
      linear_combination hc''
    have hxa : x = a := by
      apply (pow_left_inj₀ hx.le ha.le (show (3 : ℕ) ≠ 0 by decide)).1
      rw [hcube, ha3]
    exact Prod.ext hxa (by rw [← hy', hst, hxa])

/-- The approach integral of a positive ellipse is finite and positive. -/
theorem hertzRF_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < hertzRF a b := by
  let c := min 1 (min a b)
  have hc : 0 < c := lt_min zero_lt_one (lt_min ha hb)
  have hc' : c ≤ 1 := min_le_left ..
  have hca : c ≤ a := (min_le_right (1 : ℝ) (min a b)).trans (min_le_left a b)
  have hcb : c ≤ b := (min_le_right (1 : ℝ) (min a b)).trans (min_le_right a b)
  have hroot (x : ℝ) : c ^ 2 * (1 + x ^ 2) ≤ (hertzRoot c x) ^ 2 := by
    unfold hertzRoot
    rw [sq_sqrt (by positivity)]
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hc' 2) (sq_nonneg x)
    nlinarith only [he]
  have hkernel (x : ℝ) : 0 < rfKernel a b x :=
    inv_pos.mpr (mul_pos (hertzRoot_pos ha x) (hertzRoot_pos hb x))
  have he : IntegrableOn (rfKernel a b) (Ioi 0) := by
    apply (integrable_inv_one_add_sq.const_mul (c ^ 2)⁻¹).integrableOn.mono'
    · have hm : Measurable (rfKernel a b) := by unfold rfKernel hertzRoot; fun_prop
      exact hm.aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_pos (hkernel x), ← mul_inv]
      apply inv_anti₀ (by positivity)
      have hra : hertzRoot c x ≤ hertzRoot a x := le_hertzRoot hc.le hca
      have hrb : hertzRoot c x ≤ hertzRoot b x := le_hertzRoot hc.le hcb
      exact (hroot x).trans (by
        rw [pow_two]
        exact mul_le_mul hra hrb (hertzRoot_pos hc x).le (hertzRoot_pos ha x).le)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hkernel x).le) he).2
  have hsupport : Function.support (rfKernel a b) = univ := by
    ext x
    simp [(hkernel x).ne']
  rw [hsupport, univ_inter, Real.volume_Ioi]
  exact WithTop.top_pos

/-- Hertz's load homogeneity at fixed curvatures and modulus. Scaling
the load by `s³` scales approach by `s²` and peak pressure by `s`. -/
theorem hertz_load_scale {s a b load modulus : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < modulus) :
    let approach := fun p x y => 3 * p * hertzRF x y / (2 * π * modulus)
    let pressure := fun p x y : ℝ => 3 * p / (2 * π * x * y)
    approach (s ^ 3 * load) (s * a) (s * b) = s ^ 2 * approach load a b ∧
      pressure (s ^ 3 * load) (s * a) (s * b) = s * pressure load a b := by
  dsimp only
  rw [(hertz_integral_scale hs a b).2]
  constructor <;> field_simp [hs.ne', ha.ne', hb.ne', he.ne', Real.pi_ne_zero]

/-- The circular Hertz limit of the two integrals. -/
theorem hertz_circular_integrals {a : ℝ} (ha : 0 < a) :
    hertzRD a a = 3 * π / (4 * a ^ 3) ∧ hertzRF a a = π / (2 * a) := by
  have hrd (x : ℝ) : rdKernel 1 1 x = ((1 + x ^ 2) ^ 2)⁻¹ := by
    unfold rdKernel hertzRoot
    have h : √(x ^ 2 + 1 ^ 2) ^ 2 = x ^ 2 + 1 ^ 2 := sq_sqrt (by positivity)
    congr 1
    linear_combination (x ^ 2 + (1 : ℝ) ^ 2) * h
  have hrf (x : ℝ) : rfKernel 1 1 x = (1 + x ^ 2)⁻¹ := by
    unfold rfKernel hertzRoot
    rw [← pow_two, sq_sqrt (by positivity)]
    congr 1
    ring
  have hRF : hertzRF 1 1 = π / 2 := by
    simp [hertzRF, hrf]
  let primitive := fun x : ℝ => x / (1 + x ^ 2) + arctan x
  have hderiv (x : ℝ) : HasDerivAt primitive (2 * rdKernel 1 1 x) x := by
    have hx : 0 < 1 + x ^ 2 := by positivity
    have h := ((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).const_add 1) hx.ne').add
      (hasDerivAt_arctan' x)
    apply h.congr_deriv
    change (1 * (1 + x ^ 2) - x * (2 * x ^ (2 - 1) * 1)) / (1 + x ^ 2) ^ 2 +
      (1 + x ^ 2)⁻¹ = _
    rw [hrd]
    field_simp [hx.ne']
    ring
  have ht0 : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hxp : 0 < x := zero_lt_one.trans_le hx
      rw [← one_div, div_le_div_iff₀ (by positivity : 0 < 1 + x ^ 2) hxp]
      nlinarith
  have ht : Tendsto primitive atTop (nhds (π / 2)) := by
    simpa [primitive] using ht0.add (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => hderiv x)
    (fun x _ => by rw [hrd]; positivity) ht
  simp only [integral_const_mul, primitive, zero_div, arctan_zero, add_zero, sub_zero] at hint
  have hRD : hertzRD 1 1 = 3 * π / 4 := by
    unfold hertzRD
    linarith only [hint]
  obtain ⟨hsd, hsf⟩ := hertz_integral_scale ha 1 1
  simp only [mul_one] at hsd hsf
  rw [hsd, hsf, hRD, hRF]
  constructor <;> ring

/-- With equal curvatures, the solved radius obeys the circular Hertz
cube law and the tangent stiffness reduces to twice modulus times radius. -/
theorem hertz_circular_contact {a load modulus curvature : ℝ}
    (ha : 0 < a) (he : 0 < modulus) (hk : 0 < curvature)
    (h : curvature = load * hertzRD a a / (π * modulus)) :
    let approach := 3 * load * hertzRF a a / (2 * π * modulus)
    a ^ 3 = 3 * load / (4 * modulus * curvature) ∧
      approach = curvature * a ^ 2 ∧ 3 * load / (2 * approach) = 2 * modulus * a := by
  obtain ⟨hRD, hRF⟩ := hertz_circular_integrals ha
  have hπ := mul_pos Real.pi_pos he
  have hbal := (eq_div_iff hπ.ne').1 h
  rw [hRD] at hbal
  have heq : 4 * modulus * curvature * a ^ 3 = 3 * load := by
    field_simp [Real.pi_ne_zero, ha.ne'] at hbal
    linear_combination hbal
  have ha₃ : a ^ 3 = 3 * load / (4 * modulus * curvature) := by
    apply (eq_div_iff (by positivity)).2
    rw [mul_comm]
    exact heq
  have happ : 3 * load * hertzRF a a / (2 * π * modulus) = curvature * a ^ 2 := by
    rw [hRF]
    field_simp [he.ne', ha.ne', Real.pi_ne_zero]
    linear_combination -heq
  dsimp only
  refine ⟨ha₃, happ, ?_⟩
  rw [happ]
  apply (div_eq_iff (by positivity)).2
  linear_combination -heq

end AxialHandoff
