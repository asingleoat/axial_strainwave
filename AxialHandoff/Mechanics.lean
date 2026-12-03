import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spiral handoff §§9–11 and Novikov handoff §§9–10. Contact work
uses the generalized reactions for both coordinates. The elastic
calculation condenses one independent axial support per contact. -/

noncomputable section

namespace AxialHandoff

/-- Work of the two generalized reactions (35)–(36) in the frame with
the rigid ring fixed. The signed friction force is `traction`. -/
theorem ring_contact_work (nf m r s normal length load traction input : ℝ)
    (hnf : nf ≠ 0) (hn : normal ≠ 0) (hl : length ≠ 0)
    (hlength : length ^ 2 = r ^ 2 + ((nf + m) * s) ^ 2) :
    let β := -m / nf * input
    let qb := load * nf * s / normal -
      traction * (r ^ 2 + m * (nf + m) * s ^ 2) / length
    let qg := load * m * s / normal + traction * m * (nf + m) * s ^ 2 / length
    qb * β + qg * input = -traction * β * length := by
  dsimp
  field_simp
  linear_combination -traction * m * input * normal * hlength

/-- The Coulomb sign convention turns the contact work into a loss,
including at zero speed. -/
theorem coulomb_contact_work (mu load β length : ℝ) :
    -(mu * load * (SignType.sign β : ℝ)) * β * length =
      -(mu * load * |β| * length) := by
  calc
    _ = -(mu * load * ((SignType.sign β : ℝ) * β) * length) := by ring
    _ = _ := by rw [sign_mul_self]

/-- Change from ring-fixed to flexspline-fixed port torques as in
`groundedPower`. The change of coordinates preserves total work. -/
theorem grounded_port_work (qb qg gamma reduction : ℝ) :
    qb * (-(reduction * gamma)) + qg * ((1 - reduction) * gamma) =
      -(qb + qg) * (reduction * gamma) + qg * gamma := by
  ring

/-- The normalized forward tooth efficiency from spiral handoff (40),
with the effective friction coefficient already folded into `mu`. -/
def forwardEfficiency (q mu slope : ℝ) : ℝ :=
  (1 - mu * (1 / slope + q * slope) / (1 - q)) / (1 + mu * slope)

/-- The corresponding backdrive expression (45). -/
def backdriveEfficiency (q mu slope : ℝ) : ℝ :=
  (1 - mu * slope) / (1 + mu * (1 / slope + q * slope) / (1 - q))

/-- On the positive-loss-denominator branch, useful backdrive power
requires friction times the slope to be less than one. -/
theorem positive_backdrive_iff (q mu p : ℝ)
    (h : 0 < 1 + mu * (1 / p + q * p) / (1 - q)) :
    0 < backdriveEfficiency q mu p ↔ mu * p < 1 := by
  unfold backdriveEfficiency
  rw [lt_div_iff₀ h, zero_mul, sub_pos]

/-- The slope of the forward optimum for constant effective friction. -/
def optimalSlope (mu : ℝ) : ℝ := mu + √(1 + mu ^ 2)

private theorem efficiency_loss (q mu p : ℝ)
    (hq : q < 1) (hmu : 0 ≤ mu) (hp : 0 < p) :
    forwardEfficiency q mu p =
      1 - (mu / (1 - q)) * ((p ^ 2 + 1) / (p + mu * p ^ 2)) := by
  have h₁ : 0 < 1 - q := sub_pos.mpr hq
  have h₂ : 0 < 1 + mu * p := by positivity
  have h₃ : 0 < p + mu * p ^ 2 := by positivity
  unfold forwardEfficiency
  field_simp
  ring

/-- The conditional flat-flank optimum in (43), stated in slope
coordinates. The proof factors the difference of the two losses as a
positive factor times the squared distance from the optimal slope. -/
theorem flat_efficiency_optimal (q mu p : ℝ)
    (hq : q < 1) (hmu : 0 ≤ mu) (hp : 0 < p) :
    forwardEfficiency q mu p ≤ forwardEfficiency q mu (optimalSlope mu) := by
  let t := optimalSlope mu
  have hs : 0 < √(1 + mu ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht : 0 < t := add_pos_of_nonneg_of_pos hmu hs
  have hroot : t ^ 2 - 2 * mu * t = 1 := by
    dsimp [t, optimalSlope]
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + mu ^ 2 by positivity)]
  have hfactor : (p ^ 2 + 1) * (t + mu * t ^ 2) - (t ^ 2 + 1) * (p + mu * p ^ 2) =
      (t - mu) * (p - t) ^ 2 := by
    linear_combination (p - t) * hroot
  have hnonneg : 0 ≤ (t - mu) * (p - t) ^ 2 := by
    have h : 0 ≤ t - mu := by dsimp [t, optimalSlope]; linarith
    positivity
  have hd₁ : 0 < p + mu * p ^ 2 := by positivity
  have hd₂ : 0 < t + mu * t ^ 2 := by positivity
  have hdrag : (t ^ 2 + 1) / (t + mu * t ^ 2) ≤ (p ^ 2 + 1) / (p + mu * p ^ 2) := by
    apply (div_le_div_iff₀ hd₂ hd₁).2
    linarith only [hfactor, hnonneg]
  change forwardEfficiency q mu p ≤ forwardEfficiency q mu t
  rw [efficiency_loss q mu p hq hmu hp, efficiency_loss q mu t hq hmu ht]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hdrag (div_nonneg hmu (sub_pos.mpr hq).le)) _

/-- Convert the optimal slope back to the pressure angle in (43). -/
theorem optimalSlope_pressure_angle (mu : ℝ) :
    let angle := Real.pi / 4 - Real.arctan mu / 2
    Real.cos angle / Real.sin angle = optimalSlope mu := by
  let angle := Real.pi / 4 - Real.arctan mu / 2
  change Real.cos angle / Real.sin angle = optimalSlope mu
  have hangle : 2 * angle = Real.pi / 2 - Real.arctan mu := by dsimp [angle]; ring
  have hp := Real.pi_pos
  have hsin : 0 < Real.sin angle := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [angle]; linarith [Real.arctan_lt_pi_div_two mu])
    (by dsimp [angle]; linarith [Real.neg_pi_div_two_lt_arctan mu])
  have hcos : 0 < Real.cos angle := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [angle]; linarith [Real.arctan_lt_pi_div_two mu],
     by dsimp [angle]; linarith [Real.neg_pi_div_two_lt_arctan mu]⟩
  have hsqrt : 0 < √(1 + mu ^ 2) := Real.sqrt_pos.2 (by positivity)
  calc
    _ = (1 + Real.cos (2 * angle)) / Real.sin (2 * angle) := by
      rw [Real.cos_two_mul, Real.sin_two_mul]
      field_simp
      ring
    _ = _ := by
      rw [hangle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        Real.sin_arctan, Real.cos_arctan, optimalSlope]
      field_simp
      ring

/-- The tangent normal stiffness of a Hertz power-law contact. This
establishes the factor `3/2` in the load/approach formula. -/
theorem hertz_tangent (coefficient approach : ℝ) (ha : 0 < approach) :
    HasDerivAt (fun x => coefficient * x ^ ((3 : ℝ) / 2))
      (3 * (coefficient * approach ^ ((3 : ℝ) / 2)) / (2 * approach)) approach := by
  have h := (Real.hasDerivAt_rpow_const
    (x := approach) (p := (3 : ℝ) / 2) (Or.inl ha.ne')).const_mul coefficient
  have he : coefficient * ((3 : ℝ) / 2 * approach ^ ((3 : ℝ) / 2 - 1)) =
      3 * (coefficient * approach ^ ((3 : ℝ) / 2)) / (2 * approach) := by
    rw [Real.rpow_sub_one ha.ne']
    ring
  simpa only [he] using h

/-- Independent-support stiffness, Novikov handoff (37). The
coefficients are the normal displacement per unit twist and per unit
axial motion, respectively. -/
def torsionalStiffness (lever axial kn kz : ℝ) : ℝ :=
  lever ^ 2 / (1 / kn + axial ^ 2 / kz)

/-- Condensing the support by completing the square gives both its
equilibrium displacement and the resulting torsional stiffness. -/
theorem condense_axial_support (lever axial kn kz twist z : ℝ)
    (hn : 0 < kn) (hz : 0 < kz) :
    let support := kz + kn * axial ^ 2
    let equilibrium := kn * lever * axial * twist / support
    kn / 2 * (lever * twist - axial * z) ^ 2 + kz / 2 * z ^ 2 =
      torsionalStiffness lever axial kn kz * twist ^ 2 / 2 +
        support / 2 * (z - equilibrium) ^ 2 := by
  have hsum : 0 < kz + kn * axial ^ 2 := by positivity
  have he : torsionalStiffness lever axial kn kz =
      kn * kz * lever ^ 2 / (kz + kn * axial ^ 2) := by
    unfold torsionalStiffness
    have hc : 0 < 1 / kn + axial ^ 2 / kz := by positivity
    field_simp
  dsimp
  rw [he]
  field_simp
  ring

/-- Cancelling common load and speed factors in the generalized port
powers gives the forward and reverse efficiencies of (40) and (45). -/
theorem normalized_tooth_power (q mu p normal slide loadRadius speed : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (hn : 0 < normal) (hd : 0 < slide)
    (hload : 0 < loadRadius) (hspeed : 0 < speed) (hmu : 0 ≤ mu) :
    let a := loadRadius * ((1 - q) * p / normal)
    let b := loadRadius * (mu * (1 + q * p ^ 2) / slide)
    let c := loadRadius * (q * p / normal)
    let d := loadRadius * (mu * q * p ^ 2 / slide)
    (a - b) * (q / (1 - q) * speed) / ((c + d) * speed) =
      forwardEfficiency q (mu * normal / slide) p ∧
    (c - d) * speed / ((a + b) * (q / (1 - q) * speed)) =
      backdriveEfficiency q (mu * normal / slide) p := by
  have hq₁ : 0 < 1 - q := sub_pos.mpr hq'
  have he : 0 ≤ mu * normal / slide := by positivity
  have hf : 0 < 1 + mu * normal / slide * p := by positivity
  have hb : 0 < 1 + (mu * normal / slide) * (1 / p + q * p) / (1 - q) := by positivity
  have hc : 0 < loadRadius * (q * p / normal) + loadRadius * (mu * q * p ^ 2 / slide) := by
    positivity
  have ha : 0 < loadRadius * ((1 - q) * p / normal) +
      loadRadius * (mu * (1 + q * p ^ 2) / slide) := by positivity
  dsimp [forwardEfficiency, backdriveEfficiency]
  constructor <;> field_simp [hq.ne', hq₁.ne', hp.ne', hn.ne', hd.ne', hspeed.ne', hf.ne', hb.ne',
    hc.ne', ha.ne']

/-- Any nonzero radial normal slope increases the effective friction
coefficient when the underlying Coulomb coefficient is positive. -/
theorem effective_friction_ge (mu p radial : ℝ) (hmu : 0 ≤ mu) :
    mu ≤ mu * √(1 + p ^ 2 + radial ^ 2) / √(1 + p ^ 2) := by
  have hd : 0 < √(1 + p ^ 2) := Real.sqrt_pos.2 (by positivity)
  apply (le_div_iff₀ hd).2
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg radial))) hmu

/-- The backdrive optimum has the reciprocal slope of the forward optimum. -/
def backdriveOptimalSlope (mu : ℝ) : ℝ := √(1 + mu ^ 2) - mu

private theorem backdrive_loss (q mu p : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hmu : 0 ≤ mu)
    (hp : 0 < p) :
    backdriveEfficiency q mu p =
      1 - mu * ((p ^ 2 + 1) / ((1 - q) * p + mu * (1 + q * p ^ 2))) := by
  have hq₁ : 0 < 1 - q := sub_pos.mpr hq'
  have h₁ : 0 < 1 + mu * (1 / p + q * p) / (1 - q) := by positivity
  have h₂ : 0 < (1 - q) * p + mu * (1 + q * p ^ 2) := by positivity
  unfold backdriveEfficiency
  field_simp [hq₁.ne', h₁.ne', h₂.ne', hp.ne']
  ring

theorem flat_backdrive_optimal (q mu p : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hmu : 0 ≤ mu) (hp : 0 < p) :
    backdriveEfficiency q mu p ≤ backdriveEfficiency q mu (backdriveOptimalSlope mu) := by
  let t := backdriveOptimalSlope mu
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + mu ^ 2 by positivity)
  have hs : mu < √(1 + mu ^ 2) := by
    by_contra! hbad
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg (1 + mu ^ 2)) hbad 2
    linarith only [hpow, hsq]
  have ht : 0 < t := sub_pos.mpr hs
  have hroot : t ^ 2 + 2 * mu * t = 1 := by dsimp [t, backdriveOptimalSlope]; nlinarith only [hsq]
  have hq₁ : 0 < 1 - q := sub_pos.mpr hq'
  let den := fun x : ℝ => (1 - q) * x + mu * (1 + q * x ^ 2)
  have hfactor : (p ^ 2 + 1) * den t - (t ^ 2 + 1) * den p =
      (1 - q) * (t + mu) * (p - t) ^ 2 := by
    dsimp [den]
    linear_combination (1 - q) * (p - t) * hroot
  have hdrag : (t ^ 2 + 1) / den t ≤ (p ^ 2 + 1) / den p := by
    apply (div_le_div_iff₀ (by dsimp [den]; positivity) (by dsimp [den]; positivity)).2
    linarith only [hfactor, show 0 ≤ (1 - q) * (t + mu) * (p - t) ^ 2 by positivity]
  change backdriveEfficiency q mu p ≤ backdriveEfficiency q mu t
  rw [backdrive_loss q mu p hq hq' hmu hp, backdrive_loss q mu t hq hq' hmu ht]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hdrag hmu) 1

theorem backdriveOptimalSlope_pressure_angle (mu : ℝ) :
    let angle := Real.pi / 4 + Real.arctan mu / 2
    Real.cos angle / Real.sin angle = backdriveOptimalSlope mu := by
  rw [show Real.pi / 4 + Real.arctan mu / 2 = Real.pi / 4 - Real.arctan (-mu) / 2 by
    rw [Real.arctan_neg]; ring]
  simpa [optimalSlope, backdriveOptimalSlope, sub_eq_add_neg, add_comm] using
    optimalSlope_pressure_angle (-mu)

/-- For a reusable steady cycle, the efficiency loss is exactly normalized dissipated work. -/
theorem cycle_efficiency (input output loss : ℝ) (hi : 0 < input) (hl : 0 ≤ loss)
    (ho : 0 ≤ output) (balance : input = output + loss) :
    0 ≤ output / input ∧ output / input ≤ 1 ∧ output / input = 1 - loss / input := by
  refine ⟨div_nonneg ho hi.le, (div_le_one hi).2 (by linarith), ?_⟩
  apply (div_eq_iff hi.ne').2
  field_simp
  linarith only [balance]

end AxialHandoff
