import AxialHandoff.Sinusoidal
import AxialHandoff.Spacing

/-! Conjugacy handoff §5. Sharp finite spacing for sinusoidal profiles,
including explicit contact phases and inversion of the spacing law. -/

noncomputable section

namespace AxialHandoff

open Real Set

private theorem sineEnvelope_even (a b x : ℝ) : sineEnvelope a b (-x) = sineEnvelope a b x := by
  simp [sineEnvelope]

/-- At every phase the change in sinusoidal envelope is at most the
tooth chord for the prescribed phase error. -/
theorem sine_spacing_upper {a b : ℝ} (hb : 0 < b) (hab : b < a) (E ψ : ℝ) :
    sineEnvelope a b (ψ - E) - sineEnvelope a b ψ ≤ 2 * b * |sin (E / 2)| := by
  let u := sinePeak a b (ψ - E)
  have hpeak : sineHeight a b (ψ - E) u = sineEnvelope a b (ψ - E) := by
    simp [u, sineHeight_eq_peak_cos hb hab]
  have hle := (sine_envelope hb hab ψ).2 (mem_range_self u)
  let mid := ψ - u - E / 2
  have hcos : cos (ψ - E - u) - cos (ψ - u) = 2 * sin (E / 2) * sin mid := by
    have hl : ψ - E - u = mid - E / 2 := by dsimp [mid]; ring
    have hr : ψ - u = mid + E / 2 := by dsimp [mid]; ring
    rw [hl, hr, cos_sub, cos_add]
    ring
  have hb' : 0 ≤ 2 * b := by positivity
  have hmul : sin (E / 2) * sin (ψ - u - E / 2) ≤ |sin (E / 2)| := by
    calc
      _ ≤ |sin (E / 2) * sin (ψ - u - E / 2)| := le_abs_self _
      _ = |sin (E / 2)| * |sin (ψ - u - E / 2)| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  calc
    _ ≤ sineHeight a b (ψ - E) u - sineHeight a b ψ u := by linarith only [hpeak, hle]
    _ = b * (cos (ψ - E - u) - cos (ψ - u)) := by unfold sineHeight; ring
    _ = 2 * b * (sin (E / 2) * sin (ψ - u - E / 2)) := by rw [hcos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul hb'

/-- The explicit shoulder phase in (33) generates the envelope at
both phase arguments, with the same wave phase and opposite tooth cosines. -/
theorem sine_spacing_phases {a b : ℝ} (hb : 0 < b) (hab : b < a) (E : ℝ) :
    let u := arcsin (b / a * cos (E / 2))
    let v := π / 2 - E / 2
    let ψ := π / 2 + u + E / 2
    ψ - E = u + v ∧
      a * sin u = b * cos (E / 2) ∧ b * sin v = b * cos (E / 2) ∧
      sineEnvelope a b (ψ - E) = a * cos u + b * sin (E / 2) ∧
      sineEnvelope a b ψ = a * cos u - b * sin (E / 2) := by
  let x := E / 2
  let c := b / a * cos x
  let u := arcsin c
  let v := π / 2 - x
  let ψ := π / 2 + u + x
  have ha := hb.trans hab
  have hdiv : 0 < b / a := div_pos hb ha
  have habs : |c| < 1 := by
    rw [show |c| = (b / a) * |cos x| by dsimp [c]; rw [abs_mul, abs_of_pos hdiv]]
    exact (mul_le_of_le_one_right hdiv.le (abs_cos_le_one _)).trans_lt ((div_lt_one ha).2 hab)
  have hus : a * sin u = b * cos x := by
    change a * sin (arcsin c) = _
    rw [sin_arcsin (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le]
    dsimp [c]
    field_simp [ha.ne']
  have hv : v = π / 2 - x := rfl
  have hvs : ψ - E - u = v := by dsimp [ψ, v, x]; ring
  have hvp : ψ - u = x + π / 2 := by dsimp [ψ]; ring
  have huc : 0 < cos u := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp habs).1, arcsin_lt_pi_div_two.mpr (abs_lt.mp habs).2⟩
  have hpos : |b * sin x| < a * cos u := by
    have hs : (a * cos u) ^ 2 - (b * sin x) ^ 2 = a ^ 2 - b ^ 2 := by
      calc
        _ = a ^ 2 - b ^ 2 - ((a * sin u) ^ 2 - (b * cos x) ^ 2) := by
          linear_combination a ^ 2 * cos_sq_add_sin_sq u - b ^ 2 * cos_sq_add_sin_sq x
        _ = _ := by rw [hus, sub_self, sub_zero]
    by_contra! hn
    have hp := pow_le_pow_left₀ (mul_pos ha huc).le hn 2
    rw [sq_abs] at hp
    have hq := pow_lt_pow_left₀ hab hb.le (by decide : (2 : ℕ) ≠ 0)
    linarith only [hs, hp, hq]
  change ψ - E = u + v ∧ a * sin u = b * cos x ∧ b * sin v = b * cos x ∧ _ ∧ _
  refine ⟨by linarith only [hvs], hus, by simp [v, sin_pi_div_two_sub], ?_, ?_⟩
  · have he : sineEnvelope a b (ψ - E) = sineHeight a b (ψ - E) u := by
      apply sub_eq_zero.mp
      have hg := (sine_contact_iff hb hab (by norm_num : (0 : ℝ) ≤ 0) (ψ - E) u).2
        ⟨rfl, by rw [sineResidual, hvs, hv, sin_pi_div_two_sub, hus, sub_self], ?_⟩
      · simpa only [add_zero] using hg
      · rw [sineHeight, hvs, hv, cos_pi_div_two_sub]
        linarith only [(abs_lt.mp (show |b * sin x| < a * cos u from hpos)).1]
    rw [he, sineHeight, hvs, hv, cos_pi_div_two_sub]
  · have he : sineEnvelope a b ψ = sineHeight a b ψ u := by
      apply sub_eq_zero.mp
      have hg := (sine_contact_iff hb hab (by norm_num : (0 : ℝ) ≤ 0) ψ u).2
        ⟨rfl, by rw [sineResidual, hvp, sin_add_pi_div_two, hus, sub_self], ?_⟩
      · simpa only [add_zero] using hg
      · rw [sineHeight, hvp, cos_add_pi_div_two]
        linarith only [(abs_lt.mp (show |b * sin x| < a * cos u from hpos)).2]
    rw [he, sineHeight, hvp, cos_add_pi_div_two]
    ring

/-- The chord bound is attained for every signed phase error, so it is
the exact minimum global axial separation in the sinusoidal model. -/
theorem sine_spacing_law {a b : ℝ} (hb : 0 < b) (hab : b < a) (E : ℝ) :
    IsGreatest (range (fun ψ => sineEnvelope a b (ψ - E) - sineEnvelope a b ψ))
      (2 * b * |sin (E / 2)|) := by
  constructor
  · have witness (t : ℝ) :
        ∃ ψ, sineEnvelope a b (ψ - t) - sineEnvelope a b ψ = 2 * b * sin (t / 2) := by
      obtain ⟨_, _, _, h₁, h₂⟩ := sine_spacing_phases hb hab t
      exact ⟨_, by rw [h₁, h₂]; ring⟩
    by_cases h : 0 ≤ sin (E / 2)
    · obtain ⟨ψ, he⟩ := witness E
      exact ⟨ψ, he.trans (congrArg (2 * b * ·) (abs_of_nonneg h).symm)⟩
    · obtain ⟨ψ, he⟩ := witness (-E)
      refine ⟨-ψ, ?_⟩
      change sineEnvelope a b (-ψ - E) - sineEnvelope a b (-ψ) = _
      rw [show -ψ - E = -(ψ - (-E)) by ring, sineEnvelope_even, sineEnvelope_even, he,
        show -E / 2 = -(E / 2) by ring, sin_neg, abs_of_neg (lt_of_not_ge h)]
  · rintro _ ⟨ψ, rfl⟩
    exact sine_spacing_upper hb hab E ψ

theorem sine_spacing_clearance_iff {a b : ℝ} (hb : 0 < b) (hab : b < a) (E h : ℝ) :
    (∀ ψ u : ℝ, 0 ≤ sineEnvelope a b ψ + h - sineHeight a b (ψ - E) u) ↔
      2 * b * |sin (E / 2)| ≤ h := by
  have hmax : IsGreatest (range (spacingDemand (sineEnvelope a b) (fun _ => 0) E))
      (2 * b * |sin (E / 2)|) := by
    have he : spacingDemand (sineEnvelope a b) (fun _ => 0) E =
        (fun ψ => sineEnvelope a b (ψ - E) - sineEnvelope a b ψ) :=
      funext fun ψ => sub_zero _
    rw [he]
    exact sine_spacing_law hb hab E
  have he := (finite_spacing_envelope (W := fun x => a * cos x)
    (F := fun x => b * cos x) (fun t => sine_envelope hb hab t) hmax).1 h
  simpa only [add_zero, sineHeight, sub_add_eq_sub_sub] using he

/-- The closed-form contact has the shared, nonzero working slope
in (33) for a positive phase error strictly below half a period. -/
theorem sine_spacing_contact_derivatives {a b E : ℝ}
    (hb : 0 < b) (hab : b < a) (hE : E ∈ Ioo 0 π) :
    let u := arcsin (b / a * cos (E / 2))
    let v := π / 2 - E / 2
    let ψ := π / 2 + u + E / 2
    let slope := -b * cos (E / 2)
    slope < 0 ∧
      HasDerivAt (fun x => a * cos x) slope u ∧
      HasDerivAt (fun x => b * cos x) slope v ∧
      HasDerivAt (sineEnvelope a b) slope ψ := by
  let u := arcsin (b / a * cos (E / 2))
  let v := π / 2 - E / 2
  let ψ := π / 2 + u + E / 2
  let s := -b * cos (E / 2)
  obtain ⟨hphase, hus, hvs, hE₁, hE₂⟩ := sine_spacing_phases hb hab E
  have hv : ψ - E - u = v := by change ψ - E = u + v at hphase; linarith only [hphase]
  have huSin : a * sin u = b * cos (E / 2) := hus
  have hvSin : b * sin v = b * cos (E / 2) := hvs
  have hcos : 0 < cos (E / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [hE.1, pi_pos], by linarith [hE.2]⟩
  have huD : HasDerivAt (fun x => a * cos x) s u := by
    apply ((hasDerivAt_cos u).const_mul a).congr_deriv
    dsimp [s]
    linarith only [huSin]
  have hvD : HasDerivAt (fun x => b * cos x) s v := by
    apply ((hasDerivAt_cos v).const_mul b).congr_deriv
    dsimp [s]
    linarith only [hvSin]
  have he : sineEnvelope a b (ψ - E) - sineEnvelope a b ψ = 2 * b * |sin (E / 2)| := by
    change sineEnvelope a b (ψ - E) = a * cos u + b * sin (E / 2) at hE₁
    change sineEnvelope a b ψ = a * cos u - b * sin (E / 2) at hE₂
    rw [hE₁, hE₂, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hE.1])
      (by linarith [hE.2, pi_pos]))]
    ring
  have hmax : IsLocalMax (spacingDemand (sineEnvelope a b) (fun _ => 0) E) ψ := by
    apply Filter.Eventually.of_forall
    intro t
    unfold spacingDemand
    rw [sub_zero, sub_zero, he]
    exact sine_spacing_upper hb hab E t
  have hgen : a * cos u + b * cos (ψ - E - u) = sineEnvelope a b (ψ - E) := by
    change sineEnvelope a b (ψ - E) = a * cos u + b * sin (E / 2) at hE₁
    rw [hE₁, hv, show v = π / 2 - E / 2 from rfl, cos_pi_div_two_sub]
  have hderiv := sineEnvelope_derivative hb hab ψ
  have hRigid : HasDerivAt (fun t => sineEnvelope a b t + 0)
      (-(a * b * sin ψ) / sineEnvelope a b ψ) ψ := by
    simpa only [add_zero] using hderiv.add_const 0
  have hvD' : HasDerivAt (fun x => b * cos x) s (ψ - E - u) := hv ▸ hvD
  have hslopes := finite_spacing_contact_slopes
    (fun t => sine_envelope hb hab t) hgen hmax huD hvD' (sineEnvelope_derivative hb hab _) hRigid
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hcos, huD, hvD, hderiv.congr_deriv hslopes.1.symm⟩

/-- The positive branch from zero phase error to half a tooth period
has the stated inverse, with unique indexing over that branch. -/
theorem sine_spacing_inverse {b h : ℝ} (hb : 0 < b) (hh : h ∈ Icc 0 (2 * b)) :
    let E := 2 * arcsin (h / (2 * b))
    E ∈ Icc 0 π ∧ 2 * b * |sin (E / 2)| = h ∧
      ∀ t ∈ Icc 0 π, 2 * b * |sin (t / 2)| = h → t = E := by
  have hd : 0 < 2 * b := by positivity
  have hfrac : 0 ≤ h / (2 * b) := div_nonneg hh.1 hd.le
  have hfrac' : h / (2 * b) ≤ 1 := (div_le_one hd).2 hh.2
  let E := 2 * arcsin (h / (2 * b))
  have hE : E ∈ Icc 0 π := by
    have h₀ : 0 ≤ arcsin (h / (2 * b)) := arcsin_nonneg.mpr hfrac
    have h₁ := arcsin_le_pi_div_two (h / (2 * b))
    exact ⟨by dsimp [E]; linarith, by dsimp [E]; linarith⟩
  have hsin {t : ℝ} (ht : t ∈ Icc 0 π) : 0 ≤ sin (t / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  refine ⟨hE, ?_, ?_⟩
  · rw [abs_of_nonneg (hsin hE),
      show E / 2 = arcsin (h / (2 * b)) by dsimp [E]; ring,
      sin_arcsin (by linarith) hfrac', mul_div_cancel₀ _ hd.ne']
  · intro t ht he
    rw [abs_of_nonneg (hsin ht)] at he
    have he' : sin (t / 2) = h / (2 * b) := (eq_div_iff hd.ne').2 (by linarith [mul_comm (2 * b)])
    have ht' := arcsin_sin (x := t / 2) (by linarith [ht.1, pi_pos]) (by linarith [ht.2])
    rw [he'] at ht'
    change t = 2 * arcsin (h / (2 * b))
    linarith only [ht']

/-- The reflected spacing branches have equal gap and opposite output
indexing. Their separation is the ideal geometric backlash. -/
theorem sine_spacing_backlash {b h nf m γ : ℝ} (hb : 0 < b) (hnf : nf ≠ 0)
    (hh : h ∈ Icc 0 (2 * b)) :
    let e := 2 * arcsin (h / (2 * b)) / nf
    let nominal := -(m / nf) * γ
    2 * b * |sin (nf * e / 2)| = h ∧ 2 * b * |sin (nf * (-e) / 2)| = h ∧
      (nominal + e) - (nominal - e) = 2 * e := by
  obtain ⟨_, he, _⟩ := sine_spacing_inverse hb hh
  let e := 2 * arcsin (h / (2 * b)) / nf
  have hc : nf * e = 2 * arcsin (h / (2 * b)) := by dsimp [e]; field_simp [hnf]
  change 2 * b * |sin (nf * e / 2)| = h ∧ 2 * b * |sin (nf * (-e) / 2)| = h ∧ _
  refine ⟨by rw [hc]; exact he, ?_, by ring⟩
  rw [mul_neg, neg_div, sin_neg, abs_neg, hc]
  exact he

end AxialHandoff
