import AxialHandoff.Conjugacy
import AxialHandoff.Registration
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.Compact

/-! Conjugacy handoff §§4 and 6. Global spacing from an attained
envelope, interior radial coverage, and the pressure-angle band. -/

noncomputable section

namespace AxialHandoff

open Set

/-- The separation demanded by a phase at a fixed transmission error. -/
def spacingDemand (G relief : ℝ → ℝ) (E ψ : ℝ) :=
  G (ψ - E) - G ψ - relief ψ

/-- The finite-spacing maximum is attained for continuous periodic
envelope and relief, with a single shared period. -/
theorem spacing_max_exists {G relief : ℝ → ℝ} {period : ℝ}
    (hp : 0 < period) (hG : Continuous G) (hR : Continuous relief)
    (hGp : Function.Periodic G period) (hRp : Function.Periodic relief period) (E : ℝ) :
    ∃ h, IsGreatest (range (spacingDemand G relief E)) h := by
  have hc : Continuous (spacingDemand G relief E) :=
    ((hG.comp (continuous_id.sub continuous_const)).sub hG).sub hR
  have hperiod : Function.Periodic (spacingDemand G relief E) period := by
    intro x
    unfold spacingDemand
    rw [show x + period - E = x - E + period by ring, hGp (x - E), hGp x, hRp x]
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) hc.continuousOn
  refine ⟨spacingDemand G relief E x, mem_range_self x, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hs, he⟩ := hperiod.exists_mem_Ico₀ hp t
  rw [he]
  exact hmax ⟨hs.1, hs.2.le⟩

/-- The spacing maximum is both sufficient and necessary for global graph
clearance. At the minimum separation some phase pair touches. -/
theorem finite_spacing_envelope {W F G relief : ℝ → ℝ} {E hmin : ℝ}
    (hG : ∀ t, IsGreatest (range (fun u => W u + F (t - u))) (G t))
    (hH : IsGreatest (range (spacingDemand G relief E)) hmin) :
    (∀ h : ℝ, (∀ ψ u : ℝ, 0 ≤ G ψ + relief ψ + h - W u - F (ψ - E - u)) ↔ hmin ≤ h) ∧
      ∃ ψ u : ℝ, G ψ + relief ψ + hmin - W u - F (ψ - E - u) = 0 := by
  obtain ⟨ψ₀, hψ⟩ := hH.1
  obtain ⟨u₀, hu⟩ := (hG (ψ₀ - E)).1
  refine ⟨fun h => ⟨?_, ?_⟩, ψ₀, u₀, ?_⟩
  · intro hgap
    have he := hgap ψ₀ u₀
    unfold spacingDemand at hψ
    linarith only [he, hψ, hu]
  · intro hh ψ u
    have hge := hH.2 (mem_range_self ψ)
    have hbound := (hG (ψ - E)).2 (mem_range_self u)
    dsimp only [spacingDemand] at hge
    linarith only [hh, hge, hbound]
  · unfold spacingDemand at hψ
    linarith only [hψ, hu]

/-- At smooth exposed phases the spacing maximum and the base envelope
force the wave, tooth, and relieved rigid flank to have a common slope. -/
theorem finite_spacing_contact_slopes {W F G relief : ℝ → ℝ} {E ψ u ws fs gs cs : ℝ}
    (hG : ∀ t, IsGreatest (range (fun x => W x + F (t - x))) (G t))
    (hgen : W u + F (ψ - E - u) = G (ψ - E))
    (hmax : IsLocalMax (spacingDemand G relief E) ψ)
    (hw : HasDerivAt W ws u) (hf : HasDerivAt F fs (ψ - E - u))
    (hg : HasDerivAt G gs (ψ - E))
    (hc : HasDerivAt (fun t => G t + relief t) cs ψ) :
    ws = cs ∧ fs = cs := by
  have hun : IsLocalMax (fun x => W x + F ((ψ - E) - x)) u := by
    apply Filter.Eventually.of_forall
    intro x
    change W x + F (ψ - E - x) ≤ W u + F (ψ - E - u)
    rw [hgen]
    exact (hG (ψ - E)).2 (mem_range_self x)
  have hwf := envelope_maximum_slopes hun hw hf
  have hfixed : IsLocalMax (fun t => W u + F (t - u) - G t) (ψ - E) := by
    apply Filter.Eventually.of_forall
    intro t
    change W u + F (t - u) - G t ≤ W u + F (ψ - E - u) - G (ψ - E)
    rw [hgen, sub_self]
    exact sub_nonpos.mpr ((hG t).2 (mem_range_self u))
  have hf' := hf.comp (ψ - E) ((hasDerivAt_id (ψ - E)).sub_const u)
  have hfg := hfixed.hasDerivAt_eq_zero ((hf'.const_add (W u)).sub hg)
  have hg' := hg.comp ψ ((hasDerivAt_id ψ).sub_const E)
  have hd := hg'.sub hc
  have he : (fun t => G (t - E) - (G t + relief t)) = spacingDemand G relief E := by
    funext t
    unfold spacingDemand
    ring
  change HasDerivAt (fun t => G (t - E) - (G t + relief t)) _ ψ at hd
  rw [he] at hd
  have hgc := hmax.hasDerivAt_eq_zero hd
  simp only [mul_one] at hfg hgc
  exact ⟨by linarith only [hwf, hfg, hgc], by linarith only [hfg, hgc]⟩

/-- The actual phase equations give the input registration path at
any fixed exposed phase pair, including integer tooth and lobe copies. -/
theorem offset_contact_registration {nf m θ γ ψ u dw df turn : ℝ} (tooth lobe : ℤ)
    (hm : m ≠ 0) (hnc : nf + m ≠ 0)
    (hψ : ψ = (nf + m) * θ - (dw + df) - turn * (tooth : ℝ))
    (hu : u = m * (θ - γ) - dw - turn * (lobe : ℝ)) :
    γ = (dw + df) / (nf + m) - dw / m + ψ / (nf + m) - u / m +
      turn * ((tooth : ℝ) / (nf + m) - (lobe : ℝ) / m) := by
  rw [hψ, hu]
  field_simp [hnc, hm]
  ring

/-- A continuous radial sweep wider than the requested number of
registration pitches supplies that many distinct interior radii. Both
directions of the sweep are allowed. -/
theorem spacing_radial_coverage {Γ : ℝ → ℝ} {inner outer origin pitch : ℝ} (groups : ℕ)
    (hr : inner ≤ outer) (hc : ContinuousOn Γ (Icc inner outer)) (hp : 0 < pitch)
    (hw : (groups : ℝ) * pitch < |Γ outer - Γ inner|) :
    ∃ first : ℤ, ∃ radius : Fin groups → ℝ,
      (∀ i, radius i ∈ Ioo inner outer ∧
        Γ (radius i) = origin + ((first + (i.val : ℤ) : ℤ) : ℝ) * pitch) ∧
      Function.Injective radius := by
  let lo := min (Γ inner) (Γ outer)
  let hi := max (Γ inner) (Γ outer)
  have hspan : hi - lo = |Γ outer - Γ inner| := by
    dsimp [hi, lo]
    rcases le_total (Γ inner) (Γ outer) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  obtain ⟨first, hfirst⟩ := strict_registration_overlap origin lo hi pitch groups hp (hspan ▸ hw)
  have hinter : Ioo lo hi ⊆ Γ '' Ioo inner outer := by
    intro t ht
    have image : t ∈ Γ '' Icc inner outer := by
      rcases le_total (Γ inner) (Γ outer) with h | h
      · apply intermediate_value_Icc hr hc
        simpa [lo, hi, min_eq_left h, max_eq_right h] using Ioo_subset_Icc_self ht
      · apply intermediate_value_Icc' hr hc
        simpa [lo, hi, min_eq_right h, max_eq_left h] using Ioo_subset_Icc_self ht
    obtain ⟨r, hr', he⟩ := image
    refine ⟨r, ⟨lt_of_le_of_ne hr'.1 ?_, lt_of_le_of_ne hr'.2 ?_⟩, he⟩
    · intro heq
      rw [← he, ← heq] at ht
      rcases le_total (Γ inner) (Γ outer) with h | h
      · exact (not_lt_of_ge (min_eq_left h).ge) ht.1
      · exact (not_lt_of_ge (max_eq_left h).le) ht.2
    · intro heq
      rw [← he, heq] at ht
      rcases le_total (Γ inner) (Γ outer) with h | h
      · exact (not_lt_of_ge (max_eq_right h).le) ht.2
      · exact (not_lt_of_ge (min_eq_right h).ge) ht.1
  have hex (i : Fin groups) :
      ∃ r, r ∈ Ioo inner outer ∧ Γ r = origin + ((first + (i.val : ℤ) : ℤ) : ℝ) * pitch :=
    hinter (hfirst i)
  choose radius hrad using hex
  refine ⟨first, radius, hrad, ?_⟩
  intro i j hij
  have he := (hrad i).2.symm.trans ((congrArg Γ hij).trans (hrad j).2)
  push_cast at he
  have hval : (i.val : ℝ) = j.val := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [he]
  exact Fin.ext (by exact_mod_cast hval)

/-- With the pitch normalized to one, a shifted open band of
nonintegral width contains either `floor width` or one more group.
The fraction of shifts with the larger count is the fractional width. -/
theorem registration_count_between_endpoints {width start : ℝ} (hw : 0 < width)
    (hfrac : (⌊width⌋ : ℝ) < width) (hs : start ∈ Ioo 0 1)
    (hboundary : start ≠ 1 - Int.fract width) (index : ℤ) :
    let n := ⌊width⌋
    let part := Int.fract width
    0 ≤ n ∧
      ((start < (index : ℝ) ∧ (index : ℝ) < start + width) ↔
        0 < index ∧ index ≤ if start < 1 - part then n else n + 1) ∧
      (n : ℝ) * (1 - part) + ((n + 1 : ℤ) : ℝ) * part = width := by
  let n := ⌊width⌋
  let part := Int.fract width
  have hpart : 0 < part := by
    change 0 < Int.fract width
    rw [← Int.self_sub_floor]
    exact sub_pos.mpr hfrac
  have hpart' : part < 1 := Int.fract_lt_one width
  have start_pos : 0 < start := hs.1
  have start_lt : start < 1 := hs.2
  have hfirst : start < (index : ℝ) ↔ 0 < index := by
    constructor
    · intro h
      exact_mod_cast start_pos.trans h
    · intro h
      have h₁ : (1 : ℤ) ≤ index := by omega
      exact start_lt.trans_le (by exact_mod_cast h₁)
  change 0 ≤ n ∧
    ((start < (index : ℝ) ∧ (index : ℝ) < start + width) ↔
      0 < index ∧ index ≤ if start < 1 - part then n else n + 1) ∧ _
  refine ⟨Int.floor_nonneg.mpr hw.le, ?_, ?_⟩
  · rw [hfirst]
    have bound (k : ℤ) (hk : (k : ℝ) < start + width)
        (hk' : start + width < (k : ℝ) + 1) :
        ((index : ℝ) < start + width ↔ index ≤ k) := by
      constructor
      · intro h
        have hc : (index : ℝ) < (k : ℝ) + 1 := h.trans hk'
        have hz : index < k + 1 := by exact_mod_cast hc
        omega
      · intro h
        exact (show (index : ℝ) ≤ (k : ℝ) by exact_mod_cast h).trans_lt hk
    have he : width = (n : ℝ) + part := (Int.floor_add_fract width).symm
    by_cases hs' : start < 1 - part
    · rw [if_pos hs', bound n] <;> linarith only [he, hs', start_pos, hpart]
    · have hs'' : 1 - part < start := lt_of_le_of_ne (le_of_not_gt hs') hboundary.symm
      rw [if_neg hs', bound (n + 1)] <;> push_cast <;>
        linarith only [he, hs'', start_lt, hpart']
  · push_cast
    calc
      _ = (n : ℝ) + part := by ring
      _ = _ := Int.floor_add_fract width

/-- In the constant-height design, the transverse tangent of the
pressure angle fits throughout the face precisely when the radius
ratio fits within the specified tangent ratio. -/
theorem phase_only_pressure_band {inner outer nc lo hi : ℝ}
    (hi₀ : 0 < inner) (hio : inner ≤ outer) (hn : 0 < nc)
    (hl : 0 < lo) (hh : 0 < hi) :
    (∃ s > 0, ∀ r ∈ Icc inner outer, lo ≤ r / (nc * s) ∧ r / (nc * s) ≤ hi) ↔
      outer / inner ≤ hi / lo := by
  constructor
  · rintro ⟨s, hs, hb⟩
    have hl' := (le_div_iff₀ (mul_pos hn hs)).1 (hb inner (left_mem_Icc.2 hio)).1
    have hh' := (div_le_iff₀ (mul_pos hn hs)).1 (hb outer (right_mem_Icc.2 hio)).2
    apply (div_le_div_iff₀ hi₀ hl).2
    have ha := mul_le_mul_of_nonneg_right hh' hl.le
    have hb' := mul_le_mul_of_nonneg_right hl' hh.le
    linarith only [ha, hb']
  · intro h
    have hcross := (div_le_div_iff₀ hi₀ hl).1 h
    let s := outer / (nc * hi)
    have ho := hi₀.trans_le hio
    have hs : 0 < s := div_pos ho (mul_pos hn hh)
    have he : nc * s * hi = outer := by dsimp [s]; field_simp
    refine ⟨s, hs, fun r hr => ⟨?_, ?_⟩⟩
    · apply (le_div_iff₀ (mul_pos hn hs)).2
      have hbound : lo * (nc * s) ≤ inner := by
        apply le_of_mul_le_mul_right _ hh
        calc
          _ = outer * lo := by rw [show lo * (nc * s) * hi = (nc * s * hi) * lo by ring, he]
          _ ≤ hi * inner := hcross
          _ = _ := mul_comm _ _
      exact hbound.trans hr.1
    · apply (div_le_iff₀ (mul_pos hn hs)).2
      rw [mul_comm hi, he]
      exact hr.2

/-- The phase-only graph gap in the ring-fixed frame, with the
shared radial datum cancelled. -/
def ringFrameGap (W F C : ℝ → ℝ) (nf m θ γ β dw df h : ℝ) : ℝ :=
  let ψ := (nf + m) * θ - (dw + df)
  let u := m * (θ - γ) - dw
  let v := nf * (θ - β) - df
  C ψ + h - W u - F v

/-- With the computed constant separation and strict face overlap, the
indexed assembly clears everywhere and touches at an interior radius
for every input angle. The result permits either sign of tooth difference. -/
theorem phase_only_spacing_assembly
    {W F G relief waveShift flexShift : ℝ → ℝ} {nf m : ℤ} {period E h inner outer : ℝ}
    (hnf : nf ≠ 0) (hm : m ≠ 0) (hnc : nf + m ≠ 0) (hp : 0 < period)
    (hr : inner ≤ outer)
    (hw : ContinuousOn waveShift (Icc inner outer)) (hf : ContinuousOn flexShift (Icc inner outer))
    (hW : Function.Periodic W period) (hF : Function.Periodic F period)
    (hG : Function.Periodic G period) (hR : Function.Periodic relief period)
    (henvelope : ∀ t, IsGreatest (range (fun u => W u + F (t - u))) (G t))
    (hmaximum : IsGreatest (range (spacingDemand G relief E)) h)
    (hoverlap :
      |period * (Int.gcd m (nf + m) : ℝ) / (((nf : ℝ) + (m : ℝ)) * (m : ℝ))| <
      |((waveShift outer + flexShift outer) / ((nf : ℝ) + (m : ℝ)) - waveShift outer / (m : ℝ)) -
        ((waveShift inner + flexShift inner) / ((nf : ℝ) + (m : ℝ)) - waveShift inner / (m : ℝ))|) :
    let β := fun γ : ℝ => -((m : ℝ) / (nf : ℝ)) * γ + E / (nf : ℝ)
    let gap := fun r θ γ : ℝ => ringFrameGap W F (fun ψ => G ψ + relief ψ)
      (nf : ℝ) (m : ℝ) θ γ (β γ) (waveShift r) (flexShift r) h
    (∀ r θ γ : ℝ, 0 ≤ gap r θ γ) ∧
      ∀ γ : ℝ, ∃ r ∈ Ioo inner outer, ∃ θ, gap r θ γ = 0 := by
  let β := fun γ : ℝ => -((m : ℝ) / (nf : ℝ)) * γ + E / (nf : ℝ)
  let Γ := fun r => (waveShift r + flexShift r) / ((nf : ℝ) + (m : ℝ)) - waveShift r / (m : ℝ)
  let p := period * (Int.gcd m (nf + m) : ℝ) / (((nf : ℝ) + (m : ℝ)) * (m : ℝ))
  have hn : (nf : ℝ) ≠ 0 := by exact_mod_cast hnf
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hc : (nf : ℝ) + (m : ℝ) ≠ 0 := by exact_mod_cast hnc
  have hgcd : 0 < (Int.gcd m (nf + m) : ℝ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (nf + m) hm
  have hp' : p ≠ 0 := div_ne_zero (mul_ne_zero hp.ne' hgcd.ne') (mul_ne_zero hc hm')
  have hcont : ContinuousOn Γ (Icc inner outer) :=
    ((hw.add hf).div_const _).sub (hw.div_const _)
  obtain ⟨hclear, ψ, u, htouch⟩ := finite_spacing_envelope henvelope hmaximum
  have defect (γ : ℝ) : (nf : ℝ) * β γ + (m : ℝ) * γ = E := by
    dsimp [β]
    field_simp [hn]
    ring
  have gap_form (r θ γ : ℝ) :
      let x := ((nf : ℝ) + (m : ℝ)) * θ - (waveShift r + flexShift r)
      let y := (m : ℝ) * (θ - γ) - waveShift r
      ringFrameGap W F (fun ψ => G ψ + relief ψ)
          (nf : ℝ) (m : ℝ) θ γ (β γ) (waveShift r) (flexShift r) h =
        G x + relief x + h - W y - F (x - E - y) := by
    have he := shifted_phase_sum (nf : ℝ) (m : ℝ) θ γ (β γ) (waveShift r) (flexShift r)
    rw [defect γ] at he
    dsimp [ringFrameGap]
    congr 1
    congr 1
    linarith only [he]
  constructor
  · intro r θ γ
    change 0 ≤ ringFrameGap W F (fun ψ => G ψ + relief ψ)
      (nf : ℝ) (m : ℝ) θ γ (β γ) (waveShift r) (flexShift r) h
    rw [gap_form]
    exact (hclear h).2 le_rfl _ _
  · intro γ
    let origin := γ - ψ / ((nf : ℝ) + (m : ℝ)) + u / (m : ℝ)
    obtain ⟨j, radii, hl, _⟩ := spacing_radial_coverage (Γ := Γ) (origin := origin) 1 hr hcont
      (abs_pos.mpr hp') (by simpa only [Nat.cast_one, one_mul] using (show |p| < |Γ outer - Γ inner| from hoverlap))
    let r := radii 0
    have hreg : Γ r = origin + (j : ℝ) * |p| := by simpa [r] using (hl 0).2
    have hshift : ∃ k : ℤ, -(j : ℝ) * |p| = (k : ℝ) * p := by
      rcases lt_or_gt_of_ne hp' with hneg | hpos
      · exact ⟨j, by rw [abs_of_neg hneg]; ring⟩
      · exact ⟨-j, by rw [abs_of_pos hpos, Int.cast_neg]⟩
    have hcopies := (registration_offsets (nf + m) m period _ hnc hm).2
      (by simpa only [Int.cast_add] using hshift)
    obtain ⟨tooth, lobe, hcopy⟩ := hcopies
    have hpath : γ = Γ r + ψ / ((nf : ℝ) + (m : ℝ)) - u / (m : ℝ) +
        period * ((tooth : ℝ) / ((nf : ℝ) + (m : ℝ)) - (lobe : ℝ) / (m : ℝ)) := by
      have hcopy' : -(j : ℝ) * |p| = period *
          ((tooth : ℝ) / ((nf : ℝ) + (m : ℝ)) - (lobe : ℝ) / (m : ℝ)) := by
        simpa only [Int.cast_add] using hcopy
      rw [hreg, ← hcopy']
      dsimp [origin]
      ring
    let θ := (ψ + (waveShift r + flexShift r) + period * (tooth : ℝ)) / ((nf : ℝ) + (m : ℝ))
    have hx : ((nf : ℝ) + (m : ℝ)) * θ - (waveShift r + flexShift r) =
        ψ + (tooth : ℝ) * period := by
      dsimp [θ]
      field_simp [hc]
      ring
    have hy : (m : ℝ) * (θ - γ) - waveShift r = u + (lobe : ℝ) * period := by
      dsimp [Γ] at hpath
      dsimp [θ]
      rw [hpath]
      field_simp [hc, hm']
      ring
    refine ⟨r, (hl 0).1, θ, ?_⟩
    change ringFrameGap W F (fun ψ => G ψ + relief ψ)
      (nf : ℝ) (m : ℝ) θ γ (β γ) (waveShift r) (flexShift r) h = 0
    rw [gap_form, hx, hy, hG.int_mul tooth ψ, hR.int_mul tooth ψ, hW.int_mul lobe u,
      show ψ + (tooth : ℝ) * period - E - (u + (lobe : ℝ) * period) =
        (ψ - E - u) + ((tooth - lobe : ℤ) : ℝ) * period by push_cast; ring,
      hF.int_mul (tooth - lobe) (ψ - E - u)]
    exact htouch

end AxialHandoff
