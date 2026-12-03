import AxialHandoff.Flank
import AxialHandoff.Spiral

/-! Graph clearance after angular relief, crowning, and truncation. -/

noncomputable section

namespace AxialHandoff

/-- The wave's downward displacement from its crest is nonnegative over a period. -/
theorem Flank.waveCost_nonnegative {f : Flank} (h : f.Valid) {lam u : ℝ}
    (hl : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ f.tip) :
    0 ≤ waveCost f.extended f.tip lam u := by
  have hp := h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)
  have hmono := f.extended_monotone h
  have hzero := f.extended_zero h
  have hb : 0 < 1 - lam := sub_pos.mpr hrest
  unfold waveCost
  split_ifs with hfront
  · apply mul_nonneg hl.le
    rw [← hzero]
    exact hmono Set.self_mem_Ici (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hl.le))
      (div_nonneg (abs_nonneg _) hl.le)
  · have hx : 0 ≤ (f.tip - |u|) / (1 - lam) := div_nonneg (sub_nonneg.mpr hu) hb.le
    have hxp : (f.tip - |u|) / (1 - lam) ≤ f.tip := by
      apply (div_le_iff₀ hb).2
      linarith only [lt_of_not_ge hfront]
    have hz : 0 ≤ f.extended f.tip := by
      rw [← hzero]
      exact hmono Set.self_mem_Ici (Set.mem_Ici.mpr hp.le) hp.le
    have he := hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hp.le) hxp
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left he hb.le).trans
      (mul_le_of_le_one_left hz (by linarith)))

/-- A fixed ring following the crest graph clears the flexspline at
every wave phase and attains its specified gap at the crest. -/
theorem Flank.ground_ring_gap {f : Flank} (h : f.Valid) {lam u scale crest clearance : ℝ}
    (hl : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ f.tip) (hs : 0 ≤ scale) :
    let gap := fun x => crest + clearance -
      (crest - scale * waveCost f.extended f.tip lam x)
    clearance ≤ gap u ∧ gap 0 = clearance := by
  have ht := h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)
  have hnonneg := mul_nonneg hs (f.waveCost_nonnegative h hl hrest hu)
  have hzero : waveCost f.extended f.tip lam 0 = 0 := by
    unfold waveCost
    rw [abs_zero, if_pos (mul_nonneg hl.le ht.le), zero_div, f.extended_zero h, mul_zero]
  exact ⟨by dsimp; linarith, by simp [hzero]⟩

/-- Gap in the shaped pair. The rigid cut caps the rigid cost after angular relief.
The valley cut caps the flexspline cost, adding material in its valley. -/
def shapedGap (f : Flank) (lam u v scale relief crown clearance tipDepth valleyDepth : ℝ) : ℝ :=
  scale * (waveCost f.extended f.tip lam u + min valleyDepth (flexCost f.extended lam v) -
    min tipDepth (f.extended (|wrapSum f.tip (u + v)|) - relief)) + crown + clearance

/-- When the valley fills, the separation of the two cut depths supplies a gap
bound even at the wave crest. Elsewhere the compact envelope supplies it. -/
theorem Flank.shaped_gap_bound {f : Flank} (h : f.Valid)
    {lam u v scale relief crown clearance tipDepth valleyDepth margin : ℝ}
    (hl : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ f.tip) (hv : |v| ≤ f.tip)
    (hs : 0 ≤ scale) (hr : 0 ≤ relief)
    (hc : margin ≤ scale * (valleyDepth - tipDepth)) :
    (if flexCost f.extended lam v ≤ valleyDepth then 0 else margin) + crown + clearance ≤
      shapedGap f lam u v scale relief crown clearance tipDepth valleyDepth := by
  unfold shapedGap
  by_cases hclip : flexCost f.extended lam v ≤ valleyDepth
  · rw [if_pos hclip, min_eq_right hclip]
    have hrigid := min_le_right tipDepth (f.extended (|wrapSum f.tip (u + v)|) - relief)
    have hbase := f.compact_gap h hl hrest hu hv
    have hdiff : 0 ≤ waveCost f.extended f.tip lam u + flexCost f.extended lam v -
        min tipDepth (f.extended (|wrapSum f.tip (u + v)|) - relief) := by
      linarith only [hrigid, hbase, hr]
    have h := mul_nonneg hs hdiff
    linarith only [h]
  · rw [if_neg hclip, min_eq_left (le_of_not_ge hclip)]
    have hrigid := min_le_left tipDepth (f.extended (|wrapSum f.tip (u + v)|) - relief)
    have hw := f.waveCost_nonnegative h hl hrest hu
    have hdiff : valleyDepth - tipDepth ≤ waveCost f.extended f.tip lam u + valleyDepth -
        min tipDepth (f.extended (|wrapSum f.tip (u + v)|) - relief) := by
      linarith only [hrigid, hw]
    have h := mul_le_mul_of_nonneg_left hdiff hs
    linarith only [h, hc]

theorem Flank.shaped_gap_nonnegative {f : Flank} (h : f.Valid)
    {lam u v scale relief crown clearance tipDepth valleyDepth : ℝ}
    (hl : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ f.tip) (hv : |v| ≤ f.tip)
    (hs : 0 ≤ scale) (hr : 0 ≤ relief) (hc : 0 ≤ crown) (hg : 0 ≤ clearance)
    (hd : tipDepth ≤ valleyDepth) :
    0 ≤ shapedGap f lam u v scale relief crown clearance tipDepth valleyDepth := by
  have hgap := f.shaped_gap_bound h hl hrest hu hv hs hr (crown := crown)
    (clearance := clearance) (tipDepth := tipDepth) (valleyDepth := valleyDepth)
    (mul_nonneg hs (sub_nonneg.mpr hd))
  exact (add_nonneg hc hg).trans (by simpa using hgap)

/-- Scaling profiles by radius preserves the specified minimum valley clearance
across the annulus, when the depth difference is set at the inner radius. -/
theorem radial_truncation_margin {r inner ref tipDepth valleyDepth margin : ℝ}
    (hi : 0 < inner) (hf : 0 < ref) (hr : inner ≤ r) (hm : 0 ≤ margin)
    (hd : tipDepth + margin * ref / inner ≤ valleyDepth) :
    margin ≤ r / ref * (valleyDepth - tipDepth) := by
  have h₁ : margin * ref / inner ≤ valleyDepth - tipDepth := by linarith
  have h₂ : 0 ≤ valleyDepth - tipDepth := (div_nonneg (mul_nonneg hm hf.le) hi.le).trans h₁
  calc
    margin = inner / ref * (margin * ref / inner) := by field_simp
    _ ≤ inner / ref * (valleyDepth - tipDepth) :=
      mul_le_mul_of_nonneg_left h₁ (div_nonneg hi.le hf.le)
    _ ≤ r / ref * (valleyDepth - tipDepth) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr hf.le) h₂

/-- The axial clearance is attained at a retained uncut shoulder with zero
angular relief and zero crown. -/
theorem retained_shoulder_gap {f : Flank}
    {lam ψ scale k shoulder tipDepth valleyDepth clearance : ℝ}
    (hl : 0 < lam) (hrest : lam < 1) (hψ : |ψ| ≤ f.tip)
    (hangle : Real.cos ψ = Real.cos shoulder)
    (htip : f.extended |ψ| ≤ tipDepth)
    (hvalley : flexCost f.extended lam ((1 - lam) * ψ) ≤ valleyDepth) :
    shapedGap f lam (lam * ψ) ((1 - lam) * ψ) scale
      (spiralRelief k shoulder ψ) 0 clearance tipDepth valleyDepth = clearance := by
  obtain ⟨_, _, he⟩ := compact_envelope_attained f.extended f.tip lam ψ hl hrest hψ
  have hs : lam * ψ + (1 - lam) * ψ = ψ := by ring
  simp only [hs, wrapSum_of_abs_le hψ] at he
  unfold shapedGap
  rw [hs, wrapSum_of_abs_le hψ, min_eq_right hvalley]
  simp only [spiralRelief, hangle, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero, min_eq_right htip, ← he, sub_self, zero_add]

end AxialHandoff
