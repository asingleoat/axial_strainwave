import AxialHandoff.Envelope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Piecewise

/-! The common quadratic entry, working flank, quadratic exit and tangent extension. -/

namespace AxialHandoff

open Filter Set
open scoped Topology

noncomputable section

def tangentQuadratic (value slope curvature dx : ℝ) : ℝ :=
  value + dx * (slope + dx * curvature / 2)

theorem hasDerivAt_tangentQuadratic (value slope curvature origin x : ℝ) :
    HasDerivAt (fun t => tangentQuadratic value slope curvature (t - origin))
      (slope + (x - origin) * curvature) x := by
  have h := (hasDerivAt_id x).sub_const origin
  have hq := ((h.mul_const curvature).div_const 2).const_add slope
  unfold tangentQuadratic
  have he : 1 * (slope + (x - origin) * curvature / 2) +
      (x - origin) * (1 * curvature / 2) = slope + (x - origin) * curvature := by ring
  exact ((h.mul hq).const_add value).congr_deriv he

structure Flank where
  left : ℝ
  right : ℝ
  tip : ℝ
  entryCurvature : ℝ
  middle : ℝ → ℝ
  middleSlope : ℝ → ℝ
  middleCurvature : ℝ → ℝ
  exitCurvature : ℝ

namespace Flank

variable (f : Flank)

def entry (x : ℝ) : ℝ := tangentQuadratic 0 0 f.entryCurvature x

def exit (x : ℝ) : ℝ :=
  tangentQuadratic (f.middle f.right) (f.middleSlope f.right) f.exitCurvature (x - f.right)

private def splice (c : ℝ) (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ c then p x else q x

def cost : ℝ → ℝ := splice f.right (splice f.left f.entry f.middle) f.exit

def slope : ℝ → ℝ :=
  splice f.right (splice f.left (fun x => x * f.entryCurvature) f.middleSlope)
    (fun x => f.middleSlope f.right + (x - f.right) * f.exitCurvature)

/-- The sampled curvature uses the earlier piece at each join. -/
def second : ℝ → ℝ :=
  splice f.right (splice f.left (fun _ => f.entryCurvature) f.middleCurvature)
    (fun _ => f.exitCurvature)

def extended : ℝ → ℝ :=
  splice f.tip f.cost (fun x => f.cost f.tip + (x - f.tip) * f.slope f.tip)

def extendedSlope : ℝ → ℝ := splice f.tip f.slope (fun _ => f.slope f.tip)

theorem extended_eq_cost {x : ℝ} (hx : x ≤ f.tip) : f.extended x = f.cost x :=
  if_pos hx

theorem cost_middle {x : ℝ} (hl : f.left < x) (hr : x ≤ f.right) :
    f.cost x = f.middle x := by
  simp [cost, splice, hl.not_ge, hr]

theorem slope_middle {x : ℝ} (hl : f.left < x) (hr : x ≤ f.right) :
    f.slope x = f.middleSlope x := by
  simp [slope, splice, hl.not_ge, hr]

theorem cost_exit {x : ℝ} (hr : f.right < x) : f.cost x = f.exit x := by
  simp [cost, splice, hr.not_ge]

theorem slope_exit {x : ℝ} (hr : f.right < x) :
    f.slope x = f.middleSlope f.right + (x - f.right) * f.exitCurvature := by
  simp [slope, splice, hr.not_ge]

theorem second_middle {x : ℝ} (hl : f.left < x) (hr : x ≤ f.right) :
    f.second x = f.middleCurvature x := by
  simp [second, splice, hl.not_ge, hr]

theorem second_exit {x : ℝ} (hr : f.right < x) : f.second x = f.exitCurvature := by
  simp [second, splice, hr.not_ge]

structure Valid : Prop where
  left_pos : 0 < f.left
  left_lt_right : f.left < f.right
  right_lt_tip : f.right < f.tip
  entry_pos : 0 < f.entryCurvature
  exit_pos : 0 < f.exitCurvature
  value_join : f.middle f.left = f.entry f.left
  slope_join : f.middleSlope f.left = f.left * f.entryCurvature
  middle_deriv : ∀ x ∈ Icc f.left f.right, HasDerivAt f.middle (f.middleSlope x) x
  middle_slope_deriv : ∀ x ∈ Icc f.left f.right,
    HasDerivAt f.middleSlope (f.middleCurvature x) x
  middle_curvature_pos : ∀ x ∈ Icc f.left f.right, 0 < f.middleCurvature x

theorem hasDerivAt_slope_middle (h : f.Valid) {x : ℝ} (hl : f.left < x) (hr : x < f.right) :
    HasDerivAt f.slope (f.middleCurvature x) x := by
  apply (h.middle_slope_deriv x ⟨hl.le, hr.le⟩).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hl, gt_mem_nhds hr] with y hy hyt
  exact f.slope_middle hy hyt.le

theorem hasDerivAt_slope_entry (h : f.Valid) {x : ℝ} (hx : x < f.left) :
    HasDerivAt f.slope f.entryCurvature x := by
  apply ((hasDerivAt_id x).mul_const f.entryCurvature).congr_deriv (one_mul _)
    |>.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy
  simp [slope, splice, hy.le, hy.le.trans h.left_lt_right.le]

theorem hasDerivAt_slope_exit {x : ℝ} (hx : f.right < x) :
    HasDerivAt f.slope f.exitCurvature x := by
  have hd := (((hasDerivAt_id x).sub_const f.right).mul_const f.exitCurvature).const_add
    (f.middleSlope f.right)
  apply (hd.congr_deriv (one_mul _)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact f.slope_exit hy

theorem hasDerivAt_slope (h : f.Valid) {x : ℝ} (hl : x ≠ f.left) (hr : x ≠ f.right) :
    HasDerivAt f.slope (f.second x) x := by
  rcases lt_or_gt_of_ne hl with hx | hx
  · simpa [second, splice, hx.le, hx.le.trans h.left_lt_right.le] using
      f.hasDerivAt_slope_entry h hx
  rcases lt_or_gt_of_ne hr with hy | hy
  · simpa [second, splice, hx.not_ge, hy.le] using f.hasDerivAt_slope_middle h hx hy
  · simpa [second, splice, hy.not_ge] using f.hasDerivAt_slope_exit hy

private theorem deriv_splice {c x a b : ℝ} {p q : ℝ → ℝ}
    (hp : x ≤ c → HasDerivAt p a x) (hq : c ≤ x → HasDerivAt q b x)
    (hjoin : x = c → p x = q x ∧ a = b) :
    HasDerivAt (splice c p q) (if x ≤ c then a else b) x := by
  rcases lt_trichotomy x c with h | rfl | h
  · rw [if_pos h.le]
    apply (hp h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    exact if_pos hy.le
  · obtain ⟨hv, hd⟩ := hjoin rfl
    rw [if_pos le_rfl]
    have hl : HasDerivWithinAt (splice x p q) a (Iic x) x :=
      (hp le_rfl).hasDerivWithinAt.congr_of_mem (fun y hy => if_pos hy) self_mem_Iic
    have hr : HasDerivWithinAt (splice x p q) a (Ici x) x := by
      rw [hd]
      apply (hq le_rfl).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy
      · simpa [splice] using hv
      · exact if_neg hy.not_ge
    have h := hl.union hr
    rw [Iic_union_Ici] at h
    exact h.hasDerivAt univ_mem
  · rw [if_neg h.not_ge]
    apply (hq h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    exact if_neg hy.not_ge

theorem hasDerivAt_cost (h : f.Valid) (x : ℝ) : HasDerivAt f.cost (f.slope x) x := by
  unfold cost slope
  apply deriv_splice
  · intro hx
    apply deriv_splice
    · intro _
      have he : (fun t => tangentQuadratic 0 0 f.entryCurvature (t - 0)) = f.entry := by
        funext t
        rw [sub_zero]
        rfl
      rw [← he]
      simpa only [sub_zero, zero_add] using hasDerivAt_tangentQuadratic 0 0 f.entryCurvature 0 x
    · intro hl
      exact h.middle_deriv x ⟨hl, hx⟩
    · rintro rfl
      exact ⟨h.value_join.symm, h.slope_join.symm⟩
  · intro _
    exact hasDerivAt_tangentQuadratic _ _ _ _ _
  · rintro rfl
    simp [splice, h.left_lt_right.not_ge, exit, tangentQuadratic]

theorem hasDerivAt_extended (h : f.Valid) (x : ℝ) :
    HasDerivAt f.extended (f.extendedSlope x) x := by
  unfold extended extendedSlope splice
  apply deriv_splice
  · intro _
    exact f.hasDerivAt_cost h x
  · intro _
    simpa using (((hasDerivAt_id x).sub_const f.tip).mul_const (f.slope f.tip)).const_add
      (f.cost f.tip)
  · rintro rfl
    simp

private theorem strictMonoOn_splice {a c b : ℝ} {p q : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hp : StrictMonoOn p (Icc a c)) (hq : StrictMonoOn q (Icc c b)) (hjoin : p c = q c) :
    StrictMonoOn (splice c p q) (Icc a b) := by
  intro x hx y hy hxy
  by_cases hyc : y ≤ c
  · simpa only [splice, if_pos hyc, if_pos (hxy.le.trans hyc)] using
      hp ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
  by_cases hxc : x ≤ c
  · simp only [splice, if_pos hxc, if_neg hyc]
    have hpc := hp.monotoneOn ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩ hxc
    rw [hjoin] at hpc
    exact hpc.trans_lt (hq ⟨le_rfl, hcb⟩ ⟨le_of_not_ge hyc, hy.2⟩ (lt_of_not_ge hyc))
  · simpa only [splice, if_neg hxc, if_neg hyc] using
      hq ⟨le_of_not_ge hxc, hx.2⟩ ⟨le_of_not_ge hyc, hy.2⟩ hxy

theorem strictMonoOn_slope (h : f.Valid) : StrictMonoOn f.slope (Icc 0 f.tip) := by
  unfold slope
  apply strictMonoOn_splice (h.left_pos.le.trans h.left_lt_right.le) h.right_lt_tip.le
  · refine strictMonoOn_splice h.left_pos.le h.left_lt_right.le
      ((strictMono_mul_right_of_pos h.entry_pos).strictMonoOn _) ?_ h.slope_join.symm
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (h.middle_slope_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(h.middle_slope_deriv x hx').deriv]
      exact h.middle_curvature_pos x hx'
  · intro x _ y _ hxy
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hxy _) h.exit_pos) _
  · simp [splice, h.left_lt_right.not_ge]

private theorem continuousOn_splice {s : Set ℝ} {c : ℝ} {p q : ℝ → ℝ}
    (hp : ContinuousOn p (s ∩ Iic c)) (hq : ContinuousOn q (s ∩ Ici c))
    (hjoin : p c = q c) : ContinuousOn (splice c p q) s := by
  change ContinuousOn ((Iic c).piecewise p q) s
  apply ContinuousOn.piecewise
  · intro x hx
    rw [frontier_Iic] at hx
    rwa [mem_singleton_iff.mp hx.2]
  · rwa [closure_Iic]
  · rwa [compl_Iic, closure_Ioi]

theorem continuousOn_slope (h : f.Valid) : ContinuousOn f.slope (Icc 0 f.tip) := by
  unfold slope
  apply continuousOn_splice
  · apply continuousOn_splice
    · exact (continuous_id.mul continuous_const).continuousOn
    · intro x hx
      exact (h.middle_slope_deriv x ⟨hx.2, hx.1.2⟩).continuousAt.continuousWithinAt
    · exact h.slope_join.symm
  · exact (continuous_const.add ((continuous_id.sub continuous_const).mul
      continuous_const)).continuousOn
  · simp [splice, h.left_lt_right.not_ge]

theorem slope_zero (h : f.Valid) : f.slope 0 = 0 := by
  simp [slope, splice, h.left_pos.le, h.left_pos.le.trans h.left_lt_right.le]

theorem extendedSlope_eq (x : ℝ) : f.extendedSlope x = f.slope (min x f.tip) := by
  by_cases hx : x ≤ f.tip
  · simp [extendedSlope, splice, hx]
  · simp [extendedSlope, splice, hx, min_eq_right (le_of_not_ge hx)]

theorem monotoneOn_extendedSlope (h : f.Valid) : MonotoneOn f.extendedSlope (Ici 0) := by
  intro x hx y hy hxy
  have ht := h.left_pos.le.trans (h.left_lt_right.le.trans h.right_lt_tip.le)
  simp only [extendedSlope_eq]
  exact (f.strictMonoOn_slope h).monotoneOn
    ⟨le_min hx ht, min_le_right ..⟩ ⟨le_min hy ht, min_le_right ..⟩ (min_le_min_right _ hxy)

theorem continuousOn_extendedSlope (h : f.Valid) : ContinuousOn f.extendedSlope (Ici 0) := by
  unfold extendedSlope
  apply continuousOn_splice
  · exact (f.continuousOn_slope h).mono (fun _ hx => ⟨hx.1, hx.2⟩)
  · exact continuous_const.continuousOn
  · rfl

theorem extended_convex (h : f.Valid) : ConvexOn ℝ (Ici 0) f.extended := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
  · intro x _
    exact (f.hasDerivAt_extended h x).continuousAt.continuousWithinAt
  · intro x _
    exact (f.hasDerivAt_extended h x).differentiableAt.differentiableWithinAt
  · exact (fun x hx y hy hxy => by
      rw [(f.hasDerivAt_extended h x).deriv, (f.hasDerivAt_extended h y).deriv]
      exact f.monotoneOn_extendedSlope h (interior_subset hx) (interior_subset hy) hxy)

/-- Linear continuation preserves strict increase, including for scaled flexspline depths. -/
theorem strictMonoOn_extended (h : f.Valid) : StrictMonoOn f.extended (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x _
    exact (f.hasDerivAt_extended h x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have ht := h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)
    have hmin : 0 < min x f.tip := lt_min hx ht
    rw [(f.hasDerivAt_extended h x).deriv, f.extendedSlope_eq, ← f.slope_zero h]
    exact f.strictMonoOn_slope h ⟨le_rfl, ht.le⟩ ⟨hmin.le, min_le_right _ _⟩ hmin

theorem extended_monotone (h : f.Valid) : MonotoneOn f.extended (Ici 0) :=
  (f.strictMonoOn_extended h).monotoneOn

theorem strictMonoOn_cost (h : f.Valid) : StrictMonoOn f.cost (Icc 0 f.tip) := by
  intro x hx y hy hxy
  rw [← f.extended_eq_cost hx.2, ← f.extended_eq_cost hy.2]
  exact f.strictMonoOn_extended h (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) hxy

/-- Instantiates the compact envelope for either verified flank. -/
theorem compact_gap (h : f.Valid) {lam u v : ℝ}
    (hlam : 0 < lam) (hrest : lam < 1) (hu : |u| ≤ f.tip) (hv : |v| ≤ f.tip) :
    f.extended (|wrapSum f.tip (u + v)|) ≤
      waveCost f.extended f.tip lam u + flexCost f.extended lam v :=
  compact_gap_nonnegative f.extended f.tip lam u v
    (h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)) hlam hrest hu hv
    (f.extended_monotone h) (f.extended_convex h)

private theorem existsUnique_phase {g : ℝ → ℝ} {tip value : ℝ} (ht : 0 ≤ tip)
    (hc : ContinuousOn g (Icc 0 tip)) (hm : StrictMonoOn g (Icc 0 tip))
    (hv : value ∈ Icc (g 0) (g tip)) :
    ∃! x, x ∈ Icc 0 tip ∧ g x = value := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc ht hc hv
  exact ⟨x, ⟨hx, he⟩, fun _ hy => hm.injOn hy.1 hx (hy.2.trans he.symm)⟩

/-- An attainable slope has exactly one phase on the tooth. -/
theorem existsUnique_phaseAtSlope (h : f.Valid) {s : ℝ} (hmin : 0 ≤ s)
    (hmax : s ≤ f.slope f.tip) :
    ∃! x, x ∈ Icc 0 f.tip ∧ f.slope x = s :=
  existsUnique_phase (h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)).le
    (f.continuousOn_slope h) (f.strictMonoOn_slope h) ⟨(f.slope_zero h).symm ▸ hmin, hmax⟩

theorem extended_zero (h : f.Valid) : f.extended 0 = 0 := by
  have hr := h.left_pos.le.trans h.left_lt_right.le
  simp [extended, cost, splice, hr.trans h.right_lt_tip.le, hr, h.left_pos.le,
    entry, tangentQuadratic]

/-- An attainable rigid-tip or flexspline-valley depth has exactly one phase. -/
theorem existsUnique_phaseAtDepth (h : f.Valid) {scale depth : ℝ} (hs : 0 < scale)
    (hd : 0 ≤ depth) (hd' : depth ≤ scale * f.extended (f.tip / scale)) :
    ∃! x, x ∈ Icc 0 f.tip ∧ scale * f.extended (x / scale) = depth := by
  have ht := h.left_pos.trans (h.left_lt_right.trans h.right_lt_tip)
  apply existsUnique_phase ht.le
  · intro x _
    have hc := (f.hasDerivAt_extended h (x / scale)).continuousAt
    have hdiv : ContinuousAt (fun y : ℝ => y / scale) x := continuous_id.continuousAt.div_const scale
    have hf : ContinuousAt (fun y => f.extended (y / scale)) x := hc.comp_of_eq hdiv rfl
    exact (hf.const_mul scale).continuousWithinAt
  · intro x hx y hy hxy
    apply mul_lt_mul_of_pos_left _ hs
    exact f.strictMonoOn_extended h (div_nonneg hx.1 hs.le) (div_nonneg hy.1 hs.le)
      ((div_lt_div_iff_of_pos_right hs).2 hxy)
  · exact ⟨by simpa only [zero_div, f.extended_zero h, mul_zero] using hd, hd'⟩

end Flank

end

end AxialHandoff
