import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Novikov handoff (22) and spiral handoff (23)–(24). The registration
groups lie on a lattice, and strict overlap gives a worst-case bound
that excludes contacts at the ends of a working band. -/

namespace AxialHandoff

/-- Bézout's identity gives exactly the group indices obtained by
combining tooth shifts and lobe shifts. -/
theorem registration_indices (nc m index : ℤ) :
    (∃ tooth lobe : ℤ, m * tooth - nc * lobe = index) ↔
      (Int.gcd m nc : ℤ) ∣ index := by
  constructor
  · rintro ⟨tooth, lobe, rfl⟩
    exact Int.dvd_sub
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left m nc) tooth)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right m nc) lobe)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA m nc * k, -Int.gcdB m nc * k, ?_⟩
    rw [Int.gcd_eq_gcd_ab m nc]
    ring

/-- The shifts themselves have pitch `turn · gcd(m,nc)/(m·nc)`
in the fixed-ring frame. `turn = 2π` gives spiral handoff (23).
Changing the sign of a lobe count only reverses the indexing. -/
theorem registration_offsets (nc m : ℤ) (turn shift : ℝ)
    (hnc : nc ≠ 0) (hm : m ≠ 0) :
    (∃ tooth lobe : ℤ, shift = turn * ((tooth : ℝ) / (nc : ℝ) - (lobe : ℝ) / (m : ℝ))) ↔
    (∃ k : ℤ, shift = (k : ℝ) * (turn * (Int.gcd m nc : ℝ) / ((nc : ℝ) * (m : ℝ)))) := by
  have hn' : (nc : ℝ) ≠ 0 := by exact_mod_cast hnc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have offset (tooth lobe : ℤ) :
      turn * ((tooth : ℝ) / (nc : ℝ) - (lobe : ℝ) / (m : ℝ)) =
        turn * ((m * tooth - nc * lobe : ℤ) : ℝ) / ((nc : ℝ) * (m : ℝ)) := by
    push_cast
    field_simp
  constructor
  · rintro ⟨tooth, lobe, h⟩
    obtain ⟨k, hk⟩ := (registration_indices nc m _).1 ⟨tooth, lobe, rfl⟩
    refine ⟨k, ?_⟩
    rw [h, offset, hk]
    push_cast
    ring
  · rintro ⟨k, h⟩
    obtain ⟨tooth, lobe, hkl⟩ := (registration_indices nc m _).2 ⟨k, rfl⟩
    refine ⟨tooth, lobe, ?_⟩
    rw [h, offset, hkl]
    push_cast
    ring

/-- Every open band wider than `groups * pitch` contains at least that
many consecutive registration groups, regardless of its phase. -/
theorem strict_registration_overlap (origin lo hi pitch : ℝ) (groups : ℕ)
    (hp : 0 < pitch) (hwide : (groups : ℝ) * pitch < hi - lo) :
    ∃ first : ℤ, ∀ i : Fin groups,
      lo < origin + ((first + (i.val : ℤ) : ℤ) : ℝ) * pitch ∧
      origin + ((first + (i.val : ℤ) : ℤ) : ℝ) * pitch < hi := by
  let t := (lo - origin) / pitch
  let first : ℤ := ⌊t⌋ + 1
  have hbelow : (⌊t⌋ : ℝ) ≤ t := Int.floor_le _
  have habove : t < (first : ℝ) := by
    simp [first, Int.lt_floor_add_one]
  have hfirst₁ : lo < origin + (first : ℝ) * pitch := by
    have h := (div_lt_iff₀ hp).1 habove
    linarith
  have hfirst₂ : origin + (first : ℝ) * pitch ≤ lo + pitch := by
    have h : (first : ℝ) - 1 ≤ t := by simp [first, hbelow]
    have h' := (le_div_iff₀ hp).1 h
    nlinarith only [h']
  refine ⟨first, fun i => ?_⟩
  have hi' : (i.val : ℝ) + 1 ≤ (groups : ℝ) := by
    exact_mod_cast i.isLt
  have hi₀ : 0 ≤ (i.val : ℝ) * pitch := by positivity
  have hi₁ := mul_le_mul_of_nonneg_right hi' hp.le
  push_cast
  constructor
  · nlinarith only [hfirst₁, hi₀]
  · nlinarith only [hfirst₂, hi₁, hwide]

/-- At exact overlap with lattice-aligned endpoints, the open band
contains just the interior indices. Neither endpoint counts. -/
theorem aligned_open_registration (origin pitch : ℝ) (groups index : ℤ) (hp : 0 < pitch) :
    (origin < origin + (index : ℝ) * pitch ∧
      origin + (index : ℝ) * pitch < origin + (groups : ℝ) * pitch) ↔
        0 < index ∧ index < groups := by
  have hleft : origin < origin + (index : ℝ) * pitch ↔ (0 : ℝ) < (index : ℝ) := by
    rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_right hp]
  have hright :
      origin + (index : ℝ) * pitch < origin + (groups : ℝ) * pitch ↔ (index : ℝ) < (groups : ℝ) := by
    rw [add_lt_add_iff_left]
    constructor
    · intro h
      by_contra! he
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he hp.le)) h
    · exact fun h => mul_lt_mul_of_pos_right h hp
  rw [hleft, hright]
  exact_mod_cast Iff.rfl

/-- The input angle in the ring frame advances at `1 - q` times the
grounded input rate. Rescaling its lattice pitch changes the tooth
count in the denominator from the output count to the flexspline count. -/
theorem grounded_registration_pitch (nf m waveSpan : ℝ) (hnf : nf ≠ 0)
    (hnc : nf + m ≠ 0) (hm : |m| ≠ 0) :
    (waveSpan / ((nf + m) * |m|)) / (1 - m / (nf + m)) = waveSpan / (nf * |m|) := by
  rw [show 1 - m / (nf + m) = nf / (nf + m) by field_simp; ring]
  field_simp

/-- Once the counts are divided by their gcd, equivalent registrations
differ by whole reduced tooth and lobe counts. -/
theorem registration_copies {nc m t l : ℤ} (hn : nc ≠ 0)
    (hcoprime : Int.gcd nc m = 1) :
    m * t = nc * l ↔ ∃ j : ℤ, t = nc * j ∧ l = m * j := by
  constructor
  · intro h
    let a := Int.gcdA nc m
    let b := Int.gcdB nc m
    have hab : (1 : ℤ) = nc * a + m * b := by
      have he := Int.gcd_eq_gcd_ab nc m
      rw [hcoprime] at he
      exact he
    let j := a * t + b * l
    have ht : t = nc * j := by
      dsimp [j]
      linear_combination t * hab + b * h
    have hl : l = m * j := by
      apply mul_left_cancel₀ hn
      rw [← h, ht]
      ring
    exact ⟨j, ht, hl⟩
  · rintro ⟨j, rfl, rfl⟩
    ring

/-- A half-open physical circumference includes exactly the copy indices
from zero to the common divisor minus one. -/
theorem registration_copy_period {nc count first j : ℤ} (hn : 0 < nc) :
    (first ≤ first + nc * j ∧ first + nc * j < first + nc * count) ↔
      0 ≤ j ∧ j < count := by
  rw [le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hn, add_lt_add_iff_left,
    mul_lt_mul_iff_of_pos_left hn]

end AxialHandoff
