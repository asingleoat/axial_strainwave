import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed transmission ratio and phase registration of the axial handoffs.

These are exact scalar identities, like the algebra in `Proofs.Rules`. The
field operations describe the derivation. The rounded machine computations
of angles and phases are a separate question. -/

namespace AxialHandoff

section Phase

variable {K : Type*} [Field K]

/-- CAD handoff (3)–(5) and spiral handoff (1)–(3). In the frame of the
fixed ring, matching all three shifted phases is equivalent to the
signed transmission law if the shifts sum to the output shift. -/
theorem fixedRing_phase_iff (nf m θ γ β waveShift flexShift : K) :
    m * (θ - γ) - waveShift + (nf * (θ - β) - flexShift) =
      (nf + m) * θ - (waveShift + flexShift) ↔
    nf * β = -(m * γ) := by
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- In the sketch's grounded-flexspline frame the output turns in the
input direction for a positive tooth difference. This also handles a
negative tooth difference and a logarithmic (or other) angular trace. -/
theorem groundedFlex_phase (nf m θ γ trace : K)
    (hnc : nf + m ≠ 0) (hnf : nf ≠ 0) :
    m * (θ - γ) + nf * (θ - (nf + m) * trace / nf) =
      (nf + m) * (θ - m / (nf + m) * γ - trace) := by
  field_simp
  ring

/-- The ring-frame input is input minus output, and its flexspline angle
is minus output. This is the coordinate change in `groundedPower`. -/
theorem ringFrame_motion (nf m γ : K) (hnc : nf + m ≠ 0) (hnf : nf ≠ 0) :
    -(m / (nf + m) * γ) = -(m / nf) * (γ - m / (nf + m) * γ) := by
  field_simp
  ring

/-- Spiral handoff (11), for one tooth and lobe copy. The two supplied
equalities define the output phase and the retained contact branch. -/
theorem spiral_registration (nf m θ γ ψ lam offset waveShift outputShift : K)
    (hnc : nf + m ≠ 0) (hm : m ≠ 0)
    (hψ : ψ = (nf + m) * θ - outputShift)
    (hu : m * (θ - γ) - waveShift = lam * ψ + offset) :
    γ = outputShift / (nf + m) - waveShift / m +
      (m / (nf + m) - lam) / m * ψ - offset / m := by
  field_simp
  linear_combination -(nf + m) * hu - m * hψ

/-- A common physical angular twist contributes zero registration shift.
Only the relative twist of the wave and teeth buys face overlap. -/
theorem common_twist_registration (nf m twist : K) (hnc : nf + m ≠ 0) (hm : m ≠ 0) :
    (nf + m) * twist / (nf + m) - m * twist / m = 0 := by
  rw [mul_div_cancel_left₀ _ hnc, mul_div_cancel_left₀ _ hm, sub_self]

/-- Spiral handoff (31), axial component of the material slip.
The wave-support motion is part of the material velocity. -/
theorem material_slip_axial (nf m β γ slope : K)
    (h : nf * β = -(m * γ)) :
    m * (β - γ) * slope = (nf + m) * slope * β := by
  linear_combination -slope * h

end Phase

end AxialHandoff
