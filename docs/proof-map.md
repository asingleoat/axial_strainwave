# Proof map

The names below follow the engineering derivations that accompanied the
Vertex axial gear sketches. Each link leads to the Lean statements that
give the precise hypotheses.

| Result | Lean modules |
| --- | --- |
| Signed motion and tooth registration in the fixed-ring and grounded-flexspline frames | [Kinematics](../AxialHandoff/Kinematics.lean) |
| Attained sinusoidal envelope, exact gap and working-angle window, contact branches and strict two-flank coverage | [Sinusoidal](../AxialHandoff/Sinusoidal.lean), [SinusoidalContact](../AxialHandoff/SinusoidalContact.lean) |
| Tight compact envelope, the circular and nearly linear flank constructions, their tangent joins, and inverse slope and depth | [Envelope](../AxialHandoff/Envelope.lean), [Flank](../AxialHandoff/Flank.lean), [CircularFlank](../AxialHandoff/CircularFlank.lean), [RampFlank](../AxialHandoff/RampFlank.lean) |
| Deformed flexspline curvature, Novikov mismatch, both phase allocations, and the minimum mismatch for a negative tooth difference | [Novikov](../AxialHandoff/Novikov.lean) |
| Global clearance after tip and valley cuts, spiral relief and crowning, and fixed ground-ring clearance | [Shaping](../AxialHandoff/Shaping.lean) |
| Logarithmic radial sweep, periodic registration groups, contact overlap, and the gap Hessian at the retained shoulder | [Spiral](../AxialHandoff/Spiral.lean), [Registration](../AxialHandoff/Registration.lean), [ContactVariation](../AxialHandoff/ContactVariation.lean) |
| Relative curvature in the common tangent plane, tilt-induced shift, and ellipse reach toward a flank edge | [Curvature](../AxialHandoff/Curvature.lean) |
| Finite spacing, global clearance and interior contact with strict overlap, the constant-height pressure-angle band, the exact sinusoidal spacing law, and ideal geometric backlash | [Conjugacy](../AxialHandoff/Conjugacy.lean), [Spacing](../AxialHandoff/Spacing.lean), [SinusoidalSpacing](../AxialHandoff/SinusoidalSpacing.lean) |
| Signed power and Coulomb loss, flat-flank forward and backdrive optima, and cycle energy balance | [Mechanics](../AxialHandoff/Mechanics.lean) |
| Unique positive Hertz ellipse from two positive principal curvatures, circular limit, and load scaling | [Hertz](../AxialHandoff/Hertz.lean) |
| Independent and coupled support stiffness, fixed-active-set elastic equilibrium, tangent compliance, and the distinction between angular error and ratio ripple | [Stiffness](../AxialHandoff/Stiffness.lean), [TransmissionError](../AxialHandoff/TransmissionError.lean) |

## Representative statements

- `groundedFlex_phase` expresses the phases in the CAD assembly frame.
- `Flank.shaped_gap_nonnegative` gives the shaped graph clearance with
  explicit conditions on the cuts and relief.
- `phase_only_spacing_assembly` gives global clearance and an interior
  contact at every input angle on the offset branch.
- `sine_spacing_law` gives the exact maximum of the shifted envelope
  difference, with an attaining phase.
- `exact_hertz_ellipse` proves existence and uniqueness of the sorted
  positive semiaxes under the Hertz equations.
- `loaded_contact_equilibrium` gives the energy minimum for the fixed
  active set. `bounded_error_large_derivative` proves that an arbitrarily
  small angular error bound can coexist with a large ratio error.
