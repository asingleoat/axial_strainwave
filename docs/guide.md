# What the axial strain-wave proofs say

An axial strain-wave drive turns a rigid output ring slowly by running a
wave under a flexible ring of teeth. The two tooth faces oppose one
another axially. As the wave generator turns, it lifts new parts of the
flexible ring into mesh. In the CAD layout the flexspline is grounded
against rotation and the rigid ring is the output.

## Tooth count sets the ratio

The proofs track three angles within repeating patterns. The **wave
phase** locates a point between the crest and trough of a wave lobe. The
**flexspline phase** and **output phase** locate it within a tooth pitch
on each ring. The model uses these phases to account for where a
surface point is within each pattern as the gears move.

With the flexspline grounded, the output turns by the input angle times
the signed tooth-count difference divided by the output tooth count.
A 38-tooth flexspline and a 40-tooth output give one turn of output for
every 20 turns of input. A flexspline with more teeth than the output
reverses the output direction.

That is the designed ratio. The conjugacy theorem also shows why a
smooth contact enforces it. The two working flanks have matching
slopes in phase coordinates, so the relative material motion lies in
their common tangent plane. A contact on a flat crest, with its
normal pointing axially, has zero first-order authority to turn the
output.

## The mate is generated from the motion

At a fixed radius and output phase, imagine moving the wave past all
possible phases of the flexible tooth. The highest position reached
by the flexible surface determines the lowest clearing height of the
rigid face. This boundary is the **envelope**. Lean proves the gap is
nonnegative across the full phase range and that the envelope is
attained.

The proofs cover the sinusoidal pair and the compact envelope used
with the circular Novikov and nearly linear flanks. The circular and
nearly linear profiles join their entry and exit segments with matching
height and slope. At the **working shoulder**, the flank slope gives the
specified **pressure angle**, measured here from the circumferential
direction to the contact normal projected into the circumferential–axial
plane. The **phase allocation** sets how the change in phase through the
working shoulder is divided between the wave and the flexible tooth.

The Novikov form puts a convex working surface on the deformed flexspline
against a concave groove on the rigid ring. The **curvature mismatch**
measures how closely those surfaces fit in a developed circumferential
section. A second curvature across the face can localize their contact
to a patch. The clearance proofs also cover tip and valley flats when
their depths leave the specified separation.

## Spiral teeth stagger engagement across the face

A spiral tooth leads or trails as you move from its inner edge to its
outer edge. With a radial wave, the retained contact point sweeps
across the face as the input turns. **Spiral relief** is a shallow cut
around the working shoulder that preserves its height and slope and
opens clearance to either side. It helps localize that moving contact.
**Face overlap** compares the input-angle span of the radial sweep
with the spacing between successive contact groups. A strict overlap
margin gives continuous geometric coverage on the chosen branch.

The spiral design has two height laws. Scaling all heights with
radius can keep the working pressure angle constant. With **constant
heights**, radius shifts the phase of the profiles while leaving their
axial amplitudes fixed. The pressure angle then varies across the face.
For the constant-height design, Lean proves that a fixed axial spacing
offset can shift the output indexing while preserving the ratio. This
result requires enough overlap for an interior contact at every input
angle and applies to a smooth, maintained contact with nonzero output
authority.

The sinusoidal model gives an exact example. An axial separation `h`
requires a shift of `2 arcsin(h / (2B))` in tooth phase on one branch,
where `B` is the flexible tooth amplitude. The opposite torque flank
has the opposite shift. The angular distance between those two
positions is the ideal geometric backlash when both branches have
coverage.

## Load adds elastic error

With two positive relative curvatures, the Hertz model gives a unique
elliptical patch. The proofs give its scaling with load and the
directional reach used to check a flank edge. The stiffness model
combines local Hertz compliance with the flexibility of the axial
support. The power balance accounts for sliding friction in the teeth.
Under constant friction the flat-flank model has a calculable
efficiency-optimal pressure angle in each direction of power flow.

**Angular transmission error** is the actual output angle minus the
nominal ratio times the input angle. A constant error shifts indexing.
**Ratio ripple** measures how fast the error changes with input angle.
A small peak-to-peak angular error can still change quickly. For a fixed
set of loaded contacts, the proofs give the elastic equilibrium and show
how load and stiffness variation can contribute to ripple.

## What the guarantees assume

- The imposed deformation lifts material points axially. The model
  leaves tooth rocking and in-plane annulus strain outside this motion.
- Geometric coverage is about interior contact on the specified flank.
  The finite-spacing ratio guarantee assumes a constant setup offset
  and a maintained contact with a useful circumferential normal component.
- The Hertz model assumes a small elastic patch on smooth surfaces.
  The loaded transmission-error result assumes a fixed set of loaded
  contacts or a differentiable equilibrium branch where tangent
  compliance is integrated.
- The geometry and equations use exact arithmetic. Physical load
  sharing, elastic deformation beyond the prescribed model, and measured
  performance require their own models and validation.

## Figures for the web version

| View | What to label |
| --- | --- |
| Exploded annulus and two input positions | Wave generator, flexspline, ground ring, output ring, and the lifted region as it advances around the annulus. |
| Developed circumferential section of the radial forms | Phase measured over one pitch, the upper envelope, the working shoulder and pressure angle, and the valley and tip flats with their remaining gap. Compare the circular groove and nearly linear flank at the same scale. |
| Top view of the spiral form at successive input angles | Inner and outer usable radii, radial wave crest, spiral tooth trace, and the outgoing and incoming contact points. Use an inset section to show curvature mismatch and an elliptical patch. |
| Constant-height and proportional-height spirals with an axial shim | Fixed assembly separation, shifted output index, and the slope of output angle versus input angle. In a separate plot, show a constant error and a small rapidly varying error on identical axes. |
