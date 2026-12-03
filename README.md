100% slopped up lean derivations of axial strainwave gear kinematics. presented without warranty or vouch

# Axial strain-wave gear proofs

Lean 4 proofs about axial strain-wave gear geometry, conjugacy, spacing
tolerance, and contact mechanics. The model uses exact real arithmetic
for geometry and integer indices for teeth and wave lobes.

[Read the mechanical guide](docs/guide.md) for the gear layout, results,
and assumptions. The [proof map](docs/proof-map.md) links those claims
to the Lean modules.

## Build

Enter the Nix dev shell from the project root.

```sh
nix develop
```

In a newly initialized Git working tree, `nix develop path:.` includes
the flake before its files are tracked. The shell provides Elan, Git,
and curl. Elan reads the pinned Lean version from `lean-toolchain`.
You can also run the same build with Elan installed directly.

```sh
lake exe cache get
lake build
```

The cache command downloads prebuilt Mathlib artifacts for the first
build. Lake pins Mathlib and its dependencies in `lake-manifest.json`.
`import AxialHandoff` loads the full development. The default build
audits the project's proof dependencies for the three standard Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

The proofs were developed alongside the axial gear sketches in the
Vertex CAD project. Their statements describe ideal surfaces and the
specified contact models.

## License

[MIT](LICENSE).
