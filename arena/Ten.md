# Ten unit squares in a disk

[Signed verification](https://github.com/Kiaelen/packing-in-disks/actions/runs/52495943295) · [Proof](https://github.com/Kiaelen/packing-in-disks/blob/e08920c14f843c131adbf55c2f129c6e627b3df0/arena/squincir-10.lean) · [Certificate](certificates/squincir-10-optimal.certificate.json) · [Contribution](submissions/squincir-10.json)

The least radius is $3/\sqrt{2}$. This proof concerns arbitrary planar isometries in the Packing Arena formulation. It includes both feasibility at the threshold and impossibility below it. Erich Friedman recorded the construction in 1997.

The single-file adapter proves the correspondence between the open regions of Packing Arena and the centered squares of [the full Lean project](https://github.com/Kiaelen/packing-in-disks-lean/releases/tag/ten-squares-lean-v1.0.0). Packed integer literals decode to lists of radial endpoints. The Lean kernel checks each decoded certificate against its region. The comparison uses [Packing Arena's definitions](https://github.com/Darkstorme697/PackingArena-Verify/blob/3a5c95b5d1458dbf0fe1e5c235d91749b43d3e8d/lean/Definitions.lean) and Lean 4.37.1. The submitted value and theorem concern optimality. Classification, capacity and the variable-side conclusions are separate results of the full project.

* The raw file is 1,923,767 bytes. The judge counted 1,904,068 bytes.
* Proof SHA-256 is `bc70a5f0fb29cc5f50732722caf9779f227a9f24f051251738a84137f143b160`.
* Statement SHA-256 is `c4b8f857db8eecb92f82649ba1304d221a9907f6f77ad06c661d598d81e0dad9`.
* The signed verdict is “checked by Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda”.

Kiaelen is the project author and maintainer. OpenAI Codex agents developed the mathematics and Lean proofs. Gemini agents contributed research, review and weighted radial measure tooling. The Lean proof is adapted from the [Apache-2.0 project](https://github.com/Kiaelen/packing-in-disks-lean/tree/023ff11e537d44df9e47e0c500cb7f7f792ffcdf/ten). See the [source notices](README.md#source-notices) for the upstream definitions. Permission for publication under CC BY 4.0 applies only to catalogue values, bounds and links. The source and manuscripts retain their own terms.
