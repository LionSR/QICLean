# Global Markov Property Comparator

Built-in Lean 4 `lake comparator` specification for Isaac H. Kim,
*Global Markov property of quantum Gibbs states* (`hexagon:2612.03328v1`).

## Files

- `Challenge.lean` — imports only pre-existing `QICLean` foundations and `Mathlib`,
  defines the paper-specific objects (`l1Dist`, `boxBoundary`, `regionDist`,
  `gibbsState`, `freeEnergy`, `optimalFreeEnergy`, `mixedCMI`,
  `IsConsistentMarginals`, `medFreeEnergy`, `optimalMedFreeEnergy`), and states
  Theorems 1, 2, and 3 with `sorry`.
- `Solution.lean` — imports the verified proof module
  `QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov`.
- `comparator.json` — configuration for Lean's built-in `lake comparator`.

## Verification

From the repository root:

```bash
lake comparator --config=comparator/GlobalMarkov/comparator.json
```

For multi-kernel verification (`leanchecker-paranoid`, `lean4lean`, `nanoda`,
`con-leche`, `con-ron`):

```bash
lake comparator --paranoid --config=comparator/GlobalMarkov/comparator.json
```
