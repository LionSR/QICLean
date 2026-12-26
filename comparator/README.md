# Comparator statements

Each directory pairs a short statement file (`Challenge.lean`) with its proof (`Solution.lean`), and
`lake comparator` checks that the two state the same theorems.

| Directory | Theorem |
|---|---|
| `QICLeanComparator/Wielandt` | Shitov's quadratic quantum Wielandt inequality |
| `QICLeanComparator/GKSL` | The Gorini–Kossakowski–Sudarshan–Lindblad theorem |
| `QICLeanComparator/StrongSubadditivity` | Strong subadditivity of the von Neumann entropy |
| `QICLeanComparator/LiebRobinson` | The Lieb–Robinson bound on finite graphs, in the form of Hastings and Koma |
| `QICLeanComparator/GlobalMarkov` | Kim's global Markov property of quantum Gibbs states |
| `GlobalMarkov` | The same theorems, stated with the definitions of QICLean |

The statements under `QICLeanComparator` import Mathlib only and carry the metadata
(`formalization.yaml`) that the [Palomar registry](https://palomar-registry.org) requires. The
statement of `GlobalMarkov` imports QICLean, which the registry does not accept.

```bash
lake comparator --config=comparator/QICLeanComparator/Wielandt/comparator.json
```
