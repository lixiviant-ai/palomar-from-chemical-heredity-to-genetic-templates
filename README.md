# From Chemical Heredity to Genetic Templates

This is the Lean 4 package that accompanies the paper by Michael Mislan (Lixiviant Research). It contains 49 theorems about a reversible chemical reaction network with `k` binary slots, a maintained fuel bath and division at a count threshold. Every theorem is stated in `Challenge.lean` and proved in `Solution.lean`.

## What is proved here, and what is not

The paper has five theorems about a continuous-time Markov process. This package does **not** define that process and does not prove those five theorems in full. It proves the exact identities and inequalities on which they rest:

| Section of `Challenge.lean` | Paper | Content |
|---|---|---|
| 1. Thermodynamic balance | Theorem 1(i) | Mass conservation, internal cycles and log affinity `2c log b`. For positive activities the cycle ratio is `b^(2c)`. At unit fuel activity the shared and local weights balance each reaction edge. At the same activity, the prescribed-volume circuit balances exactly when `V₁ = V₀`, for any positive `V₂`. |
| 2. Concentration capacity | Theorem 1(ii)–(iv) | The tangent-gap identity for `G` gives concavity at fixed contrast on positive concentrations in the paper’s regime `h > 1`. The minimum stationary concentration budget for each word is `k p_ρ` in a shared volume. The minimum local cap is `p_ρ`. The section also bounds washout time and proves positive single-slot Lyapunov damping on the polarized branch. |
| 3. Emergence and shared-volume heredity | Theorem 2 | Shared-volume energy derivative, uniformity of reflection-invariant word laws, a quadratic form for the linear return, and conditional sufficient and necessary copy bounds for inheritance through repeated divisions. |
| 4. Bounded-density phases | Theorem 3 | Sublinear growth, derivative `2^(−θ)` of the doubling map at balance, a triangular return contraction, bulk exchange and share-potential bounds. Two site pairings preserve both daughters’ count and volume data and the separate law of their signed excesses. Their failure probabilities differ by `1/2` for every `m ≥ 1`. |
| 5. Selection and template takeover | Theorems 4 and 5 | Growth on a perturbed ray, flip gain, ordered expectations for independent bits, encounter bounds conditional on event ranks, and a unique invasion threshold between `3/5` and `2/3`. Template results cover monomer conservation, fixation for a finite attempt-count law, critical specificity, integer throughput, the cliff at throughput one and critical fidelity. |

The thermodynamic identities apply to unnormalized weights. Interpreting them as probability fluxes requires nonnegative rates and a finite, positive total weight on the state space. For example, with one shared slot at `D = 2`, the weights at each total count sum to one. Summing over all total counts then diverges.

The two copy bounds have different hypotheses. The sufficient budget assumes an upper bound on the increase in cumulative failure at each division. The necessary budget assumes an upper bound on the mission success probability. For a mission satisfying both, with fixed positive constants `C, c` independent of `k, T, δ` and `0 < δ ≤ 1/2`, they give the same order `log(kT/δ)` as `kT/δ` grows. The declarations `mission_copy_budget` and `copy_lower_bound` give the exact inequalities.

The concentration, stopping-time, central-limit and change-of-measure arguments that connect these statements to the stochastic process are proved by conventional analysis in Appendices A to F of the paper. `formalization.yaml` records this boundary statement by statement, and Appendix G of the paper maps each declaration to the step it supports.

## Build and check

Use the release of Lean selected by `lean-toolchain` and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Challenge
python3 scripts/check_palomar_surface.py
```

The default build treats proof warnings as errors. The separate Challenge build emits one deliberate placeholder warning per statement. The surface checker compares theorem signatures and definitions and asks Lean to report each solution theorem’s axiom dependencies. Palomar also performs an independent kernel comparison on a fixed public commit.

The seven modules under `OriginOfLifeMonograph/` hold the proof library. To regenerate the Solution wrapper from the Challenge and its proof mappings, run `python3 scripts/generate_solution.py`. The registry metadata gives the informal statement and paper correspondence for each of the 49 theorems.

## License

The files in this repository are licensed under Apache-2.0. See [LICENSE](LICENSE).
