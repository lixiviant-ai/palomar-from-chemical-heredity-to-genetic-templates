# Formal statements for *Concentration, division, and the passage from compositional to digital heredity*

This is the Lean 4 package that accompanies the paper by Michael Mislan (Lixiviant Research). It contains 49 theorems about a reversible chemical reaction network with `k` binary slots, a maintained fuel bath and division at a count threshold. Every theorem is stated in `Challenge.lean` and proved in `Solution.lean`.

## What is proved here, and what is not

The paper has five theorems about a continuous-time Markov process. This package does **not** define that process and does not prove those five theorems in full. It proves the exact identities and inequalities on which they rest:

| Section of `Challenge.lean` | Paper | Content |
|---|---|---|
| 1. Thermodynamic balance | Theorem 1(i) | Mass conservation, internal cycles, cycle affinity `b^(2c)`, count-level detailed balance at `b = 1` for every number of slots in the shared, local, sublinear-mobility and rate-perturbed ensembles, and the defect of a prescribed volume |
| 2. Concentration capacity | Theorem 1(ii)–(iv) | Tangent inequality for `G`, the threshold concentration `p_ρ`, stationary capacity of a shared volume (`D ≥ k p_ρ`) and of local volumes (`p_ρ`) for every word, the washout time bound, the single-slot Lyapunov derivative |
| 3. Emergence and shared-volume heredity | Theorem 2 | Geometric-mean dissipation identity for `k` slots, uniformity of reflection-invariant word laws, the quadratic form for the linear return, the sufficient copy budget and the matching lower bound |
| 4. Bounded-density phases | Theorem 3 | Sublinear growth and the contraction `2^(-θ)`, the contrast multiplier, the triangular return map, the bulk-exchange threshold, share-potential bounds, and two site assignments with equal marginals whose joint failure probabilities differ by exactly `1/2` for every `m ≥ 1` |
| 5. Selection and template takeover | Theorems 4 and 5 | Growth on a perturbed ray, flip gain, the neutral control, rank bounds `5/8` and `3/8`, summability, continuity, strict monotonicity, rational values and threshold of the invasion series, monomer conservation, monotone fixation, critical specificity, the integer-throughput law, the cliff at throughput one and the critical roots |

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
