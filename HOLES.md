# Proof holes (Ananova–Cont 2026 / WeakPathwiseIto)

File-level inventory of Lean modules. A module is **done** only if it is listed in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, **and** the file contains no `sorry`. A subgoal is **done** exactly when `sorryAx` is not among its `#print axioms` (recorded by `scripts/axioms_check.py` in `holes-axioms.json`); it is **open** if its own body has `sorry`, and **blocked** if it uses `sorry` only through lemmas it cites.

**Updated:** 2026-12-20T20:40:46Z  
**`sorry` occurrences:** 0 · 0 open · 0 blocked · 1593 done + 0 provisional (goals + subgoals) · goals {'open': 0, 'blocked': 0, 'provisional': 0, 'done': 125} · subgoals {'open': 0, 'blocked': 0, 'provisional': 0, 'done': 1468} · 0 file(s) with `sorry`.

**Live board:** [`holes.html`](holes.html) (graph embedded; open the file directly).

```bash
python3 scripts/axioms_check.py  # after lake build: #print axioms per subgoal -> holes-axioms.json
python3 scripts/build_holes.py   # refreshes HOLES.md, holes-graph.json, holes-edges.txt, holes.html
scripts/serve_holes.sh           # http://127.0.0.1:8770/holes.html
```

## Paper goals

| Status | Module | Paper | `sorry` | Holes |
|---|---|---|---|---|
| done | `Main.Theorem51` | Theorem 5.1 | 0 |  |
| done | `Main.Theorem52` | Theorem 5.2 (v3, eqs. (17)-(20)), alternative proof | 0 |  |
| done | `Main.Theorem52Original` | Theorem 5.2 (v3, eqs. (17)-(20)), original authors' proof | 0 |  |
| done | `Main.Corollary53` | Corollary 5.3 (v3, eqs. (21)-(22)): Sobolev trace along Brownian paths | 0 |  |
| done | `Main.Proposition54` | Proposition 5.4 (Follmer-Protter): eqs. (gradient-integrability), (stochastic-identification), (Laplacian-identification), (weak-Brownian-Ito) | 0 |  |
| done | `Main.Proposition55` | Proposition 5.5: eqs. (direct-integral), (direct-covariation) under Assumption 1 (proposition_5_5); independence of the representative | 0 |  |

## Open now

_None._

## Subgoals (helper lemmas/defs)

Each helper a goal depends on is its own board node `Module::Name`. Label it by opening its docstring with `**Subgoal** (<paper item>)`.

| Status | Subgoal | Label | `sorry` |
|---|---|---|---|
| done | `Appendix.AppendixBDensity::appendix_B.exists_continuous_approx` | subgoal of Appendix B, density step | 0 |
| done | `Appendix.AppendixBDensity::appendix_B.exists_polar_ae_tendsto_timeIntegral_zero` | subgoal of Appendix B, density step: time integrals of the errors vanish | 0 |
| done | `Appendix.AppendixBDensity::appendix_B.tendstoUniformlyOn_of_approx` | subgoal of Appendix B, density step, the `ε/3` argument | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.ae_tendsto_sum_heatMean_tsub` | subgoal of Theorem 5.2, alternative proof, large values | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.lintegral_heatKernel_mul_add` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.lintegral_mul_timeIntegral` | subgoal of Theorem 5.2, Appendix B: Markov property for time integrals | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.lintegral_mul_timeIntegral_eq` | subgoal of Theorem 5.2, Appendix B: `E_x[Z V_i] = E_x[Z k_i]` for `𝓕_{t_i}`-measurable `Z ≥ 0`; the paper's `E_x[V_i | 𝓕_{t_i}] = k_i` | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.lintegral_timeIntegral_eq` | subgoal of Theorem 5.2, Appendix B: Tonelli and the Markov property | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.sum_timeIntegral_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBDomination::appendix_B.tsub_le_rpow_mul_rpow` | subgoal of Theorem 5.2, alternative proof, truncation of large values | 0 |
| done | `Appendix.AppendixBEq41::appendix_B.ofReal_truncMean_le` | subgoal of Theorem 5.2, Appendix B: conditional means, before eq. (41 | 0 |
| done | `Appendix.AppendixBEq41::appendix_B.setLIntegral_Ioc_mul` | subgoal of Theorem 5.2, Appendix B: the substitution `s = cu` | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.exists_polar_setLIntegral_heatSemigroup_lt_top` | subgoal of Lemma A.1 for `[0, ∞]`-valued functions | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.isBrownianPolar_union` | subgoal of Definition 2.8 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.measurable_occReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.measurable_qvReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.measurable_timeReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.mesh_pos` | subgoal of eq. (16 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.piece_eq_zero_sub` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.reward_occReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.reward_qvReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.reward_timeReward` | subgoal of eq. (36 | 0 |
| done | `Appendix.AppendixBEq41Rewards::appendix_B.tsum_ofReal_mesh_rpow_ne_top` | subgoal of eq. (16 | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.abs_fluct_le_one` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.ae_tendsto_sum_reward_sub_truncMean` | subgoal of Theorem 5.2, alternative proof, replaces eqs. (39 | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.integral_fluct_mul_fluct` | subgoal of Theorem 5.2, alternative proof, orthogonality | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.integral_past_increment` | subgoal of Theorem 5.2, Appendix B: independence of the past, Bochner form | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.integral_sq_sum_fluct` | subgoal of Theorem 5.2, alternative proof, orthogonality | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.integral_truncReward_mem` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.isProbabilityMeasure_incLaw` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.lintegral_fluct_sq_le` | subgoal of Theorem 5.2, alternative proof, second moments | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.measurable_fluct` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.measurable_fluct_naturalSigma` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.measurable_reward` | subgoal of Theorem 5.2, Appendix B: measurability of the interval rewards | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.measurable_truncMean_naturalSigma` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.measurable_truncReward` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.min_one_sq_le_rpow` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.ofReal_sq_integral_truncReward_le` | subgoal of Theorem 5.2, alternative proof, Jensen | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.sub_min_one_le_rpow` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.truncMean_le_one` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.truncMean_nonneg` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.truncReward_le_one` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBFluctuation::appendix_B.truncReward_nonneg` | subgoal of Theorem 5.2, alternative proof, truncation | 0 |
| done | `Appendix.AppendixBGaussian::appendix_B.hasLaw_increment_heatKernel` | subgoal of Theorem 5.2, Appendix B: Gaussian increments | 0 |
| done | `Appendix.AppendixBGaussian::appendix_B.lintegral_past_increment` | subgoal of Theorem 5.2, Appendix B: independence of the past and Fubini | 0 |
| done | `Appendix.AppendixBGaussian::appendix_B.map_toLp_pi_gaussianReal` | subgoal of Theorem 5.2, Appendix B: Gaussian increments | 0 |
| done | `Appendix.AppendixBGaussian::appendix_B.measurable_heatKernel` | subgoal of Theorem 5.2, Appendix B: Gaussian increments | 0 |
| done | `Appendix.AppendixBLocal::appendix_B.exists_polar_ae_tendstoUniformlyOn_loc` | subgoal of Theorem 5.2, localization | 0 |
| done | `Appendix.AppendixBLocal::appendix_B.occupationSeminorm_eq_of_tendsto` | subgoal of eq. (18 | 0 |
| done | `Appendix.AppendixBLr::appendix_B.abs_integral_mul_piece_sub_le'` | subgoal of Theorem 5.2 / App. B the three sums for h in L^r, alternative proof | 0 |
| done | `Appendix.AppendixBLr::appendix_B.abs_intervalIntegral_sub_le` | subgoal of Theorem 5.2 / App. B the three sums for h in L^r, alternative proof | 0 |
| done | `Appendix.AppendixBLr::appendix_B.abs_mul_sub_mul_le` | subgoal of Theorem 5.2 / App. B the three sums for h in L^r, alternative proof | 0 |
| done | `Appendix.AppendixBLr::appendix_B.abs_sum_filter_sub_le` | subgoal of finite sums | 0 |
| done | `Appendix.AppendixBLr::appendix_B.exists_polar_ae_setLIntegral_lt_top` | subgoal of Appendix B, density step | 0 |
| done | `Appendix.AppendixBLr::appendix_B.exists_polar_ae_tendstoUniformlyOn_Lr` | subgoal of Theorem 5.2, Appendix B, density step: the three convergences for h in L^r | 0 |
| done | `Appendix.AppendixBLr::appendix_B.integrable_mul_piece` | subgoal of Theorem 5.2 / App. B the three sums for h in L^r, alternative proof | 0 |
| done | `Appendix.AppendixBLr::appendix_B.lintegral_enorm_rpow_ne_top` | subgoal of L^r membership as a finite lintegral | 0 |
| done | `Appendix.AppendixBLr::appendix_B.tendstoUniformlyOn_of_approx_limsup` | subgoal of Appendix B, density step, the eps/3 argument with eq. (41 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.heatKernel_nonneg` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.lintegral_mul_piece_rpow_le` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.lintegral_occupationReward_le` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.lintegral_qvReward_le` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.lintegral_timeIntegral_heat_translate` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.lintegral_timeReward_le` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.measurable_heatKernel_uncurry` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.measurable_piece` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.measurable_piece_zero_uncurry` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.piece_add` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBMoments::appendix_B.rpow_mul_heatKernel_le_time` | subgoal of Theorem 5.2, Appendix B, eq. (36 | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.ae_tendsto_sup_sum_sub_condExp` | subgoal of Theorem 5.2, Appendix B, eq. (40 | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.condExp_toReal_ae_eq` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.enorm_toReal_le` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.finSeq_fin` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.le_one_add_rpow` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.lintegral_ne_top_of_rpow` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.lintegral_ne_top_of_tsum` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.measurable_rewardMean` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.measurable_reward_naturalSigma` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.memLp_finSeq` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.memLp_toReal_of_lintegral_rpow` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.ofReal_abs_le_iSup` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.partFiltration_of_lt` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.partFiltration_succ_of_lt` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.rewardMean_le` | subgoal of conditional means, before eq. (41 | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.rpow_setLIntegral_le` | subgoal of Hölder/Jensen on an interval | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.setLIntegral_reward_eq` | subgoal of Markov property | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.setLIntegral_timeIntegral_eq` | subgoal of Markov property for time integrals | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.stronglyMeasurable_finSeq` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.sum_range_eq_sum_fin` | subgoal of Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |
| done | `Appendix.AppendixBOriginal::appendix_B_original.timeIntegral_rpow_le` | subgoal of Jensen before eq. (41 | 0 |
| done | `Appendix.AppendixBSmooth::appendix_B.abs_grid_sub_integral_le` | subgoal of Theorem 5.2, Appendix B, Riemann sums | 0 |
| done | `Appendix.AppendixBSmooth::appendix_B.tendstoUniformlyOn_of_monotoneOn` | subgoal of Theorem 5.2, Appendix B, uniformity in `t`; Pólya's theorem | 0 |
| done | `Appendix.AppendixBSmooth::appendix_B.tendstoUniformlyOn_sum_weighted` | subgoal of Theorem 5.2, Appendix B, weighted right-endpoint sums, uniformly in `t` | 0 |
| done | `Appendix.AppendixBSmooth::appendix_B.tendsto_sum_weighted` | subgoal of Theorem 5.2, Appendix B, weighted right-endpoint sums at a fixed time | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.abs_integral_mul_piece_sub_le` | subgoal of Appendix B, smooth case, right-endpoint comparison | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.ae_tendsto_sum_sq` | subgoal of Brownian quadratic variation, trace | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.continuousOn_path` | subgoal of Appendix B: Brownian paths are continuous on `[0, T]` | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.norm_sq_eq_sum_inner` | subgoal of Theorem 5.2 / App. B the three sums for continuous h, alternative proof | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.norm_sub_right_le_of_mem` | subgoal of eq. (7 | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.piece_eq_zero_of_notMem` | subgoal of eq. (7 | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.tendstoUniformlyOn_occupation_of` | subgoal of Appendix B, smooth case: occupation sums vs right-endpoint quadratic sums | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.tendsto_mesh_of_meshSummable` | subgoal of eq. (16 | 0 |
| done | `Appendix.AppendixBSmoothSums::appendix_B.tendsto_sum_cells` | subgoal of Riemann sums | 0 |
| done | `Appendix.AppendixBSums::appendix_B.heatKernel_le_of_le` | subgoal of Theorem 5.2, Appendix B, eq. (38 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.heatSemigroup_le_of_le` | subgoal of Theorem 5.2, Appendix B, eq. (38 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.lintegral_B_heatTime` | subgoal of Theorem 5.2, Appendix B, eq. (37 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.measurable_heatSemigroup_uncurry` | subgoal of Theorem 5.2, Appendix B, eq. (37 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.setLIntegral_Ioc_add` | subgoal of Theorem 5.2, Appendix B, eq. (38 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.sum_lintegral_reward_le` | subgoal of Theorem 5.2, Appendix B, eqs. (37 | 0 |
| done | `Appendix.AppendixBSums::appendix_B.sum_setLIntegral_heat_le` | subgoal of Theorem 5.2, Appendix B, eq. (38 | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.abs_timeFluct_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.ae_limsup_sum_heatMean_le` | subgoal of Theorem 5.2, Appendix B, alternative proof: `∑_i k_i(G | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.ae_tendsto_sum_timeFluct_min` | subgoal of Theorem 5.2, Appendix B, alternative proof, bounded part of the time-integral comparison | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.heatMean_add` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.heatMean_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.heatMean_mono` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.heatSemigroup_le_const` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.integral_mul_timeIntegral_eq_of_nonneg` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.integral_mul_timeIntegral_eq_real` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.integral_timeFluct_mul_timeFluct` | subgoal of Theorem 5.2, Appendix B, orthogonality | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.integral_timeFluct_sq_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.lintegral_sq_sum_timeFluct_le` | subgoal of Theorem 5.2, Appendix B, alternative proof | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.lintegral_timeIntegral_sq_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_heatMean` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_heatMean_naturalSigma` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_timeFluct` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_timeFluct_naturalSigma` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_timeIntegral` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.measurable_timeIntegral_naturalSigma` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.min_sq_le_rpow` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.sq_setLIntegral_le` | subgoal of Theorem 5.2, Appendix B, Cauchy–Schwarz on a set of times | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.timeIntegral_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.toReal_heatMean_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.AppendixBTimeFluct::appendix_B.toReal_timeIntegral_le` | subgoal of Theorem 5.2, Appendix B | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.abs_sum_cells_sub_le` | subgoal of Appendix B, Brownian QV, quadratic variation, deterministic step | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.ae_hasQuadraticVariation` | subgoal of Section 5.2, Appendix B: Brownian quadratic variation | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.ae_tendsto_discreteQV_inner` | subgoal of Appendix B, Brownian QV, quadratic variation in a fixed direction | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.ae_tendsto_discreteQV_inner_at` | subgoal of Appendix B, Brownian QV.6, fixed time | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.ae_tendsto_zero_of_tsum_lintegral_lt_top` | subgoal of Appendix B, Borel-Cantelli / Tonelli step | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.hasLaw_inner_increment` | subgoal of Appendix B, Brownian QV.3, law of `⟨B(t | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.integral_pow_four_gaussianReal` | subgoal of Appendix B, Brownian QV.1, fourth Gaussian moment | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.integral_sq_sub_sq_gaussianReal` | subgoal of Appendix B, Brownian QV.2, variance of a squared centred Gaussian | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.lintegral_discreteQV_sub_sq_le` | subgoal of Appendix B, quadratic variation of Brownian paths, variance step | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.monotone_discreteQV` | subgoal of Appendix B, Brownian QV.7 | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.norm_basisVec_add_sq` | subgoal of Appendix B | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.sum_sq_gap_le` | subgoal of Appendix B, Brownian QV.4 | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.sum_telescope` | subgoal of Appendix B, Brownian QV.5, telescoping over a partition | 0 |
| done | `Appendix.BrownianQuadraticVariation::appendix_B.tendsto_forall_of_rat` | subgoal of Appendix B, Brownian QV, quadratic variation, from rational times to all times | 0 |
| done | `Appendix.HeatKernel::heatKernel.integrableOn_Ioc` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.integrableOn_unitKernel` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.integral_le_potentialProfile_of_two_lt` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.integral_le_potentialProfile_one` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.integral_le_potentialProfile_two` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.le_inv_two_mul_add` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.HeatKernel::heatKernel.scaling` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.LemmaA1::lemma_A_1.integral_heatKernel_le` | subgoal of Appendix A, eq. (31 | 0 |
| done | `Appendix.LemmaA1::lemma_A_1.lintegral_brownianHitting.heatSemigroup_le` | subgoal of Lemma A.1, eq. (33 | 0 |
| done | `Appendix.LemmaA1::lemma_A_1.potentialProfile_nonneg` | subgoal of Appendix A, eq. (32 | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.besselCapacity_le_of_feasible` | subgoal of Lemma A.1, a feasible `h` bounds the capacity, Definition 2.7 | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.besselKernel_sub_comm` | subgoal of Lemma A.1, symmetry of the radial kernel | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.besselKernel_two_ge_log` | subgoal of Lemma A.1, `g_2` at the origin for `d = 2`, the logarithmic case of (4 | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.isBrownianPolar_of_nonpos` | subgoal of Lemma A.1, `T ≤ 0` | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.isNull_potential_eq_top` | subgoal of Lemma A.1, `E = {g_2 ⋆ |h| = ∞}` is `(2,1 | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.lintegral_le_norm_add_potential` | subgoal of Lemma A.1, the integral bound | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.lintegral_lt_top_of_le_one` | subgoal of Lemma A.1, `d ≤ 1` | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.nonnegPotential_congr_ae` | subgoal of Lemma A.1, the potential depends only on the a.e. class of `h`, `α ≠ 0` | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.nonnegPotential_const_mul` | subgoal of Lemma A.1, homogeneity of the potential | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.potentialProfile_le_besselKernel` | subgoal of Lemma A.1, `ν(|z| | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.potentialProfile_le_of_le` | subgoal of Lemma A.1, `ν` is bounded away from the origin, `d ≥ 1` | 0 |
| done | `Appendix.LemmaA1Steps::lemma_A_1.proof` | subgoal of Lemma A.1, assembly; same statement as `lemma_B_1` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.aux_mul` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.det_one` | subgoal of Lemma A.2, `d = 1` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.det_two` | subgoal of Lemma A.2, `d ≥ 2` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.heat_majorant_le` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.heat_majorant_le_one` | subgoal of Lemma A.2, `d = 1` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.integral_ball_rpow` | subgoal of Lemma A.2 proof, scaling of `∫_{B(0,ρ | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.le_majorant` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lintegral_exp_neg` | subgoal of Lemma A.2 proof, Gaussian integral | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lintegral_rpow_mul_exp_le` | subgoal of Lemma A.2 proof, in dimensions `d ≥ 2` the remaining integral admits a bound independent of the parameters, in scaled form | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lower_far` | subgoal of Lemma A.2 proof, lower bound on `[8τ, 16τ]` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lower_far'` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lower_near` | subgoal of Lemma A.2 proof, lower bound near the origin, integration over the time window `[|z|², 2|z|²]` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.lower_rpow` | subgoal of Lemma A.2, `d ≥ 2` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.majorant` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.measurable_majorant` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.norm_le_of_mem` | subgoal of Lemma A.2 proof, the support ball of the increment density lies inside the closed ball of radius `|u|` about the origin | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.occupationConstant_nonneg` | subgoal of Lemma A.2 proof, `c_d ≥ 0` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.piece_zero_le` | subgoal of Lemma A.2 proof, from the explicit formula for `L_{0,u}` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.rpow_mul_exp_le` | subgoal of Lemma A.2 proof, a polynomial factor is dominated by a Gaussian | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.rpow_mul_heatKernel_le` | subgoal of Lemma A.2 proof, Gaussian absorption with the cut-off `|u| ≥ |z|` | 0 |
| done | `Appendix.LemmaA2::lemma_A_2.w4` | subgoal of Lemma A.2 | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.exists_polar_ae_tendsto_fluct` | subgoal of Lemma C.1, martingale step, alternative route | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.heatSemigroup_one` | subgoal of Lemma C.1 | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.leftQvReward` | subgoal of Lemma C.1 | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.lintegral_reward_rpow_le` | subgoal of Lemma C.1, `E_x|D_i|^r` bound | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.lintegral_sq_incLaw` | subgoal of Lemma C.1, Gaussian second moment | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.lintegral_sq_rpow_le` | subgoal of Lemma C.1, Gaussian moment bound | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.measurable_leftQvReward` | subgoal of Lemma C.1 | 0 |
| done | `Appendix.LemmaC1::lemma_C_1.truncMean_le` | subgoal of Lemma C.1, conditional mean of `D_i` | 0 |
| done | `Appendix.SemigroupMaximal::semigroup_maximal.heatKernel_le_tsum` | subgoal of eq. (35 | 0 |
| done | `Appendix.SemigroupMaximal::semigroup_maximal.rpow_mul_pow_eq` | subgoal of eq. (35 | 0 |
| done | `Appendix.SemigroupMaximal::semigroup_maximal.setLIntegral_ball_le` | subgoal of eq. (35 | 0 |
| done | `Appendix.SemigroupMaximal::semigroup_maximal.summable_weights` | subgoal of eq. (35 | 0 |
| done | `Basic.Partition::Partition.gap_le_mesh` | subgoal of Assumption 1 mesh | 0 |
| done | `Basic.Partition::Partition.left_lt_right` | subgoal of Section 3 partitions | 0 |
| done | `Basic.Partition::Partition.mesh_nonneg` | subgoal of Assumption 1 mesh | 0 |
| done | `Basic.Partition::Partition.nonneg` | subgoal of Section 3 partitions | 0 |
| done | `Basic.Partition::Partition.right_le_mul_left` | subgoal of balanced partitions, ratio step | 0 |
| done | `Basic.Partition::Partition.sum_gap` | subgoal of Lemma A.1 proof, step 3: `∑_i Δ_i^n = T` | 0 |
| done | `Basic.Partition::Partition.t_mem` | subgoal of Section 3 partitions | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.IsNull.iUnion` | subgoal of Definition 2.7, countable unions | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.IsNull.one_two_of_two_one` | subgoal of Lemma A.1 proof, [AM71] | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.IsNull.one_two_of_two_p` | subgoal of Corollary 5.3 proof, [AM71] | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.ae_measure_singleton_eq_zero` | subgoal of Lemma A.1 proof, AM route, S5b: a finite measure on `ℝ^d`, `d ≥ 1`, has Lebesgue-null set of atoms. Sketch: the atoms are disjoint singletons of positive mass, so at most countably many, and singletons are Lebesgue-null | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_closedBall_le` | subgoal of [AM71] for `d ≥ 3`, H2: small balls have `(1,2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_empty_two` | subgoal of Lemma A.1 proof, AM route, S5d: the empty set has `(α, 2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_exceptional_le` | subgoal of Lemma A.1 proof, AM route, S6e, the exceptional set (Meyers 1970 Thm. 4, p. 261: strong convergence gives convergence of potentials off sets of small capacity | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_one_two_iUnion_of_monotone` | subgoal of Lemma A.1 proof, AM route, S6, Meyers 1970, Thm. 6 (p. 262: `A_i ↑ A` gives `C_{k,p}(A_i | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_one_two_le_two_one` | subgoal of Lemma A.1 proof, AM route, S5, the comparison on bounded open sets, after [AM71] Cor. 2.2 (p. 885 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselCapacity_one_two_superlevel_le` | subgoal of Lemma A.1 proof, AM route, S6a, Meyers 1970 Thm. 2 (p. 260 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_conv_eq_of_ne` | subgoal of Lemma A.1 proof, AM route, S0: the semigroup law `g_1 ⋆ g_1 = g_2` holds at every point off the origin. Sketch: both sides are given by the subordination integral in `δ`; Tonelli and the Gaussian convolution `e^{-π|·|²/δ₁} ⋆ e^{-π|·|²/δ₂}` reduce the left side to the profile integral defining `g_2(x | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_dim_zero` | subgoal of Lemma A.1 proof, AM route, S5c: on the point `ℝ⁰`, `g_α ≡ 1`, since `∫ g_α = ĝ_α(0 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_le_mul_of_norm_le_two_mul` | subgoal of Lemma A.1 proof, AM route, S3c, the doubling step in the proof of [AM71] Prop. 2.1, p. 880, `k(r | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_le_mul_of_one_le_norm` | subgoal of Lemma A.1 proof, AM route, S3d, the decay of `g_α` at infinity, [AM71] §1, p. 878, `g_α(x | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_le_of_norm_le` | subgoal of Lemma A.1 proof, AM route, S2a: `g_α` is radially nonincreasing, `|z| ≤ |w|`, `z ≠ 0` gives `g_α(w | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_one_ge_rpow` | subgoal of [AM71] for `d ≥ 3`, H1: near the origin the kernel `g_1` is bounded below by the Riesz kernel, `g_1(z | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_slice_le` | subgoal of Definition 2.7 LSC, step 1: the subordination integrand `e^{-π|z|²/δ} e^{-δ/(4π | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_two_le_rpow` | subgoal of [AM71] for `d ≥ 3`, H2a: the kernel `g_2` is dominated by the Newtonian kernel, `g_2(z | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.besselKernel_two_le_zero` | subgoal of [AM71] in dimensions `d ≤ 2`, L1: for `d ≤ 1` the kernel `g_2` is largest at the origin, hence bounded | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.continuousAt_besselKernel` | subgoal of Lemma A.1 proof, AM route, S3a, [AM71] §1, p. 878 (`g_α` is continuous off the origin | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.eLpNorm_rpow_eq` | subgoal of Definition 2.7, countable subadditivity, step 2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.eLpNorm_sub_sq_add_four_mul_eLpNorm_midpoint_sq` | subgoal of Lemma A.1 proof, AM route, S6b, the parallelogram law in `L^2` (behind the uniqueness in Meyers 1970 Thm. 9, p. 264 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.energy_le_liminf` | subgoal of Lemma A.1 proof, AM route, S4b, after Meyers 1970, Lemma 1 (p. 259: `k(ν, μ | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.energy_le_lintegral_of_isMin` | subgoal of Lemma A.1 proof, AM route, S4d, after Meyers 1970, the variational inequality of Thm. 9 (p. 264 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.eq_empty_of_isNull_two_one_low` | subgoal of [AM71] in dimensions `d ≤ 2`, L2: for `d ≤ 1` only `∅` is `(2,1 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.eq_empty_of_isNull_two_p_low` | subgoal of [AM71] in dimensions `d ≤ 2`, P3: for `p > 1` only `∅` is `(2,p | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_cone_partition` | subgoal of Lemma A.1 proof, AM route, S2c, the cone cover in the proof of [AM71] Thm. 2.3, p. 884: `ℝ^d` is a finite disjoint union of measurable cones of aperture `π/3` with vertex `0`; two points of one cone with `|y| ≤ |z|` satisfy `|z - y| ≤ |z|`. Sketch: cover the unit sphere by finitely many caps of angular radius `π/6` (compactness | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_cover_of_hausdorff_null` | subgoal of [AM71] for `d ≥ 3`, H3: an `𝓗^s`-null set, `s > 0`, has countable covers by closed balls of radii `r_n ≤ 1` with `∑ r_n^s` arbitrarily small | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_disjoint_cover` | subgoal of [AM71] for `d ≥ 3`, H2e, Vitali covering: if each `x ∈ S` carries a radius `0 < r(x | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_equilibrium` | subgoal of Lemma A.1 proof, AM route, S4, Gauss–Frostman after Meyers 1970: existence of the `c_{k,p}`-capacitary distribution, Thm. 13 (p. 272; AM Prop. 1.8 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_exhaustion` | subgoal of Lemma A.1 proof, AM route, S8, exhaustion: an open set is the increasing union of bounded open sets whose closures lie inside it. Sketch: `K_j = {x : |x| < j, closedBall(x, 1/(j+1 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_fast_limit` | subgoal of Lemma A.1 proof, AM route, S6d, completeness of `L^2` (Meyers 1970 Thm. 4, p. 261, uses a fast subsequence | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_feasible_lt` | subgoal of Definition 2.7, countable subadditivity, step 5 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_isGδ_isNull` | subgoal of Definition 2.7, outer regularity of null sets | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_isOpen_superset_of_isNull_two_one` | subgoal of Lemma A.1 proof, AM route, S7, the outer step: a `(2,1 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_probabilityMeasure_energy_lt_top` | subgoal of Lemma A.1 proof, AM route, S4c, our own argument (Meyers 1970 Thm. 15, p. 275, characterizes compact sets of infinite capacity instead | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_tendsto_probabilityMeasure_of_isCompact` | subgoal of Lemma A.1 proof, AM route, S4a, after Meyers 1970, proof of Thm. 13 (p. 272; AM Prop. 1.8 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.exists_test_functions_cauchy` | subgoal of Lemma A.1 proof, AM route, S6c, the minimal-norm argument (Meyers 1970 Thm. 9, p. 264, and its second Corollary, p. 265, in Hilbert-space form | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.hausdorffMeasure_eq_zero_of_covers` | subgoal of [AM71] for `d ≥ 3`, H2f: `𝓗^s(S | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.hausdorff_null_of_two_p` | subgoal of [AM71], `(2,p | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.iSup_rpow_le_tsum` | subgoal of Definition 2.7, countable subadditivity, step 4 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.iUnion_le` | subgoal of Definition 2.7, countable subadditivity [Fuk93] | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.integrableOn_besselKernel_slice` | subgoal of Lemma A.1 proof, AM route, S0d, our own step: off the origin the subordination integrand of `g_α` is integrable in `δ`; by `e^{-u} ≤ d!/u^d` it is dominated by a constant times `δ^{(α+d | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.isNull_empty_two` | subgoal of Definition 2.7, L3: the empty set is `(α,2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.isNull_one_two_of_hausdorff` | subgoal of [AM71], `𝓗^{d-2}`-null sets are `(1,2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.le_lintegral_ae_of_isMin` | subgoal of Lemma A.1 proof, AM route, S4e, after Meyers 1970, Thm. 16(ii | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_Ioi_rpow_neg_half_mul_comp_add` | subgoal of Lemma A.1 proof, AM route, S0b, our own step: for measurable `F ≥ 0`, `∫_0^∞ ∫_0^∞ a^{-1/2} b^{-1/2} F(a + b | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_Ioo_beta_half` | subgoal of Lemma A.1 proof, AM route, S0a, our own step: the Beta integral `B(1/2, 1/2 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_Ioo_rpow_neg_half_mul_sub` | subgoal of Lemma A.1 proof, AM route, S0b1, our own step: the scaled Beta integral `∫_0^s a^{-1/2} (s - a | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_ball_besselKernel_le` | subgoal of Lemma A.1 proof, AM route, S3b, the hypothesis of [AM71] Prop. 2.1 for `k = g_α`, `k(r | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_besselKernel_reflect_le` | subgoal of Lemma A.1 proof, AM route, S2b, the reflection lemma [AM71] (2.8 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_besselKernel_two_eq` | subgoal of Lemma A.1 proof, AM route, S5a, Tonelli and S0: off the atoms of `ν`, `g_2 ⋆ ν = g_1 ⋆ (g_1 ⋆ ν | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_besselKernel_two_rpow_lt_top` | subgoal of [AM71] in dimensions `d ≤ 2`, P1: `g_2 ∈ L^q` for every `1 ≤ q < ∞`: Minkowski's integral inequality over the subordination formula, with P1a and P1b | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_closedBall_le_holder` | subgoal of [AM71] for `d ≥ 3`, H2c: Hölder on a ball, `∫_B f ≤ |B|^{1 - 1/p} (∫_B f^p | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_exp_mul_exp_sub` | subgoal of Lemma A.1 proof, AM route, S0c, our own step: Gaussian convolution, for `a, b > 0`, `∫ e^{-π|x-y|²/a} e^{-π|y|²/b} dy = (ab/(a+b | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_exp_slice_rpow` | subgoal of [AM71] in dimensions `d ≤ 2`, P1a: Gaussian slice in `L^q`, `∫ e^{-qπ|x|²/δ} dx = (δ/q | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_far_le` | subgoal of [AM71] for `d ≥ 3`, H2b: the far part of `g_2 ⋆ f` is controlled by `‖f‖_p`. Sketch: Hölder with exponents `p' , p`; on `|z| > 1`, `g_2 ≤ g_2(e | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_le_of_mem_support_of_isMin` | subgoal of Lemma A.1 proof, AM route, S4f, the inequality of Meyers 1970, Corollary to Thm. 16 (p. 278; AM Prop. 1.9(iii | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_potential_le_of_le_on_support` | subgoal of Lemma A.1 proof, AM route, S2, the boundedness principle [AM71] Thm. 2.3, pp. 883–884, at `p = 2`, `k_1 = k_2 = g_1`: there is `Q` depending only on `d` such that `u = g_1 ⋆ (g_1 ⋆ ν | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_potential_le_of_nearer` | subgoal of Lemma A.1 proof, AM route, S2e, the bisector step in the proof of [AM71] Thm. 2.3, p. 884: if a finite `ν` is carried by `{w : |w - x'| ≤ |w - x|}` then `g_1 ⋆ (g_1 ⋆ ν | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_potential_two_le_of_balls` | subgoal of [AM71] for `d ≥ 3`, H2d, the key estimate: if `∫_{B(x, 2^{-k} | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_profile_rpow_lt_top` | subgoal of [AM71] in dimensions `d ≤ 2`, P1b: the Minkowski bound is finite, `∫_0^∞ e^{-δ/(4π | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lintegral_smul_besselKernel_le` | subgoal of Lemma A.1 proof, AM route, S3e, the bound `ψ_ε ⋆ g_α ≤ Q g_α` in the proof of [AM71] Prop. 2.1, p. 880, for `Γ_ε = ε Γ` with `Γ ⊆ B(0,1 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lowerSemicontinuous_besselKernel` | subgoal of Definition 2.7 LSC, step 2: `g_α` is lower semicontinuous, as an `ℝ≥0∞`-valued function: at points where a dominating integrable slice exists (`z = 0` with an integrable slice, or `z ≠ 0` using an a.e.-integrable slice at smaller radius from `besselKernel.integrable_uncurry` | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.lowerSemicontinuous_nonnegPotential` | subgoal of Definition 2.7, the potential of `h ≥ 0` is lower semicontinuous for `α > 0`: Fatou, `g_α` is continuous off `0` and lower semicontinuous at `0` | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.mass_le_mul_besselCapacity_two_one` | subgoal of Lemma A.1 proof, AM route, S1, duality: if `ν` is a finite measure carried by `L` and `g_2 ⋆ ν ≤ M < ∞` a.e., then `ν(ℝ^d | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.measurePotential_reflect_le` | subgoal of Lemma A.1 proof, AM route, S2d, the step "`g_1 ⋆ ν_i` is larger on that side" in the proof of [AM71] Thm. 2.3, p. 884: if a finite `ν` is carried by the half-space `P₊ = {⟪w, e⟫ ≥ c}` then `g_1 ⋆ ν(σ y | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.mono` | subgoal of Definition 2.7, L4.1: the capacity is monotone in the set | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.nonnegPotential_mono_ae` | subgoal of Definition 2.7, countable subadditivity, step 1 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.nonnegPotential_two_le_holder` | subgoal of [AM71] in dimensions `d ≤ 2`, P2: Hölder, `g_2 ⋆ h (x | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.norm_sub_le_max_of_mem_closure` | subgoal of Lemma A.1 proof, AM route, S2f, our own step for the closed cones used in the proof of [AM71] Thm. 2.3, p. 884: the cone inequality of S2c passes to the closure, `y, z ∈ closure C` gives `|z - y| ≤ max(|y|, |z| | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.one_le_lintegral_besselKernel_of_ae` | subgoal of Lemma A.1 proof, AM route, S3, the cone lemma [AM71] Prop. 2.1, pp. 879–880: if `g_α ⋆ f ≥ 1` a.e. on an open set `U` (`f ≥ 0` | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.one_le_of_toReal_eq_zero` | subgoal of Definition 2.7, countable subadditivity, step 3 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.one_le_potential_of_not_mem_exceptional` | subgoal of Lemma A.1 proof, AM route, S6f, the limit tests the union off the exceptional set (Meyers 1970 Thm. 6, p. 262, via Thm. 5 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.one_two_of_two_p_low` | subgoal of [AM71] in dimensions `d ≤ 2`, `(2,p | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.supFn` | subgoal of Definition 2.7, countable subadditivity, step 6 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.supFn_props` | subgoal of Definition 2.7, countable subadditivity, step 6 | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.tendsto_lintegral_smul_besselKernel` | subgoal of Lemma A.1 proof, AM route, S3f, `ψ_ε ⋆ g_α(x | 0 |
| done | `Bessel.BesselCapacity::besselCapacity.volume_univ_dim_zero` | subgoal of Lemma A.1 proof, AM route, S5e: Lebesgue measure on the point `ℝ⁰` has total mass `1` | 0 |
| done | `Bessel.BesselKernel::besselKernel.asymptotic_origin` | subgoal of Definition 2.4 | 0 |
| done | `Bessel.BesselKernel::besselKernel.fourier_eq` | subgoal of Definition 2.4 | 0 |
| done | `Bessel.BesselKernel::besselKernel.fourier_fubini` | subgoal of Definition 2.4, Fourier transform step 2: Fubini | 0 |
| done | `Bessel.BesselKernel::besselKernel.fourier_slice` | subgoal of Definition 2.4, Fourier transform step 1: Gaussian Fourier transform | 0 |
| done | `Bessel.BesselKernel::besselKernel.integrable` | subgoal of Definition 2.4 | 0 |
| done | `Bessel.BesselKernel::besselKernel.integrableOn_profile` | subgoal of Definition 2.4, integrability step 2: Gamma-type profile | 0 |
| done | `Bessel.BesselKernel::besselKernel.integrable_uncurry` | subgoal of Definition 2.4, integrability step 3: Tonelli | 0 |
| done | `Bessel.BesselKernel::besselKernel.integral_comp_div` | subgoal of Definition 2.4, behaviour at the origin, step 1: substitution `δ = a/u` | 0 |
| done | `Bessel.BesselKernel::besselKernel.integral_exp_slice` | subgoal of Definition 2.4, integrability step 1: Gaussian slice | 0 |
| done | `Bessel.BesselKernel::besselKernel.integral_profile_exp` | subgoal of Definition 2.4, Fourier transform step 3: Gamma integral | 0 |
| done | `Bessel.BesselKernel::besselKernel.mul_eq_integral` | subgoal of Definition 2.4, behaviour at the origin, step 2: rescaled kernel | 0 |
| done | `Bessel.BesselKernel::besselKernel.nonneg` | subgoal of Definition 2.4 | 0 |
| done | `Bessel.BesselKernel::besselKernel.tendsto_integral` | subgoal of Definition 2.4, behaviour at the origin, step 3: dominated convergence | 0 |
| done | `Bessel.BesselSpace::BesselSpace.aestronglyMeasurable_potential` | subgoal of Definition 2.5, Young: `g_α ⋆ f` is a.e. strongly measurable | 0 |
| done | `Bessel.BesselSpace::BesselSpace.eLpNorm_potential_le` | subgoal of Definition 2.5, Young's inequality | 0 |
| done | `Bessel.BesselSpace::BesselSpace.enorm_potential_le` | subgoal of Definition 2.5, Young: pointwise bound `|g_α ⋆ f(x | 0 |
| done | `Bessel.Capacitability::besselCapacity.ballCapacity` | subgoal of P1.3; `B_{1,2}` as a Choquet capacity on `closedBall 0 R` for the paving of closed sets | 0 |
| done | `Bessel.Capacitability::besselCapacity.besselCapacity_iUnion_exceptional_le` | subgoal of P1.2j; exceptional sets have small capacity | 0 |
| done | `Bessel.Capacitability::besselCapacity.cauchySeq_admissible` | subgoal of P1.2e; near-optimal admissible functions are Cauchy | 0 |
| done | `Bessel.Capacitability::besselCapacity.cauchySeq_of_sq_dist_le` | subgoal of P1.2e3; a Cauchy criterion | 0 |
| done | `Bessel.Capacitability::besselCapacity.dist_toLp_sq` | subgoal of P1.2e2; `L²` distance of the classes | 0 |
| done | `Bessel.Capacitability::besselCapacity.eLpNorm_rpow_two_eq_ofReal_integral` | subgoal of P1.2e0; `L²` norm as a real integral | 0 |
| done | `Bessel.Capacitability::besselCapacity.eLpNorm_sq_le_of_tendsto` | subgoal of P1.2h; the limit's norm | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_admissible_lt` | subgoal of P1.2a; unfolding the infimum | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_admissible_seq` | subgoal of P1.2n; near-optimal admissible sequence | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_ball_ne_zero` | subgoal of P1.6; reduction to a ball | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_fast_subseq` | subgoal of P1.2g; fast subsequence | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_isCompact_of_ball` | subgoal of P1.5; capacitability in a ball | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_isOpen_lt_of_isCompact` | subgoal of P1.1a; outer regularity, [AH96, Prop 2.3.5] | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_subset_of_antitone_isCompact` | subgoal of P1.1b; compactness | 0 |
| done | `Bessel.Capacitability::besselCapacity.exists_tendsto_of_cauchySeq` | subgoal of P1.2f; completeness of `L²` with a nonnegative Borel limit | 0 |
| done | `Bessel.Capacitability::besselCapacity.iInter_antitone_isCompact` | subgoal of P1.1 | 0 |
| done | `Bessel.Capacitability::besselCapacity.iUnion_monotone` | subgoal of P1.2 | 0 |
| done | `Bessel.Capacitability::besselCapacity.integral_sq_half_sub` | subgoal of P1.2d; parallelogram law in `L²` | 0 |
| done | `Bessel.Capacitability::besselCapacity.integral_sq_half_sub_le` | subgoal of P1.2e1; the uniform-convexity estimate | 0 |
| done | `Bessel.Capacitability::besselCapacity.isClosed_of_mem_countableInfClosure` | subgoal of P1.5a | 0 |
| done | `Bessel.Capacitability::besselCapacity.isCompact_image_ball` | subgoal of P1.3a; closed subsets of the ball are compact in `ℝ^d` | 0 |
| done | `Bessel.Capacitability::besselCapacity.isPavingAnalytic_ball` | subgoal of P1.4; Borel sets are analytic for the closed paving of the ball | 0 |
| done | `Bessel.Capacitability::besselCapacity.le_add_of_admissible_off` | subgoal of P1.2m; admissible off an exceptional set | 0 |
| done | `Bessel.Capacitability::besselCapacity.le_midpoint` | subgoal of P1.2c; midpoints stay admissible | 0 |
| done | `Bessel.Capacitability::besselCapacity.le_of_admissible` | subgoal of P1.2l; an admissible function bounds the capacity | 0 |
| done | `Bessel.Capacitability::besselCapacity.nonnegPotential_add` | subgoal of P1.2b; potentials are additive | 0 |
| done | `Bessel.Capacitability::besselCapacity.nonnegPotential_le_add_abs_sub` | subgoal of P1.2i; potentials are subadditive under perturbation | 0 |
| done | `Bessel.Capacitability::besselCapacity.one_le_nonnegPotential_off_exceptional` | subgoal of P1.2k; the limit is admissible off the exceptional set | 0 |
| done | `Bessel.Capacitability::besselCapacity.tendsto_tsum_quarter_pow` | subgoal of P1.2o; geometric tails vanish | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.besselCapacity_le_inv_of_ae` | subgoal of P2.1a; the test-function step of S5, `besselCapacity_one_two_le_two_one` | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.energy_le_of_tendsto` | subgoal of P2.6; S4b | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.exists_probabilityMeasure_energy_le` | subgoal of P2.1; S4 + P2.1a | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.exists_seq_energy_le` | subgoal of P2.3; P2.1, P2.2a–c | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.exists_tendsto_of_cthickening` | subgoal of P2.5; S4a, P2.4, P2.2d | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.iInter_cthickening_eq` | subgoal of P2.2d | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.measure_compl_eq_zero_of_tendsto` | subgoal of P2.4; portmanteau | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.nonempty_of_besselCapacity_ne_zero` | subgoal of P2.2a | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.subset_interior_cthickening` | subgoal of P2.2c | 0 |
| done | `Bessel.FiniteEnergy::besselCapacity.volume_cthickening_pos` | subgoal of P2.2b | 0 |
| done | `Bessel.HittingSteps::brownianHitting.P_eq_map_add` | subgoal of Thm 4.2.1 route, M5.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.P_eq_map_shift` | subgoal of [Fuk93, Thm 4.2.1] route, M4.4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.abs_heatConv_le` | subgoal of O2.7j | 0 |
| done | `Bessel.HittingSteps::brownianHitting.abs_integral_mul_le_norm_toLp` | subgoal of O2.12b | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_B_zero` | subgoal of Thm 4.2.1 route, M1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_eq_zero_of_forall_le` | subgoal of Thm 4.2.1 route, G3; Chebyshev | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_eventually_small_maximal` | subgoal of Thm 4.2.1 route, O3.4e; Borel–Cantelli with the maximal bound O3.4c | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_hitting_horizon_mono` | subgoal of Thm 4.2.1 route, P3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_nonneg_of_integral_mul_nonneg` | subgoal of [Fuk93, Thm 4.2.1] route, O2.3; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.ae_restrict_one_le_of_tendsto` | subgoal of O1.4; closedness of the obstacle constraint | 0 |
| done | `Bessel.HittingSteps::brownianHitting.analyticSet_hitEvent` | subgoal of Thm 4.2.1 route, P4.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.capOneOpen_superlevel_le` | subgoal of Thm 4.2.1 route, C4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.coord_sum_smul_basisVec` | subgoal of O2.10b, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.dyadicStopped_eq_sum` | subgoal of Thm 4.2.1 route, E10a; the stopped value as a finite sum | 0 |
| done | `Bessel.HittingSteps::brownianHitting.eLpNorm_two_sq` | subgoal of Thm 4.2.1 route, C3.2.0; bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.energyOne_const_smul` | subgoal of Thm 4.2.1 route, C4.2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.energyOne_eq_ofReal` | subgoal of O2.1b, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.energyOne_potential_le` | subgoal of Thm 4.2.1 route, C3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.energy_pair_fourier` | subgoal of [Fuk93, Thm 4.2.1] route, O2.9; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.eqPotT_le_of_isOneExcessive` | subgoal of Thm 4.2.1 route, E10; minimality of the equilibrium potential | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_bounds_measure_image_ge` | subgoal of Thm 4.2.1 route, P4.2d | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_compact_subset_measure_ge` | subgoal of Thm 4.2.1 route, P4.2f; Lusin–Choquet | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_energy_minimizer` | subgoal of [Fuk93, Thm 4.2.1] route, O1; projection onto a closed convex set of `H¹` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_isOneExcessive_majorant` | subgoal of Thm 4.2.1 route, O5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_isOneExcessive_version` | subgoal of [Fuk93, Thm 4.2.1] route, O3; excessive regularization `v = sup_{t > 0} e^{-t} P_t w` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_open_capOneOpen_lt` | subgoal of Thm 4.2.1 route, C5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_open_lintegral_eqPotT_lt` | subgoal of Thm 4.2.1 route, G2; capacity zero gives equilibrium potentials tending to `0` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.exists_weakGradient_potential_one` | subgoal of Thm 4.2.1 route, C3.1; Theorem 2.6 with `k = 1`, `p = 2` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.firstHit_mem_Icc` | subgoal of Thm 4.2.1 route, E3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourierInv_eq_integral_exp` | subgoal of O2.4a, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourier_L2_heatConv` | subgoal of [Fuk93, Thm 4.2.1] route, O2.7; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourier_ae_eq_L2` | subgoal of [Fuk93, Thm 4.2.1] route, O2.4; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourier_heatConv` | subgoal of [Fuk93, Thm 4.2.1] route, O2.7f | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourier_heatKernel` | subgoal of [Fuk93, Thm 4.2.1] route, O2.7b; standard | 0 |
| done | `Bessel.HittingSteps::brownianHitting.fourier_isWeakDerivative` | subgoal of [Fuk93, Thm 4.2.1] route, O2.5; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatConv_facts_of_compact` | subgoal of O2.10a, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatKernel_eq_cexp` | subgoal of O2.7a, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatKernel_mul_eq` | subgoal of Thm 4.2.1 route, O3.2b; completing the square | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatKernel_nonneg` | subgoal of O2.7h, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatKernel_sub_comm` | subgoal of O2.7c, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatSemigroup_add` | subgoal of Thm 4.2.1 route, O3.2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatSemigroup_antitone_of_supermedian` | subgoal of Thm 4.2.1 route, O3.5; supermedian functions decay along the semigroup | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatSemigroup_eq_lintegral_scaled` | subgoal of Thm 4.2.1 route, O3.3b; translation and Brownian scaling `z = y + √t v` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatSemigroup_le_maximal` | subgoal of Thm 4.2.1 route, O3.4b; radially decreasing integrable kernel | 0 |
| done | `Bessel.HittingSteps::brownianHitting.heatSemigroup_ofReal_eq` | subgoal of [Fuk93, Thm 4.2.1] route, O2.15; bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.hitAfter_eq_preimage_shift` | subgoal of Thm 4.2.1 route, P2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.hitEvent_mono` | subgoal of Thm 4.2.1 route, G4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.hitPos_eq_iUnion` | subgoal of Thm 4.2.1 route, P1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.hitProb_le_eqPotT` | subgoal of Thm 4.2.1 route, E4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.iIndepFun_continuousMap` | subgoal of [Fuk93, Thm 4.2.1] route, M4.3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.iInter_closure_image_subset` | subgoal of Thm 4.2.1 route, P4.2c | 0 |
| done | `Bessel.HittingSteps::brownianHitting.indepFun_pi_of_iIndepFun` | subgoal of [Fuk93, Thm 4.2.1] route, M4.1; independence of vector functionals | 0 |
| done | `Bessel.HittingSteps::brownianHitting.indepFun_shift_past` | subgoal of [Fuk93, Thm 4.2.1] route, M4.2; weak Markov property of one coordinate | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_conj_mul_L2` | subgoal of O2.9a, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_heatConv` | subgoal of O2.7i | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_heatKernel` | subgoal of O2.7e, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_heatKernel_complex` | subgoal of O2.7d, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_heatKernel_mul_of_memLp` | subgoal of [Fuk93, Thm 4.2.1] route, O2.13b | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_prod_heatKernel` | subgoal of [Fuk93, Thm 4.2.1] route, O2.13d | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integrable_weight_conj_mul_fourier` | subgoal of O2.11a | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_Ioc_mul_exp_neg` | subgoal of O2.11d, calculus | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_conj_fourier_mul_fourier` | subgoal of [Fuk93, Thm 4.2.1] route, O2.8; Plancherel | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_conj_mul_fourier` | subgoal of O2.4b, our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_conj_mul_fourier_L2` | subgoal of O2.4c, our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_heatKernel` | subgoal of O2.7g, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_mul_conj_fderiv_of_isWeakDerivative` | subgoal of O2.5a, our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_mul_eq_fourier_of_compact` | subgoal of O2.11b | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_mul_fderiv_of_isWeakDerivative` | subgoal of [Fuk93, Thm 4.2.1] route, O2.2; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_mul_heatConv_comm` | subgoal of [Fuk93, Thm 4.2.1] route, O2.13; symmetry of `P_s` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.integral_mul_heatConv_eq_fourier` | subgoal of O2.11c | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isCompact_boundedSeqs` | subgoal of Thm 4.2.1 route, P4.2b | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isOneExcessive_top` | subgoal of Thm 4.2.1 route, O5.1; infinite-energy case | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isOpen_superlevel_nonnegPotential` | subgoal of Thm 4.2.1 route, C1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakDerivative_of_fourier` | subgoal of [Fuk93, Thm 4.2.1] route, O2.6; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakGradient_add` | subgoal of O1.2; linearity | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakGradient_congr_ae` | subgoal of O1.1; weak gradients are a.e. classes | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakGradient_const_smul` | subgoal of Thm 4.2.1 route, C4.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakGradient_heatConv` | subgoal of [Fuk93, Thm 4.2.1] route, O2.10; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.isWeakGradient_of_tendsto` | subgoal of O1.3; closedness of the graph of `∇` in `L² × L²` | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_B_eq_heatSemigroup` | subgoal of Thm 4.2.1 route, M2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_Lp_two_sq` | subgoal of O1.5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_ball_le_maximal` | subgoal of Thm 4.2.1 route, O3.4b.2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_enorm_sq_eq_ofReal` | subgoal of O2.1a, bookkeeping | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_eqPotT_sq_le` | subgoal of Thm 4.2.1 route, G1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_fin_prod_eq_prod` | subgoal of Thm 4.2.1 route, M2.2; Tonelli in `n` variables | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_gaussian_sub` | subgoal of Thm 4.2.1 route, O3.2a | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_heatKernel_mul_heatKernel` | subgoal of Thm 4.2.1 route, O3.2c; Chapman–Kolmogorov | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_heatKernel_one` | subgoal of Thm 4.2.1 route, O3.3a | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_ofReal_sq_le_energyOne` | subgoal of Thm 4.2.1 route, O5.2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_pi_prod_eq_prod` | subgoal of Thm 4.2.1 route, M2.3; Tonelli over a finite index type | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_potential_one_sq_schwartz` | subgoal of Thm 4.2.1 route, C3.2a; Plancherel for Schwartz data | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_sq_eq_of_ae_eq` | subgoal of Thm 4.2.1 route, O5.3; a.e. versions have the same square integral | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lintegral_weakGradient_sq_eq` | subgoal of Thm 4.2.1 route, C3.2d; uniqueness of the gradient | 0 |
| done | `Bessel.HittingSteps::brownianHitting.lowerSemicontinuous_heatSemigroup` | subgoal of Thm 4.2.1 route, O3.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.map_W_eval_eq_pi` | subgoal of Thm 4.2.1 route, M2.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.map_restrictPath` | subgoal of Thm 4.2.1 route, M3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.markov_property` | subgoal of [Fuk93, Thm 4.2.1] route, M4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.meas_maximal_gt_le` | subgoal of Thm 4.2.1 route, O3.4c; Hardy–Littlewood maximal inequality in `L²`, weak form | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measurableSet_hitEvent` | subgoal of Thm 4.2.1 route, E1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measurable_eqPotT` | subgoal of Thm 4.2.1 route, E5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measurable_firstHit` | subgoal of Thm 4.2.1 route, E2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measurable_lintegral_P` | subgoal of Thm 4.2.1 route, M5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measurable_of_eval` | subgoal of Thm 4.2.1 route, M0 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measure_image_eq_iSup_bounded` | subgoal of Thm 4.2.1 route, P4.2a; Lusin via inner compact approximation | 0 |
| done | `Bessel.HittingSteps::brownianHitting.measure_shift_preimage_eq_zero` | subgoal of Thm 4.2.1 route, P5; Markov property at time `s > 0` and absolute continuity of the law of `B(s | 0 |
| done | `Bessel.HittingSteps::brownianHitting.memLp_two_heatConv` | subgoal of O2.7k | 0 |
| done | `Bessel.HittingSteps::brownianHitting.memLp_two_heatConv_of_memLp` | subgoal of [Fuk93, Thm 4.2.1] route, O2.13c | 0 |
| done | `Bessel.HittingSteps::brownianHitting.memLp_two_heatKernel` | subgoal of [Fuk93, Thm 4.2.1] route, O2.13a | 0 |
| done | `Bessel.HittingSteps::brownianHitting.memLp_two_of_energyOne_lt_top` | subgoal of Thm 4.2.1 route, O4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.memLp_two_pair_of_energyOne` | subgoal of O1.6 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.minimizer_ae_nonneg` | subgoal of [Fuk93, Thm 4.2.1] route, O2.12; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.minimizer_heatConv_le` | subgoal of [Fuk93, Thm 4.2.1] route, O2.14; real supermedian inequality | 0 |
| done | `Bessel.HittingSteps::brownianHitting.minimizer_integral_sub_heatConv_nonneg` | subgoal of [Fuk93, Thm 4.2.1] route, O2.11; our own argument | 0 |
| done | `Bessel.HittingSteps::brownianHitting.minimizer_supermedian` | subgoal of [Fuk93, Thm 4.2.1] route, O2; Markovian contraction | 0 |
| done | `Bessel.HittingSteps::brownianHitting.minimizer_variational` | subgoal of [Fuk93, Thm 4.2.1] route, O2.1; variational inequality | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nonnegPotential_eq_ofReal_ae` | subgoal of Thm 4.2.1 route, C2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nonnegPotential_eq_ofReal_of_lt_top` | subgoal of Thm 4.2.1 route, C2.2 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nonnegPotential_lt_top_ae` | subgoal of Thm 4.2.1 route, C2.1 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.norm_toLp_heatConv_le` | subgoal of O2.12a | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nullMeasurableSet_hitEvent` | subgoal of [Fuk93, Thm 4.2.1] route, P4; analytic sets are universally measurable | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nullMeasurableSet_of_analyticSet` | subgoal of Thm 4.2.1 route, P4.2; Lusin's theorem [Kechris, *Classical Descriptive Set Theory*, Thm 21.10] | 0 |
| done | `Bessel.HittingSteps::brownianHitting.nullMeasurableSet_of_forall_compact` | subgoal of Thm 4.2.1 route, P4.2e | 0 |
| done | `Bessel.HittingSteps::brownianHitting.one_le_v_dyadicHit` | subgoal of Thm 4.2.1 route, E9 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.optional_stopping_dyadicHit` | subgoal of [Fuk93, Thm 4.2.1] route, E7 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.pi_gaussianReal_eq_withDensity` | subgoal of Thm 4.2.1 route, M2.4 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.plancherel_potential_one` | subgoal of [Fuk93, Thm 4.2.1] route, C3.2; Plancherel with the multiplier `(1 + 4π²|ξ|² | 0 |
| done | `Bessel.HittingSteps::brownianHitting.plancherel_potential_one_rieszStein` | subgoal of Thm 4.2.1 route, C3.2c; extension to `L²` by density | 0 |
| done | `Bessel.HittingSteps::brownianHitting.plancherel_potential_one_schwartz` | subgoal of Thm 4.2.1 route, C3.2b; the identity for Schwartz data | 0 |
| done | `Bessel.HittingSteps::brownianHitting.prod_gaussianPDF_eq_heatKernel` | subgoal of Thm 4.2.1 route, M2.5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.setOf_lt_heatKernel_eq_ball` | subgoal of Thm 4.2.1 route, O3.4b.1; the heat kernel is radially decreasing | 0 |
| done | `Bessel.HittingSteps::brownianHitting.shiftPath_ofCoords` | subgoal of [Fuk93, Thm 4.2.1] route, M4.5 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.supermartingale_of_isOneExcessive` | subgoal of [Fuk93, Thm 4.2.1] route, E6 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.tendsto_dyadicHit` | subgoal of Thm 4.2.1 route, E8 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.tendsto_heatSemigroup_ae` | subgoal of Thm 4.2.1 route, O3.4; approximate identity | 0 |
| done | `Bessel.HittingSteps::brownianHitting.tendsto_heatSemigroup_indicator` | subgoal of Thm 4.2.1 route, O3.3 | 0 |
| done | `Bessel.HittingSteps::brownianHitting.tendsto_heatSemigroup_of_approx` | subgoal of Thm 4.2.1 route, O3.4d; pointwise approximation | 0 |
| done | `Bessel.HittingSteps::brownianHitting.tendsto_heatSemigroup_of_continuous` | subgoal of Thm 4.2.1 route, O3.4a | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.ae_hitting_eq_zero_of_isNull` | subgoal of [Fuk93, Thm 4.2.1], capacity zero gives a.e. non-hitting | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.continuous_shiftPath` | subgoal of P0b | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_borel_hull_isBrownianPolar` | subgoal of P0; Borel hull, so Definition 2.8 and Fukushima's notion coincide | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_hitting_pos_of_energy` | subgoal of [Fuk93, Thm 4.2.1] route, P3; second-moment method after [MP, Thm 8.23], adapted to a fixed horizon and `B_{1,2}`, see `Bessel/SecondMoment.lean` | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_isCompact_besselCapacity_ne_zero` | subgoal of [Fuk93, Thm 4.2.1] route, P1; capacitability of `B_{1,2}`, [AH96, Thm 2.3.11] via Choquet's theorem | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_isCompact_disjoint_compl_lt` | subgoal of P0a; measurable hull + tightness of `ℙ_x` on the Polish space `C([0,T], ℝ^d | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_measurable_dominating_hitProb` | subgoal of Thm 4.2.1 route, A2 | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.exists_measure_energy_lt_top` | subgoal of [Fuk93, Thm 4.2.1] route, P2; [AH96, Thm 2.2.7] proves it by the dual definition of capacity and minimax, we instead reuse Meyers' equilibrium measures, see `Bessel/FiniteEnergy.lean` | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.heatSemigroup_eq_zero_of_eq_zero` | subgoal of P0d; positivity of the heat kernel | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.hitAfter_eq_empty_of_lt` | subgoal of Thm 4.2.1 route, B1 | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.hitProb_le_of_subset_isOpen` | subgoal of Thm 4.2.1 route, A1 | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.iUnion` | subgoal of Definition 2.8, countable unions | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.iff_isNull` | subgoal of Definition 2.8, polar iff `(1, 2 | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.isNull_of_isBrownianPolar` | subgoal of [Fuk93, Thms 4.1.2, 4.2.1], polar sets have capacity zero | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.isNull_of_isBrownianPolar_of_measurableSet` | subgoal of [Fuk93, Thm 4.2.1] route, P4; the Borel case | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.measure_hitAfter_eq_zero` | subgoal of Thm 4.2.1 route, B2; Markov property at time `s` | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.measure_shiftPath_preimage_eq_heatSemigroup` | subgoal of P0c; Markov property at time `s` | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.mono` | subgoal of Definition 2.8, monotonicity | 0 |
| done | `Bessel.IsBrownianPolar::IsBrownianPolar.of_ae_hitting_eq_zero` | subgoal of Markov property at a small time `s` and absolute continuity of the law of `B(s | 0 |
| done | `Bessel.NonnegPotentialBasic::BesselSpace.nonnegPotential_const_mul` | subgoal of Definition 2.7, homogeneity of `g_α ⋆ h` | 0 |
| done | `Bessel.SecondMoment::brownianHitting.besselKernel_two_eq_lintegral_heatKernel` | subgoal of P3.1c; MP5; subordination | 0 |
| done | `Bessel.SecondMoment::brownianHitting.exists_le_lintegral_occupation` | subgoal of P3.3; MP2; first moment | 0 |
| done | `Bessel.SecondMoment::brownianHitting.exists_mem_dist_lt_of_mollified_ne_zero` | subgoal of P3.6a; MP7 | 0 |
| done | `Bessel.SecondMoment::brownianHitting.exists_near_of_occupation_ne_zero` | subgoal of P3.6b; MP7; P3.6a | 0 |
| done | `Bessel.SecondMoment::brownianHitting.heatKernel_ge` | subgoal of P3.1a; MP2 | 0 |
| done | `Bessel.SecondMoment::brownianHitting.heatKernel_le` | subgoal of P3.1b; MP4 | 0 |
| done | `Bessel.SecondMoment::brownianHitting.iInter_near_subset` | subgoal of P3.7b; MP7; compactness | 0 |
| done | `Bessel.SecondMoment::brownianHitting.isOpen_near` | subgoal of P3.7a; MP7 | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_B_mul_B_eq` | subgoal of P3.2b; MP4; P3.2a extended from indicators | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_Ioo_heatKernel_sub_le` | subgoal of P3.4b2; MP5; time shift | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_conv_mollified_sq_le` | subgoal of P3.4d; MP5; Jensen | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_f_B_mul_f_B_le` | subgoal of P3.4b3; MP4; P3.2b, M2, P3.1b | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_heatKernel_le_conv` | subgoal of P3.1d; MP5; truncated Green kernel | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_heatKernel_le_conv_of_eq_zero` | subgoal of P3.1e; MP5; dimension `0`, where P3.1d's diagonal is not null | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_mul_conv_eq_sq` | subgoal of P3.4c; MP5; Tonelli and `g_1(-v | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_mul_mollified` | subgoal of P3.3a; MP2; Tonelli | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_occupation_sq_eq` | subgoal of P3.4b4; MP3; P3.4a + Tonelli | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_occupation_sq_le` | subgoal of P3.4b; MP4; Tonelli, P3.2b, P3.1b | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_occupation_sq_le_energy` | subgoal of P3.4; MP5; second moment | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_sq_eq_two_mul` | subgoal of P3.4a; MP3; symmetrization | 0 |
| done | `Bessel.SecondMoment::brownianHitting.lintegral_sq_le_mul_measure_ne_zero` | subgoal of P3.5; MP6; Paley–Zygmund | 0 |
| done | `Bessel.SecondMoment::brownianHitting.measurable_B_uncurry` | subgoal of P3.4b1; joint measurability of the coordinate process | 0 |
| done | `Bessel.SecondMoment::brownianHitting.measurable_mollified` | subgoal of P3.4b0; measurability | 0 |
| done | `Bessel.SecondMoment::brownianHitting.measure_visit_pos` | subgoal of P3.7; MP7; P3.3–P3.6, P3.7a–b | 0 |
| done | `Bessel.SecondMoment::brownianHitting.setLIntegral_B_eq_heatSemigroup` | subgoal of P3.2a; MP4; M4 + M2 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.abs_rieszKernel_sub_le` | subgoal of Theorem 2.6, T2.6g, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.abs_rieszTransform_le_const` | subgoal of Theorem 2.6, T2.8a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ae_convolutionExistsAt_of_memLp` | subgoal of Theorem 2.6, T1.4b: `K ⋆ F` exists a.e. for `K ∈ L¹`, `F ∈ L^p`, `p ≥ 1`, by Young's inequality `‖ |K| ⋆ |F| ‖_p ≤ ‖K‖_1 ‖F‖_p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ae_eq_zero_of_fourier_eq_zero` | subgoal of Theorem 2.6, T1.3a: uniqueness of the Fourier transform on `L¹` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ae_exists_tendsto_rieszTruncation` | subgoal of Theorem 2.6, T2.9p, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ae_summable_stein` | subgoal of Theorem 2.6, T4.4d1: for `f ∈ L^p`, `p ≥ 1`, the Stein series `∑ A_m (g_{2m} ⋆ f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.aestronglyMeasurable_rieszTruncation` | subgoal of Theorem 2.6, T2.7b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.besselKernel_conv` | subgoal of Theorem 2.6, T1.3: the semigroup law `g_α ⋆ g_β = g_{α+β}` a.e. | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.bessel_norm_succ_le` | subgoal of Theorem 2.6, T6.6e: `‖F‖_{𝓛^p_{k+1}} ≲ ‖F‖_{W^{k+1,p}}`. With `F = g_k ⋆ f_0`, `∂_j F = g_k ⋆ h_j` (induction hypothesis | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.bessel_of_memW_one` | subgoal of Theorem 2.6, T5.3, our own argument; the paper cites [Ste70]: `W^{1,p} ⊂ 𝓛^p_1` with `‖F‖_{𝓛^p_1} ≤ C ‖F‖_{W^{1,p}}`: `F = g_1 ⋆ u`, `u = g_1 ⋆ F + ∑_j R_j T(∂_j F | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.bessel_succ_iff` | subgoal of Theorem 2.6, T6.4: `𝓛^p_{k+1} = g_1 ⋆ 𝓛^p_k` (T1.4 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.choose_half_mul_neg_one_pow` | subgoal of Theorem 2.6, T3.3b: `binom(1/2, m | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.contDiff_mollify` | subgoal of Theorem 2.6, T5.1e.2: `f ⋆ ψ` is smooth for locally integrable `f` and smooth compactly supported `ψ` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.contDiff_potential_schwartz` | subgoal of Theorem 2.6, T4.4a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.contDiff_testDeriv` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.continuous_integral_sin_div` | subgoal of Theorem 2.6, T2.4c3: `X ↦ ∫_0^X sin u / u du` is continuous | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.cotlar_rieszTruncation` | subgoal of Theorem 2.6, T2.9f, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.cotlar_rieszTruncation_ball` | subgoal of Theorem 2.6, T2.9g, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.czOperator_riesz_ofReal` | subgoal of Theorem 2.6, T2.6j1, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.dim_zero` | subgoal of Theorem 2.6, T7.1: dimension `d = 0`: `g_α = δ`, `𝓛^p_k = L^p = W^{k,p}` with equal norms | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.directions_add_single_perm` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_besselKernel` | subgoal of Theorem 2.6, T1.2: `‖g_α‖_1 = 1` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_globalMaximalFunction_le` | subgoal of Theorem 2.6, T2.9e, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_le_liminf_ennreal` | subgoal of Theorem 2.6, T2.9l, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_le_memW_norm` | subgoal of Theorem 2.6, T5.3a: any weak derivative of order `|α| ≤ k` is bounded in `L^p` by the Sobolev norm: `‖g‖_p ≤ ‖F‖_{W^{k,p}}` when `D^α F = g` weakly | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_le_of_dual` | subgoal of Theorem 2.6, T2.8c2, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_mollify_le` | subgoal of Theorem 2.6, T5.1e.13: Young's inequality for a probability density: `‖f ⋆ ψ‖_p ≤ ‖f‖_p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_nontangentialSup_le` | subgoal of Theorem 2.6, T2.9i, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_nontangentialSup_le_memLp` | subgoal of Theorem 2.6, T2.9m, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_potential_one_sub_le` | subgoal of Theorem 2.6, T5.3c: `g_1 ⋆` is a contraction on `L^p` for differences: `‖g_1 ⋆ a - g_1 ⋆ b‖_p ≤ ‖a - b‖_p`, `p ≥ 1` (Young, `‖g_1‖_1 = 1` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTransform_le_of_le_two` | subgoal of Theorem 2.6, T2.7: Marcinkiewicz interpolation between T2.6 and T2.5: `‖R_j f‖_p ≤ C_p ‖f‖_p` for `1 < p ≤ 2` (cf. Carleson's `RealInterpolation` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTransform_le_of_two_le` | subgoal of Theorem 2.6, T2.8: duality (T2.3, T2.7 at the conjugate exponent | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTransform_steinOperator_sub_le` | subgoal of Theorem 2.6, T5.3b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTruncation_le` | subgoal of Theorem 2.6, T2.9d, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTruncation_le_of_lt_two` | subgoal of Theorem 2.6, T2.7d, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_rieszTruncation_le_of_two_lt` | subgoal of Theorem 2.6, T2.9c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_steinOperator_le` | subgoal of Theorem 2.6, T3.4: `T` is bounded on `L^p`, `‖T f‖_p ≤ 2 ‖f‖_p` (Young, T1.2, T3.1, T3.2 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_two_le_of_fourier_multiplier` | subgoal of Theorem 2.6, T2.6b, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eLpNorm_two_rieszTransform_le` | subgoal of Theorem 2.6, T2.5: `L²` bound `‖R_j f‖_2 ≤ ‖f‖_2` (Plancherel, `|ξ_j|/|ξ| ≤ 1` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.enorm_ball_odd_sub_le` | subgoal of Theorem 2.6, T2.4d3c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.enorm_integral_mul_le` | subgoal of Theorem 2.6, T2.8c1, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.enorm_integral_mul_le_of_schwartz` | subgoal of Theorem 2.6, T2.8c3, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.enorm_mollify_rpow_le` | subgoal of Theorem 2.6, T5.1e.11: Jensen: `|(f ⋆ ψ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eq_of_isWeakDerivative_dim_zero` | subgoal of Theorem 2.6, T7.1e: on `ℝ⁰` the only multi-index is `0` and `D^0 F = F`: any weak derivative of `F` equals `F` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eq_potential_of_memW_one` | subgoal of Theorem 2.6, T6.5c, the identity inside T5.3: for `F ∈ W^{1,p}`, `p > 1`, with weak derivatives `D_j = ∂_j F`, `F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T D_j | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eq_potential_of_smooth` | subgoal of Theorem 2.6, T5.2: for smooth compactly supported `F`, `F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T (∂_j F | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.eq_potential_of_smooth_any_dim` | subgoal of Theorem 2.6, T5.2 in every dimension: for smooth compactly supported `F`, `F = g_1 ⋆ (g_1 ⋆ F + ∑_j R_j T(∂_j F | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_bound_integral_ball_rieszKernel_sin` | subgoal of Theorem 2.6, T2.5a, our own argument following [Ste70, Ch. II §4.2]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_bound_integral_sin_div` | subgoal of Theorem 2.6, T2.4c6: `∫_0^X sin u / u du` is bounded uniformly in `X` (T2.4c2, T2.4c3, T2.4c5 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_compactSupport_tendsto_memW` | subgoal of Theorem 2.6, T5.1d: cutoff step: compactly supported `W^{1,p}` functions are dense in `W^{1,p}`, `1 ≤ p < ∞` (multiply by `χ(·/R | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_cutoff_seq` | subgoal of Theorem 2.6, T5.1d.3: smooth cutoffs `η_n = χ(·/(n+1 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_eLpNorm_two_rieszTruncation_le` | subgoal of Theorem 2.6, T2.6c, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_eLpNorm_two_rieszTruncation_le_memLp` | subgoal of Theorem 2.6, T2.6f, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_eq_add_single` | subgoal of Theorem 2.6, T6.3d: every multi-index `α ≠ 0` is `β + e_j` for some `j`, `β` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_rep_of_norm_lt_top` | subgoal of Theorem 2.6, T6.6c: a finite `𝓛^p_α` norm comes from a representation `F = g_α ⋆ f`, `f ∈ L^p` (the infimum over the empty set is `∞` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_schwartz_potential_eq` | subgoal of Theorem 2.6, T1.6d: every Schwartz `ψ` is `g_α ⋆ φ` with `φ` Schwartz: `φ := Re 𝓕⁻¹((1 + 4π²|ξ|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_schwartz_tendsto` | subgoal of Theorem 2.6, T4.2: Schwartz functions are dense in `L^p`, `1 ≤ p < ∞` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_smooth_tendsto_memW` | subgoal of Theorem 2.6, T5.1: smooth compactly supported functions are dense in `W^{1,p}`, `1 ≤ p < ∞` (cutoff and mollification | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_smooth_tendsto_memW_of_hasCompactSupport` | subgoal of Theorem 2.6, T5.1e: mollification step: a compactly supported `W^{1,p}` function is a `W^{1,p}`-limit of smooth compactly supported functions `ρ_ε ⋆ F`, `1 ≤ p < ∞` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.exists_tendsto_of_approx` | subgoal of Theorem 2.6, T2.9o, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fderiv_mollify_single` | subgoal of Theorem 2.6, T5.1e.6: convolution commutes with weak derivatives: `∂_i (f ⋆ ψ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fderiv_potential_one_schwartz` | subgoal of Theorem 2.6, T4.1: for Schwartz `f`, `∂_j (g_1 ⋆ f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fderiv_potential_schwartz` | subgoal of Theorem 2.6, T4.1k, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourierInv_ae_eq_L2` | subgoal of Theorem 2.6, T2.5g, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_eq_integral_exp` | subgoal of Theorem 2.6, T1.5a: Mathlib's `𝓕 g(ξ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_fderiv_basisVec` | subgoal of Theorem 2.6, T4.1j, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_ofReal_besselKernel` | subgoal of Theorem 2.6, T1.3b: Definition 2.4 in Mathlib's normalisation | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_potential` | subgoal of Theorem 2.6, T1.5: the Fourier transform of `g_α ⋆ f` for `f ∈ L¹` is `(1 + 4π²|ξ|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_rieszTransform` | subgoal of Theorem 2.6, T2.4: the Fourier multiplier of `R_j` is `-i ξ_j/|ξ|` (with `f̂(ξ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.fourier_steinOperator` | subgoal of Theorem 2.6, T3.5: the Fourier multiplier of `T` on `L¹` (T1.5, T3.3 with `t = (1 + 4π²|ξ|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasBoundedStrongType_czOperator_riesz` | subgoal of Theorem 2.6, T2.6j, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasCompactSupport_mollify` | subgoal of Theorem 2.6, T5.1e.3: `f ⋆ ψ` has compact support when `f` and `ψ` do | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasCompactSupport_testDeriv` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasFDerivAt_rieszKernel` | subgoal of Theorem 2.6, T2.1b: the derivative of `y_j / |y|^r` at `y ≠ 0`, by the product and chain rules (T2.1a | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasSum_steinCoeff` | subgoal of Theorem 2.6, T3.2: `∑_m A_m = 1` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.hasSum_steinCoeff_mul_pow` | subgoal of Theorem 2.6, T3.3c: for `0 ≤ t < 1`, `∑_m A_m t^m = 1 - √(1 - t | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iInf_isWeakDerivative_add_single` | subgoal of Theorem 2.6, T6.3b: if `D = ∂_j F` weakly, the `D^{β+e_j} F` term of the Sobolev norm equals the `D^β D` term | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iInf_isWeakDerivative_zero` | subgoal of Theorem 2.6, T6.3c: the `α = 0` term of the Sobolev norm is `‖F‖_p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrableOn_rieszKernel_sin` | subgoal of Theorem 2.6, T2.4d2: `K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrableOn_rieszTruncation` | subgoal of Theorem 2.6, T2.7a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrableOn_rieszTruncation_memLp` | subgoal of Theorem 2.6, T2.9k, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_mul_of_hasCompactSupport` | subgoal of Theorem 2.6, T5.1d.1: a locally integrable function times a continuous compactly supported one is integrable | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_mul_shift` | subgoal of Theorem 2.6, T5.1e.10: `y ↦ f(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_mul_sub_and_enorm_le` | subgoal of Theorem 2.6, T2.6e, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_mul_testDeriv` | subgoal of Theorem 2.6, T5.1a: a locally integrable function times the derivative `∂^α φ` of a smooth compactly supported test function is integrable | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_norm_mul_gaussian` | subgoal of Theorem 2.6, T2.4c8h: `|x| e^{-π|x|²}` is integrable on `ℝ^d` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_prod_ball_rieszOdd` | subgoal of Theorem 2.6, T2.4a0: integrability on `B_R × ℝ^d` of `e^{-2πi⟨x,ξ⟩} K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_prod_rieszOdd` | subgoal of Theorem 2.6, T2.3c: `g(x | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_rieszKernel_mul_inner` | subgoal of Theorem 2.6, T2.4d1: `y ↦ K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_rieszOdd` | subgoal of Theorem 2.6, T2.2d: the odd part `K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integrable_rieszOdd_of_lipschitz` | subgoal of Theorem 2.6, T4.1a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_Ioi_pow_mul_gaussian` | subgoal of Theorem 2.6, T2.4c8b: radial Gamma integral `∫_0^∞ y^{d-1} · y e^{-πy²} dy = Γ((d+1 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_Ioi_sin_mul_exp` | subgoal of Theorem 2.6, T2.4c2b: `∫_0^∞ sin u e^{-ut} dt = sin u / u` for `u > 0` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_abs_coord_gaussian` | subgoal of Theorem 2.6, T2.4c8e: `∫_{ℝ^d} |x_1| e^{-π|x|²} dx = 1/π` (product structure, T2.4c8a | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_abs_inner_gaussian` | subgoal of Theorem 2.6, T2.4c8f: `∫_{ℝ^d} |⟨x,ξ⟩| e^{-π|x|²} dx = |ξ|/π` (reflection taking `|ξ| e_1` to `ξ`, T2.4c8e | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_abs_mul_gaussian` | subgoal of Theorem 2.6, T2.4c8a: `∫_ℝ |t| e^{-πt²} dt = 1/π` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_ball_rieszKernel_sin_eq_sphere` | subgoal of Theorem 2.6, T2.4c1: polar coordinates `y = rω` ([Ste70, Ch. II §4.2] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_ball_rieszOdd_eq_fourier` | subgoal of Theorem 2.6, T2.5c, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_ball_rieszOdd_eq_fourier_of_integrable` | subgoal of Theorem 2.6, T4.1e, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_ball_rieszTransform` | subgoal of Theorem 2.6, T2.4a: Fubini on `B_R × ℝ^d` (T2.3a, T2.3b | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_besselKernel` | subgoal of Theorem 2.6, T1.1: `∫ g_α = ĝ_α(0 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_besselKernel_dim_zero` | subgoal of Theorem 2.6, T7.1b: `∫_{ℝ⁰} g_α = ĝ_α(0 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_conj_mul_fourierInv` | subgoal of Theorem 2.6, T2.5e, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_conj_mul_fourierInv_L2` | subgoal of Theorem 2.6, T2.5f, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_coord_sign_gaussian` | subgoal of Theorem 2.6, T2.4c8i: `∫ x_j sign⟨x,ξ⟩ e^{-π|x|²} dx = ξ_j / (π|ξ| | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_inner_sign_gaussian_eq_zero` | subgoal of Theorem 2.6, T2.4c8g: for `v ⊥ ξ`, `∫ ⟨x,v⟩ sign⟨x,ξ⟩ e^{-π|x|²} dx = 0` (reflection in `v^⊥` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_mul_homogeneous_polar` | subgoal of Theorem 2.6, T2.4c8j: polar coordinates for `h` homogeneous of degree `0`: `∫_{ℝ^d} f(|x| | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_mul_odd_translate` | subgoal of Theorem 2.6, T2.3d: translation invariance: `∫ g(x | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_potential_mul` | subgoal of Theorem 2.6, T6.1 helper, Fubini for Bessel potentials | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_potential_mul_holder` | subgoal of Theorem 2.6, T1.6b: Fubini for Bessel potentials against `L^q`, `1/p + 1/q = 1`: `∫ (g_α ⋆ f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_potential_mul_schwartz` | subgoal of Theorem 2.6, T1.6c: `g_α` is even, so `∫ (g_α ⋆ h | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_rieszTransform_mul` | subgoal of Theorem 2.6, T2.3: antisymmetry `∫ (R_j f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_rieszTruncation_mul` | subgoal of Theorem 2.6, T2.9a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sin_div_eq_Ioi` | subgoal of Theorem 2.6, T2.4c2c: Fubini (T2.4c2a, T2.4c2b | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sin_div_neg` | subgoal of Theorem 2.6, T2.4c5: `∫_0^{-X} sin u / u du = -∫_0^X sin u / u du` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sin_mul_div_eq` | subgoal of Theorem 2.6, T2.4c4: substitution `u = a r`: `∫_0^M sin(a r | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sin_mul_exp_eq` | subgoal of Theorem 2.6, T2.4c2a: `∫_0^X sin u e^{-ut} du = (1 - e^{-Xt}(t sin X + cos X | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sphere_coord_sign` | subgoal of Theorem 2.6, T2.4c8: spherical identity `c_d ∫_{S^{d-1}} ω_j (π/2 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.integral_sub_setIntegral_split` | subgoal of Theorem 2.6, T2.4d5: splitting `∫ k J - ∫_B k s = ∫_B k (J - s | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isProbabilityMeasure_volume_dim_zero` | subgoal of Theorem 2.6, T7.1a: Lebesgue measure on the point `ℝ⁰` is a probability measure, `|ℝ⁰| = 1` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isTwoSidedKernel_riesz` | subgoal of Theorem 2.6, T2.6i, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_add` | subgoal of Theorem 2.6, T5.1b: weak derivatives are additive: if `∂^α f = g` and `∂^α f' = g'` weakly then `∂^α (f + f' | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_add_single` | subgoal of Theorem 2.6, T6.2 helper, weak derivatives compose across multi-indices | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_congr_ae_left` | subgoal of Theorem 2.6, T4.5a: weak derivatives only see `f` up to a.e. equality: if `D^α f = g` weakly and `f₁ = f` a.e., then `D^α f₁ = g` weakly | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_mollify` | subgoal of Theorem 2.6, T5.1e.7: for `|α| ≤ 1`, `D^α (f ⋆ ψ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_neg` | subgoal of Theorem 2.6, T5.1b2: weak derivatives are odd: `D^α(-f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_of_add_single` | subgoal of Theorem 2.6, T6.2 helper, weak derivatives compose across multi-indices | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_of_tendsto` | subgoal of Theorem 2.6, T4.3: weak derivatives pass to `L^p` limits | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_potential` | subgoal of Theorem 2.6, T6.1: weak derivatives commute with Bessel potentials: `∂_j (g_α ⋆ F | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_potential_one` | subgoal of Theorem 2.6, T4.4: for `f ∈ L^p`, `∂_j (g_1 ⋆ f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_potential_one_schwartz` | subgoal of Theorem 2.6, T4.4b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_single_of_contDiff` | subgoal of Theorem 2.6, T5.1e.5: the classical partial `∂_i u` of a `C¹` function is its weak derivative (integration by parts | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_smooth_mul_single` | subgoal of Theorem 2.6, T5.1d.2: Leibniz rule for weak derivatives times a smooth function: `∂_i (η f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.isWeakDerivative_zero_self` | subgoal of Theorem 2.6, T5.1e.4: `D^0 f = f` weakly for locally integrable `f` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iteratedFDeriv_cast` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iteratedFDeriv_cons_congr` | subgoal of Theorem 2.6, T6.2 helper, test-derivative commutation | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iteratedFDeriv_cons_cons_swap` | subgoal of Theorem 2.6, T6.2 helper, Schwarz symmetry | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.iteratedFDeriv_list_perm` | subgoal of Theorem 2.6, T6.2 helper, symmetry of derivatives of smooth functions | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.lintegral_ball_compl_shell_le` | subgoal of Theorem 2.6, T2.4d3e, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.lintegral_compl_ball_shell_le` | subgoal of Theorem 2.6, T2.4d4a: shell bound `∫_{|y| ≥ R, |y - w| < R} |y|^{-d} dy ≤ |B_1| ((1 + |w|/R | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.lintegral_lintegral_mul_shift` | subgoal of Theorem 2.6, T5.1e.12: Tonelli: `∫∫ F(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.list_get_cons` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.measurable_nontangentialSup` | subgoal of Theorem 2.6, T2.9h, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.measurable_rieszKernel` | subgoal of Theorem 2.6, T2.2c: the Riesz kernel `y_j / |y|^{d+1}` is measurable | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.measurable_sign_real` | subgoal of Theorem 2.6, T2.4c8c: `t ↦ sign t` is measurable on `ℝ` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_dim_zero` | subgoal of Theorem 2.6, T7.1d: every function on `ℝ⁰` is in `L^p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_potential` | subgoal of Theorem 2.6, T6.5a: `g_α ⋆` maps `L^p` into `L^p`, `p ≥ 1` (Young, T1.2 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_potential_two_mul` | subgoal of Theorem 2.6, T3.4a: `g_{2m} ⋆ f ∈ L^p` with `‖g_{2m} ⋆ f‖_p ≤ ‖f‖_p` (Young, T1.2; `g_0 ⋆ f = f` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_rieszKernel_truncation` | subgoal of Theorem 2.6, T2.9j, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_rieszTransform` | subgoal of Theorem 2.6, T2.9: `R_j` on all of `L^p`, `1 < p < ∞`: the principal value exists a.e. (maximal truncated operator | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_rieszTransform_of_two_le` | subgoal of Theorem 2.6, T2.8b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_rieszTruncation_of_two_le` | subgoal of Theorem 2.6, T2.9b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_tsum_stein` | subgoal of Theorem 2.6, T3.4b: `∑ A_m g_{2m} ⋆ f` converges a.e. and in `L^p` norm is `≤ ∑ A_m ‖f‖_p = ‖f‖_p` (T3.1, T3.2, T3.4a, Fatou for `eLpNorm` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memLp_two_rieszKernel_truncation` | subgoal of Theorem 2.6, T2.6d, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_norm_le_succ` | subgoal of Theorem 2.6, T6.6a: `‖F‖_{W^{k,p}} ≤ ‖F‖_{W^{k+1,p}}`, since every multi-index with `|α| ≤ k` has `|α| ≤ k + 1` (T6.3a | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_norm_lt_top` | subgoal of Theorem 2.6, T6.6b: `F ∈ W^{k,p}` has finite Sobolev norm: each term is at most `‖g‖_p < ∞` for an `L^p` weak derivative `g` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_norm_sub_le` | subgoal of Theorem 2.6, T5.1c: triangle inequality for the `W^{k,p}` (semi | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_norm_succ_equiv` | subgoal of Theorem 2.6, T6.3: the `W^{k+1,p}` norm is equivalent to `‖F‖_p + ∑_j ‖∂_j F‖_{W^{k,p}}` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_norm_succ_le` | subgoal of Theorem 2.6, T6.6f: `‖F‖_{W^{k+1,p}} ≲ ‖F‖_{𝓛^p_{k+1}}`. With `F = g_{k+1} ⋆ f`, `∂_j F = g_k ⋆ (-R_j T f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_one_of_bessel` | subgoal of Theorem 2.6, T4.5: `𝓛^p_1 ⊂ W^{1,p}` with `‖F‖_{W^{1,p}} ≤ C ‖F‖_{𝓛^p_1}` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.memW_succ_iff` | subgoal of Theorem 2.6, T6.2: `W^{k+1,p} = {F ∈ W^{1,p} : ∂_j F ∈ W^{k,p} ∀ j}` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mem_iff` | subgoal of Theorem 2.6, T7.2: membership `𝓛^p_k = W^{k,p}`, `k ≥ 1`, by induction from `k = 1` (T4.5, T5.3, T6.5 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mem_iff_succ` | subgoal of Theorem 2.6, T6.5: inductive step for membership: `𝓛^p_k = W^{k,p}` implies `𝓛^p_{k+1} = W^{k+1,p}` (T6.1, T6.2, T6.4, T4.4, T5.3 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mem_multiIndices_iff` | subgoal of Theorem 2.6, T6.3a: `α ∈ multiIndices d k ↔ |α| ≤ k` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mollify_eq_convolution` | subgoal of Theorem 2.6, T5.1e.1: `x ↦ ∫ f(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mollify_eq_swap` | subgoal of Theorem 2.6, T5.1e.8: `f ⋆ ψ = ψ ⋆ f` (change of variables `y ↦ x - y` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.mul_sign_real` | subgoal of Theorem 2.6, T2.4c8d: `t · sign t = |t|` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.multiIndices_dim_zero` | subgoal of Theorem 2.6, T7.1f: the multi-indices on `ℝ⁰` with `|α| ≤ k` are `{0}` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_equiv` | subgoal of Theorem 2.6, T7.3: norm equivalence, `k ≥ 1`, by induction from `k = 1` (T4.5, T5.3, T6.6 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_equiv_succ` | subgoal of Theorem 2.6, T6.6: inductive step for the norm equivalence (T6.3, T1.7, T4.5, T5.3 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_potential` | subgoal of Theorem 2.6, T1.7: `‖g_α ⋆ f‖_{𝓛^p_α} = ‖f‖_p` (T1.6 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_potential_sub_le` | subgoal of Theorem 2.6, T4.1g, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_rieszOdd_le` | subgoal of Theorem 2.6, T2.3b: uniform-in-`x` bound on the odd part: `≤ C M |y|^{1-d}` on the unit ball (T2.1, T2.2b | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_steinOperator_sub_le` | subgoal of Theorem 2.6, T4.1h, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.norm_sub_mul_pow_le_of_schwartz` | subgoal of Theorem 2.6, T2.4d3a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_besselKernel_conv_eq` | subgoal of Theorem 2.6, T1.3c: the convolution integral `∫ g_α(x - y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_odd_eq_integral_fourier` | subgoal of Theorem 2.6, T2.5b, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_odd_eq_integral_fourier_of_integrable` | subgoal of Theorem 2.6, T4.1d, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_potential_eq_convolution` | subgoal of Theorem 2.6, T1.5b: the complexified potential `g_α ⋆ f` is the complex convolution `g_α ⋆[mul] f` (T1.4a | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_potential_eq_integral_fourier` | subgoal of Theorem 2.6, T4.1l, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_rieszTransform_eq_integral_fourier` | subgoal of Theorem 2.6, T2.5d, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_rieszTransform_eq_integral_fourier_of_lipschitz` | subgoal of Theorem 2.6, T4.1f, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_rieszTransform_steinOperator_eq` | subgoal of Theorem 2.6, T4.1i, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ofReal_rieszTruncation_eq_integral_fourier` | subgoal of Theorem 2.6, T2.6a, our own argument following [Ste70]; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.order_add_single` | subgoal of Theorem 2.6, T6.2 helper | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_add_sum_ae` | subgoal of Theorem 2.6, T6.5d: linearity a.e. for finite sums, as T1.6a: `g_α ⋆ (a + ∑_j b_j | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_dim_zero` | subgoal of Theorem 2.6, T7.1c: in dimension `0`, `g_α = δ`, i.e. `g_α ⋆ f = f` for `α > 0` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_eq_convolution` | subgoal of Theorem 2.6, T1.4a: for `α ≠ 0` the potential `g_α ⋆ f` is Mathlib's convolution `g_α ⋆[mul] f` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_injective` | subgoal of Theorem 2.6, T1.6: `f ↦ g_α ⋆ f` is injective on `L^p`, `1 < p < ∞` (pairing with Schwartz functions and Fourier inversion | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_potential` | subgoal of Theorem 2.6, T1.4: `g_α ⋆ (g_β ⋆ f | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_sub_ae` | subgoal of Theorem 2.6, T1.6a: linearity a.e.: `g_α ⋆ f - g_α ⋆ f' = g_α ⋆ (f - f' | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_sub_sum_schwartz` | subgoal of Theorem 2.6, T5.2b: for `α > 0` and Schwartz `ψ, φ_j`, `g_α ⋆ ψ - ∑_j g_α ⋆ φ_j = g_α ⋆ (ψ - ∑_j φ_j | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.potential_two_sub_laplacian_schwartz` | subgoal of Theorem 2.6, T5.2c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszKernel_bounds` | subgoal of Theorem 2.6, T2.1: the Riesz kernel `K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszKernel_eq_mul` | subgoal of Theorem 2.6, T2.1a: `y_j / |y|^r = y_j · (|y|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszKernel_neg` | subgoal of Theorem 2.6, T2.2a: the Riesz kernel is odd, `K_j(-y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszStein_bound` | subgoal of Theorem 2.6, T6.6d: `R_j T` is bounded on `L^p`, `1 < p < ∞`, with one constant for all `j` (T2.9, T3.4 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform` | subgoal of Theorem 2.6, T2.0: the Riesz transform ([Ste70, Ch. II §4.2] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_add` | subgoal of Theorem 2.6, T2.10: `R_j` is linear on `L^p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_eq_odd` | subgoal of Theorem 2.6, T2.3a: the principal value equals `c_d ∫ K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_eq_odd_of_lipschitz` | subgoal of Theorem 2.6, T4.1c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_steinOperator_fderiv_eq` | subgoal of Theorem 2.6, T5.2a, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_steinOperator_potential` | subgoal of Theorem 2.6, T6.5b, our own argument; the paper cites [Ste70]: `R_j T` commutes with `g_α ⋆` on `L^p`, `p > 1`: `-R_j T(g_α ⋆ h | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.rieszTransform_sub_ae` | subgoal of Theorem 2.6, T4.4c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.ring_choose_mul_succ` | subgoal of Theorem 2.6, T3.3a: `(m+1 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.schwartz_norm_sub_le` | subgoal of Theorem 2.6, T2.2b: a Schwartz function is Lipschitz with constant its `(0, 1 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.setIntegral_rieszTruncation_eq_half` | subgoal of Theorem 2.6, T2.2e: cancellation: by oddness (T2.2a | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.setIntegral_rieszTruncation_eq_half_of_integrable` | subgoal of Theorem 2.6, T4.1b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.sqrt_one_sub_eq` | subgoal of Theorem 2.6, T3.3: binomial series `√(1 - t | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.sqrt_one_sub_inv_eq` | subgoal of Theorem 2.6, T3.5a: `√(1 - (1 + 4π²|ξ|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.steinCoeff` | subgoal of Theorem 2.6, T3.0: Stein's coefficients `A_m` of `√(1 - t | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.steinCoeff_nonneg` | subgoal of Theorem 2.6, T3.1: `A_m ≥ 0` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.steinOperator` | subgoal of Theorem 2.6, T3.0': Stein's operator `T f := f - ∑_{m ≥ 1} A_m g_{2m} ⋆ f`, with Fourier multiplier `2π|ξ| (1 + 4π²|ξ|² | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.steinOperator_sub_ae` | subgoal of Theorem 2.6, T4.4d: `T` is linear a.e. on `L^p`, `p ≥ 1`: `T f - T g = T (f - g | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_ball_rieszKernel_inner_sub` | subgoal of Theorem 2.6, T2.4d3: inner part of the interchange: `∫_{B_R} K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_compl_ball_rieszKernel_inner` | subgoal of Theorem 2.6, T2.4d4: tail estimate `∫_{|y| ≥ R} K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_eLpNorm_mollify` | subgoal of Theorem 2.6, T5.1e.14: `L^p` convergence of mollifiers: `‖f ⋆ ψ_n - f‖_p → 0`, `1 ≤ p < ∞` (T5.1e.9, T5.1e.13 and density of `C_c` in `L^p` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_eLpNorm_mollify_of_continuous` | subgoal of Theorem 2.6, T5.1e.9: mollifiers converge in `L^p` on continuous compactly supported functions (uniform continuity on a fixed compact set | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_eLpNorm_mul_of_le` | subgoal of Theorem 2.6, T5.1d.5: `‖k_n f‖_p → 0` when `sup |k_n| → 0` (gradient-of-cutoff term | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_eLpNorm_mul_sub_self` | subgoal of Theorem 2.6, T5.1d.4: convergence of the cutoff: `‖η_n f - f‖_p → 0` (dominated convergence | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_integral_Ioi_sin_exp` | subgoal of Theorem 2.6, T2.4c2d: dominated convergence: `∫_0^∞ (1 - e^{-Xt}(t sin X + cos X | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_integral_ball_odd` | subgoal of Theorem 2.6, T2.4b: for fixed `y`, the inner integral tends as `R → ∞` to `-i sin(2π⟨y,ξ⟩ | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_integral_mul_of_eLpNorm` | subgoal of Theorem 2.6, T4.3a: if `w n → h` in `L^q`, `q ≥ 1`, then `∫ w n * ψ → ∫ h * ψ` for continuous compactly supported `ψ` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_integral_sin_div` | subgoal of Theorem 2.6, T2.4c2: Dirichlet integral `∫_0^X sin u / u du → π/2` | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_integral_sin_mul_div` | subgoal of Theorem 2.6, T2.4c7: `∫_0^M sin(a r | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_lintegral_ball_one_riesz_odd` | subgoal of Theorem 2.6, T2.4d3d, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_lintegral_ball_shift_far` | subgoal of Theorem 2.6, T2.4d3f, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_lintegral_compl_ball_inv_pow` | subgoal of Theorem 2.6, T2.4d3b, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_lintegral_compl_ball_shift` | subgoal of Theorem 2.6, T2.4d4b: for `g, |z|^d g ∈ L¹`, `∫_{|y| ≥ R} |y|^{-d} ∫_{|x| < R} |g(x - y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_rieszKernel_sin` | subgoal of Theorem 2.6, T2.4c: the multiplier of the Riesz kernel ([Ste70, Ch. II §4.2] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_rieszTruncation` | subgoal of Theorem 2.6, T2.2: cancellation: the Riesz kernel has mean zero on spheres, so the truncated integrals of a Schwartz function converge (the principal value exists | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.tendsto_riesz_ball_sub` | subgoal of Theorem 2.6, T2.4d: interchange of `R → ∞` with the `y`-integral in T2.4a: the difference from `c_d ∫_{B_R} K_j(y | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.testDeriv_add_single` | subgoal of Theorem 2.6, T6.2 helper, commuting test derivatives | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.vol_eq_mul_dist_pow` | subgoal of Theorem 2.6, T2.6h, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.volume_maximalTruncation_gt_le` | subgoal of Theorem 2.6, T2.9n, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.weakType_one_rieszTransform` | subgoal of Theorem 2.6, T2.6: weak type `(1,1 | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.weakType_one_rieszTruncation` | subgoal of Theorem 2.6, T2.6k, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.weakType_one_rieszTruncation_L1` | subgoal of Theorem 2.6, T2.7c, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.weakType_one_rieszTruncation_schwartz` | subgoal of Theorem 2.6, T2.6l, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem26Steps::theorem_2_6.weak_bound_of_tendsto` | subgoal of Theorem 2.6, T2.6l0, our own argument; the paper cites [Ste70] | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.besselCapacity_maximal_superlevel_le` | subgoal of Theorem 2.9, capacitary weak-type estimate | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.besselCapacity_superlevel_approx_le` | subgoal of Theorem 2.9, T9.3, capacity of one superlevel set | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.besselCapacity_superlevel_le` | subgoal of Theorem 2.9, superlevel sets of potentials, Definition 2.7 | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.continuous_potential` | subgoal of Theorem 2.9, potentials of continuous compactly supported functions are continuous | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.exists_continuous_approx` | subgoal of Theorem 2.9, density | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.exists_potential_rep` | subgoal of Theorem 2.9, Bessel representation via Theorem 2.6 | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.isLebesguePoint_congr_ae` | subgoal of Theorem 2.9, Lebesgue points depend only on the a.e. class | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.isLebesguePoint_of_not_mem_limsup` | subgoal of Theorem 2.9, T9.5, Lebesgue points off the limsup | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.isLebesguePoint_of_tendsto_maximal` | subgoal of Theorem 2.9, Lebesgue points from maximal convergence | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.isNull_limsup_of_summable` | subgoal of Theorem 2.9, Borel–Cantelli for capacities | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.isNull_zero_of_volume_eq_zero` | subgoal of Theorem 2.9, `k = 0` | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.localMaximal_potential_le` | subgoal of Theorem 2.9, maximal function of a potential | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.nonLebesgue_subset_limsup` | subgoal of Theorem 2.9, T9.6, inclusion | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.potential_sub_approx_ae` | subgoal of Theorem 2.9, T9.2, linearity | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.proof` | subgoal of Theorem 2.9, assembly; same statement as `theorem_2_9` | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.proof_pos` | subgoal of Theorem 2.9, T9.7, case `k ≥ 1` | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.proof_zero` | subgoal of Theorem 2.9, T9.1, case `k = 0` | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.tsum_besselCapacity_superlevel_lt_top` | subgoal of Theorem 2.9, T9.4, summability | 0 |
| done | `Bessel.Theorem29Steps::theorem_2_9.volume_nonLebesgue_eq_zero` | subgoal of Theorem 2.9, `k = 0`, Lebesgue differentiation | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.aemeasurable_of_aemeasurable_eval` | subgoal of Section 2.2 Wiener space, measurability of `ω' ↦ x + W(ω' | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.exists_isLaw` | subgoal of Section 2.2 Wiener space | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.ext_of_map_coe` | subgoal of Section 2.2 Wiener space, uniqueness step 2 | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.isLaw_P` | subgoal of Section 2.2 Wiener space | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.isLaw_unique` | subgoal of Section 2.2 Wiener space | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.isProbabilityMeasure_P` | subgoal of Section 2.2 Wiener space | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.map_coords_restrict` | subgoal of Section 2.2 Wiener space, uniqueness step 3: finite-dimensional distributions of `d` independent Brownian motions | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.map_restrict_eq` | subgoal of Section 2.2 Wiener space, uniqueness step 4: f.d.d. of `ℙ` | 0 |
| done | `Bessel.WienerLawExists::CanonicalWienerSpace.measurableSpace_eq_comap_coe` | subgoal of Section 2.2 Wiener space, uniqueness step 1: Borel = cylinder σ-algebra | 0 |
| done | `Bessel.Young::BesselSpace.young.lintegral_conv_le_of_ae_le` | subgoal of Definition 2.5, Young for `p = ∞`: an a.e. bound on `F` passes through | 0 |
| done | `Bessel.Young::BesselSpace.young.lintegral_lintegral_sub_mul` | subgoal of Definition 2.5, Young: Tonelli and translation invariance, `∫∫ K(x - y | 0 |
| done | `Bessel.Young::BesselSpace.young.lintegral_rpow_conv_le` | subgoal of Definition 2.5, Young for `1 ≤ q < ∞` in integrated form, `∫ (∫ K(x - y | 0 |
| done | `Bessel.Young::BesselSpace.young.rpow_lintegral_mul_le` | subgoal of Definition 2.5, Young: weighted Jensen via Hölder, `(∫ u v | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.contDiffBounded_convolution` | subgoal of Corollary 5.3 proof, mollification: `F * ψ ∈ C²_b` for `F ∈ W^{2,1}`: its derivatives of order `≤ 2` are `F * ψ`, `F * Dψ`, `F * D²ψ`, bounded by `‖F‖_1 ‖D^k ψ‖_∞` | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.coord_toEuclideanCLM` | subgoal of Corollary 5.3 proof, mollification: the `(i, j | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.eLpNorm_mollify_sub_le` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 3: Minkowski's integral inequality, `‖ψ ⋆ f - f‖_p ≤ sup_{|z| < r} ‖f(· - z | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.exists_isWeakGradient` | subgoal of Corollary 5.3 proof, mollification: a `W^{1,1}` function has a weak gradient, assembled from its first-order weak derivatives | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.exists_isWeakGradient_of_memW` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 1: a `W^{k,q}` function, `k ≥ 1`, has a weak gradient, assembled from its first-order weak derivatives | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.exists_isWeakHessian` | subgoal of Corollary 5.3 proof, mollification: a `W^{2,1}` function has a weak Hessian, assembled from its second-order weak derivatives | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.fderiv_convolution_apply` | subgoal of Corollary 5.3 proof, mollification: `∂_v (F * g | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.isWeakDerivative_single_of_contDiff` | subgoal of Corollary 5.3 proof, mollification: the classical partial derivative of a `C¹` function is its weak derivative, by integration by parts | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.isWeakDerivative_zero` | subgoal of Corollary 5.3 proof, mollification: `D^0 f = f` weakly | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.le_one_cases` | subgoal of Corollary 5.3 proof, mollification: the multi-indices of order `≤ 1` are `0` and `e_i` | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.memLp_of_isWeakHessian` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 4: the weak Hessian of a `W^{2,p}` function is in `L^p`, by uniqueness of weak derivatives | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.memW_convolution` | subgoal of Corollary 5.3 proof, mollification: `F * ψ ∈ W^{2,1}` for `F ∈ W^{2,1}`: its classical, hence weak, derivatives of order `≤ 2` are `F * D^α ψ`, integrable by Young's inequality | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.mollify_mem` | subgoal of Corollary 5.3 proof, mollification: `F_m ∈ C²_b ∩ W^{2,1}` | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.mollify_sub_eq` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 3: `(ψ ⋆ f | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.norm_convolution_le_of_bound` | subgoal of Corollary 5.3 proof, mollification: `‖(F ⋆[L] g | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.order_le_two_cases` | subgoal of Corollary 5.3 proof, mollification: the multi-indices of order `≤ 2` are `0`, `e_i` and `e_i + e_j` | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.smoothHessian_convolution` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 1: the Hessian of the mollification is the mollified weak Hessian, `∇²(F ⋆ ψ | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.tendsto_eLpNorm_comp_sub_sub` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 2: translation is continuous in `L^p`, `‖f(· - z | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.tendsto_eLpNorm_comp_sub_sub_of_hasCompactSupport` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 2: translation is continuous in `L^p` for continuous compactly supported functions | 0 |
| done | `Main.Corollary53Mollify::corollary_5_3.tendsto_eLpNorm_mollify_sub` | subgoal of Corollary 5.3 proof, `tendsto_mollify_hessian`, step 3: mollification converges in `L^p`, `‖ψ_n ⋆ f - f‖_p → 0` | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.abs_mollify_sub_le` | subgoal of Corollary 5.3 proof, mollification at Lebesgue points: `|F * ψ(x | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.abs_setAverage_sub_le` | subgoal of Corollary 5.3 proof, mollification at Lebesgue points: `|⨍_s f - c| ≤ ⨍_s |f - c|` | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.ae_ae_notMem_of_null` | subgoal of Corollary 5.3, a Brownian path visits a fixed Lebesgue-null set only on a Lebesgue-null set of times | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.ae_forall_path_not_mem` | subgoal of Corollary 5.3 proof, Brownian motion does not enter a polar set at positive times | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.ae_tendsto_conv_sub` | subgoal of Corollary 5.3, Lebesgue differentiation | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.contDiff_scale` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.enorm_conv_le` | subgoal of Corollary 5.3, `‖η_m * H‖ ≤ ∫ η_m(x - y | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.enorm_conv_sub_le` | subgoal of Corollary 5.3, domination `u_m ≤ C M|H| + |H|` for `m ≥ 1`, everywhere, with `M` the maximal function over all radii and `C = (sup η | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.exists_bound` | subgoal of Corollary 5.3, standard mollifier | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.exists_measurableSet_of_ae` | subgoal of Corollary 5.3, the event `A_x` | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.hasCompactSupport_of` | subgoal of Corollary 5.3, standard mollifier | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.hasCompactSupport_scale` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.integral_scale` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.lintegral_kernel_le` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.lintegral_weightedOccupationMeasure` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.nonneg_scale` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.preciseRepresentative_eq_of_tendsto` | subgoal of Corollary 5.3 proof, mollification at Lebesgue points: at a Lebesgue point with value `c`, `F̃(x | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.qv_eq` | subgoal of Corollary 5.3, `[B]_π = t I_d` on the coordinates | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.scale_le` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.support_scale` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.tendsto_mollify_of_isLebesguePoint` | subgoal of Corollary 5.3 proof, mollification: `F_m(x | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.tendsto_one_div_nhdsGT` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.tendsto_setLIntegral_of_dominated` | subgoal of Corollary 5.3, dominated convergence along one path | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.traceMeasure_restrict` | subgoal of Corollary 5.3, `μ_B^T = d ∫_0^T δ_{B(s | 0 |
| done | `Main.Corollary53Steps::corollary_5_3.trace_eq` | subgoal of Corollary 5.3 | 0 |
| done | `Main.Definition43Subspace::definition_4_3.average_ball_add` | subgoal of Definition 4.3 prose: ball averages of locally integrable functions are additive | 0 |
| done | `Main.Definition43Subspace::definition_4_3.contDiffBounded_add` | subgoal of Definition 4.3 prose: `C^2_b` is closed under addition | 0 |
| done | `Main.Definition43Subspace::definition_4_3.contDiffBounded_smul` | subgoal of Definition 4.3 prose: `C^2_b` is closed under scalar multiplication | 0 |
| done | `Main.Definition43Subspace::definition_4_3.gradient_add` | subgoal of Definition 4.3 prose: gradients of differentiable functions are additive | 0 |
| done | `Main.Definition43Subspace::definition_4_3.gradient_smul` | subgoal of Definition 4.3 prose: gradients are homogeneous | 0 |
| done | `Main.Definition43Subspace::definition_4_3.isWeakDerivative_add` | subgoal of Definition 4.3 prose: weak derivatives are additive | 0 |
| done | `Main.Definition43Subspace::definition_4_3.isWeakDerivative_smul` | subgoal of Definition 4.3 prose: weak derivatives are homogeneous | 0 |
| done | `Main.Definition43Subspace::definition_4_3.isWeakHessian_add` | subgoal of Definition 4.3 prose: weak Hessians are additive | 0 |
| done | `Main.Definition43Subspace::definition_4_3.isWeakHessian_smul` | subgoal of Definition 4.3 prose: weak Hessians are homogeneous | 0 |
| done | `Main.Definition43Subspace::definition_4_3.memW_add` | subgoal of Definition 4.3 prose: `W^{k,p}` is closed under addition | 0 |
| done | `Main.Definition43Subspace::definition_4_3.memW_smul` | subgoal of Definition 4.3 prose: `W^{k,p}` is closed under scalar multiplication | 0 |
| done | `Main.Definition43Subspace::definition_4_3.preciseRepresentative_add` | subgoal of Definition 4.3 prose: the precise-value convention (3 | 0 |
| done | `Main.Definition43Subspace::definition_4_3.preciseRepresentative_smul` | subgoal of Definition 4.3 prose: the precise-value convention (3 | 0 |
| done | `Main.Definition43Subspace::definition_4_3.smoothHessian_add` | subgoal of Definition 4.3 prose: the Hessian of `C^2_b` functions is additive | 0 |
| done | `Main.Definition43Subspace::definition_4_3.smoothHessian_smul` | subgoal of Definition 4.3 prose: the Hessian of `C^2_b` functions is homogeneous | 0 |
| done | `Main.Definition43Subspace::definition_4_3.zero_mem` | subgoal of Definition 4.3 prose: `0 ∈ W^2_{ω,π}` | 0 |
| done | `Main.DoobL2::DoobL2.lintegral_sq_le_of_weak_type` | subgoal of Doob `L²`, weak type ⇒ strong type | 0 |
| done | `Main.DoobL2::DoobL2.lintegral_sup_sq_le` | subgoal of Doob's `L²` maximal inequality, discrete time | 0 |
| done | `Main.ItoL2Theory::itoL2.ae_eq_condExp_of_add` | subgoal of L2.M, helper | 0 |
| done | `Main.ItoL2Theory::itoL2.ae_eq_of_tendsto_ae_of_eLpNorm` | subgoal of L2.E, almost sure and `L²` limits agree (a subsequence converges a.s. | 0 |
| done | `Main.ItoL2Theory::itoL2.ae_eq_of_tendsto_eLpNorm` | subgoal of L2.M, uniqueness of `L²` limits | 0 |
| done | `Main.ItoL2Theory::itoL2.aemeasurable_lintegral_sub_of_isProgressive` | subgoal of L2.M, measurability of the integrand errors | 0 |
| done | `Main.ItoL2Theory::itoL2.aemeasurable_uncurry_of_isProgressive` | subgoal of L2.M, joint measurability of a progressive process on `Ω × (0, t]` | 0 |
| done | `Main.ItoL2Theory::itoL2.clamp_eq_or` | subgoal of L2.M, common refinement, step 2c: if neither `a` nor `b` lies strictly inside `(x, y | 0 |
| done | `Main.ItoL2Theory::itoL2.condExp_elementaryIntegral` | subgoal of L2.M, conditional expectation of an elementary integral | 0 |
| done | `Main.ItoL2Theory::itoL2.condExp_inner_increment` | subgoal of L2.M, helper | 0 |
| done | `Main.ItoL2Theory::itoL2.condExp_isL2ItoIntegral` | subgoal of L2.M, martingale property | 0 |
| done | `Main.ItoL2Theory::itoL2.condExp_self_isL2ItoIntegral` | subgoal of L2.M, `I(t | 0 |
| done | `Main.ItoL2Theory::itoL2.continuousOn_elementaryIntegral_min` | subgoal of L2.E, elementary integral processes `t ↦ ∫_0^{s ∧ t} H dB` have continuous paths on `[0, T]` | 0 |
| done | `Main.ItoL2Theory::itoL2.continuous_movingAverage` | subgoal of L2.E, the moving average has continuous paths | 0 |
| done | `Main.ItoL2Theory::itoL2.dyadicGrid` | subgoal of L2.E, the `n`-th dyadic grid of `[0, t]`, `s_j = j t / 2^n` | 0 |
| done | `Main.ItoL2Theory::itoL2.dyadicGrid_props` | subgoal of L2.E, the dyadic grid is a grid of `[0, t]` | 0 |
| done | `Main.ItoL2Theory::itoL2.eLpNorm_two_sq` | subgoal of L2.M, the `L²` norm squared | 0 |
| done | `Main.ItoL2Theory::itoL2.elementary_sub_same_grid` | subgoal of L2.M, common refinement, step 3: linearity on a common grid | 0 |
| done | `Main.ItoL2Theory::itoL2.ennreal_add_sq_le` | subgoal of L2.M helper: `(x + y | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_bounded_approx` | subgoal of L2.E, truncation | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_continuous_approx_of_bounded` | subgoal of L2.E, bounded progressive ⇒ continuous in time | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_continuous_isL2ItoIntegral` | subgoal of L2.E, continuous version | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_eLpNorm_tendsto_of_cauchy` | subgoal of L2.E, completeness of `L²` | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_elementary_approx` | subgoal of L2.E, density | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_elementary_approx_of_continuous` | subgoal of L2.E, density for bounded integrands continuous in time | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_elementary_sub` | subgoal of L2.M, common refinement | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_isL2ItoIntegral` | subgoal of L2.E, existence at a fixed time | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_martingale_sample` | subgoal of L2.BDG, the sampled process is a discrete martingale | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_merge_grid` | subgoal of L2.M, common refinement, step 1: the merged grid | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_refine_elementary` | subgoal of L2.M, common refinement, step 2: refining the grid | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_tendstoUniformlyOn_of_fast` | subgoal of L2.E, Borel–Cantelli along a fast subsequence | 0 |
| done | `Main.ItoL2Theory::itoL2.exists_truncated_elementary` | subgoal of L2.M, truncating an elementary integrand at `r` | 0 |
| done | `Main.ItoL2Theory::itoL2.iSup_Icc_eq_iSup_dyadic` | subgoal of L2.BDG, the supremum over `[0, T]` along dyadic times | 0 |
| done | `Main.ItoL2Theory::itoL2.iSup_sq_eq` | subgoal of L2.BDG, `(max_j a_j | 0 |
| done | `Main.ItoL2Theory::itoL2.isL2ItoIntegral_congr_ae` | subgoal of L2.E, `IsL2ItoIntegral` only depends on the a.e. class of the integral | 0 |
| done | `Main.ItoL2Theory::itoL2.isL2ItoIntegral_elementary` | subgoal of L2.E, an adapted elementary integrand is `L²`-integrable at every time, with integral `∫_0^{s ∧ t} H dB` | 0 |
| done | `Main.ItoL2Theory::itoL2.isL2ItoIntegral_sub` | subgoal of L2.Ea, linearity of the `L²` integral | 0 |
| done | `Main.ItoL2Theory::itoL2.isL2ItoIntegral_unique` | subgoal of L2.M, uniqueness | 0 |
| done | `Main.ItoL2Theory::itoL2.isProgressive_elementaryValue` | subgoal of L2.M, elementary integrands are progressive | 0 |
| done | `Main.ItoL2Theory::itoL2.isProgressive_movingAverage` | subgoal of L2.E, the moving average of a bounded progressive process is progressive | 0 |
| done | `Main.ItoL2Theory::itoL2.isProgressive_truncate` | subgoal of L2.E, truncations of a progressive process are progressive | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_elementaryIntegral_sq` | subgoal of L2.M, the elementary isometry in `∫⁻` form on `(0, s_k]` | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_elementaryIntegral_sub_sq` | subgoal of L2.M, the isometry for differences | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_sq_isL2ItoIntegral` | subgoal of L2.M, the isometry for the `L²` integral | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_sub_sq_le_two_mul` | subgoal of L2.M, triangle inequality in `L²(dℙ ⊗ ds | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_sup_elementary_sub_le` | subgoal of L2.Eb, Doob for differences of elementary processes | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_sup_sq_finite_le` | subgoal of L2.BDG, finite time sets | 0 |
| done | `Main.ItoL2Theory::itoL2.lintegral_sup_sq_le` | subgoal of L2.BDG, `p = 2` | 0 |
| done | `Main.ItoL2Theory::itoL2.measurable_B_naturalSigma` | subgoal of L2.M, helper | 0 |
| done | `Main.ItoL2Theory::itoL2.measurable_elementaryIntegral_naturalSigma` | subgoal of L2.M, elementary integrals on a grid of `[0, t]` are `𝓕_t`-measurable | 0 |
| done | `Main.ItoL2Theory::itoL2.measurable_path_naturalSigma` | subgoal of L2.E, the canonical process is adapted | 0 |
| done | `Main.ItoL2Theory::itoL2.measurable_sample` | subgoal of L2.E, a progressive process at a fixed time `r ≥ 0` is `𝓕_r`-measurable | 0 |
| done | `Main.ItoL2Theory::itoL2.memLp_elementaryIntegral` | subgoal of L2.M, elementary integrals are `L²` | 0 |
| done | `Main.ItoL2Theory::itoL2.memLp_two_of_bounded` | subgoal of L2.E, bounded measurable random vectors are `L²` | 0 |
| done | `Main.ItoL2Theory::itoL2.monotone_iSup_dyadic` | subgoal of L2.BDG, the dyadic maxima increase with `n`; the grids are nested | 0 |
| done | `Main.ItoL2Theory::itoL2.movingAverage` | subgoal of L2.E, the moving average `H_n(u | 0 |
| done | `Main.ItoL2Theory::itoL2.naturalSigma_le` | subgoal of L2.M, helper | 0 |
| done | `Main.ItoL2Theory::itoL2.naturalSigma_mono` | subgoal of L2.M, helper | 0 |
| done | `Main.ItoL2Theory::itoL2.norm_movingAverage_le` | subgoal of L2.E, the moving average keeps the bound `C` | 0 |
| done | `Main.ItoL2Theory::itoL2.norm_truncate_le` | subgoal of L2.E, the truncation is bounded by `n` | 0 |
| done | `Main.ItoL2Theory::itoL2.notMem_between_refinement` | subgoal of L2.M, common refinement, step 2d: no point of `s` lies strictly inside a cell of a refinement `s` that contains every point of `s` | 0 |
| done | `Main.ItoL2Theory::itoL2.setIntegral_inner_increment_eq_zero` | subgoal of L2.M, increments are orthogonal to the past | 0 |
| done | `Main.ItoL2Theory::itoL2.sum_indicator_Ioc_telescope` | subgoal of L2.M, common refinement, step 2b: for a monotone grid `p`, the indicators of the cells `(p_i, p_{i+1}]` add up to the indicator of `(p_0, p_n]` | 0 |
| done | `Main.ItoL2Theory::itoL2.sum_succ_sub_castSucc` | subgoal of L2.M, common refinement, step 2a: telescoping `∑_i (f(i+1 | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_eLpNorm_condExp` | subgoal of L2.M, conditional expectation is continuous on `L²` | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_elementaryValue_dyadic` | subgoal of L2.E, left-endpoint sampling of a continuous path converges | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_lintegral_energy` | subgoal of L2.M, energies converge | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_lintegral_of_bounded` | subgoal of L2.E, dominated convergence in `L²(dℙ ⊗ ds | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_lintegral_sq_of_eLpNorm` | subgoal of L2.M, second moments converge along `L²` limits | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_lintegral_truncate` | subgoal of L2.E, truncations converge in `L²(dℙ ⊗ ds | 0 |
| done | `Main.ItoL2Theory::itoL2.tendsto_movingAverage` | subgoal of L2.E, Lebesgue differentiation: `H_n(u | 0 |
| done | `Main.ItoL2Theory::itoL2.truncate` | subgoal of L2.E, the truncation `H_n = H 1_{|H| ≤ n}` | 0 |
| done | `Main.MeshSummability::MeshSummable.mesh_le` | subgoal of eq. (16 | 0 |
| done | `Main.MeshSummability::MeshSummable.summable_mesh` | subgoal of Section 5.2, after eq. (16 | 0 |
| done | `Main.PartitionEta::Partition.cells_disjoint` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.PartitionEta::Partition.eta_le_of_mem_Ico` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.PartitionEta::Partition.eta_mem_Icc` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.PartitionEta::Partition.eta_of_mem_Ico` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.PartitionEta::Partition.exists_mem_Ico` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.PartitionEta::Partition.measurable_eta` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Main.Proposition54Steps::proposition_5_4.integral_eq` | subgoal of Proposition 5.4, eq. (25 | 0 |
| done | `Main.Proposition54Steps::proposition_5_4.matrixIntegral_eq` | subgoal of Proposition 5.4, eq. (25 | 0 |
| done | `Main.Proposition54Steps::proposition_5_4.norm_basisVec_add_sq` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Steps::proposition_5_4.stieltjesMeasure_restrict` | subgoal of Proposition 5.4, eq. (25 | 0 |
| done | `Main.Proposition54Steps::proposition_5_4.weakCovariation_eq_of` | subgoal of Proposition 5.4, eq. (25 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.ae_ae_tendsto_gradient` | subgoal of Proposition 5.4, `∇F_m(B(s | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.ae_tendsto_sup_itoRiemannSum_sub_of_summable` | subgoal of Proposition 5.4, smooth integrals `J_m` along `π` | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.enorm_matrixIntegral_sub_le` | subgoal of Proposition 5.4, second-order terms of the smooth Itô formulas | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.exists_function_dominator` | subgoal of Proposition 5.4, the function dominator | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.exists_hessian_dominator` | subgoal of Proposition 5.4, the Hessian dominator of Corollary 5.3 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.exists_polar_lintegral_timeIntegral_lt_top` | subgoal of Proposition 5.4, Lemma A.1 in expectation | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.exists_subseq_ae_tendsto_zero` | subgoal of Proposition 5.4, a.s. uniformly convergent subsequence | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.gradient_mollify_eq` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.le_one_add_rpow` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.lintegral_B_le` | subgoal of Proposition 5.4, `F_m(B(T | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.lintegral_cauchy_of_le` | subgoal of Proposition 5.4, `L¹`-Cauchy criterion | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.lintegral_dom_rpow_ne_top` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.locallyIntegrable_of_isWeakGradient` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.norm_coord_apply_le` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.norm_weakLaplacian_le` | subgoal of Proposition 5.4 | 0 |
| done | `Main.Proposition54Stochastic::proposition_5_4.stochastic_part` | subgoal of Proposition 5.4, stochastic part, assembly | 0 |
| done | `Main.Proposition55::proposition_5_5.approximatingSequence_ext` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.abs_le_three` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.abs_sum_sub_le` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.abs_trapezoid_split` | subgoal of Proposition 5.5, eq. (direct-integral | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.coord_gradient` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.coord_sub` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.exists_abs_inner_le` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.exists_polar_ae_tendstoUniformlyOn_cov` | subgoal of Proposition 5.5, eq. (direct-covariation | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.exists_subseq_hessian` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.first_taylor_le` | subgoal of Proposition 5.5, first interval | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.inv_rpow_le_potentialProfile` | subgoal of Proposition 5.5, first interval | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.isWeakDerivative_sub` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.isWeakGradient_gradient` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.isWeakGradient_sub` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.isWeakHessian_sub` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.left_first` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.m_pos` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.memW_sub` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.monotone_sum_right` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.pathwiseCovariation_zero` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.preciseRepresentative_sub_continuous` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.sum_coord_smul` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.sum_eq_first_add` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendstoUniformlyOn_cov_smooth` | subgoal of Proposition 5.5, smooth part | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendstoUniformlyOn_integral_of_trapezoid` | subgoal of Proposition 5.5, eq. (direct-integral | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendstoUniformlyOn_of_approx_eventually` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendstoUniformlyOn_straddle` | subgoal of Proposition 5.5, eq. (direct-integral | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendsto_first_taylor` | subgoal of Proposition 5.5, first interval | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.tendsto_sum_abs_trapezoid` | subgoal of Proposition 5.5, eq. (direct-integral | 0 |
| done | `Main.Proposition55Covariation::proposition_5_5.vec_sub_continuous` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.abs_le_of_ofReal_le` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.ae_forall_notMem_of_null` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.ae_notMem_of_null` | subgoal of Proposition 5.5, absolute continuity of the laws at positive times | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.bddAbove_ratios_of_balanced` | subgoal of Proposition 5.5 / Remark 5.6 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.covRemSum` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.cov_le` | subgoal of Proposition 5.5, Theorem 2.3 applied in both directions | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.exists_polar_ae_limsup_le` | subgoal of Proposition 5.5, eq. (endpoint-control | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.full_norm` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.isLebesguePoint_coord_of_full_ne_top` | subgoal of Proposition 5.5, Lebesgue points | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.isLebesguePoint_of_full_ne_top` | subgoal of Proposition 5.5, Lebesgue points | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.limsup_le_of_le_mul` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.localMaximalFunction_le_full` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.maxFn` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.pos_left_of_one_le` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.taylorRemSum` | subgoal of Proposition 5.5 | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.taylor_le` | subgoal of Proposition 5.5, Theorem 2.3 at points with `M|∇²f| < ∞` | 0 |
| done | `Main.Proposition55Steps::proposition_5_5.volume_full_eq_top` | subgoal of Proposition 5.5 | 0 |
| done | `Main.SmoothItoAt::theorem_5_1.ito_at` | subgoal of Theorem 5.1 proof, eq. (14 | 0 |
| done | `Main.SmoothItoAt::theorem_5_1.ito_at.abs_trapezoid_le` | subgoal of Theorem 5.1 proof, (21 | 0 |
| done | `Main.SmoothItoAt::theorem_5_1.ito_at.stopped_sum_eq` | subgoal of Theorem 5.1 proof, (21 | 0 |
| done | `Main.SmoothItoAt::theorem_5_1.ito_at.sub_eq_sum_stopped` | subgoal of Theorem 5.1 proof, (21 | 0 |
| done | `Main.SmoothItoAt::theorem_5_1.ito_at.tendsto_trapezoid` | subgoal of Theorem 5.1 proof, (21 | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.gap_le` | subgoal of Lemma C.1 | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.nonneg` | subgoal of Lemma C.1 | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.prev` | subgoal of Lemma C.1, index shift | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.ratios` | subgoal of Lemma C.1, `M₂` | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.right_prev` | subgoal of Lemma C.1, index shift | 0 |
| done | `Main.SuccessiveRatioBound::successiveRatioBound.sum_prev_le` | subgoal of Lemma C.1, index shift | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.abs_inner_increment_le` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.abs_inner_increment_le_lintegral` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.abs_riemannSum_le` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.eventually_hessian_close` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.eventually_sum_abs_le` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covBound.le_lintegral_piece` | subgoal of Theorem 5.1 proof, (18 | 0 |
| done | `Main.Theorem51CovariationBound::theorem_5_1.covariation_bound` | subgoal of Theorem 5.1 proof, covariation bound | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.abs_covariation_sub_le` | subgoal of Theorem 5.1 proof, covariation estimate along an approximating sequence | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.contDiffBounded_sub` | subgoal of Theorem 5.1 proof: `C²_b` is closed under differences, used for `F_m - F_k` | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.gradient_smoothHessian_sub` | subgoal of Theorem 5.1 proof: linearity of `∇` and `∇²` on `C²` | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.isWeakDerivative_ae_unique` | subgoal of Theorem 5.1 proof, uniqueness: weak derivatives are unique a.e., by the fundamental lemma of the calculus of variations | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.isWeakHessian_ae` | subgoal of Theorem 5.1 proof, uniqueness: weak Hessians are unique a.e. and a.e.-strongly measurable | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.pathwiseCovariation_sub` | subgoal of Theorem 5.1 proof: linearity of the covariation on `C²_b` | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.tendsto_covariation` | subgoal of Theorem 5.1 proof, eq. (12 | 0 |
| done | `Main.Theorem51Steps::theorem_5_1.tendsto_integral` | subgoal of Theorem 5.1 proof, eq. (11 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.abs_coord_apply_basisVec_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.ae_norm_le` | subgoal of Theorem 5.1 proof: `μ^T_ω` is carried by the bounded range of `ω` | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.continuousOn_integral` | subgoal of Theorem 5.1 proof: continuity of the generalized covariation | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.continuousOn_matrixIntegral` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.continuous_qvExt` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.covariation_trace` | subgoal of Theorem 5.1 proof, eqs. (12 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.density_eq_zero_of_lt_norm` | subgoal of Theorem 5.1 proof, eq. (15 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.discreteQV_sub` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.eVariationOn_le_measure` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.eVariationOn_matrixIntegral_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.edist_matrixIntegral_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.exists_norm_le` | subgoal of Theorem 5.1 proof, eq. (15 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.exists_trace` | subgoal of Theorem 5.1 proof, eq. (9 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.exists_trace_stronglyMeasurable` | subgoal of Theorem 5.1 proof, eq. (9 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.integrableOn_coord` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.integrable_smoothHessian` | subgoal of Theorem 5.1 proof | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.isFiniteMeasure_occupation` | subgoal of Theorem 5.1 proof: the weighted occupation measure `μ^T_ω` is finite | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.lintegral_Ioc_le_four` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.lintegral_Ioc_trace_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.lintegral_enorm_add` | subgoal of Theorem 5.1 proof: additivity of the lower integral of norms | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.lintegral_sub_le` | subgoal of Theorem 5.1 proof, eq. (15 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.lintegral_trace_eq` | subgoal of Theorem 5.1 proof, eq. (10 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.matrixIntegral_congr_ae` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.matrixIntegral_sub` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.matrixIntegral_zero` | subgoal of Theorem 5.1 proof: the generalized covariation vanishes at zero | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.nullSingletonClass_stieltjesMeasure` | subgoal of Theorem 5.1 proof: `d[x]_π` has no atoms, since `[x]_π` is continuous | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.occupationSeminorm_eq_lintegral` | subgoal of Theorem 5.1 proof, eq. (15 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.pathwiseCovariation_eq_matrixIntegral` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.piece_eq_zero_of_lt_norm` | subgoal of Theorem 5.1 proof, eq. (15 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.qv_add_increment_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.setIntegral_Ioc_sub` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.smoothHessian_continuous_bounded` | subgoal of Theorem 5.1 proof: Hessians of `C^2_b` functions are continuous and bounded | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.stieltjesMeasure_le` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.stieltjesMeasure_le_four_trace` | subgoal of Theorem 5.1 proof, eq. (13 | 0 |
| done | `Main.Theorem51Trace::theorem_5_1.trace_ae_eq` | subgoal of Theorem 5.1 proof: independence of the trace | 0 |
| done | `Main.Theorem52::appendix_B.theorem_5_2_of_eq_41` | subgoal of Theorem 5.2 from eq. (41 | 0 |
| done | `Main.Theorem52Original::theorem_5_2_original_eq_theorem_5_2` | subgoal of Theorem 5.2 (v3, eqs. (17)-(20)), original authors' proof | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.exists_isometry_basisVec` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.integrable_piece` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.integral_closedBall_affine` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.integral_eq` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.integral_piece` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.piece_nonneg` | subgoal of Eq. (7 | 0 |
| done | `Occupation.DiscreteOccupationDensity::discreteOccupationDensity.setIntegral_closedBall_eq_ball` | subgoal of Eq. (7 | 0 |
| done | `Occupation.Lemma42::lemma_4_2.abs_integral_sub_grid_le` | subgoal of Lemma 4.2 proof, `tendsto_riemannStieltjes` grid step b: the Stieltjes integral | 0 |
| done | `Occupation.Lemma42::lemma_4_2.abs_integral_sub_le` | subgoal of Lemma 4.2 proof, first display | 0 |
| done | `Occupation.Lemma42::lemma_4_2.abs_sum_sub_grid_le` | subgoal of Lemma 4.2 proof, `tendsto_riemannStieltjes` grid step a: discrete sums | 0 |
| done | `Occupation.Lemma42::lemma_4_2.norm_increment_le` | subgoal of Lemma 4.2 proof: increments are bounded by the oscillation | 0 |
| done | `Occupation.Lemma42::lemma_4_2.tendsto_discreteTrace` | subgoal of Lemma 4.2 proof: discrete trace | 0 |
| done | `Occupation.Lemma42::lemma_4_2.tendsto_riemannStieltjes` | subgoal of Lemma 4.2 proof: Riemann–Stieltjes convergence | 0 |
| done | `Occupation.Lemma42::lemma_4_2.tendsto_sum_left` | subgoal of Lemma 4.2 proof, last display | 0 |
| done | `Occupation.Lemma42::lemma_4_2.tendsto_sum_sq` | subgoal of Lemma 4.2 proof: total discrete quadratic variation | 0 |
| done | `Occupation.Lemma42::lemma_4_2.traceMeasure_Ioc` | subgoal of Lemma 4.2 proof: Stieltjes measure of an interval | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.clm_integral_sphere` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.contDiffOn_norm_rpow` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.continuousOn_fderiv_fderiv_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.continuousOn_integral_sphere` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.eq_inv_integral` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.fderiv_fderiv_comp_norm_apply` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.fderiv_fderiv_norm_rpow_apply` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.fderiv_fderiv_norm_sub_rpow_apply` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.harmonicAt_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.hasFDerivAt_comp_norm` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.hasFDerivAt_fderiv_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.hasFDerivAt_integral_sphere` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.hasFDerivAt_norm_rpow_of_ne` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.hasFDerivAt_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integrableOn_term` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integral_Ioo_pow_mul` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integral_ball_polar` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integral_reflect` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integral_sphere_eq_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.integral_toSphere_isometry` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.laplacian_comp_norm` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.laplacian_newtonKernel` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.newton_ball` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.newton_ball_dim_one` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.newton_ball_dim_two` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.newton_ball_of_three_le` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.radial_eq_profile` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.radial_harmonic_eq` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.radial_ode_eq` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sphereMean_bounds` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sphereMean_eq_integral` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sphereMean_outside` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sphereMean_radial` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.sum_fderiv_fderiv_newtonKernel_sub` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.tendsto_sphereMean` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.toSphere_real_univ` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.volume_ball_eq` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationConstant::occupationConstant.volume_ball_half` | subgoal of Eq. (7 | 0 |
| done | `Occupation.OccupationSeminorm::occupationSeminorm.add_le` | subgoal of Section 4.2 seminorm | 0 |
| done | `Occupation.OccupationSeminorm::occupationSeminorm.congr_ae` | subgoal of Section 4.2: `‖·‖_{W^0_{ω,π}}` is defined on equivalence classes modulo Lebesgue-null sets | 0 |
| done | `Occupation.OccupationSeminorm::occupationSeminorm.neg` | subgoal of Section 4.2 seminorm | 0 |
| done | `Occupation.OccupationSeminorm::occupationSeminorm.smul` | subgoal of Section 4.2 seminorm | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.contDiffBounded_subset` | subgoal of Definition 4.3 | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.coord_smoothHessian` | subgoal of Definition 4.3 proof, `C²` functions have a weak Hessian: Hessian entries | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.directions_single_add_single` | subgoal of Definition 4.3 proof, `C²` functions have a weak Hessian: the multi-index `e_i + e_j` | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.integral_mul_fderiv_fderiv` | subgoal of Definition 4.3 proof, `C²` functions have a weak Hessian: integration by parts twice | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.isWeakHessian_smoothHessian` | subgoal of Definition 4.3 proof | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.occupationSeminorm_sub_self` | subgoal of Definition 4.3 proof, the constant approximating sequence `F_m = F` | 0 |
| done | `Occupation.PathwiseSobolevSpace::PathwiseSobolevSpace.testDeriv_single_add_single` | subgoal of Definition 4.3 proof, `C²` functions have a weak Hessian: the test derivative | 0 |
| done | `Occupation.Remark44::remark_4_4.aestronglyMeasurable_mollify_sub` | subgoal of Remark 4.4 inclusion, measurability | 0 |
| done | `Occupation.Remark44::remark_4_4.besselCapacity_le_of_admissible` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.conjExponent_facts` | subgoal of Remark 4.4 inclusion, conjugate exponent | 0 |
| done | `Occupation.Remark44::remark_4_4.continuousOn_brownianPath` | subgoal of Remark 4.4, Brownian case | 0 |
| done | `Occupation.Remark44::remark_4_4.discreteQuadraticVariation_add_self` | subgoal of Remark 4.4, Brownian case | 0 |
| done | `Occupation.Remark44::remark_4_4.dist_midpoint_half` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.incrementBall_subset_ball` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.integrableOn_norm_sub_rpow_neg` | subgoal of Remark 4.4, `d ≥ 3`, polar coordinates | 0 |
| done | `Occupation.Remark44::remark_4_4.integrable_mul_conj` | subgoal of Remark 4.4, Hölder | 0 |
| done | `Occupation.Remark44::remark_4_4.isBrownianPolar_singleton` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.isNull_singleton` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.lintegral_besselKernel_sq_eq_top` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.lintegral_le_eLpNorm_mul` | subgoal of Remark 4.4 inclusion, Hölder | 0 |
| done | `Occupation.Remark44::remark_4_4.lintegral_ofReal_mul_eq` | subgoal of Remark 4.4, lower vs. Bochner integral | 0 |
| done | `Occupation.Remark44::remark_4_4.measurableSet_incrementBall` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.measurable_besselKernel_one` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.memLp_piece` | subgoal of Remark 4.4, `d ≥ 3`, sufficiency | 0 |
| done | `Occupation.Remark44::remark_4_4.norm_sub_left_le` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.norm_sub_right_le` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.not_integrableOn_rpow_closedBall` | subgoal of Remark 4.4, `d ≥ 3`, necessity, homothety | 0 |
| done | `Occupation.Remark44::remark_4_4.not_memLp_piece_of_le` | subgoal of Remark 4.4, `d ≥ 3`, necessity | 0 |
| done | `Occupation.Remark44::remark_4_4.occupationConstant_pos` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.piece_eq_indicator` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.piece_le` | subgoal of Remark 4.4, `d ≤ 2` | 0 |
| done | `Occupation.Remark44::remark_4_4.piece_self` | subgoal of Remark 4.4 | 0 |
| done | `Occupation.Remark44::remark_4_4.tendsto_mollify_of_continuousAt` | subgoal of Remark 4.4 inclusion, path convergence | 0 |
| done | `Occupation.Remark44::remark_4_4.tendsto_seminorm_mollify_sub` | subgoal of Remark 4.4 inclusion, Hessian convergence | 0 |
| done | `Occupation.Remark44::remark_4_4.trace_eq_of_covariation` | subgoal of Remark 4.4, Brownian case | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel.le_kernel` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel.lintegral_sq_lt_top` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel.measurable` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel.nonneg` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark44::remark_4_4.truncKernel.tendsto_lintegral_sq` | subgoal of Remark 4.4, singletons polar for d ≥ 2 | 0 |
| done | `Occupation.Remark45::Partition.reverse_left` | subgoal of Remarks 4.1 and 4.5 | 0 |
| done | `Occupation.Remark45::Partition.reverse_right` | subgoal of Remarks 4.1 and 4.5 | 0 |
| done | `Occupation.Remark45::Rd.coord_one_apply` | subgoal of Remark 4.5, identifying `ℝ` with `ℝ^1` | 0 |
| done | `Occupation.Remark45::Rd.coord_one_injective` | subgoal of Remark 4.5, identifying `ℝ` with `ℝ^1` | 0 |
| done | `Occupation.Remark45::Rd.norm_one_eq` | subgoal of Remark 4.5, identifying `ℝ` with `ℝ^1` | 0 |
| done | `Occupation.Remark45::discreteLocalTime.reversed_eq` | subgoal of Remark 4.5, `λ^{n,-}_T` | 0 |
| done | `Occupation.Remark45::discreteOccupationDensity.piece_one` | subgoal of Remark 4.5, eq. (7 | 0 |
| done | `Occupation.Remark45::incrementBall_one_iff` | subgoal of Remark 4.5, eq. (7 | 0 |
| done | `Occupation.Remark45::occupationConstant_one` | subgoal of Remark 4.5, eq. (7 | 0 |
| done | `Occupation.Remark45::remark_4_5.abs_coord_apply_le` | subgoal of Remark 4.5, `|⟨M e_0, e_0⟩| ≤ ‖M‖` | 0 |
| done | `Occupation.Remark45::remark_4_5.abs_sub_le_integral` | subgoal of Remark 4.5, first increment estimate | 0 |
| done | `Occupation.Remark45::remark_4_5.abs_taylor_le` | subgoal of Remark 4.5, second increment estimate | 0 |
| done | `Occupation.Remark45::remark_4_5.ae_nonneg_of_weakLpTendsto` | subgoal of Remark 4.5, positivity of weak limits | 0 |
| done | `Occupation.Remark45::remark_4_5.card_straddle_le_one` | subgoal of Remark 4.5, the single truncated increment | 0 |
| done | `Occupation.Remark45::remark_4_5.covSum_eq_of_gradient` | subgoal of Remark 4.5, covariation sums in `d = 1` | 0 |
| done | `Occupation.Remark45::remark_4_5.eLpNorm_top_le_of_setIntegral_abs_le` | subgoal of Remark 4.5 bounded case, `L^∞` norm by duality | 0 |
| done | `Occupation.Remark45::remark_4_5.enorm_le_lintegral` | subgoal of Remark 4.5, increment estimate in `L^1` form | 0 |
| done | `Occupation.Remark45::remark_4_5.enorm_stopped_sum_le` | subgoal of Remark 4.5, sum over all increments | 0 |
| done | `Occupation.Remark45::remark_4_5.exists_deriv` | subgoal of Remark 4.5, `W^{2,1}(ℝ | 0 |
| done | `Occupation.Remark45::remark_4_5.exists_hasDerivAt_of_weak` | subgoal of Remark 4.5, `W^{2,1}(ℝ | 0 |
| done | `Occupation.Remark45::remark_4_5.exists_pairing` | subgoal of Remark 4.5 bounded case, the `L^1`–`L^∞` pairing | 0 |
| done | `Occupation.Remark45::remark_4_5.exists_uniform_bound` | subgoal of Remark 4.5 bounded case, Banach–Steinhaus | 0 |
| done | `Occupation.Remark45::remark_4_5.isWeakDerivative_deriv` | subgoal of Remark 4.5, `F'' = (F' | 0 |
| done | `Occupation.Remark45::remark_4_5.lintegral_line_le` | subgoal of Remark 4.5, from `ℝ` back to `ℝ^1` | 0 |
| done | `Occupation.Remark45::remark_4_5.riemannSum_eq_of_gradient` | subgoal of Remark 4.5, left sums in `d = 1` | 0 |
| done | `Occupation.Remark45::remark_4_5.setIntegral_abs_le_opNorm` | subgoal of Remark 4.5 bounded case, testing against signs | 0 |
| done | `Occupation.Remark45::remark_4_5.sum_completed_le` | subgoal of Remark 4.5, completed increments | 0 |
| done | `Occupation.Remark45::remark_4_5.sum_straddle_le` | subgoal of Remark 4.5, the truncated increment | 0 |
| done | `Occupation.Remark45::remark_4_5.tendsto_of_approx` | subgoal of Remark 4.5, the `limsup_n`, then `m → ∞` argument | 0 |
| done | `Occupation.Remark45::remark_4_5.weakLpTendsto_congr` | subgoal of Remark 4.5, weak convergence is a.e.-invariant | 0 |
| done | `Occupation.Remark45::remark_4_5.weakLpTendsto_half_add` | subgoal of Remark 4.5, averaging | 0 |
| done | `Occupation.Remark45::remark_4_5.weakLpTendsto_posPart` | subgoal of Remark 4.5, positive part | 0 |
| done | `Occupation.Remark45::remark_4_5_term_eq` | subgoal of Remark 4.5, identity off the endpoints | 0 |
| done | `Occupation.WeightedOccupationMeasure::weightedOccupationMeasure.integral_eq` | subgoal of Lemma 4.2 | 0 |
| done | `Smooth.Corollary32::corollary_3_2.pathwiseCovariation_eq` | subgoal of Corollary 3.2 proof, via Proposition 3.1 | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula` | subgoal of Corollary 3.2 proof, [Föl81] | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.abs_taylor2_le` | subgoal of [Föl81] proof: second-order Taylor remainder | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.contDiffBounded_gradient` | subgoal of [Föl81] proof: `∇f ∈ C^1_b` for `f ∈ C^2_b` | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.hessian_symm` | subgoal of [Föl81] proof: the Hessian of a `C²` function is symmetric | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.riemannSum_eq` | subgoal of [Föl81] proof: at `t = T` the stopped left Riemann sum is the plain one | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.sub_eq_sum` | subgoal of [Föl81] proof: telescoping `f(ω(T | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.tendsto_hessian_left` | subgoal of [Föl81] proof: `∑_k ⟨∇²f(ω(t_k | 0 |
| done | `Smooth.FollmerItoFormula::follmer_ito_formula.tendsto_remainder` | subgoal of [Föl81] proof: the second-order Taylor remainders sum to `o(1 | 0 |
| done | `Smooth.HasQuadraticVariation::HasQuadraticVariation.tendsto_cross` | subgoal of Section 3 Q^π(ℝ^d | 0 |
| done | `Smooth.HasQuadraticVariation::HasQuadraticVariation.traceExt` | subgoal of Lemma 4.2 trace measure | 0 |
| done | `Smooth.HasQuadraticVariation::HasQuadraticVariation.traceExt_monotone` | subgoal of Lemma 4.2 trace measure | 0 |
| done | `Smooth.HasQuadraticVariation::HasQuadraticVariation.trace_monotoneOn` | subgoal of Lemma 4.2 trace measure | 0 |
| done | `Smooth.HasScalarQuadraticVariation::HasScalarQuadraticVariation.qvExt` | subgoal of Eq. (5 | 0 |
| done | `Smooth.HasScalarQuadraticVariation::HasScalarQuadraticVariation.qvExt_monotone` | subgoal of Eq. (5 | 0 |
| done | `Smooth.PathOscillation::pathOscillation.vanishes_of_mesh` | subgoal of Eq. (6 | 0 |
| done | `Smooth.Proposition31::proposition_3_1.abs_integral_sub_grid_le` | subgoal of Proposition 3.1 proof, convergence of `I_1^n`, grid step | 0 |
| done | `Smooth.Proposition31::proposition_3_1.inner_apply_eq` | subgoal of Proposition 3.1 proof, `⟨∇f, δω ᵗδω⟩` by polarization | 0 |
| done | `Smooth.Proposition31::proposition_3_1.norm_sub_left_le` | subgoal of Proposition 3.1 proof, (6 | 0 |
| done | `Smooth.Proposition31::proposition_3_1.norm_taylor_le` | subgoal of Proposition 3.1 proof, Newton–Leibniz remainder `r_k^n` | 0 |
| done | `Smooth.Proposition31::proposition_3_1.riemannSum_eq` | subgoal of Proposition 3.1 proof: splitting the discrete covariation | 0 |
| done | `Smooth.Proposition31::proposition_3_1.stieltjesMeasure_Ioc` | subgoal of Proposition 3.1 proof: Stieltjes measure of an interval | 0 |
| done | `Smooth.Proposition31::proposition_3_1.tendsto_boundary` | subgoal of Proposition 3.1 proof: the straddling interval `t_k < t < t_{k+1}` contributes at most `sup |∇f| · osc(ω, π_n | 0 |
| done | `Smooth.Proposition31::proposition_3_1.tendsto_main` | subgoal of Proposition 3.1 proof: `I_1^n(t | 0 |
| done | `Smooth.Proposition31::proposition_3_1.tendsto_remainder` | subgoal of Proposition 3.1 proof: `I_2^n(t | 0 |
| done | `Smooth.Proposition31::proposition_3_1.tendsto_riemannStieltjes` | subgoal of Proposition 3.1 proof, convergence of `I_1^n`, [CF10] | 0 |
| done | `Sobolev.DimOne::dimOne.continuous_coord_zero` | subgoal of dimension one, D1.3a: `v ↦ v⁰` is continuous | 0 |
| done | `Sobolev.DimOne::dimOne.continuous_single_zero` | subgoal of dimension one, D1.3b: `t ↦ t e_0` is continuous | 0 |
| done | `Sobolev.DimOne::dimOne.coord_zero_apply` | subgoal of dimension one, D1.1: the coordinate `v⁰ = ⟨v, e_0⟩` is `v 0` | 0 |
| done | `Sobolev.DimOne::dimOne.coord_zero_single` | subgoal of dimension one, D1.2: `(t e_0 | 0 |
| done | `Sobolev.DimOne::dimOne.integral_comp_coord_zero` | subgoal of dimension one, D1.6: change of variables `∫_{ℝ¹} f(v⁰ | 0 |
| done | `Sobolev.DimOne::dimOne.isWeakDerivative_single_iff` | subgoal of dimension one, D2.9: the weak derivative `D^{e_0}` on `ℝ¹` is the one-variable weak derivative on `ℝ` | 0 |
| done | `Sobolev.DimOne::dimOne.locallyIntegrable_comp_coord_zero_iff` | subgoal of dimension one, D1.8: local integrability transfers along `v ↦ v⁰` | 0 |
| done | `Sobolev.DimOne::dimOne.measurableEmbedding_coord_zero` | subgoal of dimension one, D1.3c: `v ↦ v⁰` is a measurable embedding, as the composite of the measurable equivalences `ℝ¹ ≃ (Fin 1 → ℝ | 0 |
| done | `Sobolev.DimOne::dimOne.measurable_coord_zero` | subgoal of dimension one, D1.4: `v ↦ v⁰` is measurable | 0 |
| done | `Sobolev.DimOne::dimOne.measurePreserving_coord_zero` | subgoal of dimension one, D1.5: `v ↦ v⁰` maps Lebesgue measure on `ℝ¹` to Lebesgue measure on `ℝ` | 0 |
| done | `Sobolev.DimOne::dimOne.order_eq_apply_zero` | subgoal of dimension one, D2.5: `|α| = α_0` for `α ∈ ℕ¹` | 0 |
| done | `Sobolev.DimOne::dimOne.single_coord_zero` | subgoal of dimension one, D1.3: `v = v⁰ e_0` in `ℝ¹` | 0 |
| done | `Sobolev.DimOne::dimOne.testDeriv_single_eq_deriv` | subgoal of dimension one, D2.3: the test derivative `D^{e_0} ψ` is the ordinary derivative along `ℝ` | 0 |
| done | `Sobolev.DimOne::dimOne.test_comp_coord_zero` | subgoal of dimension one, D2.2: a test function on `ℝ` lifts to a test function on `ℝ¹` | 0 |
| done | `Sobolev.DimOne::dimOne.test_comp_single` | subgoal of dimension one, D2.1: a test function on `ℝ¹` restricts to a test function on `ℝ` | 0 |
| done | `Sobolev.HardyLittlewood::hardyLittlewood.le_globalMaximalFunction` | subgoal of Hardy–Littlewood, `M_1 f ≤ M f` pointwise | 0 |
| done | `Sobolev.HardyLittlewood::hardyLittlewood.le_globalMaximalFunction_of` | subgoal of Hardy–Littlewood, `M_1 f ≤ M f` pointwise (any `M_R`, `R ∈ (0, ∞]` | 0 |
| done | `Sobolev.HardyLittlewood::hardyLittlewood.lintegral_rpow_le` | subgoal of Hardy–Littlewood, strong type `(p, p | 0 |
| done | `Sobolev.HardyLittlewood::hardyLittlewood.lintegral_rpow_le_full` | subgoal of Hardy–Littlewood maximal inequality, strong type `(p, p | 0 |
| done | `Sobolev.HardyLittlewood::hardyLittlewood.lintegral_rpow_le_of` | subgoal of Hardy–Littlewood, strong type `(p, p | 0 |
| done | `Sobolev.IsLebesguePoint::IsLebesguePoint.of_continuous` | subgoal of Definition 4.3, continuous functions | 0 |
| done | `Sobolev.IsLebesguePoint::IsLebesguePoint.tendsto_of_continuous` | subgoal of Definition 4.3, continuous functions | 0 |
| done | `Sobolev.Lemma22::lemma_2_2.lintegral_closedBall_kernel_le_of_ge` | subgoal of Lemma 2.2 proof, `d ≤ α` | 0 |
| done | `Sobolev.Lemma22::lemma_2_2.lintegral_closedBall_kernel_le_of_lt` | subgoal of Lemma 2.2 proof, `α < d` | 0 |
| done | `Sobolev.Lemma22::lemma_2_2.lintegral_closedBall_le` | subgoal of Lemma 2.2 proof, maximal function on a closed ball | 0 |
| done | `Sobolev.Lemma22::lemma_2_2.lintegral_shell_le` | subgoal of Lemma 2.2 proof, `α < d`, one dyadic shell | 0 |
| done | `Sobolev.Lemma22::lemma_2_2.subset_closedBall` | subgoal of Lemma 2.2 proof, `Q ⊂ B̄(x, diam Q | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.congr_ae` | subgoal of `M_1`, `M_1 f` depends only on the a.e. class of `f` | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.le_add` | subgoal of `M_1`, sublinearity: `|f| ≤ |g| + |h|` gives `M_1 f ≤ M_1 g + M_1 h` | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.lowerSemicontinuous_mul_measure_ball` | subgoal of `M_1`, `M_1 f` is Borel: `x ↦ c ν(B(x, r | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.measurable` | subgoal of `M_1`, `M_1 f` is Borel | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.measurable_full` | subgoal of `M = M_∞`, `M f` is Borel | 0 |
| done | `Sobolev.LocalMaximalFunction::localMaximalFunction.measurable_of` | subgoal of `M_1`, `M_1 f` is Borel, any `R ∈ (0, ∞]`: a supremum of lower semicontinuous ball averages | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.Exists.of_continuous` | subgoal of Definition 4.3, continuous functions | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.Exists.of_isLebesguePoint` | subgoal of eq. (3 | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.Exists.tendsto` | subgoal of eq. (3 | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.eq_of_continuous` | subgoal of Definition 4.3, continuous functions | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.eq_of_tendsto` | subgoal of eq. (3 | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.eq_self_of_continuous` | subgoal of Definition 4.3, continuous functions | 0 |
| done | `Sobolev.PreciseRepresentative::preciseRepresentative.tendsto_of_isLebesguePoint` | subgoal of eq. (3 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.abs_sub_average_le` | subgoal of Theorem 2.1 proof, the Lebesgue-point limit | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.abs_sub_le_lintegral_segment` | subgoal of Theorem 2.1 proof, (2 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.ball_subset_subset` | subgoal of Theorem 2.1 proof: ball sandwich for cubes and balls | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.contDiff_convolution` | subgoal of Theorem 2.1 proof, mollification step 1 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.coord_integrable` | subgoal of Theorem 2.1 proof, mollification: the weak gradient of `f ∈ W^{1,1}` is integrable, since it agrees a.e. with the `L¹` weak derivatives given by `W^{1,1}` | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.exists_mollifier` | subgoal of Theorem 2.1 proof, mollification: a smooth approximate identity exists | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.exists_subseq_ae_tendsto_zero` | subgoal of Theorem 2.1 proof, mollification: `L¹` convergence gives a.e. convergence of a subsequence, for `ℝ≥0∞`-valued functions | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.isCubeOrBall_props` | subgoal of Theorem 2.1 proof: cubes and balls | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.lintegral_Ioc_rpow_indicator_le` | subgoal of Theorem 2.1 proof, (2 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.lintegral_ball_kernel_le` | subgoal of Theorem 2.1 proof, [BH93, Lemma 2] with `α = 1` | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.lintegral_comp_homothety_le` | subgoal of Theorem 2.1 proof, (2 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.lintegral_convolution_le` | subgoal of Theorem 2.1 proof, mollification step 2: Young's inequality in `L¹` | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.lintegral_potential_le` | subgoal of Theorem 2.1 proof: the Riesz potential `I¹_Q` is bounded on `L¹(Q | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.poincare_ae` | subgoal of Theorem 2.1 proof, eq. (2 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.poincare_of_contDiff` | subgoal of Theorem 2.1 proof, eq. (2 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.preciseRepresentative_eq` | subgoal of Theorem 2.1 proof: at a Lebesgue point the precise representative is the Lebesgue value | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.tendsto_convolution` | subgoal of Theorem 2.1 proof, mollification step 4 | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.tendsto_convolution_of_hasCompactSupport` | subgoal of Theorem 2.1 proof, mollification step 3: continuous compactly supported case | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.tendsto_lintegral_gradient` | subgoal of Theorem 2.1 proof, mollification: `∇(f * ψ_n | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.testDeriv_single` | subgoal of Theorem 2.1 proof, mollification step 1, first-order test derivative | 0 |
| done | `Sobolev.Theorem21First::theorem_2_1_first.volume_inter_ball_ge` | subgoal of Theorem 2.1 proof: cubes and balls have positive density at each of their points | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.abs_sub_taylorAverage_le` | subgoal of Theorem 2.1 proof, second estimate: [BH93, Thm 1, (5 | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.abs_taylor_le` | subgoal of Theorem 2.1 proof, second estimate, (5 | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.coord_hessian_integrable` | subgoal of Theorem 2.1 proof, second estimate: the Hessian entries are integrable | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.hessian_convolution` | subgoal of Theorem 2.1 proof, second estimate: the mollification of a `W^{2,1}` function is `C²`, with second derivatives the mollified weak Hessian entries | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.integrable_hessian` | subgoal of Theorem 2.1 proof, second estimate: the weak Hessian of a `W^{2,1}` function is integrable as an operator-valued map | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.isWeakGradient_coord` | subgoal of Theorem 2.1 proof, second estimate: the coordinates `∂_i f` of the weak gradient have weak gradient `(∂_j ∂_i f | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.lintegral_ball_kernel2_le` | subgoal of Theorem 2.1 proof, second estimate: [BH93, Lemma 2] with `α = 2`, in the unified form `⨍_{B(x,r | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.lintegral_comp_homothety_sq_le` | subgoal of Theorem 2.1 proof, second estimate, (5 | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.lintegral_potential2_le` | subgoal of Theorem 2.1 proof, second estimate: the local Riesz potential of order `2` is bounded on `L¹(Q | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.memW_coord` | subgoal of Theorem 2.1 proof, second estimate: `∂_i f ∈ W^{1,1}` | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.norm_le_sum_entries` | subgoal of Theorem 2.1 proof, second estimate: a bilinear form is bounded by the sum of its entries in the standard basis | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.poincare2_ae` | subgoal of Theorem 2.1 proof, second estimate, (5 | 0 |
| done | `Sobolev.Theorem21Second::theorem_2_1_second.poincare2_of_contDiff` | subgoal of Theorem 2.1 proof, second estimate, (5 | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.abs_average_sub_average_le` | subgoal of Theorem 2.3 proof: averages over comparable concentric balls are close, `|f_{B(x,s | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.abs_average_sub_average_le_maximal` | subgoal of Theorem 2.3 proof: telescoping over dyadic radii, `|f_{B(x,s | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.closedBall_midpoint` | subgoal of Theorem 2.3 proof: the ball with diameter `[x, y]` | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.isLebesguePoint_of_maximal_lt_top` | subgoal of Theorem 2.3 proof: if `M_R|∇f|(x | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.lintegral_abs_sub_average_ball_le` | subgoal of Theorem 2.3 proof, Poincaré on balls: `∫_B |f - f_B| ≤ C r ∫_B |∇f|` | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.lintegral_ball_potential_le` | subgoal of Theorem 2.3 proof, Poincaré on balls, step 1: the Riesz potential `I¹` on a ball `B` of radius `r` is bounded on `L¹(B | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.lintegral_kernel_le_maximal` | subgoal of Theorem 2.3 proof: Lemma 2.2 for vector- or operator-valued integrands, with the maximal radius enlarged to any `R ≥ diam Q` | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.maximal_coord_hessian_le` | subgoal of Theorem 2.3 proof: the gradient of `∂_i f` is dominated by the Hessian | 0 |
| done | `Sobolev.Theorem23Steps::theorem_2_3.maximal_lt_top_of_isLebesguePoint` | subgoal of Theorem 2.3 proof: at a common Lebesgue point of the coordinates of a locally integrable `G`, some local maximal function of `G` is finite | 0 |
| done | `Sobolev.WeakDerivReal::weakDerivReal.ae_eq_const_add_primitive` | subgoal of Remark 4.5, `d = 1` | 0 |
| done | `Sobolev.WeakDerivReal::weakDerivReal.exists_ae_eq_const` | subgoal of Remark 4.5, `d = 1`, du Bois-Reymond lemma | 0 |
| done | `Sobolev.WeakDerivReal::weakDerivReal.exists_eq_zero_of_le_abs` | subgoal of Remark 4.5, `d = 1` | 0 |
| done | `Sobolev.WeakDerivReal::weakDerivReal.integral_eq_intervalIntegral` | subgoal of Remark 4.5, `d = 1` | 0 |
| done | `Sobolev.WeakDerivReal::weakDerivReal.integral_primitive_mul_deriv` | subgoal of Remark 4.5, `d = 1` | 0 |
| done | `Sobolev.WeakDerivativeBasic::IsWeakDerivative.ae_unique` | subgoal of Section 2.1, uniqueness of weak derivatives | 0 |
| done | `Sobolev.WeakDerivativeBasic::IsWeakDerivative.multiIndex_cases` | subgoal of Section 2.1, the multi-indices of order `≤ 1` are `0` and the `e_i` | 0 |
| done | `Sobolev.WeakDerivativeBasic::IsWeakDerivative.testDeriv_zero` | subgoal of Section 2.1, `D^0 φ = φ` | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.coord_apply` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.coord_sum_smul_basisVec` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.disjoint_Ioc_grid` | subgoal of Itô infrastructure for Prop. 5.4, step B, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.exists_rep_increment` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.iIndepFun_bool` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.increment_moments` | subgoal of Itô infrastructure for Prop. 5.4, step A, increment moments | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.indepFun_coords_past_shift` | subgoal of Itô infrastructure for Prop. 5.4, step A, independent Brownian coordinates: the joint past is independent of the joint future increments | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.indepFun_map_of_comp` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.indepFun_naturalSigma_increment` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.indepFun_past_increment` | subgoal of Itô infrastructure for Prop. 5.4, step A, canonical space | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.indep_naturalSigma_increment` | subgoal of Itô infrastructure for Prop. 5.4, step A | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.inner_eq_sum_coord` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.integral_inner_increment_mul_eq_zero` | subgoal of Itô infrastructure for Prop. 5.4, step A, cross terms | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.integral_inner_increment_sq` | subgoal of Itô infrastructure for Prop. 5.4, step A, one-step isometry | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.integral_sq_elementaryIntegral` | subgoal of Itô infrastructure for Prop. 5.4, step B, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.measurable_B` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.measurable_coord` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.memLp_inner_increment` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.norm_sq_elementaryValue` | subgoal of Itô infrastructure for Prop. 5.4, step B, helper | 0 |
| done | `Stochastic.BrownianIncrements::brownianIto.norm_sq_eq_sum_coord` | subgoal of Itô infrastructure for Prop. 5.4, step A, helper | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.B_ofCoords` | subgoal of Lemma A.1 proof, step 2a: coordinates of `B` | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.ae_path_zero` | subgoal of Corollary 5.3 proof, `B(0 | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.continuousOn_path` | subgoal of Corollary 5.3 proof, Brownian paths are continuous on `[0, T]` | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.covariance_coordIncrements_eq_zero` | subgoal of Lemma A.1 proof, step 2d-ii: uncorrelated | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.hasGaussianLaw_coordIncrements` | subgoal of Lemma A.1 proof, step 2d-i: jointly Gaussian | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.hasLaw_increment` | subgoal of Lemma A.1 proof, step 2c: `Z_i^n ∼ N(0, I_d | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.hasLaw_sum_smul_basisVec` | subgoal of Lemma A.1 proof, step 2b: from coordinates to `N(0, I_d | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.iIndepFun_increments` | subgoal of Lemma A.1 proof, step 2d: the `Z_i^n` are independent | 0 |
| done | `Stochastic.BrownianLaw::brownianIto.iIndepFun_map_of_comp` | subgoal of Lemma A.1 proof, step 2d-iii: transport to `ℙ_x = Q ∘ g⁻¹` | 0 |
| done | `Stochastic.DoobLr::doobLr.lintegral_rpow_Ioc` | subgoal of original authors' proof of Theorem 5.2, Doob `L^r` | 0 |
| done | `Stochastic.DoobLr::doobLr.lintegral_rpow_le_of_weak_type` | subgoal of original authors' proof of Theorem 5.2, Doob `L^r`, weak type ⇒ strong type | 0 |
| done | `Stochastic.DoobLr::doobLr.lintegral_sup_rpow_le` | subgoal of Theorem 5.2 original authors' proof, Doob L^r maximal inequality | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.IsClock.ae_forall_eq_zero` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.IsClock.measurable_apply` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.ae_eq_of_clock` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.ae_eq_of_isGeneralLocalItoIntegral` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.cumul_left` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.cumul_mono` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_clockCut_le` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_eq_cumul` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_left` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_localizedIntegrand_le` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_mono` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.energy_of_nonpos` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.exists_isGeneralLocalItoIntegral` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isClock_cumul` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isClock_energy` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isGeneralLocalItoIntegral_of_isL2` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isProgressiveENN_enorm_sq` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isProgressive_clockCut` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.isProgressive_localizedIntegrand` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.le_localizingTime_iff` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.lintegral_cut_le` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.lintegral_energy_clockCut_lt_top` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.lintegral_energy_localizedIntegrand_lt_top` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.localizedIntegrand_eq` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.localizedIntegrand_eq_clockCut` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.measurable_cumul_prod` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.measurable_energy` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.GeneralLocalIto::generalLocalIto.measurable_energy_prod` | subgoal of Prop. 5.4 general local Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.ae_eq_zero_at_zero` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.afterGrid_castSucc_succ` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.afterGrid_succ_succ` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.afterIntegrand_enorm_le` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.afterIntegrand_sub` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.elementaryIntegral_after` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.elementaryValue_after` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.exists_stronglyMeasurable_version` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.integral_mul_sub_eq_zero` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.isL2ItoIntegral_afterIntegrand` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.isProgressive_afterIntegrand` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.lintegral_enorm_sq_eq` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.lintegral_indicator_sub_sq` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.lintegral_sq_add_of_orth` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.lintegral_sq_sum_indicator_sub` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.max_sub_max_eq` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.monotone_afterGrid` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoIncrement::itoIncrement.tendsto_truncated` | subgoal of Itô infrastructure for Prop. 5.4, increments of the L² Itô integral | 0 |
| done | `Stochastic.ItoLimit::itoLimit.ae_energy_lt_top` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.aemeasurable_iSup_Icc_enorm` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.aemeasurable_section` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.energy_cauchy_in_prob` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.energy_sub_comm` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.energy_sub_tendsto_in_prob` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.exists_isGeneralLocalItoIntegral_limit` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.measure_eventually_le` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLimit::itoLimit.tendsto_lintegral_min` | subgoal of Itô infrastructure for Prop. 5.4, limits of L² Itô integrals | 0 |
| done | `Stochastic.ItoLocality::itoLocality.ae_eq_zero_of_clock_fixed` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.ae_forall_eq_zero_of_clock` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.aemeasurable_lintegral_Ioc` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_last` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_le` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_mono` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_nonneg` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_succ_le` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoLocality::itoLocality.grid_zero` | subgoal of Itô infrastructure for Prop. 5.4, locality along a clock | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.add_sq_le_four` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.add_two_mul_sq_le` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.aemeasurable_iSup_Icc` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.lintegral_indicator_energy_le` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.meas_sup_finite_le` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.meas_sup_gt_le` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.meas_sup_sub_gt_le` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.sq_iSup` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.stopped_sum_bound` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoMaximal::itoMaximal.sum_lintegral_Ioc` | subgoal of Itô infrastructure for Prop. 5.4, maximal and energy bounds | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.ae_B_zero_eq` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.ae_follmerIntegral_eq` | subgoal of Itô infrastructure for Prop. 5.4, step D, pathwise integral of `∇F_m` is `J_m` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.aemeasurable_iSup_Icc` | subgoal of Itô infrastructure for Prop. 5.4, step D, measurability of the running supremum | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.bdg_two` | subgoal of Itô infrastructure for Prop. 5.4, step D, Burkholder–Davis–Gundy inequality, `p = 2` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.continuousOn_itoRiemannSum` | subgoal of Itô infrastructure for Prop. 5.4, step D, `S` has continuous paths on `[0, T]` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.elementaryValue_eta_ae_eq` | subgoal of Itô infrastructure for Prop. 5.4, step D, the integrand `g(B(η(u | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.exists_isL2ItoIntegral_of_lipschitz` | subgoal of Itô infrastructure for Prop. 5.4, step D, existence of `J_m` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.isL2ItoIntegral_congr_integrand` | subgoal of Itô infrastructure for Prop. 5.4, step D, the `L²` integral only sees the integrand a.e. in time | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.isL2ItoIntegral_itoRiemannSum_of_lipschitz` | subgoal of Itô infrastructure for Prop. 5.4, step D, `S` is an `L²` integral also for unbounded Lipschitz `g`, the case needed in the BDG bound for `S_n^m - J_m` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.isProgressive_comp_eta` | subgoal of Itô infrastructure for Prop. 5.4, step D, `g(B(η(u | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.isProgressive_comp_path` | subgoal of Itô infrastructure for Prop. 5.4, step D, `g(B(u | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.isProgressive_comp_path_of_measurable` | subgoal of Itô infrastructure for Prop. 5.4, step C, `G(B | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.itoRiemannSum_eq_elementaryIntegral` | subgoal of Itô infrastructure for Prop. 5.4, step D, `S` as an elementary integral | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_comp_path_sq_lt_top` | subgoal of Itô infrastructure for Prop. 5.4, step D, finite energy of `g(B | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_eta_sub_sq_le` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_increment_sq` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_lipschitz_comp_sub_le` | subgoal of Itô infrastructure for Prop. 5.4, step D, Lipschitz step of the BDG bound | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_path_eta_sub_le` | subgoal of Itô infrastructure for Prop. 5.4, step D, the last step of the BDG bound | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lintegral_sup_itoRiemannSum_sub_le` | subgoal of Itô infrastructure for Prop. 5.4, step D, BDG bound for `S_n^m - J_m` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.lipschitz_gradient_of_contDiffBounded` | subgoal of Itô infrastructure for Prop. 5.4, step E, `∇F_m` is globally Lipschitz with constant `‖∇²F_m‖_∞` for `F_m ∈ C²_b` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.measurable_path_prod` | subgoal of Itô infrastructure for Prop. 5.4, step C, joint measurability of `B`, piecewise | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.measurable_projIcc_eval_prod` | subgoal of Itô infrastructure for Prop. 5.4, step C, joint measurability of the clamped path, Carathéodory | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.measurable_sq_sub_proj` | subgoal of Itô infrastructure for Prop. 5.4, step D, helper | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.memLp_comp_path_of_lipschitz` | subgoal of Itô infrastructure for Prop. 5.4, step D, the coefficients `g(B(t_j | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.path_eq_ite` | subgoal of Itô infrastructure for Prop. 5.4, step C, the path through the clamp to `[0, T]` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.riemannSum_path_eq_itoRiemannSum` | subgoal of Itô infrastructure for Prop. 5.4, step D, `S_n^m` is the Föllmer Riemann sum along `B` | 0 |
| done | `Stochastic.ItoRiemannSums::brownianIto.tendsto_iSup_of_tendsto_iSup_sq` | subgoal of Itô infrastructure for Prop. 5.4, step D, `sup |·|² → 0` gives `sup |·| → 0` | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.abs_add_rpow_le` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.abs_rpow_mul_abs_le` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.abs_rpow_sub_rpow_le` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.abs_signedPow` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.abs_signedPow_sub_le` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.hasDerivAt_abs_rpow'` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.integrable_abs_rpow` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.integral_mul_eq_zero` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.integral_rpow_sum_le` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.lintegral_enorm_rpow_eq` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.lintegral_enorm_rpow_eq_eLpNorm` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.lintegral_rpow_sub_condExp_le` | subgoal of Appendix B, via the conditional form of Jensen's inequality | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.martingale_sum` | subgoal of eq. (39 | 0 |
| done | `Stochastic.VonBahrEsseen::vonBahrEsseen.measurable_signedPow` | subgoal of eq. (39 | 0 |

## All modules by section

### Stochastic integration

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Stochastic.BrownianIncrements` | Brownian increments, natural filtration, elementary Ito integrals (Prop 5.4 / App. B infrastructure) | 0 |  |
| done | `Stochastic.BrownianLaw` | Law of Brownian increments, independence over partitions, B(0) = x0 and path continuity (infrastructure) | 0 |  |
| done | `Stochastic.DoobLr` | Theorem 5.2 original authors' proof (Appendix B, eq. (martingale-moments)) infrastructure: Doob L^r maximal inequality, discrete time, r > 1 | 0 |  |
| done | `Stochastic.GeneralLocalIto` | General local Ito integral: existence, uniqueness, L2 integrals, clock cuts (Prop 5.4) | 0 |  |
| done | `Stochastic.IsGeneralLocalItoIntegral` | General local Ito integral (Prop 5.4), localized at sigma_n = inf{t : int_0^t |theta|^2 > n} | 0 |  |
| done | `Stochastic.ItoIncrement` | Prop 5.4 infrastructure: increments of the L2 Ito integral (conditional isometry, orthogonality, discrete stopped sums) | 0 |  |
| done | `Stochastic.ItoLimit` | Prop 5.4 infrastructure: limits of L2 Ito integrals (L1-Cauchy terminal values + ds dP-a.e. convergence of integrands => energy finite a.s., general local integral of the limit, uniform convergence in probability) | 0 |  |
| done | `Stochastic.ItoLocality` | Prop 5.4 infrastructure: locality of the L2 Ito integral along an adapted clock | 0 |  |
| done | `Stochastic.ItoMaximal` | Prop 5.4 infrastructure: Doob weak-L1 for continuous L2 Ito integrals, Lenglart-type energy bound E[1_{sup|I|<=eps} int_0^T|H|^2] <= eps^2, comparison of general local integrals via a clock cut | 0 |  |
| done | `Stochastic.ItoRiemannSums` | Ito Riemann sums of Lipschitz integrands, BDG p=2, L2 Ito integrals (Prop 5.4 infrastructure) | 0 |  |
| done | `Stochastic.VonBahrEsseen` | Theorem 5.2 original authors' proof: App. B eq. (39) (martingale-moments), von Bahr-Esseen + Doob L^r; conditional Jensen | 0 |  |

### Preliminaries

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Basic.ContDiffBounded` | C^k_b | 0 |  |
| done | `Basic.IsCubeOrBall` | Section 2.1 cube or ball Q | 0 |  |
| done | `Basic.Partition` | Section 3 (partitions) | 0 |  |
| done | `Basic.Rd` |  | 0 |  |
| done | `Basic.SmoothHessian` |  | 0 |  |
| done | `Basic.WeakLpTendsto` | Remarks 4.4/4.5 weak L^r convergence | 0 |  |

### §2.1 Sobolev spaces

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Sobolev.DimOne` | Rd 1 = R transfer lemmas for weak derivatives (Remark 4.5, d = 1) | 0 |  |
| done | `Sobolev.HardyLittlewood` | Hardy–Littlewood bound for M_1 (Appendix C; bridge to Carleson project) | 0 |  |
| done | `Sobolev.IsLebesguePoint` |  | 0 |  |
| done | `Sobolev.IsWeakDerivative` | Section 2.1 weak derivative | 0 |  |
| done | `Sobolev.IsWeakGradient` |  | 0 |  |
| done | `Sobolev.IsWeakHessian` |  | 0 |  |
| done | `Sobolev.Lemma22` | Lemma 2.2 | 0 |  |
| done | `Sobolev.LocalMaximalFunction` | Section 2.1 M_R f | 0 |  |
| done | `Sobolev.MemW` | Section 2.1 W^{k,p} | 0 |  |
| done | `Sobolev.PreciseRepresentative` | Eq. (3) | 0 |  |
| done | `Sobolev.StandardMollification` | Standard mollifications F_m = eta_m * F (Corollary 5.3) | 0 |  |
| done | `Sobolev.Theorem21` | Theorem 2.1 | 0 |  |
| done | `Sobolev.Theorem21First` |  | 0 |  |
| done | `Sobolev.Theorem21Second` |  | 0 |  |
| done | `Sobolev.Theorem23` | Theorem 2.3 | 0 |  |
| done | `Sobolev.Theorem23Steps` |  | 0 |  |
| done | `Sobolev.WeakDerivReal` |  | 0 |  |
| done | `Sobolev.WeakDerivativeBasic` | Section 2.1 weak derivative: uniqueness, D^0 | 0 |  |
| done | `Sobolev.WeakLaplacian` | Weak Laplacian Delta F = tr H (Proposition 5.4) | 0 |  |

### §2.2 Bessel potentials, capacity, polar sets

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Bessel.BesselCapacity` | Definition 2.7 | 0 |  |
| done | `Bessel.BesselKernel` | Definition 2.4 | 0 |  |
| done | `Bessel.BesselSpace` | Definition 2.5 | 0 |  |
| done | `Bessel.CanonicalWienerSpace` | Section 2.2 Wiener space | 0 |  |
| done | `Bessel.Capacitability` |  | 0 |  |
| done | `Bessel.FiniteEnergy` |  | 0 |  |
| done | `Bessel.HittingSteps` |  | 0 |  |
| done | `Bessel.IsBrownianPolar` | Definition 2.8 | 0 |  |
| done | `Bessel.NonnegPotential` | Definition 2.7 g_α ⋆ h | 0 |  |
| done | `Bessel.NonnegPotentialBasic` | Definition 2.7 g_α ⋆ h: homogeneity | 0 |  |
| done | `Bessel.SecondMoment` |  | 0 |  |
| done | `Bessel.Theorem26` | Theorem 2.6 | 0 |  |
| done | `Bessel.Theorem26Steps` |  | 0 |  |
| done | `Bessel.Theorem29` | Theorem 2.9 | 0 |  |
| done | `Bessel.Theorem29Steps` |  | 0 |  |
| done | `Bessel.WienerLawExists` | Section 2.2 ℙ_x exists (subgoals) | 0 |  |
| done | `Bessel.Young` |  | 0 |  |

### §3 Smooth change of variable

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Smooth.Corollary32` | Corollary 3.2 | 0 |  |
| done | `Smooth.DiscreteQuadraticVariation` | Eq. (5) sums | 0 |  |
| done | `Smooth.FollmerIntegral` | Corollary 3.2 integral | 0 |  |
| done | `Smooth.FollmerItoFormula` | [Föl81] Itô formula | 0 |  |
| done | `Smooth.HasQuadraticVariation` | Section 3 Q^π(ℝ^d) | 0 |  |
| done | `Smooth.HasScalarQuadraticVariation` | Eq. (5) | 0 |  |
| done | `Smooth.PathOscillation` | Eq. (6) | 0 |  |
| done | `Smooth.PathwiseCovariation` | Proposition 3.1 covariation | 0 |  |
| done | `Smooth.Proposition31` | Proposition 3.1 | 0 |  |

### §4 Occupation measures and 𝓦²_{ω,π}

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Occupation.ApproximatingSequence` | Eq. (8) | 0 |  |
| done | `Occupation.DiscreteLocalTime` | Remark 4.5 λ^{n,±}_T [DOS18] | 0 |  |
| done | `Occupation.DiscreteOccupationDensity` | Eq. (7) | 0 |  |
| done | `Occupation.IncrementBall` | Eq. (7) Q^n_i | 0 |  |
| done | `Occupation.Lemma42` | Lemma 4.2 | 0 |  |
| done | `Occupation.OccupationConstant` | Eq. (7) c_d | 0 |  |
| done | `Occupation.OccupationSeminorm` | Section 4.2 seminorm ||.||_{W^0_{omega,pi}} | 0 |  |
| done | `Occupation.PathwiseSobolevSpace` | Definition 4.3 | 0 |  |
| done | `Occupation.Remark44` | Remark 4.4 (incl. integrability for d >= 3 and polar points / null Brownian range) | 0 |  |
| done | `Occupation.Remark45` | Remark 4.5 (incl. d = 1 left sums) | 0 |  |
| done | `Occupation.WeightedOccupationMeasure` | Lemma 4.2 μ^T_ω | 0 |  |

### §5 Main results

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Main.BalancedPartitions` | Assumption 1 | 0 |  |
| done | `Main.Corollary53` | Corollary 5.3 (v3, eqs. (21)-(22)): Sobolev trace along Brownian paths | 0 |  |
| done | `Main.Corollary53Mollify` | Corollary 5.3 steps: mollification (exists_isWeakHessian, mollify_mem, smoothHessian_convolution) | 0 |  |
| done | `Main.Corollary53Steps` | Corollary 5.3 steps: maximal domination, Lebesgue differentiation, Brownian occupation of null sets, mu_B^T = d dt o B^-1 | 0 |  |
| done | `Main.Definition43Subspace` |  | 0 |  |
| done | `Main.DoobL2` | Doob L² maximal inequality (for BDG p=2; Itô infrastructure for Prop. 5.4) | 0 |  |
| done | `Main.IsItoIntegral` | Itô integral (elementary integrands, natural filtration) | 0 |  |
| done | `Main.IsL2ItoIntegral` | L² Itô integral (stopped integrals J^R) | 0 |  |
| done | `Main.IsProgressive` | progressively measurable integrands (Itô infrastructure for Prop. 5.4) | 0 |  |
| done | `Main.ItoL2Theory` | L² Itô integral: martingale, BDG p=2, existence (Itô infrastructure for Prop. 5.4) | 0 |  |
| done | `Main.ItoRiemannSum` | S_n^m Riemann sums (Itô infrastructure for Prop. 5.4) | 0 |  |
| done | `Main.MeshSummability` |  | 0 |  |
| done | `Main.PartitionEta` | η_n left grid point (Itô infrastructure for Prop. 5.4) | 0 |  |
| done | `Main.Proposition54` | Proposition 5.4 (Follmer-Protter): eqs. (gradient-integrability), (stochastic-identification), (Laplacian-identification), (weak-Brownian-Ito) | 0 |  |
| done | `Main.Proposition54Steps` | Proposition 5.4 steps: eq. (25) [grad F(B), B]_pi(t) = int_0^t Delta F(B) ds | 0 |  |
| done | `Main.Proposition54Stochastic` | Proposition 5.4 steps: smooth Ito integrals J_m of grad F_m(B), L1-Cauchy J_m(T) (classical Ito formula + L^p dominators + Lemma A.1), ds dP-a.e. grad F_m(B) -> grad F(B), identification with the pathwise integral, a.s. continuity of F(B) | 0 |  |
| done | `Main.Proposition55` | Proposition 5.5: eqs. (direct-integral), (direct-covariation) under Assumption 1 (proposition_5_5); independence of the representative | 0 |  |
| done | `Main.Proposition55Covariation` | Proposition 5.5 steps: eqs. (direct-covariation) and (direct-integral) under M_2 < inf given continuity of F(B); smooth covariation sums (Polya), first interval (Thm 2.1 + Hedberg + Lemma A.1), trapezoid decomposition of the left sums | 0 |  |
| done | `Main.Proposition55Steps` | Proposition 5.5 steps: endpoint control (Theorem 2.3 both ways + Lemma C.1), Assumption 1 => M_2 < inf | 0 |  |
| done | `Main.Remark56` | Remark 5.6: M_2 < inf suffices for Prop 5.5 (endpoint control, direct-integral, direct-covariation); right endpoint sums and Prop 5.4 eq. (25) need only eq. (16) | 0 |  |
| done | `Main.SmoothItoAt` |  | 0 |  |
| done | `Main.SuccessiveRatioBound` | Step-ratio constant M_2 = sup Delta t_i / Delta t_{i-1} (Lemma C.1) | 0 |  |
| done | `Main.Theorem51` | Theorem 5.1 | 0 |  |
| done | `Main.Theorem51CovariationBound` | Theorem 5.1 proof: |[grad H(omega),omega]_pi(t)| <= C_d ||Hess H||_{W^0} for C^2_b H | 0 |  |
| done | `Main.Theorem51Steps` |  | 0 |  |
| done | `Main.Theorem51Trace` |  | 0 |  |
| done | `Main.Theorem52` | Theorem 5.2 (v3, eqs. (17)-(20)), alternative proof | 0 |  |
| done | `Main.Theorem52Original` | Theorem 5.2 (v3, eqs. (17)-(20)), original authors' proof | 0 |  |
| done | `Main.WeakCovariation` | Eq. (12) | 0 |  |
| done | `Main.WeakPathwiseIntegral` | Eq. (11) | 0 |  |

### Appendices A–B

| Status | Module | Paper | `sorry` | Blocked by |
|---|---|---|---|---|
| done | `Appendix.AppendixBDensity` | Theorem 5.2 / App. B density step tools, alternative proof (subgoals) | 0 |  |
| done | `Appendix.AppendixBDomination` | Theorem 5.2 / App. B time integrals toward eq. (41), alternative proof (subgoals) | 0 |  |
| done | `Appendix.AppendixBEq41` | Theorem 5.2 / App. B eq. (41), alternative proof | 0 |  |
| done | `Appendix.AppendixBEq41Rewards` | Theorem 5.2 / App. B eq. (41) for the three rewards, alternative proof | 0 |  |
| done | `Appendix.AppendixBFluctuation` | Theorem 5.2 / App. B fluctuations, alternative proof (subgoals) | 0 |  |
| done | `Appendix.AppendixBGaussian` | Theorem 5.2 / App. B Gaussian increments (subgoals) | 0 |  |
| done | `Appendix.AppendixBLocal` | Theorem 5.2 / App. B localization to L^p_loc and eq. (18), alternative proof | 0 |  |
| done | `Appendix.AppendixBLr` | Theorem 5.2 / App. B the three sums for h in L^r, alternative proof | 0 |  |
| done | `Appendix.AppendixBMoments` | Theorem 5.2 / App. B eq. (36) (subgoals) | 0 |  |
| done | `Appendix.AppendixBOriginal` | Theorem 5.2 original authors' proof: App. B eqs. (40) (fluctuation-vanishes) and (41) (occupation-domination) by the martingale route | 0 |  |
| done | `Appendix.AppendixBSmooth` | Theorem 5.2 / App. B weighted right-endpoint sums, uniformly in t (subgoals) | 0 |  |
| done | `Appendix.AppendixBSmoothSums` | Theorem 5.2 / App. B the three sums for continuous h, alternative proof | 0 |  |
| done | `Appendix.AppendixBSums` | Theorem 5.2 / App. B eqs. (37)-(38) (subgoals) | 0 |  |
| done | `Appendix.AppendixBTimeFluct` | Theorem 5.2 / App. B time-integral fluctuations and limsup bound toward eq. (41), alternative proof (subgoals) | 0 |  |
| done | `Appendix.BrownianQuadraticVariation` |  | 0 |  |
| done | `Appendix.HeatKernel` | Eqs. (32), (34), (35) | 0 |  |
| done | `Appendix.LemmaA1` | Lemma A.1 | 0 |  |
| done | `Appendix.LemmaA1Steps` | Lemma A.1 proof steps | 0 |  |
| done | `Appendix.LemmaA2` | Lemma A.2 | 0 |  |
| done | `Appendix.LemmaC1` | Lemma C.1 (v3, eq. (42)): endpoint estimates for Brownian paths | 0 |  |
| done | `Appendix.PotentialProfile` | Eq. (33) | 0 |  |
| done | `Appendix.SemigroupMaximal` |  | 0 |  |

