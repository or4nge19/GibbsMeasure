/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Pow.InvSqrtDifference
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition
public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The square partition of unity of the cubes

T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
CMP 95 (1984), 17, Sect. F, (1.118): a function `h ∈ C₀^∞(]−2/3, 2/3[)` with `h = 1` on
`[−1/3, 1/3]` and `∑ₙ h²(t − n) = 1`, whose products `h_z(x) = ∏_μ h((x_μ − z_μ)/M₀)` over the
centres `z` of the cubes of side `2M₀` form a square partition of unity. CMP 96 (2.36) and
CMP 99b §C rescale it to the cubes of the multiscale cover `𝒟`.

**The profile** (`cubeSqCutoff`): `h(t) = sin((π/2) θ(3 − 5|t|))`, `θ = Real.smoothTransition`
(RV4 §4.1: the transition `cubeCutoff` of CMP 109 (3.3) is positive on all of `(−2/3, 2/3)`, so
its closed support would not be compact inside that open interval). It is smooth
(`contDiff_cubeSqCutoff`), even (`cubeSqCutoff_neg`), takes values in `[0, 1]`, is `1` for
`|t| ≤ 2/5` and `0` for `|t| ≥ 3/5`, so its closed support lies in `[−3/5, 3/5]`
(`tsupport_cubeSqCutoff_subset`), satisfies `h(t)² + h(t − 1)² = 1` on `[0, 1]`
(`cubeSqCutoff_sq_add_cubeSqCutoff_sub_one_sq`: the values are `sin θ`, `cos θ`), hence
`∑ₙ h(t − n)² = 1` for every `t` (`tsum_cubeSqCutoff_sub_sq`). Every printed clause of (1.118)
is `cubeSqCutoff_profile`.

**The cover `𝒟`** (CMP 96, p. 229, before (2.36); CMP 99b §C). The cubes of `𝒟_j` have side
`2m`, `m = M L^j`, centre `c` on the grid `m ℤ^ι`, and are the union of the `2^d` big blocks
`c + ε + [0, m)^ι`, `ε ∈ {0, −m}^ι`; a cube is in `𝒟_j` iff one of its big blocks lies in
`B^j(Λ_j)` (its centre is in `Λ_j` or on its boundary; `coverCentres`, the encoding of
`not_forall_exists_support_subset_eq_one_on_torusBox`). The rescaled bump is
`b_□(x) = ∏_μ h(|x_μ − c_μ| / m)` (`coverBump`, torus distances), supported in the box of radius
`3m/5` (`coverBump_eq_zero_of_le`), inside the open box of radius `2m/3` of (1.118). On the
single-scale grid `s (ℤ/N)^ι` these bumps square-sum to one (`sum_coverBump_cubeCorner_sq`, the
tensor identity of (1.118) on the torus). The square sum `W = ∑_{□ ∈ 𝒟} b_□²` (`coverWeight`) is
at least `1` on `Ω₀` (`one_le_coverWeight`, `M ∣ N`, `2M ≤ N`): the `2^d` vertices of the big
block of a site of layer `j` are centres of `𝒟_j` (`towerIndex_mem_levelSites_of_val_div_eq`), and
their bumps square-sum to `∏_μ (h(t_μ)² + h(t_μ − 1)²) = 1`
(`sum_cubeSqCutoff_circleDist_sub_sq`).

**CMP 96 (2.36) is false as printed.** The rescaled bumps do not square-sum to one: at a vertex
of a big block of `Λ₀` which is the corner of a big block of `Λ₁` the cube of each level centred
there is in `𝒟` and both bumps are `1`, so `W ≥ 2` (`two_le_coverWeight_parentCounterexample`, at
the domains `isDomainSequence_parentCounterexample`; `not_forall_coverWeight_eq_one`). The
corrected family is the squared normalisation `ĥ_□ = b_□ / √W` (rs61 (3.1); `coverCutoff`), with
`∑_{□ ∈ 𝒟} ĥ_□² = 1` on `Ω₀` (`sum_coverCutoff_sq_of_mem`) and the same support.

**Differences.** The cover bumps and the product radial transitions are Lipschitz in the circle
distance with constants `C / m` and `C / (b − a)`, one `C` for every radius, centre and torus
(`exists_abs_coverBump_sub_le`, `exists_abs_torusRadialBump_sub_le`), and their mixed second
differences along `e_α`, `e_β` (`α = β` included) are at most `C / m²` and `C / (b − a)²` when the
torus is large against the support (`exists_abs_coverBump_second_le`,
`exists_abs_torusRadialBump_second_le`, through `abs_prod_circleDist_second_le`). `C` is not
explicit: the bound (3.89) of CMP 99b (1985), `balaban1985-2/sections/C. Generalized Random Walk
Expansions.md:29`, carries `O(M^{-1})` with no printed constant.

**Differences of the normalised cutoffs.** For `5 ≤ M`, `M ∣ N`, `2M ≤ N`, `13 |ι| M L < ϱ`,
the cutoffs `ĥ_□ = b_□ / √W` of the cubes of `𝒟` have first differences at most
`C L / (M L^{j(x)})` and mixed second differences at most `C L² / (M L^{j(x)})²` at a site `x` of
layer `j(x)` (`exists_abs_coverCutoff_sub_le`, `exists_abs_coverCutoff_second_le`; rs61 (3.6),
NOT the source's `h_□`). At most `3 · 2^{|ι|}` cubes have their bump nonzero near a site,
uniformly in the depth (`IsDomainSequence.card_filter_coverBump_ne_zero_le`): the separation
keeps their levels within one of the site's layer
(`IsDomainSequence.layer_le_add_one_of_mem_coverCentres`) and each grid contributes `2^{|ι|}`
(`card_filter_grid_coverBump_ne_zero_le`); the discrete quotient rule
`exists_abs_div_sqrt_sum_sq_sub_le`, `exists_abs_div_sqrt_sum_sq_second_le` does the rest. The
same bounds hold for the repaired cutoffs `b̂_γ / √Ŵ` of rs62 (3.7) (`repairedBump`; the corrected
construction, NOT the source's `h′`) under the hypotheses of `one_half_le_repairedWeight`
(`exists_abs_repairedBump_div_sqrt_sub_le`; `exists_abs_repairedBump_div_sqrt_second_le` with
`11 M ≤ N`): the root cutoff and the inserted bump move only near the root cube and the parent's
enlarged cube (`exists_abs_torusRadialBump_sub_le_of_mem_coverCentres`,
`exists_abs_torusRadialBump_second_le_of_mem_coverCentres`).

**The cover condition of the root-aware repair** (rs62 (3.7)–(3.8)) at the modification of `𝒟`
at a root `□ ∈ 𝒟_j` of CMP 99b p. 411 (transcription
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`: if `□̃` meets no cube of
`𝒟_{j+1}`, replace `□` by `□̃²` and remove the cubes meeting `□̃`; otherwise take `□₁ ∈ 𝒟_{j+1}`
closest to the centre of `□`, replace `□` by `□̃₁²` and remove the cubes meeting `□̃₁`). One
transition family `Real.radialTransition a b = θ((b − |·|)/(b − a))` carries every cutoff here:
`cubeCutoff = θ_{1/3, 2/3}` (`cubeCutoff_eq_radialTransition`), `cubeSqCutoff =
sin((π/2) θ_{2/5, 3/5})` (`cubeSqCutoff_eq_sin_radialTransition`), and the product bumps
`torusRadialBump`: the inserted raw bump `∏_μ θ_{(K+3/4) m_p, (K+1) m_p}(|x_μ − p_μ|)` of rs61 (3.4)
and the root cutoff `∏_μ θ_{3m/4, 7m/8}(|x_μ − c_μ|)` of rs62 §3.5. The surviving cubes
(`coverSurvivors`) are `𝒟` minus the root and the cubes meeting `p + [−K m_p, K m_p)^ι`. At every
`x ∈ Ω₀` the surviving bumps square-sum to at least `1`, or the inserted bump is `1`, or the root
cutoff is `1` (`one_le_sum_coverSurvivors_or`: parent in `𝒟_{j+1}`, `K ≤ 4`;
`one_le_sum_coverSurvivors_or_of_disjoint`: the first case, parent the root, `K = 2`); hence the
repaired square sum is at least `1/2` (`one_half_le_repairedWeight`). The scale fact (every deleted
cube other than the root has level at most the parent's, so it divides the parent's grid and its
bump lies in the plateau of the inserted bump) is proved from the separation `13 |ι| M L < ϱ`
(`IsDomainSequence.lt_torusNatDist_add_of_mem_coverCentres`,
`torusRadialBump_eq_one_of_coverBump_ne_zero_of_not_disjoint`), not assumed. The hypotheses are
met (`not_forall_false_of_coverSurvivors`, `not_forall_false_of_coverSurvivors_of_disjoint`). This
is the corrected construction of rs61/rs62, NOT a source statement: the source fixes `h'` only by
the false assertion of p. 412 (row CMP99b-p412).

**The second modification at the root is false as printed** (after (3.105), CMP 99b (1985)
p. 415, scan-checked; transcription
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:187`: `□₀ = □̃²` is replaced by
`□̃₀² = □̃⁴` and the cubes meeting `□̃₀ = □̃³` are removed). In the first case a cube of `𝒟_{j+1}`
can miss `□̃` and meet `□̃³`; its bump then reaches past `□̃⁴`. At the domains
`isDomainSequence_parentCounterexample` (every `M ≥ 3`, every `ϱ`) there is a site of `Ω₀` where
every surviving bump and every function supported in `□̃⁴` vanish
(`sum_coverSurvivors_eq_zero_secondModification`,
`not_forall_one_le_sum_coverSurvivors_or_of_disjoint`).
The corrected construction restores the deleted cubes of `𝒟_{j+1}`, and the cover condition then
holds at every root and every `K ≤ 4` (`one_le_sum_coverSurvivors_add_sum_or`); the source's
deletion is correct under the stronger hypothesis that no cube of `𝒟_{j+1}` meets `c + [−Km, Km)^ι`
(`one_le_sum_coverSurvivors_or_of_forall_disjoint`, a reduction). In the corrected first case
(`2 ≤ K`, `□̃` meeting no cube of `𝒟_{j+1}`) the normalised inserted cutoff is `1` on `□̃`
(`torusRadialBump_div_sqrt_eq_one_of_mem_torusBox`: the value-one assertion of p. 412,
transcription `…md:93`, at the corrected cutoffs, NOT the source's `h′`). In the second branch the
repaired cutoffs of rs62 (3.7) are those of `𝒟` wherever the inserted raw bump and the root cutoff
vanish (`one_sub_mul_div_sqrt_eq_coverCutoff`).
-/

@[expose] public section

namespace LatticeGauge

/-- **The square-partition profile of CMP 95 (1.118)**: `h(t) = sin((π/2) θ(3 − 5|t|))`,
`θ = Real.smoothTransition` (RV4 §4.1). -/
noncomputable def cubeSqCutoff (t : ℝ) : ℝ :=
  Real.sin (Real.pi / 2 * Real.smoothTransition (3 - 5 * |t|))

theorem cubeSqCutoff_nonneg (t : ℝ) : 0 ≤ cubeSqCutoff t := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) ?_
  have := Real.smoothTransition.le_one (3 - 5 * |t|)
  nlinarith [Real.pi_pos]

theorem cubeSqCutoff_le_one (t : ℝ) : cubeSqCutoff t ≤ 1 :=
  Real.sin_le_one _

/-- **The plateau**: `h = 1` for `|t| ≤ 2/5`, containing the plateau `[−1/3, 1/3]` of (1.118). -/
theorem cubeSqCutoff_eq_one {t : ℝ} (h : |t| ≤ 2 / 5) : cubeSqCutoff t = 1 := by
  simp [cubeSqCutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 5 * |t| by linarith)]

theorem cubeSqCutoff_eq_zero {t : ℝ} (h : 3 / 5 ≤ |t|) : cubeSqCutoff t = 0 := by
  simp [cubeSqCutoff, Real.smoothTransition.zero_of_nonpos (show 3 - 5 * |t| ≤ 0 by linarith)]

theorem cubeSqCutoff_neg (t : ℝ) : cubeSqCutoff (-t) = cubeSqCutoff t := by
  simp only [cubeSqCutoff, abs_neg]

theorem cubeSqCutoff_abs (t : ℝ) : cubeSqCutoff |t| = cubeSqCutoff t := by
  simp only [cubeSqCutoff, abs_abs]

/-- **The profile is smooth**: it is constant near `0` and a composition of smooth maps away
from `0`. -/
theorem contDiff_cubeSqCutoff {n : ℕ∞} : ContDiff ℝ n cubeSqCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · have h : cubeSqCutoff =ᶠ[nhds 0] fun _ ↦ 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 2 / 5)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact cubeSqCutoff_eq_one hs.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact Real.contDiff_sin.contDiffAt.comp t (contDiffAt_const.mul
      (Real.smoothTransition.contDiffAt.comp t
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_abs ht)))))

/-- **The support of the profile is compact inside `(−2/3, 2/3)`** (the clause
`h ∈ C₀^∞(]−2/3, 2/3[)` of CMP 95 (1.118)): its closed support lies in `[−3/5, 3/5]`. -/
theorem tsupport_cubeSqCutoff_subset : tsupport cubeSqCutoff ⊆ Set.Icc (-(3 / 5)) (3 / 5) := by
  refine closure_minimal (fun t ht ↦ abs_le.1 ?_) isClosed_Icc
  by_contra h
  exact ht (cubeSqCutoff_eq_zero (not_le.1 h).le)

theorem hasCompactSupport_cubeSqCutoff : HasCompactSupport cubeSqCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_cubeSqCutoff_subset)

/-- **The squares of two neighbouring profiles add to one** on `[0, 1]`: the transition
arguments `3 − 5t` and `3 − 5(1 − t)` add to `1`, so the values are `sin θ` and `cos θ`. -/
theorem cubeSqCutoff_sq_add_cubeSqCutoff_sub_one_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cubeSqCutoff t ^ 2 + cubeSqCutoff (t - 1) ^ 2 = 1 := by
  have h := smoothTransition_add_smoothTransition_one_sub (3 - 5 * t)
  rw [cubeSqCutoff, cubeSqCutoff, abs_of_nonneg h0, abs_of_nonpos (by linarith),
    show 3 - 5 * -(t - 1) = 1 - (3 - 5 * t) by ring,
    show Real.smoothTransition (1 - (3 - 5 * t)) = 1 - Real.smoothTransition (3 - 5 * t) by
      linarith,
    show Real.pi / 2 * (1 - Real.smoothTransition (3 - 5 * t)) =
      Real.pi / 2 - Real.pi / 2 * Real.smoothTransition (3 - 5 * t) by ring,
    Real.sin_pi_div_two_sub]
  exact Real.sin_sq_add_cos_sq _

/-- **The integer translates of the profile form a square partition of unity**,
`∑ₙ h(t − n)² = 1`; only `n = ⌊t⌋` and `n = ⌊t⌋ + 1` contribute. -/
theorem tsum_cubeSqCutoff_sub_sq (t : ℝ) : ∑' n : ℤ, cubeSqCutoff (t - n) ^ 2 = 1 := by
  have hf0 := Int.fract_nonneg t
  have hf1 := Int.fract_lt_one t
  have hfr : t - (⌊t⌋ : ℝ) = Int.fract t := Int.self_sub_floor t
  have hsupp : ∀ n ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), cubeSqCutoff (t - n) ^ 2 = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases (show n ≤ ⌊t⌋ - 1 ∨ ⌊t⌋ + 2 ≤ n by omega) with h | h
    · have h' : (n : ℝ) ≤ ⌊t⌋ - 1 := by exact_mod_cast h
      rw [cubeSqCutoff_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)]
      norm_num
    · have h' : (⌊t⌋ : ℝ) + 2 ≤ n := by exact_mod_cast h
      rw [cubeSqCutoff_eq_zero (by rw [abs_of_neg (by linarith)]; linarith)]
      norm_num
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega), hfr,
    show t - ((⌊t⌋ + 1 : ℤ) : ℝ) = Int.fract t - 1 by push_cast; linarith]
  exact cubeSqCutoff_sq_add_cubeSqCutoff_sub_one_sq hf0 hf1.le

/-- **The profile of CMP 95 (1.118)**, every printed clause: `h ∈ C₀^∞(]−2/3, 2/3[)` (smooth, closed
support compact inside the open interval), `h = 1` on `[−1/3, 1/3]`, `∑ₙ h²(t − n) = 1`. -/
theorem cubeSqCutoff_profile : ContDiff ℝ (⊤ : ℕ∞) cubeSqCutoff ∧ HasCompactSupport cubeSqCutoff ∧
    tsupport cubeSqCutoff ⊆ Set.Ioo (-(2 / 3)) (2 / 3) ∧
    Set.EqOn cubeSqCutoff 1 (Set.Icc (-(1 / 3)) (1 / 3)) ∧
    ∀ t, ∑' n : ℤ, cubeSqCutoff (t - n) ^ 2 = 1 :=
  ⟨contDiff_cubeSqCutoff, hasCompactSupport_cubeSqCutoff,
    tsupport_cubeSqCutoff_subset.trans (Set.Icc_subset_Ioo (by norm_num) (by norm_num)),
    fun t ht ↦ cubeSqCutoff_eq_one ((abs_le.2 ht).trans (by norm_num)),
    tsum_cubeSqCutoff_sub_sq⟩

/-- **The profile changes by at most `π/2` times the change of its transition.** -/
theorem abs_cubeSqCutoff_sub_le (t u : ℝ) :
    |cubeSqCutoff t - cubeSqCutoff u| ≤ Real.pi / 2 *
      |Real.smoothTransition (3 - 5 * |t|) - Real.smoothTransition (3 - 5 * |u|)| := by
  refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]

/-- **The cutoff of CMP 109 (3.3) is a radial transition**: `ζ = θ_{1/3, 2/3}`. -/
theorem cubeCutoff_eq_radialTransition (t : ℝ) :
    cubeCutoff t = Real.radialTransition (1 / 3) (2 / 3) t := by
  rw [cubeCutoff, Real.radialTransition]
  congr 1
  ring

/-- **The square-partition profile is the sine of a radial transition**:
`h = sin((π/2) θ_{2/5, 3/5})`. -/
theorem cubeSqCutoff_eq_sin_radialTransition (t : ℝ) :
    cubeSqCutoff t = Real.sin (Real.pi / 2 * Real.radialTransition (2 / 5) (3 / 5) t) := by
  rw [cubeSqCutoff, Real.radialTransition]
  congr 3
  ring

/-! ### The profile on the circle -/

section Circle

variable {n s : ℕ} [NeZero n]

/-- **The circle distance of a small integer is its absolute value** (`2 |z| ≤ n`). -/
theorem circleDist_intCast_of_two_mul_abs_le {z : ℤ} (h : 2 * |z| ≤ n) :
    circleDist (z : ZMod n) = z.natAbs := by
  rcases le_or_gt 0 z with hz | hz
  · exact circleDist_intCast_of_le hz (by rw [abs_of_nonneg hz] at h; linarith)
  · have h' := circleDist_intCast_of_le (n := n) (z := -z) (by omega)
      (by rw [abs_of_neg hz] at h; linarith)
    rwa [Int.cast_neg, circleDist_neg, Int.natAbs_neg] at h'

/-- **The profile of a lifted distance**: for `2 |z| ≤ n`, the profile of the circle distance of
`z (mod n)` is the profile of `z`. -/
theorem cubeSqCutoff_circleDist_intCast (hs : 0 < s) {z : ℤ} (hz : 2 * |z| ≤ n) :
    cubeSqCutoff ((circleDist (z : ZMod n) : ℝ) / s) = cubeSqCutoff ((z : ℝ) / s) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [circleDist_intCast_of_two_mul_abs_le hz, Nat.cast_natAbs, Int.cast_abs,
    show |(z : ℝ)| / s = |(z : ℝ) / s| by rw [abs_div, abs_of_pos hsR], cubeSqCutoff_abs]

/-- **The two vertices of the cell of a site square-sum to one** (CMP 95 (1.118) on the circle
`ℤ/n`, `2 s ≤ n`): for `x` in the cell `[q s, (q + 1) s)`, `q = ⌊x/s⌋`, the profiles of the
distances to the vertices `q s` and `(q + 1) s`, rescaled by `s`, satisfy `h² + h² = 1`. -/
theorem sum_cubeSqCutoff_circleDist_sub_sq (hs : 0 < s) (h2s : 2 * s ≤ n) (x : ZMod n) :
    ∑ b : Fin 2, cubeSqCutoff ((circleDist (x - (((x.val / s + b.val) * s : ℕ) : ZMod n)) : ℝ) /
      s) ^ 2 = 1 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨r, hr⟩ : ∃ r, x.val % s = r := ⟨_, rfl⟩
  have hrs : r < s := hr ▸ Nat.mod_lt _ hs
  have hx : x = ((x.val / s * s + r : ℕ) : ZMod n) := by
    rw [← hr, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have key (b : ℕ) (hb : b ≤ 1) :
      cubeSqCutoff ((circleDist (x - (((x.val / s + b) * s : ℕ) : ZMod n)) : ℝ) / s) =
        cubeSqCutoff ((r : ℝ) / s - b) := by
    have hd : x - (((x.val / s + b) * s : ℕ) : ZMod n) = (((r : ℤ) - b * s : ℤ) : ZMod n) := by
      calc x - (((x.val / s + b) * s : ℕ) : ZMod n) =
          ((x.val / s * s + r : ℕ) : ZMod n) - (((x.val / s + b) * s : ℕ) : ZMod n) := by
            rw [← hx]
        _ = _ := by push_cast; ring
    have h1 : (r : ℤ) < s := by exact_mod_cast hrs
    have h2 : (2 * s : ℤ) ≤ n := by exact_mod_cast h2s
    have hb' : (b : ℤ) ≤ 1 := by exact_mod_cast hb
    have hs' : (0 : ℤ) ≤ s := by positivity
    have hr' : (0 : ℤ) ≤ r := by positivity
    have hb0 : (0 : ℤ) ≤ b := by positivity
    have habs : |(r : ℤ) - b * s| ≤ s := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [hd, cubeSqCutoff_circleDist_intCast hs (by linarith)]
    congr 1
    push_cast
    rw [sub_div, mul_div_assoc, div_self hsR.ne', mul_one]
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, key 0 (Nat.zero_le 1), key 1 le_rfl]
  have ht0 : (0 : ℝ) ≤ (r : ℝ) / s := by positivity
  have ht1 : (r : ℝ) / s ≤ 1 := by
    rw [div_le_one hsR]
    exact_mod_cast hrs.le
  simpa using cubeSqCutoff_sq_add_cubeSqCutoff_sub_one_sq ht0 ht1

/-- **CMP 95 (1.118) on the circle** `ℤ/n`, `n = s N`, `N ≥ 2`: the profiles of the distances to
the grid sites `s c`, `c ∈ ℤ/N`, rescaled by `s`, square-sum to one; only the two vertices of the
cell of `x` contribute (`circleDist_sub_cubeCorner`). -/
theorem sum_cubeSqCutoff_circleDist_cubeCorner_sq {N : ℕ} [NeZero N] (hn : s * N = n)
    (hs : 0 < s) (hN : 2 ≤ N) (x : ZMod n) :
    ∑ c : ZMod N, cubeSqCutoff ((circleDist (x - cubeCorner s n c) : ℝ) / s) ^ 2 = 1 := by
  obtain ⟨ha, hb, hc⟩ := circleDist_sub_cubeCorner hn hs hN x
  have hab : ((x.val / s : ℕ) : ZMod N) ≠ ((x.val / s : ℕ) + 1 : ZMod N) := by
    intro h
    have h1 : (1 : ZMod N) = 0 := by
      have := congrArg (· - ((x.val / s : ℕ) : ZMod N)) h
      simpa using this.symm
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h1
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hz (c : ZMod N) (hcab : c ≠ ((x.val / s : ℕ) : ZMod N) ∧
      c ≠ ((x.val / s : ℕ) + 1 : ZMod N)) :
      cubeSqCutoff ((circleDist (x - cubeCorner s n c) : ℝ) / s) ^ 2 = 0 := by
    have h := hc c hcab.1 hcab.2
    have : (s : ℝ) ≤ circleDist (x - cubeCorner s n c) := by exact_mod_cast h
    rw [cubeSqCutoff_eq_zero, zero_pow two_ne_zero]
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hsR]
    linarith
  rw [Fintype.sum_eq_add _ _ hab hz, ha, hb]
  have hρ : x.val % s < s := Nat.mod_lt _ hs
  have e : ((s - x.val % s : ℕ) : ℝ) / s = -((x.val % s : ℕ) / (s : ℝ) - 1) := by
    rw [Nat.cast_sub hρ.le]
    field_simp
    ring
  rw [e, cubeSqCutoff_neg]
  refine cubeSqCutoff_sq_add_cubeSqCutoff_sub_one_sq (by positivity) ?_
  rw [div_le_one hsR]
  exact_mod_cast hρ.le

end Circle

/-! ### The rescaled bumps of the cubes -/

section Bump

open Finset

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The rescaled bump of a cube** (CMP 96 (2.36), CMP 95 (1.118) rescaled): for the cube of
centre `c` and radius `m` of the torus `(ℤ/n)^ι`, `b(x) = ∏_μ h(|x_μ − c_μ| / m)`, `h` the
profile `cubeSqCutoff` and `|·|` the circle distance. -/
noncomputable def coverBump (m : ℕ) (c x : ι → ZMod n) : ℝ :=
  ∏ μ, cubeSqCutoff ((circleDist (x μ - c μ) : ℝ) / m)

theorem coverBump_nonneg (m : ℕ) (c x : ι → ZMod n) : 0 ≤ coverBump m c x :=
  prod_nonneg fun _ _ ↦ cubeSqCutoff_nonneg _

theorem coverBump_le_one (m : ℕ) (c x : ι → ZMod n) : coverBump m c x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ cubeSqCutoff_nonneg _) fun _ _ ↦ cubeSqCutoff_le_one _

/-- **The bump is `1` at the centre.** -/
theorem coverBump_self (m : ℕ) (c : ι → ZMod n) : coverBump m c c = 1 :=
  prod_eq_one fun _ _ ↦ cubeSqCutoff_eq_one (by norm_num [circleDist])

/-- **The support of the bump** lies in the box of radius `3m/5` about the centre, inside the
open box of radius `2m/3` of (1.118): the bump vanishes at a site at circle distance at least
`3m/5` from the centre in some direction. -/
theorem coverBump_eq_zero_of_le {m : ℕ} (hm : 0 < m) {c x : ι → ZMod n} {μ : ι}
    (h : 3 * m ≤ 5 * circleDist (x μ - c μ)) : coverBump m c x = 0 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine prod_eq_zero (mem_univ μ) (cubeSqCutoff_eq_zero ?_)
  rw [abs_of_nonneg (by positivity), le_div_iff₀ hmR]
  have : (3 * m : ℝ) ≤ 5 * circleDist (x μ - c μ) := by exact_mod_cast h
  linarith

/-- **CMP 95 (1.118) on the torus** `(ℤ/n)^ι`, `n = s N`, `N ≥ 2`: the bumps of radius `s` at the
grid sites `s c`, `c ∈ (ℤ/N)^ι` (the centres of the cubes of side `2s`), square-sum to one. -/
theorem sum_coverBump_cubeCorner_sq [DecidableEq ι] [NeZero n] {s N : ℕ} [NeZero N]
    (hn : s * N = n) (hs : 0 < s) (hN : 2 ≤ N) (x : ι → ZMod n) :
    ∑ c : ι → ZMod N, coverBump s (fun μ ↦ cubeCorner s n (c μ)) x ^ 2 = 1 := by
  have h := sum_prod_piFinset (ι := ι) (univ : Finset (ZMod N))
    (fun μ c ↦ cubeSqCutoff ((circleDist (x μ - cubeCorner s n c) : ℝ) / s) ^ 2)
  rw [Fintype.piFinset_univ] at h
  simp only [coverBump, ← prod_pow]
  rw [h]
  exact prod_eq_one fun μ _ ↦ sum_cubeSqCutoff_circleDist_cubeCorner_sq hn hs hN (x μ)

/-- **The product radial transition about a site** of the torus `(ℤ/n)^ι`:
`∏_μ θ_{a,b}(|x_μ − c_μ|)`, `θ_{a,b} = Real.radialTransition a b`, circle distances: `1` on the
box of radius `a` about `c` (`torusRadialBump_eq_one`), `0` off the open box of radius `b`
(`torusRadialBump_eq_zero`). -/
noncomputable def torusRadialBump (a b : ℝ) (c x : ι → ZMod n) : ℝ :=
  ∏ μ, Real.radialTransition a b (circleDist (x μ - c μ))

theorem torusRadialBump_nonneg (a b : ℝ) (c x : ι → ZMod n) : 0 ≤ torusRadialBump a b c x :=
  prod_nonneg fun _ _ ↦ Real.radialTransition_nonneg _ _ _

theorem torusRadialBump_le_one (a b : ℝ) (c x : ι → ZMod n) : torusRadialBump a b c x ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ Real.radialTransition_nonneg _ _ _)
    fun _ _ ↦ Real.radialTransition_le_one _ _ _

theorem torusRadialBump_mem_Icc (a b : ℝ) (c x : ι → ZMod n) :
    torusRadialBump a b c x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨torusRadialBump_nonneg a b c x, torusRadialBump_le_one a b c x⟩

theorem torusRadialBump_eq_one {a b : ℝ} (hab : a < b) {c x : ι → ZMod n}
    (h : ∀ μ, (circleDist (x μ - c μ) : ℝ) ≤ a) : torusRadialBump a b c x = 1 :=
  prod_eq_one fun μ _ ↦ Real.radialTransition_eq_one hab (by rw [Nat.abs_cast]; exact h μ)

theorem torusRadialBump_eq_zero {a b : ℝ} (hab : a ≤ b) {c x : ι → ZMod n} {μ : ι}
    (h : b ≤ circleDist (x μ - c μ)) : torusRadialBump a b c x = 0 :=
  prod_eq_zero (mem_univ μ) (Real.radialTransition_eq_zero hab (by rw [Nat.abs_cast]; exact h))

/-- **The plateau of a radial bump contains the support of a cover bump**: if the bump of radius
`m > 0` about `c` is nonzero at `x` and `(3/5) m ≤ a < b`, then `∏_μ θ_{a,b}(|x_μ − c_μ|) = 1`. -/
theorem torusRadialBump_eq_one_of_coverBump_ne_zero {m : ℕ} (hm : 0 < m) {a b : ℝ}
    (ha : 3 / 5 * (m : ℝ) ≤ a) (hab : a < b) {c x : ι → ZMod n} (hx : coverBump m c x ≠ 0) :
    torusRadialBump a b c x = 1 := by
  refine torusRadialBump_eq_one hab fun μ ↦ ?_
  have h : 5 * circleDist (x μ - c μ) < 3 * m := by
    by_contra h
    exact hx (coverBump_eq_zero_of_le hm (not_lt.1 h))
  have h' : (5 * circleDist (x μ - c μ) : ℝ) < 3 * m := by exact_mod_cast h
  linarith

/-- **The circle distance to a centre changes by at most the step**:
`| |x − c| − |y − c| | ≤ |x − y|` (circle distances). -/
theorem abs_circleDist_sub_sub_le (x y c : ZMod n) :
    |(circleDist (x - c) : ℝ) - circleDist (y - c)| ≤ circleDist (x - y) := by
  have h1 := circleDist_sub_le x y c
  have h2 := circleDist_sub_le y x c
  rw [show circleDist (y - x) = circleDist (x - y) by rw [← neg_sub, circleDist_neg]] at h2
  rw [abs_le]
  constructor
  · have : (circleDist (y - c) : ℝ) ≤ circleDist (x - y) + circleDist (x - c) := by
      exact_mod_cast h2
    linarith
  · have : (circleDist (x - c) : ℝ) ≤ circleDist (x - y) + circleDist (y - c) := by
      exact_mod_cast h1
    linarith

/-- **The cover bumps are Lipschitz with constant `C / m`**, one `C` for every radius `m`,
centre and torus `(ℤ/n)^ι` (for each `ι`): `|b(x) − b(y)| ≤ (C / m) ∑_μ |x_μ − y_μ|` (circle
distances; `C` is a Lipschitz constant of the profile `cubeSqCutoff`, not explicit). -/
theorem exists_abs_coverBump_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (m : ℕ) (c x y : ι → ZMod n),
    |coverBump m c x - coverBump m c y| ≤ C / m * ∑ μ, (circleDist (x μ - y μ) : ℝ) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hasCompactSupport_cubeSqCutoff
    (contDiff_cubeSqCutoff (n := 1)) (by simp)
  refine ⟨K, K.coe_nonneg, fun {n} m c x y ↦ ?_⟩
  refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ cubeSqCutoff_nonneg _)
    (fun _ _ ↦ cubeSqCutoff_le_one _) (fun _ _ ↦ cubeSqCutoff_nonneg _)
    fun _ _ ↦ cubeSqCutoff_le_one _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  have h := hK.dist_le_mul ((circleDist (x μ - c μ) : ℝ) / m) ((circleDist (y μ - c μ) : ℝ) / m)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast] at h
  refine h.trans ?_
  calc (K : ℝ) * (|(circleDist (x μ - c μ) : ℝ) - circleDist (y μ - c μ)| / m)
      ≤ K * (circleDist (x μ - y μ) / m) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_circleDist_sub_sub_le _ _ _) (Nat.cast_nonneg m))
        K.coe_nonneg
    _ = K / m * circleDist (x μ - y μ) := by ring

/-- **The product radial transitions are Lipschitz with constant `C / (b − a)`**, one `C` for
all `a < b`, centres and tori `(ℤ/n)^ι` (for each `ι`): `|B(x) − B(y)| ≤ (C / (b − a)) ∑_μ
|x_μ − y_μ|` (circle distances; `Real.exists_abs_radialTransition_sub_le`). -/
theorem exists_abs_torusRadialBump_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {a b : ℝ}, a < b →
    ∀ c x y : ι → ZMod n, |torusRadialBump a b c x - torusRadialBump a b c y| ≤
      C / (b - a) * ∑ μ, (circleDist (x μ - y μ) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := Real.exists_abs_radialTransition_sub_le
  refine ⟨C, hC0, fun {n a b} hab c x y ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ Real.radialTransition_nonneg _ _ _)
    (fun _ _ ↦ Real.radialTransition_le_one _ _ _) (fun _ _ ↦ Real.radialTransition_nonneg _ _ _)
    fun _ _ ↦ Real.radialTransition_le_one _ _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun μ _ ↦ (hC hab _ _).trans ?_
  calc C * |(circleDist (x μ - c μ) : ℝ) - circleDist (y μ - c μ)| / (b - a)
      ≤ C * circleDist (x μ - y μ) / (b - a) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_circleDist_sub_sub_le _ _ _) hC0) hba.le
    _ = C / (b - a) * circleDist (x μ - y μ) := by ring

/-- **The second-difference bound of the square-partition profile**:
`|h(t + s + s′) − h(t + s) − h(t + s′) + h(t)| ≤ C |s| |s′|` (`C` a bound of `h″`, not explicit). -/
theorem exists_abs_cubeSqCutoff_second_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t h h' : ℝ,
    |cubeSqCutoff (t + h + h') - cubeSqCutoff (t + h) - cubeSqCutoff (t + h') + cubeSqCutoff t| ≤
      C * |h| * |h'| := by
  have h2 : ContDiff ℝ 2 cubeSqCutoff := contDiff_cubeSqCutoff
  have hd1 : ContDiff ℝ 1 (deriv cubeSqCutoff) := h2.deriv'
  obtain ⟨C, hC⟩ := (hd1.continuous_deriv le_rfl).bounded_above_of_compact_support
    hasCompactSupport_cubeSqCutoff.deriv.deriv
  have e : iteratedDeriv 2 cubeSqCutoff = deriv (deriv cubeSqCutoff) := by
    rw [iteratedDeriv_eq_iterate]; rfl
  refine ⟨C, (norm_nonneg _).trans (hC 0), abs_apply_add_add_sub_le_of_abs_iteratedDeriv_two_le h2
    fun u ↦ ?_⟩
  rw [e, ← Real.norm_eq_abs]
  exact hC u

/-- **An even profile vanishing off `(−r, r)`, at a lifted circle distance**: if `φ |t| = φ t`,
`φ t = 0` for `r ≤ |t|`, `0 < s`, `2 r s ≤ n` and `|z| + r s ≤ n`, then
`φ(|z mod n| / s) = φ(z / s)` (off the lift both sides vanish). -/
theorem apply_circleDist_intCast_div {n s : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (heven : ∀ t, φ |t| = φ t) {r : ℝ} (hr : ∀ t, r ≤ |t| → φ t = 0) (hs : 0 < s)
    (hrn : 2 * (r * s) ≤ n) {z : ℤ} (hz : |(z : ℝ)| + r * s ≤ n) :
    φ ((circleDist (z : ZMod n) : ℝ) / s) = φ ((z : ℝ) / s) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set y := (z : ZMod n).valMinAbs
  have hy : ((y : ℤ) : ZMod n) = (z : ZMod n) := ZMod.coe_valMinAbs _
  have hy2 := ZMod.valMinAbs_mem_Ioc (z : ZMod n)
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z y n).1 hy.symm
  have hcd : ((circleDist (z : ZMod n) : ℕ) : ℝ) = |(y : ℝ)| := by
    rw [circleDist, Nat.cast_natAbs, Int.cast_abs]
  rw [hcd, show |(y : ℝ)| / s = |(y : ℝ) / s| by rw [abs_div, abs_of_pos hsR], heven]
  rcases eq_or_ne k 0 with rfl | hk0
  · have : z = y := by linarith
    rw [this]
  · have hkabs : 1 ≤ |k| := Int.one_le_abs hk0
    have hnk : (n : ℤ) ≤ |(n : ℤ) * k| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      nlinarith
    have h1 : (n : ℤ) ≤ |y| + |z| := by
      have := abs_sub y z
      rw [hk] at this
      linarith
    have hy3 : 2 * |y| ≤ n := by
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hy2.1, hy2.2]
    have h1R : (n : ℝ) ≤ |(y : ℝ)| + |(z : ℝ)| := by exact_mod_cast h1
    have hy3R : 2 * |(y : ℝ)| ≤ n := by exact_mod_cast hy3
    rw [hr _ ?_, hr _ ?_]
    all_goals rw [abs_div, abs_of_pos hsR, le_div_iff₀ hsR]; linarith

/-- **The mixed second differences of a product of profiles are quadratic**: if `0 ≤ g ≤ 1`,
`|g t − g u| ≤ C₁ |t − u|` and `|g(t + h + h′) − g(t + h) − g(t + h′) + g t| ≤ C₂ |h| |h′|`, then
`∏_μ g(t_μ)` on `ℝ^ι` has mixed second differences along `h e_α`, `h′ e_β` at most
`max C₂ C₁² |h| |h′|` (`α = β`: the second difference of `g`; `α ≠ β`: the product of two first
differences). -/
theorem abs_prod_add_single_add_single_sub_le [DecidableEq ι] {g : ℝ → ℝ}
    (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) {C₁ C₂ : ℝ}
    (hC₁ : ∀ t u, |g t - g u| ≤ C₁ * |t - u|)
    (hC₂ : ∀ t h h', |g (t + h + h') - g (t + h) - g (t + h') + g t| ≤ C₂ * |h| * |h'|)
    (t : ι → ℝ) (α β : ι) (h h' : ℝ) :
    |∏ μ, g (t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ) -
        ∏ μ, g (t μ + (Pi.single α h : ι → ℝ) μ) - ∏ μ, g (t μ + (Pi.single β h' : ι → ℝ) μ) +
        ∏ μ, g (t μ)| ≤ max C₂ (C₁ * C₁) * |h| * |h'| := by
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ 1 0
    simp only [sub_zero, abs_one, mul_one] at this
    exact (abs_nonneg _).trans this
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans ((hC₂ 0 1 1).trans_eq (by simp))
  rcases eq_or_ne α β with rfl | hαβ
  · set R := ∏ μ ∈ ({α}ᶜ : Finset ι), g (t μ)
    have hsplit : ∀ u : ι → ℝ, (∀ μ, μ ≠ α → u μ = t μ) →
        ∏ μ, g (u μ) = g (u α) * R := fun u hu ↦ by
      rw [Fintype.prod_eq_mul_prod_compl α]
      congr 1
      exact Finset.prod_congr rfl fun μ hμ ↦ by
        rw [Finset.mem_compl, Finset.mem_singleton] at hμ
        rw [hu μ hμ]
    have e1 : ∏ μ, g (t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single α h' : ι → ℝ) μ) =
        g (t α + h + h') * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e2 : ∏ μ, g (t μ + (Pi.single α h : ι → ℝ) μ) = g (t α + h) * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e3 : ∏ μ, g (t μ + (Pi.single α h' : ι → ℝ) μ) = g (t α + h') * R :=
      (hsplit _ fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]).trans (by simp)
    have e4 : ∏ μ, g (t μ) = g (t α) * R := hsplit t fun _ _ ↦ rfl
    rw [e1, e2, e3, e4]
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ hg0 _
    have hR1 : R ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ hg0 _) fun _ _ ↦ hg1 _
    have e : ∀ a b c d R : ℝ, a * R - b * R - c * R + d * R = (a - b - c + d) * R :=
      fun _ _ _ _ _ ↦ by ring
    rw [e, abs_mul, abs_of_nonneg hR0]
    calc |g (t α + h + h') - g (t α + h) - g (t α + h') + g (t α)| * R
        ≤ C₂ * |h| * |h'| * 1 := mul_le_mul (hC₂ _ _ _) hR1 hR0 (by positivity)
      _ ≤ max C₂ (C₁ * C₁) * |h| * |h'| := by
          rw [mul_one]
          gcongr
          exact le_max_left _ _
  · have hβ : β ∈ ({α}ᶜ : Finset ι) := by simpa using hαβ.symm
    have split : ∀ u : ι → ℝ, ∏ μ, g (u μ) = g (u α) * (g (u β) *
        ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, g (u μ)) := fun u ↦ by
      rw [Fintype.prod_eq_mul_prod_compl α, ← Finset.mul_prod_erase _ _ hβ]
    have hR : ∀ u : ι → ℝ, (∀ μ, μ ≠ α → μ ≠ β → u μ = t μ) →
        ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, g (u μ) =
          ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, g (t μ) :=
      fun u hu ↦ Finset.prod_congr rfl fun μ hμ ↦ by
        rw [Finset.mem_erase, Finset.mem_compl, Finset.mem_singleton] at hμ
        rw [hu μ hμ.2 hμ.1]
    rw [split (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ),
      split (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ),
      split (fun μ ↦ t μ + (Pi.single β h' : ι → ℝ) μ), split t,
      hR (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ + (Pi.single β h' : ι → ℝ) μ) fun μ h1 h2 ↦ by
        simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2],
      hR (fun μ ↦ t μ + (Pi.single α h : ι → ℝ) μ) fun μ h1 h2 ↦ by simp [Pi.single_eq_of_ne h1],
      hR (fun μ ↦ t μ + (Pi.single β h' : ι → ℝ) μ) fun μ h1 h2 ↦ by simp [Pi.single_eq_of_ne h2]]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hαβ, Pi.single_eq_of_ne hαβ.symm,
      add_zero]
    set R := ∏ μ ∈ ({α}ᶜ : Finset ι).erase β, g (t μ)
    have hR0 : 0 ≤ R := Finset.prod_nonneg fun _ _ ↦ hg0 _
    have hR1 : R ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ hg0 _) fun _ _ ↦ hg1 _
    have e : g (t α + h) * (g (t β + h') * R) - g (t α + h) * (g (t β) * R) -
        g (t α) * (g (t β + h') * R) + g (t α) * (g (t β) * R) =
        (g (t α + h) - g (t α)) * (g (t β + h') - g (t β)) * R := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hR0]
    have h1 := hC₁ (t α + h) (t α)
    have h2 := hC₁ (t β + h') (t β)
    rw [add_sub_cancel_left] at h1 h2
    calc |g (t α + h) - g (t α)| * |g (t β + h') - g (t β)| * R
        ≤ (C₁ * |h|) * (C₁ * |h'|) * 1 :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hR1 hR0 (by positivity)
      _ = C₁ * C₁ * |h| * |h'| := by ring
      _ ≤ max C₂ (C₁ * C₁) * |h| * |h'| := by
          gcongr
          exact le_max_right _ _

/-- **The mixed second differences of a product of lifted profiles on the torus**: for an even
profile `φ` with values in `[0, 1]`, vanishing for `r ≤ |t|`, `C₁`-Lipschitz and with
`C₂`-quadratic second differences, `0 < s` and `2 r s + 4 ≤ n`, the product
`P(x) = ∏_μ φ(|x_μ − c_μ| / s)` on `(ℤ/n)^ι` (circle distances) satisfies
`|P(x + e_α + e_β) − P(x + e_α) − P(x + e_β) + P(x)| ≤ max C₂ C₁² / s²` (`α = β` included: the
three sites `x_α, x_α + 1, x_α + 2` lift to `ℤ` unless all three profiles vanish). -/
theorem abs_prod_circleDist_second_le [DecidableEq ι] {φ : ℝ → ℝ} (heven : ∀ t, φ |t| = φ t)
    {r : ℝ} (hr : ∀ t, r ≤ |t| → φ t = 0) (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 1)
    {C₁ C₂ : ℝ} (hC₁ : ∀ t u, |φ t - φ u| ≤ C₁ * |t - u|)
    (hC₂ : ∀ t h h', |φ (t + h + h') - φ (t + h) - φ (t + h') + φ t| ≤ C₂ * |h| * |h'|)
    {n s : ℕ} [NeZero n] (hs : 0 < s) (hrn : 2 * (r * s) + 4 ≤ n) (c x : ι → ZMod n)
    (α β : ι) :
    |∏ μ, φ ((circleDist ((x + Pi.single α 1 + Pi.single β 1 : ι → ZMod n) μ - c μ) : ℝ) / s) -
        ∏ μ, φ ((circleDist ((x + Pi.single α 1 : ι → ZMod n) μ - c μ) : ℝ) / s) -
        ∏ μ, φ ((circleDist ((x + Pi.single β 1 : ι → ZMod n) μ - c μ) : ℝ) / s) +
        ∏ μ, φ ((circleDist (x μ - c μ) : ℝ) / s)| ≤ max C₂ (C₁ * C₁) / s ^ 2 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlift : ∀ u : ℤ, |u| ≤ 2 → ∀ μ, φ ((circleDist (x μ - c μ + (u : ZMod n)) : ℝ) / s) =
      φ ((((x μ - c μ).valMinAbs : ℤ) + (u : ℝ)) / s) := fun u hu μ ↦ by
    have e : x μ - c μ + (u : ZMod n) = (((x μ - c μ).valMinAbs + u : ℤ) : ZMod n) := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
    rw [e, apply_circleDist_intCast_div heven hr hs (by linarith) ?_, Int.cast_add]
    have hm2 := ZMod.valMinAbs_mem_Ioc (x μ - c μ)
    have h2 : 2 * |(x μ - c μ).valMinAbs| ≤ n := by
      rcases abs_cases (x μ - c μ).valMinAbs with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        linarith [hm2.1, hm2.2]
    have h2R : 2 * |(((x μ - c μ).valMinAbs : ℤ) : ℝ)| ≤ n := by exact_mod_cast h2
    have huR : |((u : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast hu
    have := abs_add_le (((x μ - c μ).valMinAbs : ℤ) : ℝ) (u : ℝ)
    push_cast
    linarith
  have hstep : ∀ (u : ι → ℤ) (y : ι → ZMod n) (w : ι → ℝ), (∀ μ, |u μ| ≤ 2) →
      (∀ μ, y μ - c μ = x μ - c μ + (u μ : ZMod n)) → (∀ μ, ((u μ : ℤ) : ℝ) / s = w μ) →
      ∏ μ, φ ((circleDist (y μ - c μ) : ℝ) / s) =
        ∏ μ, φ ((((x μ - c μ).valMinAbs : ℤ) : ℝ) / s + w μ) := fun u y w hu hy hw ↦
    Finset.prod_congr rfl fun μ _ ↦ by
      rw [hy μ, ← hw μ, ← add_div]
      exact hlift (u μ) (hu μ) μ
  have hsing : ∀ γ μ, (((Pi.single γ (1 : ℤ) : ι → ℤ) μ : ℤ) : ZMod n) =
      (Pi.single γ (1 : ZMod n) : ι → ZMod n) μ := fun γ μ ↦ by
    by_cases h : μ = γ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsingR : ∀ γ μ, (((Pi.single γ (1 : ℤ) : ι → ℤ) μ : ℤ) : ℝ) / s =
      (Pi.single γ (1 / (s : ℝ)) : ι → ℝ) μ := fun γ μ ↦ by
    by_cases h : μ = γ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsingle : ∀ γ μ, |(Pi.single γ (1 : ℤ) : ι → ℤ) μ| ≤ 1 := fun γ μ ↦ by
    by_cases h : μ = γ
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have e1 : ∏ μ, φ ((circleDist ((x + Pi.single α 1 + Pi.single β 1 : ι → ZMod n) μ - c μ) : ℝ) /
      s) = ∏ μ, φ ((((x μ - c μ).valMinAbs : ℤ) : ℝ) / s + (Pi.single α (1 / (s : ℝ)) : ι → ℝ) μ +
        (Pi.single β (1 / (s : ℝ)) : ι → ℝ) μ) :=
    (hstep (Pi.single α 1 + Pi.single β 1) _
      (fun μ ↦ (Pi.single α (1 / (s : ℝ)) : ι → ℝ) μ + (Pi.single β (1 / (s : ℝ)) : ι → ℝ) μ)
      (fun μ ↦ by
        have := abs_add_le ((Pi.single α (1 : ℤ) : ι → ℤ) μ) ((Pi.single β 1 : ι → ℤ) μ)
        simp only [Pi.add_apply]
        linarith [hsingle α μ, hsingle β μ])
      (fun μ ↦ by simp only [Pi.add_apply, Int.cast_add, hsing]; ring)
      (fun μ ↦ by rw [Pi.add_apply, Int.cast_add, add_div, hsingR, hsingR])).trans
      (Finset.prod_congr rfl fun μ _ ↦ by rw [add_assoc])
  have e2 : ∀ γ, ∏ μ, φ ((circleDist ((x + Pi.single γ 1 : ι → ZMod n) μ - c μ) : ℝ) / s) =
      ∏ μ, φ ((((x μ - c μ).valMinAbs : ℤ) : ℝ) / s + (Pi.single γ (1 / (s : ℝ)) : ι → ℝ) μ) :=
    fun γ ↦ hstep (Pi.single γ 1) _ _ (fun μ ↦ (hsingle γ μ).trans (by norm_num))
      (fun μ ↦ by rw [Pi.add_apply, hsing]; ring) (hsingR γ)
  have e4 : ∏ μ, φ ((circleDist (x μ - c μ) : ℝ) / s) =
      ∏ μ, φ ((((x μ - c μ).valMinAbs : ℤ) : ℝ) / s) :=
    (hstep 0 x 0 (fun μ ↦ by simp) (fun μ ↦ by simp) (fun μ ↦ by simp)).trans
      (Finset.prod_congr rfl fun μ _ ↦ by rw [Pi.zero_apply, add_zero])
  rw [e1, e2, e2, e4]
  refine (abs_prod_add_single_add_single_sub_le hφ0 hφ1 hC₁ hC₂
    (fun μ ↦ (((x μ - c μ).valMinAbs : ℤ) : ℝ) / s) α β (1 / (s : ℝ)) (1 / (s : ℝ))).trans_eq ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
  ring

/-- **The mixed second differences of the cover bumps are at most `C / m²`**, one `C` for every
radius `m > 0` with `6m + 20 ≤ 5n`, centre and torus `(ℤ/n)^ι` (for each `ι`):
`|b(x + e_α + e_β) − b(x + e_α) − b(x + e_β) + b(x)| ≤ C / m²`, `α = β` included (`C` is not
explicit; the source prints no constant, CMP 99b (1985) (3.89),
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:29`). -/
theorem exists_abs_coverBump_second_le [DecidableEq ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : ℕ} [NeZero n] (m : ℕ), 0 < m → 6 * m + 20 ≤ 5 * n → ∀ (c x : ι → ZMod n) (α β : ι),
      |coverBump m c (x + Pi.single α 1 + Pi.single β 1) - coverBump m c (x + Pi.single α 1) -
          coverBump m c (x + Pi.single β 1) + coverBump m c x| ≤ C / m ^ 2 := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hasCompactSupport_cubeSqCutoff
    (contDiff_cubeSqCutoff (n := 1)) (by simp)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_cubeSqCutoff_second_le
  refine ⟨max C₂ ((K : ℝ) * K), le_max_of_le_left hC₂0, fun {n} _ m hm hmn c x α β ↦ ?_⟩
  have hmn' : 2 * (3 / 5 * (m : ℝ)) + 4 ≤ n := by
    have : ((6 * m + 20 : ℕ) : ℝ) ≤ ((5 * n : ℕ) : ℝ) := by exact_mod_cast hmn
    push_cast at this
    linarith
  exact abs_prod_circleDist_second_le cubeSqCutoff_abs (fun t ht ↦ cubeSqCutoff_eq_zero ht)
    cubeSqCutoff_nonneg cubeSqCutoff_le_one
    (fun t u ↦ by simpa [Real.dist_eq] using hK.dist_le_mul t u) hC₂ hm hmn' c x α β

/-- **The mixed second differences of the product radial transitions are at most
`C / (b − a)²`**, one `C` for all `0 ≤ a < b` with `2b + 4 ≤ n`, centres and tori `(ℤ/n)^ι` (for
each `ι`), `α = β` included (`Real.exists_abs_radialTransition_sub_le`,
`Real.exists_abs_radialTransition_second_le`). -/
theorem exists_abs_torusRadialBump_second_le [DecidableEq ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : ℕ} [NeZero n] {a b : ℝ}, 0 ≤ a → a < b → 2 * b + 4 ≤ n →
      ∀ (c x : ι → ZMod n) (α β : ι),
      |torusRadialBump a b c (x + Pi.single α 1 + Pi.single β 1) -
          torusRadialBump a b c (x + Pi.single α 1) - torusRadialBump a b c (x + Pi.single β 1) +
          torusRadialBump a b c x| ≤ C / (b - a) ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Real.exists_abs_radialTransition_sub_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := Real.exists_abs_radialTransition_second_le
  refine ⟨C₂ + C₁ * C₁, by positivity, fun {n} _ a b ha hab hbn c x α β ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have h := abs_prod_circleDist_second_le (ι := ι) (φ := Real.radialTransition a b)
    (Real.radialTransition_abs a b) (fun t ht ↦ Real.radialTransition_eq_zero hab.le ht)
    (Real.radialTransition_nonneg a b) (Real.radialTransition_le_one a b)
    (C₁ := C₁ / (b - a)) (C₂ := C₂ / (b - a) ^ 2)
    (fun t u ↦ (hC₁ hab t u).trans_eq (by ring))
    (fun t h h' ↦ (hC₂ ha hab t h h').trans_eq (by ring)) (s := 1) one_pos
    (by push_cast; linarith) c x α β
  simp only [Nat.cast_one, div_one, one_pow] at h
  refine h.trans ?_
  rw [show C₁ / (b - a) * (C₁ / (b - a)) = C₁ * C₁ / (b - a) ^ 2 by
    rw [div_mul_div_comm, ← pow_two (b - a)], add_div]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

end Bump

/-! ### The cover `𝒟` of the domains and its squared normalisation -/

section Cover

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

open Classical in
variable (L N k M) in
/-- **The centres of the cubes of `𝒟_j`** (CMP 96, p. 229, before (2.36)): the sites `c` of the
grid `m ℤ^ι`, `m = M L^j`, such that one of the `2^d` big blocks `c + ε + [0, m)^ι`,
`ε ∈ {0, −m}^ι`, of the cube `c + [−m, m)^ι` lies in `B^j(Λ_j)` (`levelSites` at level `k − j`):
the centre is in `Λ_j` or on its boundary. -/
noncomputable def coverCentres (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (j : ℕ) :
    Finset (ι → ZMod (towerSize L N k)) :=
  univ.filter fun c ↦ (∀ μ, M * L ^ j ∣ (c μ).val) ∧ ∃ ε : ι → ZMod (towerSize L N k),
    (∀ μ, ε μ = 0 ∨ ε μ = -((M * L ^ j : ℕ) : ZMod (towerSize L N k))) ∧
      torusBox (c + ε) (M * L ^ j) ⊆
        univ.filter fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j)

variable (L N k M) in
/-- **The square sum of the rescaled bumps of `𝒟`** (the left side of CMP 96 (2.36)):
`W(x) = ∑_{j ≤ k} ∑_{c ∈ 𝒟_j} b_c(x)²`, the bump of radius `M L^j` at the centres of `𝒟_j`. -/
noncomputable def coverWeight (Ω : ℕ → Finset (ι → ZMod (towerSize L N k)))
    (x : ι → ZMod (towerSize L N k)) : ℝ :=
  ∑ j ∈ range (k + 1), ∑ c ∈ coverCentres L N k M Ω j, coverBump (M * L ^ j) c x ^ 2

variable (L N k M) in
/-- **The squared-normalised cutoff of a cube of `𝒟`** (rs61 (3.1), the corrected CMP 96 (2.36)):
`ĥ_c = b_c / √W`. -/
noncomputable def coverCutoff (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (j : ℕ)
    (c x : ι → ZMod (towerSize L N k)) : ℝ :=
  coverBump (M * L ^ j) c x / √(coverWeight L N k M Ω x)

variable {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

theorem mem_coverCentres {j : ℕ} {c : ι → ZMod (towerSize L N k)} :
    c ∈ coverCentres L N k M Ω j ↔ (∀ μ, M * L ^ j ∣ (c μ).val) ∧
      ∃ ε : ι → ZMod (towerSize L N k),
        (∀ μ, ε μ = 0 ∨ ε μ = -((M * L ^ j : ℕ) : ZMod (towerSize L N k))) ∧
        torusBox (c + ε) (M * L ^ j) ⊆
          univ.filter fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j) := by
  simp only [coverCentres, mem_filter, mem_univ, true_and]

theorem coverWeight_nonneg (x : ι → ZMod (towerSize L N k)) : 0 ≤ coverWeight L N k M Ω x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem coverCutoff_nonneg (j : ℕ) (c x : ι → ZMod (towerSize L N k)) :
    0 ≤ coverCutoff L N k M Ω j c x :=
  div_nonneg (coverBump_nonneg _ _ _) (Real.sqrt_nonneg _)

/-- **The support of the normalised cutoff** is that of the bump, in the box of radius
`3 M L^j / 5` about the centre. -/
theorem coverCutoff_eq_zero_of_le {j : ℕ} (hm : 0 < M * L ^ j) {c x : ι → ZMod (towerSize L N k)}
    {μ : ι} (h : 3 * (M * L ^ j) ≤ 5 * circleDist (x μ - c μ)) :
    coverCutoff L N k M Ω j c x = 0 := by
  rw [coverCutoff, coverBump_eq_zero_of_le hm h, zero_div]

/-- **The normalised cutoffs square-sum to one** wherever the weight is positive (rs61 (3.2)). -/
theorem sum_coverCutoff_sq {x : ι → ZMod (towerSize L N k)} (hx : 0 < coverWeight L N k M Ω x) :
    ∑ j ∈ range (k + 1), ∑ c ∈ coverCentres L N k M Ω j, coverCutoff L N k M Ω j c x ^ 2 = 1 := by
  have h (j : ℕ) (c : ι → ZMod (towerSize L N k)) : coverCutoff L N k M Ω j c x ^ 2 =
      coverBump (M * L ^ j) c x ^ 2 / coverWeight L N k M Ω x := by
    rw [coverCutoff, div_pow, Real.sq_sqrt hx.le]
  simp only [h, ← sum_div]
  rw [div_eq_one_iff_eq hx.ne']
  rfl

/-- **The big block of a site of layer `j` lies in `B^j(Λ_j)`**: a site `y` in the big block of
side `M L^j` of a site `x ∈ Ω₀` of layer `j` is a site of `Ω₀` of layer `j`. -/
theorem IsDomainSequence.towerIndex_mem_levelSites_of_val_div_eq
    (hΩ : IsDomainSequence L N k M ϱ Ω) {x y : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0)
    (hxy : ∀ μ, (x μ).val / (M * L ^ Multiscale.layer k Ω x) =
      (y μ).val / (M * L ^ Multiscale.layer k Ω x)) :
    towerIndex L N k (k - Multiscale.layer k Ω x) y ∈
      levelSites L N k Ω (k - Multiscale.layer k Ω x) := by
  have hj := Multiscale.layer_le k Ω x
  have hxj : x ∈ Ω (Multiscale.layer k Ω x) := (hΩ.mem_iff_le_layer hj hx).2 le_rfl
  have hyj := hΩ.cubes _ hj x y hxy hxj
  have hy0 : y ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) hj hyj
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)]
  refine ⟨hy0, ?_⟩
  have hle := (hΩ.mem_iff_le_layer hj hy0).1 hyj
  have hge : Multiscale.layer k Ω y ≤ Multiscale.layer k Ω x := by
    by_contra hlt
    have hj1 : Multiscale.layer k Ω x + 1 ≤ k := by
      have := Multiscale.layer_le k Ω y
      omega
    have hy1 := (hΩ.mem_iff_le_layer hj1 hy0).2 (by omega)
    have hx1 := hΩ.cubes _ hj1 y x (fun μ ↦ by
      rw [pow_succ, ← mul_assoc, ← Nat.div_div_eq_div_mul (y μ).val,
        ← Nat.div_div_eq_div_mul (x μ).val, hxy μ]) hy1
    have := (hΩ.mem_iff_le_layer hj1 hx).1 hx1
    omega
  omega

/-- **The rescaled bumps square-sum to at least one on `Ω₀`** (`M ∣ N`, `2M ≤ N`, the corrected
CMP 96 (2.36), rs61 (3.2)). For a site `x` of layer `j`, `m = M L^j`, the `2^d` vertices
`v + δ m`, `δ ∈ {0, 1}^ι`, of its big block `v + [0, m)^ι` are centres of `𝒟_j` (the big block,
`ε = −δ m`, lies in `B^j(Λ_j)`), and their bumps square-sum to
`∏_μ (h(t_μ)² + h(t_μ − 1)²) = 1`, `t = (x − v)/m`. -/
theorem one_le_coverWeight (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) {x : ι → ZMod (towerSize L N k)}
    (hx : x ∈ Ω 0) : 1 ≤ coverWeight L N k M Ω x := by
  have hj := Multiscale.layer_le k Ω x
  obtain ⟨j, hjdef⟩ : ∃ j, Multiscale.layer k Ω x = j := ⟨_, rfl⟩
  rw [hjdef] at hj
  have hL := NeZero.pos L
  obtain ⟨m, hmdef⟩ : ∃ m, m = M * L ^ j := ⟨_, rfl⟩
  have hm : 0 < m := hmdef ▸ Nat.mul_pos hM (pow_pos hL _)
  have hmn : m ∣ towerSize L N k := by
    rw [hmdef, towerSize_eq, mul_comm (L ^ k)]
    exact Nat.mul_dvd_mul hMN (pow_dvd_pow L hj)
  have h2m : 2 * m ≤ towerSize L N k := by
    rw [hmdef, towerSize_eq, ← mul_assoc, mul_comm (L ^ k)]
    exact Nat.mul_le_mul hN (Nat.pow_le_pow_right hL hj)
  have hq (μ : ι) : ((x μ).val / m + 1) * m ≤ towerSize L N k := by
    have h1 : (x μ).val / m < towerSize L N k / m :=
      Nat.div_lt_div_of_lt_of_dvd hmn (ZMod.val_lt _)
    calc ((x μ).val / m + 1) * m ≤ towerSize L N k / m * m := Nat.mul_le_mul_right m h1
      _ = towerSize L N k := Nat.div_mul_cancel hmn
  have hm0 : (m : ZMod (towerSize L N k)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd hm hd
    omega
  set cδ : (ι → Fin 2) → ι → ZMod (towerSize L N k) :=
    fun δ μ ↦ ((((x μ).val / m + (δ μ).val) * m : ℕ) : ZMod (towerSize L N k)) with hcδ
  have hfin (b : Fin 2) : b.val = 0 ∨ b.val = 1 := by omega
  have hmem (δ : ι → Fin 2) : cδ δ ∈ coverCentres L N k M Ω j := by
    rw [mem_coverCentres, ← hmdef]
    refine ⟨fun μ ↦ ?_, fun μ ↦ -((((δ μ).val * m : ℕ)) : ZMod (towerSize L N k)),
      fun μ ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [hcδ]
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff hmn).2 (dvd_mul_left m _)
    · rcases hfin (δ μ) with h | h <;> simp [h]
    · refine mem_filter.2 ⟨mem_univ y, ?_⟩
      have hyv : ∀ μ, (x μ).val / (M * L ^ Multiscale.layer k Ω x) =
          (y μ).val / (M * L ^ Multiscale.layer k Ω x) := by
        rw [hjdef, ← hmdef]
        intro μ
        have hlt := mem_torusBox_iff_val.1 hy μ
        have hc : (cδ δ + fun μ ↦ -((((δ μ).val * m : ℕ)) : ZMod (towerSize L N k))) μ =
            (((x μ).val / m * m : ℕ) : ZMod (towerSize L N k)) := by
          simp only [Pi.add_apply, hcδ]
          push_cast
          ring
        rw [hc] at hlt
        have hy' : y μ = (((x μ).val / m * m +
            (y μ - (((x μ).val / m * m : ℕ) : ZMod (towerSize L N k))).val : ℕ) :
              ZMod (towerSize L N k)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
        have hqμ := hq μ
        rw [add_mul, one_mul] at hqμ
        rw [hy', ZMod.val_natCast_of_lt (by linarith)]
        exact (Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [add_mul, one_mul]; linarith)).symm
      have h := hΩ.towerIndex_mem_levelSites_of_val_div_eq hx hyv
      rwa [hjdef] at h
  have hinj : Function.Injective cδ := by
    intro δ δ' h
    funext μ
    have hμ := congrFun h μ
    simp only [hcδ] at hμ
    rcases hfin (δ μ) with h1 | h1 <;> rcases hfin (δ' μ) with h2 | h2
    · exact Fin.ext (h1.trans h2.symm)
    · rw [h1, h2] at hμ
      push_cast at hμ
      exact absurd (by linear_combination -hμ) hm0
    · rw [h1, h2] at hμ
      push_cast at hμ
      exact absurd (by linear_combination hμ) hm0
    · exact Fin.ext (h1.trans h2.symm)
  calc (1 : ℝ) = ∑ δ : ι → Fin 2, coverBump m (cδ δ) x ^ 2 := by
        have h := sum_prod_piFinset (ι := ι) (univ : Finset (Fin 2))
          (fun μ (b : Fin 2) ↦ cubeSqCutoff ((circleDist (x μ -
            ((((x μ).val / m + b.val) * m : ℕ) : ZMod (towerSize L N k))) : ℝ) / m) ^ 2)
        rw [Fintype.piFinset_univ] at h
        simp only [coverBump, ← prod_pow, hcδ]
        rw [h]
        exact (prod_eq_one fun μ _ ↦ sum_cubeSqCutoff_circleDist_sub_sq hm h2m (x μ)).symm
    _ = ∑ c ∈ univ.image cδ, coverBump m c x ^ 2 :=
        (sum_image (f := fun c ↦ coverBump m c x ^ 2) fun δ _ δ' _ h ↦ hinj h).symm
    _ ≤ ∑ c ∈ coverCentres L N k M Ω j, coverBump m c x ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun c hc ↦ by
          obtain ⟨δ, -, rfl⟩ := mem_image.1 hc
          exact hmem δ) fun _ _ _ ↦ sq_nonneg _
    _ ≤ coverWeight L N k M Ω x := by
        rw [hmdef]
        exact single_le_sum (f := fun j ↦ ∑ c ∈ coverCentres L N k M Ω j,
          coverBump (M * L ^ j) c x ^ 2) (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
          (mem_range.2 (Nat.lt_succ_of_le hj))

/-- **The corrected CMP 96 (2.36)** (rs61 (3.1)–(3.2)): on `Ω₀` the squared-normalised cutoffs
`ĥ_c = b_c / √W` of the cubes of `𝒟` square-sum to one (`M ∣ N`, `2M ≤ N`). -/
theorem sum_coverCutoff_sq_of_mem (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) {x : ι → ZMod (towerSize L N k)}
    (hx : x ∈ Ω 0) :
    ∑ j ∈ range (k + 1), ∑ c ∈ coverCentres L N k M Ω j, coverCutoff L N k M Ω j c x ^ 2 = 1 :=
  sum_coverCutoff_sq (zero_lt_one.trans_le (one_le_coverWeight hΩ hM hMN hN hx))

end Cover

/-! ### The cover condition of the root-aware repair (rs62 (3.7)–(3.8)) -/

section RepairCover

open Finset

/-- **The `ℓ¹` torus distance satisfies the triangle inequality.** -/
theorem Multiscale.torusNatDist_triangle {ι : Type*} [Fintype ι] {n : ℕ} (x y z : ι → ZMod n) :
    Multiscale.torusNatDist x z ≤ Multiscale.torusNatDist x y + Multiscale.torusNatDist y z := by
  rw [Multiscale.torusNatDist, Multiscale.torusNatDist, Multiscale.torusNatDist, ← sum_add_distrib]
  exact sum_le_sum fun μ _ ↦ circleDist_sub_le (x μ) (y μ) (z μ)

/-- **Integer bound for two sites of centred boxes**: `|(t₂ − R) − (t₁ − m)| < R + m` for
`t₁ < 2m`, `t₂ < 2R`. -/
theorem natAbs_sub_sub_sub_lt {t₁ t₂ m R : ℕ} (h1 : t₁ < 2 * m) (h2 : t₂ < 2 * R) :
    (((t₂ : ℤ) - R) - ((t₁ : ℤ) - m)).natAbs < R + m := by
  omega

/-- **A multiple of `m` below `R + m` in absolute value is at most `R`** (`m ∣ R`). -/
theorem natAbs_le_of_dvd_of_natAbs_lt {m R : ℕ} {X : ℤ} (hX : (m : ℤ) ∣ X) (hR : m ∣ R)
    (h : X.natAbs < R + m) : X.natAbs ≤ R := by
  obtain ⟨q, rfl⟩ := hX
  obtain ⟨r, rfl⟩ := hR
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h ⊢
  have h' : m * q.natAbs < m * (r + 1) := by rw [mul_add, mul_one]; exact h
  exact Nat.mul_le_mul_left m (Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h'))

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **A site of a centred box is within its radius of the centre**: a site `y` of
`c + [−r, r)^ι` has `|y_μ − c_μ| ≤ r` and `|c_μ − y_μ| ≤ r` (circle distances). -/
theorem circleDist_sub_le_of_mem_torusBox {n : ℕ} [NeZero n] {c y : ι → ZMod n} {r : ℕ}
    (hy : y ∈ torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r)) (μ : ι) :
    circleDist (y μ - c μ) ≤ r ∧ circleDist (c μ - y μ) ≤ r := by
  rw [mem_torusBox_iff_val] at hy
  have h := hy μ
  simp only [Pi.sub_apply] at h
  have e1 : ((((y μ - (c μ - r)).val : ℤ) - r : ℤ) : ZMod n) = y μ - c μ := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  have e2 : (((r : ℤ) - (y μ - (c μ - r)).val : ℤ) : ZMod n) = c μ - y μ := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  exact ⟨(ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq e1).trans (by omega),
    (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq e2).trans (by omega)⟩

/-- **A big block of a cube lies in the cube**: `c + ε + [0, m)^ι ⊆ c + [−m, m)^ι` for
`ε ∈ {0, −m}^ι`. -/
theorem torusBox_add_subset_torusBox_sub {n : ℕ} [NeZero n] {c ε : ι → ZMod n} {m : ℕ}
    (hε : ∀ μ, ε μ = 0 ∨ ε μ = -(m : ZMod n)) :
    torusBox (c + ε) m ⊆ torusBox (c - fun _ ↦ (m : ZMod n)) (2 * m) := by
  intro y hy
  rw [mem_torusBox_iff_val] at hy ⊢
  intro μ
  have h := hy μ
  simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
  have heq : y μ - (c μ - m) = (y μ - (c μ + ε μ)) + (ε μ + m) := by ring
  rw [heq]
  refine (ZMod.val_add_le _ _).trans_lt ?_
  rcases hε μ with h0 | h0 <;> rw [h0] at h ⊢
  · rw [zero_add, ZMod.val_natCast]
    have := Nat.mod_le m n
    omega
  · rw [neg_add_cancel, ZMod.val_zero]
    omega

/-- **A site within circle distance `r` of a centre lies in its centred box** (one coordinate):
`|x − c| < r ⇒ (x − (c − r)).val < 2r`; the converse of `circleDist_sub_le_of_mem_torusBox`.
For `n < 2r` every value is below `n`. -/
theorem val_sub_sub_lt_of_circleDist_lt {n : ℕ} [NeZero n] {x c : ZMod n} {r : ℕ}
    (h : circleDist (x - c) < r) : (x - (c - r)).val < 2 * r := by
  by_cases hr : 2 * r ≤ n
  swap
  · exact (ZMod.val_lt _).trans_le (by omega)
  have hX : (((x - c).valMinAbs : ℤ) : ZMod n) = x - c := ZMod.coe_valMinAbs _
  have hlt : ((x - c).valMinAbs).natAbs < r := h
  have e : x - (c - r) = (((x - c).valMinAbs + r : ℤ) : ZMod n) := by
    rw [Int.cast_add, hX, Int.cast_natCast]
    ring
  have hv := ZMod.val_intCast (n := n) ((x - c).valMinAbs + r)
  rw [← e, Int.emod_eq_of_lt (by omega) (by omega)] at hv
  omega

/-- **A cover bump vanishes off its cube**: if the bump of radius `m > 0` about `c` is nonzero
at `x`, then `x ∈ c + [−m, m)^ι` (its support radius is `3m/5`, `coverBump_eq_zero_of_le`). -/
theorem mem_torusBox_of_coverBump_ne_zero {n m : ℕ} [NeZero n] (hm : 0 < m)
    {c x : ι → ZMod n} (h : coverBump m c x ≠ 0) :
    x ∈ torusBox (c - fun _ ↦ (m : ZMod n)) (2 * m) := by
  rw [mem_torusBox_iff_val]
  intro μ
  have h5 : 5 * circleDist (x μ - c μ) < 3 * m := by
    by_contra h'
    exact h (coverBump_eq_zero_of_le hm (not_lt.1 h'))
  simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := x μ) (c := c μ)
    (r := m) (by omega)

/-- **A product radial transition vanishes off its box**: if `∏_μ θ_{a,b}(|x_μ − c_μ|) ≠ 0` and
`a ≤ b ≤ r`, then `x ∈ c + [−r, r)^ι` (`torusRadialBump_eq_zero`). -/
theorem mem_torusBox_of_torusRadialBump_ne_zero {n r : ℕ} [NeZero n] {a b : ℝ} (hab : a ≤ b)
    (hbr : b ≤ r) {c x : ι → ZMod n} (h : torusRadialBump a b c x ≠ 0) :
    x ∈ torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r) := by
  rw [mem_torusBox_iff_val]
  intro μ
  have hlt : circleDist (x μ - c μ) < r := by
    by_contra h'
    exact h (torusRadialBump_eq_zero (μ := μ) hab (hbr.trans (by exact_mod_cast not_lt.1 h')))
  simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := x μ) (c := c μ) hlt

/-- **The value of an integer cast is divisible by a divisor of the side** that divides the
integer: `P ∣ n`, `P ∣ z` ⇒ `P ∣ (z : ℤ/n).val`. -/
theorem dvd_val_intCast {n P : ℕ} [NeZero n] (hP : P ∣ n) {z : ℤ} (hz : (P : ℤ) ∣ z) :
    P ∣ (z : ZMod n).val := by
  rw [← Int.natCast_dvd_natCast, ZMod.val_intCast, Int.emod_def]
  exact dvd_sub hz (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hP) _)

/-- **A grid site near a site is the grid site nearest to it**: for `m ∣ n`, sites `a`, `c` of
the grid `m ℤ / n` and a site `x` with `x − a = D`, `|D| + |x − c| < m`: `c = a`. -/
theorem eq_of_natAbs_add_circleDist_lt {n m : ℕ} [NeZero n] (hmn : m ∣ n) {x a c : ZMod n}
    {D : ℤ} (hD : x - a = D) (ha : m ∣ a.val) (hc : m ∣ c.val)
    (h : D.natAbs + circleDist (x - c) < m) : c = a := by
  have hV : (((x - c).valMinAbs : ℤ) : ZMod n) = x - c := ZMod.coe_valMinAbs _
  have e : c - a = ((D - (x - c).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_sub, hV, ← hD]
    ring
  have hdvd := intCast_dvd_of_sub_eq hmn e hc ha
  have hcd : circleDist (x - c) = ((x - c).valMinAbs).natAbs := rfl
  have h0 : D - (x - c).valMinAbs = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
  rw [h0, Int.cast_zero] at e
  exact sub_eq_zero.1 e

variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **No cube of level `j ≥ i + 2` comes near a site outside `Ω (i + 1)`** (rs61 §3.2, the
separation step of the scale fact): for a domain sequence with `2 |ι| M L ≤ ϱ` and `0 < M`, a
site `y` of a cube `c + [−m, m)^ι` of `𝒟_j`, `m = M L^j`, `i + 2 ≤ j ≤ k`, and a site
`z ∉ Ω (i + 1)`, `ϱ L^{i+1} < |z − y|₁ + 2 |ι| M L^{i+2}`. For `j = i + 2` the cube's big block
lies in `Ω (i + 2)`; for `j ≥ i + 3` the whole cube lies in `Ω (j − 1) ⊆ Ω (i + 2)`. -/
theorem IsDomainSequence.lt_torusNatDist_add_of_mem_coverCentres
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M)
    (hϱ : 2 * Fintype.card ι * M * L ≤ ϱ) {i j : ℕ} (hij : i + 2 ≤ j) (hjk : j ≤ k)
    {c y z : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (hy : y ∈ torusBox (c - fun _ ↦ ((M * L ^ j : ℕ) : ZMod (towerSize L N k)))
      (2 * (M * L ^ j)))
    (hz : z ∉ Ω (i + 1)) :
    ϱ * L ^ (i + 1) <
      ((Multiscale.torusNatDist z y + 2 * Fintype.card ι * (M * L ^ (i + 2)) : ℕ) : ℝ) := by
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hb : c + ε ∈ torusBox (c + ε) (M * L ^ j) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hb0 := (mem_filter.1 (hsub hb)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hb0
  have hbj : c + ε ∈ Ω j := (hΩ.mem_iff_le_layer hjk hb0.1).2 (by omega)
  have hyb : Multiscale.torusNatDist y (c + ε) ≤ Fintype.card ι * (2 * (M * L ^ j)) := by
    rw [Multiscale.torusNatDist_eq_dist]
    exact dist_le_of_mem_torusBox hy (torusBox_add_subset_torusBox_sub hε hb)
  have hϱ0 : 0 ≤ ϱ := le_trans (by positivity) hϱ
  have hsep (a : ℕ) (ha : a < k) (u v : ι → ZMod (towerSize L N k)) (hu : u ∉ Ω a)
      (hv : v ∈ Ω (a + 1)) : ϱ * L ^ a < (Multiscale.torusNatDist u v : ℝ) := by
    rw [Multiscale.torusNatDist_eq_dist]
    exact hΩ.separated a ha u hu v hv
  rcases (show j = i + 2 ∨ i + 3 ≤ j by omega) with rfl | hj3
  · have h1 := hsep (i + 1) (by omega) z (c + ε) hz hbj
    have h2 := Multiscale.torusNatDist_triangle z y (c + ε)
    have e : Fintype.card ι * (2 * (M * L ^ (i + 2))) =
        2 * Fintype.card ι * (M * L ^ (i + 2)) := by ring
    have h3 : ((Multiscale.torusNatDist z (c + ε) : ℕ) : ℝ) ≤
        ((Multiscale.torusNatDist z y + 2 * Fintype.card ι * (M * L ^ (i + 2)) : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  · have hyj : y ∈ Ω (j - 1) := by
      by_contra hyn
      have h1 := hsep (j - 1) (by omega) y (c + ε) hyn (by rwa [Nat.sub_add_cancel (by omega)])
      have hpow : (L : ℝ) ^ j = L * L ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : ((Multiscale.torusNatDist y (c + ε) : ℕ) : ℝ) ≤
          ((Fintype.card ι * (2 * (M * L ^ j)) : ℕ) : ℝ) := by exact_mod_cast hyb
      push_cast at h2
      rw [hpow] at h2
      have h3 := mul_le_mul_of_nonneg_right hϱ
        (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) (j - 1))
      nlinarith
    have h1 := hsep (i + 1) (by omega) z y hz (hΩ.antitone_le (by omega) (by omega) hyj)
    have h2 : ((Multiscale.torusNatDist z y : ℕ) : ℝ) ≤
        ((Multiscale.torusNatDist z y + 2 * Fintype.card ι * (M * L ^ (i + 2)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    linarith

/-- **A deleted cube lies in the plateau of the inserted bump** (rs61 §3.2, the divisibility
step). Let `i ≤ j ≤ k`, `0 < M`, `M ∣ N`, `c` on the grid `m = M L^i`, `p` on the grid `M L^j`.
If the cube `c + [−m, m)^ι` meets `p + [−r, r)^ι`, `r = K M L^j`, then `|c − p|∞ ≤ r`
(`m ∣ c − p` and `m ∣ r`), so wherever the bump of the cube is nonzero a radial bump
`∏_μ θ_{a,b}(|x_μ − p_μ|)` with `(K + 3/5) M L^j ≤ a < b` is `1`. -/
theorem torusRadialBump_eq_one_of_coverBump_ne_zero_of_not_disjoint (hM : 0 < M) (hMN : M ∣ N)
    {i j K : ℕ} (hij : i ≤ j) (hjk : j ≤ k) {c p x : ι → ZMod (towerSize L N k)}
    (hc : ∀ μ, M * L ^ i ∣ (c μ).val) (hp : ∀ μ, M * L ^ j ∣ (p μ).val)
    (hmeet : ¬ Disjoint
      (torusBox (c - fun _ ↦ ((M * L ^ i : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ i)))
      (torusBox (p - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))
    {a b : ℝ} (ha : (K + 3 / 5) * ((M * L ^ j : ℕ) : ℝ) ≤ a) (hab : a < b)
    (hx : coverBump (M * L ^ i) c x ≠ 0) :
    torusRadialBump a b p x = 1 := by
  obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.1 hmeet
  rw [mem_inter, mem_torusBox_iff_val, mem_torusBox_iff_val] at hy
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ i := Nat.mul_pos hM (pow_pos hL _)
  have hdvd : M * L ^ i ∣ M * L ^ j := Nat.mul_dvd_mul_left M (pow_dvd_pow L hij)
  have hle : M * L ^ i ≤ M * L ^ j := Nat.le_of_dvd (Nat.mul_pos hM (pow_pos hL _)) hdvd
  have hmn : M * L ^ i ∣ towerSize L N k := by
    rw [towerSize_eq, mul_comm (L ^ k)]
    exact Nat.mul_dvd_mul hMN (pow_dvd_pow L (hij.trans hjk))
  refine torusRadialBump_eq_one hab fun μ ↦ ?_
  have h1 := hy.1 μ
  have h2 := hy.2 μ
  simp only [Pi.sub_apply] at h1 h2
  have hX : c μ - p μ = (((((y μ - (p μ - ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))).val :
      ℤ) - ((K * (M * L ^ j) : ℕ) : ℤ)) - (((y μ - (c μ - ((M * L ^ i : ℕ) :
        ZMod (towerSize L N k)))).val : ℤ) - ((M * L ^ i : ℕ) : ℤ)) : ℤ) :
          ZMod (towerSize L N k)) := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  have hXd := intCast_dvd_of_sub_eq hmn hX (hc μ) (hdvd.trans (hp μ))
  have hXle := natAbs_le_of_dvd_of_natAbs_lt hXd (Dvd.dvd.mul_left hdvd K)
    (natAbs_sub_sub_sub_lt h1 h2)
  have hcp : circleDist (c μ - p μ) ≤ K * (M * L ^ j) :=
    (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hX.symm).trans hXle
  have hxc : 5 * circleDist (x μ - c μ) < 3 * (M * L ^ i) := by
    by_contra h
    exact hx (coverBump_eq_zero_of_le hm (not_lt.1 h))
  have htri := circleDist_sub_le (x μ) (c μ) (p μ)
  have hfin : 5 * circleDist (x μ - p μ) < 3 * (M * L ^ j) + 5 * (K * (M * L ^ j)) := by
    omega
  have hR : ((5 * circleDist (x μ - p μ) : ℕ) : ℝ) <
      ((3 * (M * L ^ j) + 5 * (K * (M * L ^ j)) : ℕ) : ℝ) := by exact_mod_cast hfin
  push_cast at hR ha
  nlinarith

variable (L N k M) in
/-- **The surviving cubes of the modified cover** (CMP 99b p. 411, after (3.96); rs61 §3.2): the
cubes `(j', c')` of `𝒟` (`j' ≤ k`, `c' ∈ 𝒟_{j'}`) other than the root `(j, c)` whose cube
`c' + [−m', m')^ι`, `m' = M L^{j'}`, does not meet `p + [−r, r)^ι`. The deleted cubes are the
root and the cubes meeting that box (`r = 2 M L^{j_p}` for the inserted cube
`□₀ = p + [−3 M L^{j_p}, 3 M L^{j_p})^ι` of the first modification, `r = 4 M L^{j_p}` for the
second). -/
noncomputable def coverSurvivors (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))) (j : ℕ)
    (c p : ι → ZMod (towerSize L N k)) (r : ℕ) : Finset (ℕ × (ι → ZMod (towerSize L N k))) :=
  ((range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter fun β ↦
    β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (p - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r))

/-- **A deleted cube has its bump in the plateau of the inserted bump or of the root cutoff**
(second branch of CMP 99b p. 411, `balaban1985-2/sections/C. Generalized Random Walk
Expansions.md:91`; rs61 §3.2; the corrected construction, NOT a source statement). For
`13 |ι| M L < ϱ`, `0 < M`, `M ∣ N`, `j + 1 ≤ k`, `K ≤ 4`, a root `c ∈ 𝒟_j`, a parent
`p ∈ 𝒟_{j+1}` whose cube has a site within `ℓ¹` distance `2 |ι| M L^j` of `c`, and a cube
`c' ∈ 𝒟_{j'}`, `j' ≤ k`, that is the root or meets `p + [−K m_p, K m_p)^ι` (`m_p = M L^{j+1}`):
at every site `x` of the torus where neither the inserted raw bump
`∏_μ θ_{(K+3/4)m_p, (K+1)m_p}(|x_μ − p_μ|)` nor the root cutoff `∏_μ θ_{3m/4, 7m/8}(|x_μ − c_μ|)`
(`m = M L^j`) is `1`, the bump of `c'` vanishes. A cube of level `j' ≥ j + 2` never meets that
box (the separation, from the root's big block); one of level `j' ≤ j + 1` divides the parent's
grid. -/
theorem IsDomainSequence.coverBump_eq_zero_of_deleted_of_torusNatDist_le
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hMN : M ∣ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k)
    {c p : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hcp : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ 2 * Fintype.card ι * (M * L ^ j))
    {j' : ℕ} {c' : ι → ZMod (towerSize L N k)} (hj' : j' ≤ k)
    (hc' : c' ∈ coverCentres L N k M Ω j')
    (hdel : (j', c') = (j, c) ∨ ¬ Disjoint
      (torusBox (c' - fun _ ↦ ((M * L ^ j' : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ j')))
      (torusBox (p - fun _ ↦ ((K * (M * L ^ (j + 1)) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ (j + 1))))))
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x ≠ 1)
    (hχ : torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x ≠
      1) :
    coverBump (M * L ^ j') c' x = 0 := by
  by_contra hb
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hmp : 0 < M * L ^ (j + 1) := Nat.mul_pos hM (pow_pos hL _)
  have hmR : (0 : ℝ) < ((M * L ^ j : ℕ) : ℝ) := by exact_mod_cast hm
  have hmpR : (0 : ℝ) < ((M * L ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hmp
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc
  have hz : c + ε ∈ torusBox (c + ε) (M * L ^ j) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hz0 := (mem_filter.1 (hsub hz)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hz0
  have hzΩ : c + ε ∉ Ω (j + 1) := fun h ↦ by
    have := (hΩ.mem_iff_le_layer hjk hz0.1).1 h
    omega
  have hzc : Multiscale.torusNatDist (c + ε) c ≤ Fintype.card ι * (M * L ^ j) := by
    rw [Multiscale.torusNatDist]
    refine (sum_le_sum fun μ _ ↦ (circleDist_sub_le_of_mem_torusBox
      (torusBox_add_subset_torusBox_sub hε hz) μ).1).trans_eq ?_
    simp
  obtain ⟨xp, hxp, hcxp⟩ := hcp
  have hϱ' : 2 * (Fintype.card ι : ℝ) * M * L ≤ ϱ := by
    have : (0 : ℝ) ≤ Fintype.card ι * M * L := by positivity
    linarith
  rcases hdel with heq | hmeet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hχ (torusRadialBump_eq_one_of_coverBump_ne_zero hm (by linarith) (by linarith) hb)
  have hlev : j' ≤ j + 1 := by
    by_contra hlt
    obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.1 hmeet
    rw [mem_inter] at hy
    have h1 := hΩ.lt_torusNatDist_add_of_mem_coverCentres hM hϱ' (i := j) (by omega)
      (by omega) hc' hy.1 hzΩ
    have hxy : Multiscale.torusNatDist xp y ≤
        Fintype.card ι * (M * L ^ (j + 1) + K * (M * L ^ (j + 1))) := by
      rw [Multiscale.torusNatDist]
      refine (sum_le_sum fun μ _ ↦ (circleDist_sub_le (xp μ) (p μ) (y μ)).trans
        (add_le_add (circleDist_sub_le_of_mem_torusBox hxp μ).1
          (circleDist_sub_le_of_mem_torusBox hy.2 μ).2)).trans_eq ?_
      simp
    have hd := (Multiscale.torusNatDist_triangle (c + ε) c y).trans
      (add_le_add hzc ((Multiscale.torusNatDist_triangle c xp y).trans
        (add_le_add hcxp hxy)))
    have hpow1 : M * L ^ (j + 1) = M * L ^ j * L := by ring
    have hpow2 : M * L ^ (j + 2) = M * L ^ j * L * L := by ring
    have hL2 : 3 + L + K * L + 2 * L * L ≤ 13 * L * L := by nlinarith
    have key : Multiscale.torusNatDist (c + ε) y + 2 * Fintype.card ι * (M * L ^ (j + 2)) ≤
        13 * Fintype.card ι * M * L * L ^ (j + 1) := by
      calc _ ≤ Fintype.card ι * (M * L ^ j) + (2 * Fintype.card ι * (M * L ^ j) +
            Fintype.card ι * (M * L ^ (j + 1) + K * (M * L ^ (j + 1)))) +
            2 * Fintype.card ι * (M * L ^ (j + 2)) := Nat.add_le_add_right hd _
        _ = Fintype.card ι * (M * L ^ j) * (3 + L + K * L + 2 * L * L) := by
            rw [hpow1, hpow2]
            ring
        _ ≤ Fintype.card ι * (M * L ^ j) * (13 * L * L) := Nat.mul_le_mul_left _ hL2
        _ = 13 * Fintype.card ι * M * L * L ^ (j + 1) := by ring
    have h2 : ((Multiscale.torusNatDist (c + ε) y +
        2 * Fintype.card ι * (M * L ^ (j + 2)) : ℕ) : ℝ) ≤
        ((13 * Fintype.card ι * M * L * L ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast key
    have h3 := mul_lt_mul_of_pos_right hϱ (pow_pos (by exact_mod_cast hL : (0 : ℝ) < L)
      (j + 1))
    push_cast at h1 h2 h3
    linarith
  refine hbp (torusRadialBump_eq_one_of_coverBump_ne_zero_of_not_disjoint hM hMN hlev hjk
    (mem_coverCentres.1 hc').1 (mem_coverCentres.1 hp).1 hmeet ?_ ?_ hb)
  · nlinarith
  · nlinarith

/-- **Off both plateaus the surviving bumps carry the whole weight** (second branch of CMP 99b
p. 411; the corrected construction, NOT a source statement). Under the hypotheses of
`IsDomainSequence.coverBump_eq_zero_of_deleted_of_torusNatDist_le`, at every site `x` of the
torus where neither the inserted raw bump nor the root cutoff is `1`, the bumps of
`coverSurvivors … c p (K m_p)` square-sum to `W(x)` (`coverWeight`). -/
theorem sum_coverSurvivors_eq_coverWeight_of_torusNatDist_le (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k) {c p : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hcp : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ 2 * Fintype.card ι * (M * L ^ j))
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x ≠ 1)
    (hχ : torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x ≠
      1) :
    ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
      coverBump (M * L ^ β.1) β.2 x ^ 2 = coverWeight L N k M Ω x := by
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (ℕ × (ι → ZMod (towerSize L N k))),
      T = (range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 := ⟨_, rfl⟩
  have hdel : ∀ β ∈ T.filter fun β ↦ ¬ (β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (p - fun _ ↦ ((K * (M * L ^ (j + 1)) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ (j + 1)))))), coverBump (M * L ^ β.1) β.2 x ^ 2 = 0 := by
    rintro ⟨j', c'⟩ hβ
    simp only [hTdef, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨⟨hj', hc'⟩, hns⟩ := hβ
    rw [not_and_or, not_not] at hns
    rw [hΩ.coverBump_eq_zero_of_deleted_of_torusNatDist_le hM hMN hϱ hK hjk hc hp hcp
      (by omega) hc' hns hbp hχ, zero_pow two_ne_zero]
  have hT : coverWeight L N k M Ω x = ∑ β ∈ T, coverBump (M * L ^ β.1) β.2 x ^ 2 := by
    rw [coverWeight]
    exact (sum_finset_product T (range (k + 1)) (coverCentres L N k M Ω)
      (f := fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2) fun β ↦ by
        simp [hTdef, mem_filter, mem_product]).symm
  have hsplit := sum_filter_add_sum_filter_not T (fun β ↦ β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (p - fun _ ↦ ((K * (M * L ^ (j + 1)) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ (j + 1))))))
    (fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2)
  rw [sum_eq_zero hdel, add_zero] at hsplit
  rw [hT, ← hsplit, hTdef]
  rfl

/-- **Reduction of the cover condition of rs62 (3.8) to a parent-distance bound** (second branch
of CMP 99b p. 411: the parent `p` is a cube of `𝒟_{j+1}`). For a domain sequence with
`13 |ι| M L < ϱ` (the separation of rs60 §7.2), `0 < M`, `M ∣ N`, `2M ≤ N`, a root `c ∈ 𝒟_j`,
`j + 1 ≤ k`, a parent `p ∈ 𝒟_{j+1}` whose cube has a site within `ℓ¹` distance `2 |ι| M L^j` of
`c`, and a deletion radius `K M L^{j+1}`, `K ≤ 4`: at every site `x ∈ Ω₀` the surviving bumps have
square sum at least `1`, or the inserted raw bump `∏_μ θ_{(K+3/4)m_p, (K+1)m_p}(|x_μ − p_μ|)`
(`m_p = M L^{j+1}`, rs61 (3.4)) is `1`, or the root cutoff `∏_μ θ_{3m/4, 7m/8}(|x_μ − c_μ|)`
(`m = M L^j`, rs62 §3.5) is `1`. Proof: `W(x) ≥ 1` (`one_le_coverWeight`); a deleted bump nonzero
at `x` is the root's (then the root cutoff is `1`) or has level at most `j + 1` (the scale fact,
`lt_torusNatDist_add_of_mem_coverCentres` from the root's big block, outside `Ω (j + 1)`), and then
lies in the plateau of the inserted bump (`…_of_not_disjoint`). -/
theorem one_le_sum_coverSurvivors_or_of_torusNatDist_le (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k) {c p : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hcp : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ 2 * Fintype.card ι * (M * L ^ j))
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 ∨
      torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x = 1 ∨
      torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x = 1 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hS, hbp, hχ⟩ := hcon
  rw [sum_coverSurvivors_eq_coverWeight_of_torusNatDist_le hΩ hM hMN hϱ hK hjk hc hp hcp hbp
    hχ] at hS
  exact hS (one_le_coverWeight hΩ hM hMN hN hx)

/-- **The parent selected by CMP 99b p. 411 is near the root** (second branch,
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`): if the root's enlarged cube
`c + [−2m, 2m)^ι`, `m = M L^j`, meets a cube of `𝒟_{j+1}`, a site `y` of the cube of `p` closest
to `c` among the sites of the cubes of `𝒟_{j+1}` (`ℓ¹` distance) is within `ℓ¹` distance
`2 |ι| m` of `c`. -/
theorem exists_mem_torusBox_torusNatDist_le_of_closest {j : ℕ}
    {c p : ι → ZMod (towerSize L N k)}
    (hq : ∃ q ∈ coverCentres L N k M Ω (j + 1),
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)) ∩
        torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1)))).Nonempty)
    (hclose : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
        ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y') :
    ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))),
      Multiscale.torusNatDist c y ≤ 2 * Fintype.card ι * (M * L ^ j) := by
  obtain ⟨q, hq, y', hy'⟩ := hq
  obtain ⟨y, hy, h⟩ := hclose
  refine ⟨y, hy, (h q hq y' (mem_inter.1 hy').2).trans ?_⟩
  have h1 := (mem_inter.1 hy').1
  rw [show 4 * (M * L ^ j) = 2 * (2 * (M * L ^ j)) by ring] at h1
  rw [Multiscale.torusNatDist]
  refine (sum_le_sum fun μ _ ↦ (circleDist_sub_le_of_mem_torusBox h1 μ).2).trans_eq ?_
  simp only [sum_const, card_univ, smul_eq_mul]
  ring

/-- **The cover condition of rs62 (3.8) at the parent selected by CMP 99b p. 411** (second case,
after (3.96); `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`): the root's
enlarged cube `c + [−2m, 2m)^ι`, `m = M L^j`, meets a cube of `𝒟_{j+1}`, and `p ∈ 𝒟_{j+1}` is a
cube closest to `c` in the `ℓ¹` set distance (CMP 96 p. 223,
`1103941783/sections/full-text.md:28–35`: `|x − y|` is the `ℓ¹` distance). Corrected
construction (rs61 (3.4), rs62 §3.5), not a source statement. Then, for `13 |ι| M L < ϱ`,
`0 < M`, `M ∣ N`, `2M ≤ N`, `j + 1 ≤ k` and deletion radius `K M L^{j+1}`, `K ≤ 4` (`K = 2`:
the inserted cube `□₀ = p + [−3 m_p, 3 m_p)^ι`; `K = 4`: the second modification), at every
`x ∈ Ω₀` the surviving bumps square-sum to at least `1`, or the inserted raw bump (rs61 (3.4)) is
`1`, or the root cutoff (rs62 §3.5) is `1`. -/
theorem one_le_sum_coverSurvivors_or (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k) {c p : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j)
    (hq : ∃ q ∈ coverCentres L N k M Ω (j + 1),
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)) ∩
        torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1)))).Nonempty)
    (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hclose : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
        ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y')
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 ∨
      torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x = 1 ∨
      torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x = 1 := by
  exact one_le_sum_coverSurvivors_or_of_torusNatDist_le hΩ hM hMN hN hϱ hK hjk hc hp
    (exists_mem_torusBox_torusNatDist_le_of_closest hq hclose) hx

/-- **The repaired square sum of rs62 (3.7) is at least `1/2`** at the parent selected by
CMP 99b p. 411 (second case; `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`),
the corrected construction, not a source statement: with the surviving bumps `b_β`, the inserted
raw bump `b_p`
and the root cutoff `χ` of `one_le_sum_coverSurvivors_or`, the repaired bumps
`b̂₀ = 1 − (1 − b_p)(1 − χ)`, `b̂_β = (1 − χ) b_β` satisfy `1/2 ≤ Ŵ ≤ 1 + ∑ b_β²` at every
`x ∈ Ω₀` (rs62 (3.8); `one_half_le_sq_add_sum_sq_of_cover`). -/
theorem one_half_le_repairedWeight (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k) {c p : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j)
    (hq : ∃ q ∈ coverCentres L N k M Ω (j + 1),
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)) ∩
        torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1)))).Nonempty)
    (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hclose : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
        ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y')
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 / 2 ≤ (1 - (1 - torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x) *
        (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x)) ^ 2 +
      ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        ((1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x) * coverBump (M * L ^ β.1) β.2 x) ^ 2 ∧
    (1 - (1 - torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x) *
        (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x)) ^ 2 +
      ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        ((1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x) * coverBump (M * L ^ β.1) β.2 x) ^ 2 ≤
      1 + ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 := by
  have hcov := one_le_sum_coverSurvivors_or hΩ hM hMN hN hϱ hK hjk hc hq hp hclose hx
  exact one_half_le_sq_add_sum_sq_of_cover _ (torusRadialBump_mem_Icc _ _ _ _)
    (torusRadialBump_mem_Icc _ _ _ _) hcov

/-- **Off the inserted cube and the root cutoff the repaired cutoffs are those of `𝒟`** (second
branch of CMP 99b p. 411; the corrected construction, NOT a source statement; the source's
sentence "The partition `𝒟′` coincides with `𝒟` outside `□₀`",
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`). At the parent selected as
in `one_le_sum_coverSurvivors_or`, at every site `x` of the torus where the inserted raw bump
`b_p` and the root cutoff `χ` both vanish, the repaired square sum
`Ŵ = (1 − (1 − b_p)(1 − χ))² + ∑_S ((1 − χ) b_β)²` of rs62 (3.7) (`one_half_le_repairedWeight`)
is `W`, so the repaired cutoff `(1 − χ) b_{c'} / √Ŵ` of every cube `c' ∈ 𝒟_{j'}` is
`coverCutoff`. -/
theorem one_sub_mul_div_sqrt_eq_coverCutoff (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hjk : j + 1 ≤ k) {c p : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j)
    (hq : ∃ q ∈ coverCentres L N k M Ω (j + 1),
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)) ∩
        torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1)))).Nonempty)
    (hp : p ∈ coverCentres L N k M Ω (j + 1))
    (hclose : ∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
        ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y')
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x = 0)
    (hχ : torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x =
      0) (j' : ℕ) (c' : ι → ZMod (towerSize L N k)) :
    (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x) *
        coverBump (M * L ^ j') c' x /
      √((1 - (1 - torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x) *
        (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x)) ^ 2 +
      ∑ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
        ((1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x) * coverBump (M * L ^ β.1) β.2 x) ^ 2) =
      coverCutoff L N k M Ω j' c' x := by
  have hW := sum_coverSurvivors_eq_coverWeight_of_torusNatDist_le hΩ hM hMN hϱ hK hjk hc hp
    (exists_mem_torusBox_torusNatDist_le_of_closest hq hclose) (by rw [hbp]; norm_num)
    (by rw [hχ]; norm_num)
  rw [hbp, hχ]
  simp only [sub_zero, mul_one, one_mul, sub_self]
  rw [zero_pow two_ne_zero, zero_add, hW, coverCutoff]

/-- **A deleted cube not of `𝒟_{j+1}` has its bump in the plateau of the inserted bump** (both
modifications at the root: CMP 99b p. 411 and after (3.105),
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91, 187`; rs61 §3.2). For
`13 |ι| M L < ϱ`, `0 < M`, `M ∣ N`, `j ≤ k`, `K ≤ 4`, a root `c ∈ 𝒟_j` and a cube `c' ∈ 𝒟_{j'}`,
`j' ≤ k`, `j' ≠ j + 1`, that is the root or meets `c + [−Km, Km)^ι` (`m = M L^j`): at every site
`x` of the torus where the inserted raw bump `∏_μ θ_{(K+3/4)m, (K+1)m}(|x_μ − c_μ|)` is not `1`,
the bump of `c'` vanishes. A cube of level `j' ≥ j + 2` never meets that box (the separation, from
the root's big block); one of level `j' ≤ j` divides the root's grid. -/
theorem IsDomainSequence.coverBump_eq_zero_of_deleted (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ) {j K : ℕ} (hK : K ≤ 4)
    (hj : j ≤ k) {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j) {j' : ℕ}
    {c' : ι → ZMod (towerSize L N k)} (hj' : j' ≤ k) (hc' : c' ∈ coverCentres L N k M Ω j')
    (hj1 : j' ≠ j + 1)
    (hdel : (j', c') = (j, c) ∨ ¬ Disjoint
      (torusBox (c' - fun _ ↦ ((M * L ^ j' : ℕ) : ZMod (towerSize L N k))) (2 * (M * L ^ j')))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ)) ((K + 1) * ((M * L ^ j : ℕ) : ℝ))
      c x ≠ 1) :
    coverBump (M * L ^ j') c' x = 0 := by
  by_contra hb
  have hL := NeZero.pos L
  have hm : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL _)
  have hmR : (0 : ℝ) < ((M * L ^ j : ℕ) : ℝ) := by exact_mod_cast hm
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc
  have hz : c + ε ∈ torusBox (c + ε) (M * L ^ j) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hz0 := (mem_filter.1 (hsub hz)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hz0
  have hzc : Multiscale.torusNatDist (c + ε) c ≤ Fintype.card ι * (M * L ^ j) := by
    rw [Multiscale.torusNatDist]
    refine (sum_le_sum fun μ _ ↦ (circleDist_sub_le_of_mem_torusBox
      (torusBox_add_subset_torusBox_sub hε hz) μ).1).trans_eq ?_
    simp
  have hϱ' : 2 * (Fintype.card ι : ℝ) * M * L ≤ ϱ := by
    have : (0 : ℝ) ≤ Fintype.card ι * M * L := by positivity
    linarith
  rcases hdel with heq | hmeet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hbp (torusRadialBump_eq_one_of_coverBump_ne_zero hm
      (mul_le_mul_of_nonneg_right (by linarith) hmR.le)
      (mul_lt_mul_of_pos_right (by linarith) hmR) hb)
  · have hlev : j' ≤ j := by
      by_contra hlt
      obtain ⟨y, hy⟩ := not_disjoint_iff_nonempty_inter.1 hmeet
      rw [mem_inter] at hy
      have h2 : j + 2 ≤ j' := by omega
      have hzΩ : c + ε ∉ Ω (j + 1) := fun h ↦ by
        have := (hΩ.mem_iff_le_layer (by omega) hz0.1).1 h
        omega
      have h1 := hΩ.lt_torusNatDist_add_of_mem_coverCentres hM hϱ' (i := j) h2
        (by omega) hc' hy.1 hzΩ
      have hcy : Multiscale.torusNatDist c y ≤ Fintype.card ι * (K * (M * L ^ j)) := by
        rw [Multiscale.torusNatDist]
        refine (sum_le_sum fun μ _ ↦ (circleDist_sub_le_of_mem_torusBox hy.2 μ).2).trans_eq ?_
        simp
      have hd := (Multiscale.torusNatDist_triangle (c + ε) c y).trans (add_le_add hzc hcy)
      have hpow2 : M * L ^ (j + 2) = M * L ^ j * L * L := by ring
      have hL2 : 1 + K + 2 * L * L ≤ 13 * L * L := by nlinarith
      have key : Multiscale.torusNatDist (c + ε) y + 2 * Fintype.card ι * (M * L ^ (j + 2)) ≤
          13 * Fintype.card ι * M * L * L ^ (j + 1) := by
        calc _ ≤ Fintype.card ι * (M * L ^ j) + Fintype.card ι * (K * (M * L ^ j)) +
              2 * Fintype.card ι * (M * L ^ (j + 2)) := Nat.add_le_add_right hd _
          _ = Fintype.card ι * (M * L ^ j) * (1 + K + 2 * L * L) := by
              rw [hpow2]
              ring
          _ ≤ Fintype.card ι * (M * L ^ j) * (13 * L * L) := Nat.mul_le_mul_left _ hL2
          _ = 13 * Fintype.card ι * M * L * L ^ (j + 1) := by ring
      have h2' : ((Multiscale.torusNatDist (c + ε) y +
          2 * Fintype.card ι * (M * L ^ (j + 2)) : ℕ) : ℝ) ≤
          ((13 * Fintype.card ι * M * L * L ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast key
      have h3 := mul_lt_mul_of_pos_right hϱ (pow_pos (by exact_mod_cast hL : (0 : ℝ) < L)
        (j + 1))
      push_cast at h1 h2' h3
      linarith
    exact hbp (torusRadialBump_eq_one_of_coverBump_ne_zero_of_not_disjoint (K := K) hM hMN
      hlev hj (mem_coverCentres.1 hc').1 (mem_coverCentres.1 hc).1 hmeet
      (mul_le_mul_of_nonneg_right (by linarith) hmR.le)
      (mul_lt_mul_of_pos_right (by linarith) hmR) hb)

/-- **Off the plateau of the inserted bump the corrected family carries the whole weight**
(corrected construction, NOT a source statement; both modifications at the root). Under the
hypotheses of `IsDomainSequence.coverBump_eq_zero_of_deleted`, at every site `x` of the torus
where the inserted raw bump is not `1`, the bumps of the surviving cubes
(`coverSurvivors … c c (Km)`) and of the restored deleted cubes of `𝒟_{j+1}` square-sum to
`W(x)` (`coverWeight`). -/
theorem sum_coverSurvivors_add_sum_eq_coverWeight (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ) {j K : ℕ} (hK : K ≤ 4)
    (hj : j ≤ k) {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ)) ((K + 1) * ((M * L ^ j : ℕ) : ℝ))
      c x ≠ 1) :
    ∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
        coverBump (M * L ^ β.1) β.2 x ^ 2 +
      ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
          β.1 = j + 1 ∧ ¬ Disjoint
            (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
              (2 * (M * L ^ β.1)))
            (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
              (2 * (K * (M * L ^ j))))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 = coverWeight L N k M Ω x := by
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (ℕ × (ι → ZMod (towerSize L N k))),
      T = (range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 := ⟨_, rfl⟩
  have hdel : ∀ β ∈ (T.filter fun β ↦ ¬ (β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))).filter fun β ↦ ¬ β.1 = j + 1,
      coverBump (M * L ^ β.1) β.2 x ^ 2 = 0 := by
    rintro ⟨j', c'⟩ hβ
    simp only [hTdef, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨⟨⟨hj', hc'⟩, hns⟩, hj1⟩ := hβ
    rw [not_and_or, not_not] at hns
    rw [hΩ.coverBump_eq_zero_of_deleted hM hMN hϱ hK hj hc (by omega) hc' hj1 hns hbp,
      zero_pow two_ne_zero]
  have hT : coverWeight L N k M Ω x = ∑ β ∈ T, coverBump (M * L ^ β.1) β.2 x ^ 2 := by
    rw [coverWeight]
    exact (sum_finset_product T (range (k + 1)) (coverCentres L N k M Ω)
      (f := fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2) fun β ↦ by
        simp [hTdef, mem_filter, mem_product]).symm
  have hsplit := sum_filter_add_sum_filter_not T (fun β ↦ β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))
    (fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2)
  have hsplit2 := sum_filter_add_sum_filter_not (T.filter fun β ↦ ¬ (β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j))))))
    (fun β ↦ β.1 = j + 1) (fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2)
  rw [sum_eq_zero hdel, add_zero] at hsplit2
  have hR : ((T.filter fun β ↦ ¬ (β ≠ (j, c) ∧ Disjoint
      (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ β.1)))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))).filter fun β ↦ β.1 = j + 1) =
      (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
        β.1 = j + 1 ∧ ¬ Disjoint
          (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ β.1)))
          (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
            (2 * (K * (M * L ^ j))))) := by
    ext ⟨j', c'⟩
    simp only [hTdef, mem_filter, mem_product, mem_range, mem_univ, and_true]
    constructor
    · rintro ⟨⟨⟨hj', hc'⟩, hns⟩, rfl⟩
      exact ⟨hj', hc', rfl, fun hD ↦ hns ⟨fun h ↦ by simp at h, hD⟩⟩
    · rintro ⟨hj', hc', rfl, hnD⟩
      exact ⟨⟨⟨hj', hc'⟩, fun h ↦ hnD h.2⟩, rfl⟩
  rw [hR] at hsplit2
  have hS' : ∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
      coverBump (M * L ^ β.1) β.2 x ^ 2 = ∑ β ∈ T.filter fun β ↦ β ≠ (j, c) ∧ Disjoint
        (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ β.1)))
        (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
          (2 * (K * (M * L ^ j)))), coverBump (M * L ^ β.1) β.2 x ^ 2 := by
    rw [hTdef]
    rfl
  rw [hT, hS', hsplit2]
  exact hsplit

/-- **The cover condition at the root with the deleted next-level cubes restored** (the corrected
construction for both modifications of CMP 99b with parent the root: p. 411 and after (3.105),
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91, 187`), NOT a source
statement. For `13 |ι| M L < ϱ`, `0 < M`, `M ∣ N`, `2M ≤ N`, `j ≤ k`, `K ≤ 4` and a root
`c ∈ 𝒟_j`, delete the root and the cubes meeting `c + [−K m, K m)^ι` (`m = M L^j`) as the
source does, then restore the deleted cubes of `𝒟_{j+1}`. At every `x ∈ Ω₀` the bumps of the
surviving and the restored cubes square-sum to at least `1`, or the inserted raw bump
`∏_μ θ_{(K+3/4)m, (K+1)m}(|x_μ − c_μ|)` (rs61 (3.4)) is `1`. No first-case hypothesis is used.
In the first case nothing is restored at `K = 2` (`one_le_sum_coverSurvivors_or_of_disjoint`). At
`K = 4` (second modification, deleting the cubes meeting `□̃³`) restoring is necessary
(`not_forall_one_le_sum_coverSurvivors_or_of_disjoint`). -/
theorem one_le_sum_coverSurvivors_add_sum_or (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hj : j ≤ k) {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ ∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
        coverBump (M * L ^ β.1) β.2 x ^ 2 +
      ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
          β.1 = j + 1 ∧ ¬ Disjoint
            (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
              (2 * (M * L ^ β.1)))
            (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
              (2 * (K * (M * L ^ j))))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 ∨
      torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ)) ((K + 1) * ((M * L ^ j : ℕ) : ℝ))
        c x = 1 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hS, hbp⟩ := hcon
  rw [sum_coverSurvivors_add_sum_eq_coverWeight hΩ hM hMN hϱ hK hj hc hbp] at hS
  exact hS (one_le_coverWeight hΩ hM hMN hN hx)

/-- **The corrected square sum is at least `1` on `Ω₀`** (corrected construction, NOT a source
statement). With the inserted raw bump `b_p` and the families of
`one_le_sum_coverSurvivors_add_sum_or`, `1 ≤ b_p(x)² + (∑_S b² + ∑_R b²)` at every `x ∈ Ω₀`, so the
normalised corrected cutoffs `b / √Ŵ'` are defined there. -/
theorem one_le_sq_add_sum_coverSurvivors_add_sum (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) {j K : ℕ} (hK : K ≤ 4) (hj : j ≤ k)
    {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x ^ 2 +
      (∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
          coverBump (M * L ^ β.1) β.2 x ^ 2 +
        ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
            β.1 = j + 1 ∧ ¬ Disjoint
              (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
                (2 * (M * L ^ β.1)))
              (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
                (2 * (K * (M * L ^ j))))),
          coverBump (M * L ^ β.1) β.2 x ^ 2) := by
  rcases one_le_sum_coverSurvivors_add_sum_or hΩ hM hMN hN hϱ hK hj hc hx with h | h
  · exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  · rw [h, one_pow]
    exact le_add_of_nonneg_right (add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Off the inserted cube the normalised corrected cutoffs are those of `𝒟`** (corrected
construction, NOT a source statement; CMP 99b p. 411, "The partition `𝒟′` coincides with `𝒟`
outside `□₀`", `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`). Where the
inserted raw bump vanishes (e.g. at circle distance at least `(K+1)m` from `c` in some coordinate,
`torusRadialBump_eq_zero`) the corrected square sum `Ŵ' = b_p² + (∑_S b² + ∑_R b²)` is `W`,
so the normalised cutoff `b_{c'} / √Ŵ'` of every cube `c' ∈ 𝒟_{j'}` is `coverCutoff`. This holds
at every site of the torus. -/
theorem div_sqrt_eq_coverCutoff_of_torusRadialBump_eq_zero (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) {j K : ℕ} (hK : K ≤ 4) (hj : j ≤ k)
    {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    {x : ι → ZMod (towerSize L N k)}
    (hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x = 0)
    (j' : ℕ) (c' : ι → ZMod (towerSize L N k)) :
    coverBump (M * L ^ j') c' x /
        √(torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x ^ 2 +
      (∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
          coverBump (M * L ^ β.1) β.2 x ^ 2 +
        ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
            β.1 = j + 1 ∧ ¬ Disjoint
              (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
                (2 * (M * L ^ β.1)))
              (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
                (2 * (K * (M * L ^ j))))),
          coverBump (M * L ^ β.1) β.2 x ^ 2)) =
      coverCutoff L N k M Ω j' c' x := by
  rw [sum_coverSurvivors_add_sum_eq_coverWeight hΩ hM hMN hϱ hK hj hc (by rw [hbp]; norm_num),
    hbp, coverCutoff]
  norm_num

/-- **Reduction of the cover condition at the root to a disjointness of the next level** (CMP 99b
p. 411 and after (3.105), `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91,
187`; the source's deletion, nothing restored). For `13 |ι| M L < ϱ`, `0 < M`, `M ∣ N`, `2M ≤ N`,
`j ≤ k`, `K ≤ 4`, a root `c ∈ 𝒟_j` such that (if `j < k`) no cube of `𝒟_{j+1}` meets
`c + [−K m, K m)^ι`: at every `x ∈ Ω₀` the bumps of `coverSurvivors … c c (K m)` square-sum to at
least `1`, or the inserted raw bump is `1`. At `K = 2` the hypothesis is the source's first case
(`one_le_sum_coverSurvivors_or_of_disjoint`). At `K = 4` it is stronger than the first case: NOT
the source statement, which is false there
(`not_forall_one_le_sum_coverSurvivors_or_of_disjoint`). -/
theorem one_le_sum_coverSurvivors_or_of_forall_disjoint (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j K : ℕ} (hK : K ≤ 4) (hj : j ≤ k) {c : ι → ZMod (towerSize L N k)}
    (hc : c ∈ coverCentres L N k M Ω j)
    (hq : j + 1 ≤ k → ∀ q ∈ coverCentres L N k M Ω (j + 1), Disjoint
      (torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1))))
      (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (K * (M * L ^ j)))))
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ ∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
        coverBump (M * L ^ β.1) β.2 x ^ 2 ∨
      torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ)) ((K + 1) * ((M * L ^ j : ℕ) : ℝ))
        c x = 1 := by
  rcases one_le_sum_coverSurvivors_add_sum_or hΩ hM hMN hN hϱ hK hj hc hx with h | h
  · refine Or.inl (h.trans_eq (add_eq_left.2 (sum_eq_zero fun β hβ ↦ ?_)))
    obtain ⟨j', c'⟩ := β
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨hj', hc', rfl, hnD⟩ := hβ
    exact absurd (hq (by omega) c' hc') hnD
  · exact Or.inr h

/-- **The cover condition in the first case of CMP 99b p. 411**
(`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`). The root's enlarged cube
`c + [−2m, 2m)^ι`, `m = M L^j`, meets no cube of `𝒟_{j+1}` (vacuous at `j = k`); the parent is
the root itself and `□₀ = c + [−3m, 3m)^ι`. This is the corrected construction of rs61 (3.4),
not a source statement. For `13 |ι| M L < ϱ`, `0 < M`, `M ∣ N`, `2M ≤ N`, `j ≤ k`, delete the
root and the cubes meeting `c + [−2m, 2m)^ι`. At every `x ∈ Ω₀` the surviving bumps square-sum to
at least `1` or the inserted raw bump `∏_μ θ_{11m/4, 3m}(|x_μ − c_μ|)` (rs61 (3.4)) is `1`
(`one_le_sum_coverSurvivors_or_of_forall_disjoint` at `K = 2`). -/
theorem one_le_sum_coverSurvivors_or_of_disjoint (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod (towerSize L N k)} (hc : c ∈ coverCentres L N k M Ω j)
    (hq : j + 1 ≤ k → ∀ q ∈ coverCentres L N k M Ω (j + 1), Disjoint
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)))
      (torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1)))))
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    1 ≤ ∑ β ∈ coverSurvivors L N k M Ω j c c (2 * (M * L ^ j)),
        coverBump (M * L ^ β.1) β.2 x ^ 2 ∨
      torusRadialBump (11 / 4 * ((M * L ^ j : ℕ) : ℝ)) (3 * ((M * L ^ j : ℕ) : ℝ)) c x = 1 := by
  have h := one_le_sum_coverSurvivors_or_of_forall_disjoint hΩ hM hMN hN hϱ (K := 2)
    (by norm_num) hj hc (fun hjk q hq' ↦ by
      have h := hq hjk q hq'
      rw [show 4 * (M * L ^ j) = 2 * (2 * (M * L ^ j)) by ring] at h
      exact h.symm) hx
  have e1 : ((2 : ℕ) : ℝ) + 3 / 4 = 11 / 4 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rwa [e1, e2] at h

/-- **In the corrected first case no surviving or restored bump reaches the enlarged root**
(corrected construction, NOT a source statement). Let `0 < M`, `2 ≤ K`, and let the root's
enlarged cube `□̃ = c + [−2m, 2m)^ι`, `m = M L^j`, meet no cube of `𝒟_{j+1}` (the first case of
CMP 99b p. 411, `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`). At every
`x ∈ □̃` the bumps of the surviving cubes (`coverSurvivors … c c (K m)`, disjoint from
`c + [−Km, Km)^ι ⊇ □̃`) and of the restored cubes of `𝒟_{j+1}` vanish: every bump is supported
in its cube (`mem_torusBox_of_coverBump_ne_zero`). No domain-sequence hypothesis is used. -/
theorem sum_coverSurvivors_add_sum_eq_zero_of_mem_torusBox (hM : 0 < M) {j K : ℕ} (hK : 2 ≤ K)
    {c : ι → ZMod (towerSize L N k)}
    (hq : j + 1 ≤ k → ∀ q ∈ coverCentres L N k M Ω (j + 1), Disjoint
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)))
      (torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1)))))
    {x : ι → ZMod (towerSize L N k)}
    (hx : x ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (4 * (M * L ^ j))) :
    ∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
        coverBump (M * L ^ β.1) β.2 x ^ 2 +
      ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
          β.1 = j + 1 ∧ ¬ Disjoint
            (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
              (2 * (M * L ^ β.1)))
            (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
              (2 * (K * (M * L ^ j))))),
        coverBump (M * L ^ β.1) β.2 x ^ 2 = 0 := by
  have hL := NeZero.pos L
  have hxK : x ∈ torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (K * (M * L ^ j))) := by
    by_cases hn : 2 * (K * (M * L ^ j)) ≤ towerSize L N k
    · refine torusBox_sub_subset (r' := 2 * (M * L ^ j)) (Nat.mul_le_mul_right _ hK) hn c ?_
      rwa [show 2 * (2 * (M * L ^ j)) = 4 * (M * L ^ j) by ring]
    · rw [mem_torusBox_iff_val]
      intro μ
      exact (ZMod.val_lt _).trans_le (by omega)
  rw [sum_eq_zero fun β hβ ↦ ?_, sum_eq_zero fun β hβ ↦ ?_, add_zero]
  · obtain ⟨j', c'⟩ := β
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨hj', hc', rfl, -⟩ := hβ
    refine (pow_eq_zero_iff two_ne_zero).2 (by_contra fun hb ↦ ?_)
    exact Finset.disjoint_left.1 (hq (by omega) c' hc') hx
      (mem_torusBox_of_coverBump_ne_zero (Nat.mul_pos hM (pow_pos hL _)) hb)
  · obtain ⟨j', c'⟩ := β
    simp only [coverSurvivors, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    refine (pow_eq_zero_iff two_ne_zero).2 (by_contra fun hb ↦ ?_)
    exact Finset.disjoint_left.1 hβ.2.2
      (mem_torusBox_of_coverBump_ne_zero (Nat.mul_pos hM (pow_pos hL _)) hb) hxK

/-- **The inserted cutoff is `1` on the enlarged root in the corrected first case** (corrected
construction, NOT the source statement). CMP 99b (1985) p. 412 (scan-checked; transcription
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:93`) prints "by the
construction of the partition `𝒟′` we have `h′_{□₀} = 1` on `□̃`" for the source's `h′`, the
partition of unity of `𝒟′` built as in CMP 96 (2.36) (p. 411, `…md:91`), and (2.36) is false as
printed (`not_forall_coverWeight_eq_one`). In the second case the assertion is false (rs62 §2,
`not_forall_torusRadialBump_div_sqrt_eq_one_of_closest`). Here `h′_{□₀}` is the
corrected normalised inserted cutoff `b_p / √Ŵ′`, `b_p = ∏_μ θ_{(K+3/4)m, (K+1)m}(|x_μ − c_μ|)`,
`Ŵ′ = b_p² + (∑_S b² + ∑_R b²)` (`one_le_sq_add_sum_coverSurvivors_add_sum`), at the root's
first case, `2 ≤ K` (`K = 2`: the source's first modification; `K = 4`: the second, with the
deleted cubes of `𝒟_{j+1}` restored). At every `x ∈ □̃ = c + [−2m, 2m)^ι` it equals `1`. -/
theorem torusRadialBump_div_sqrt_eq_one_of_mem_torusBox (hM : 0 < M) {j K : ℕ} (hK : 2 ≤ K)
    {c : ι → ZMod (towerSize L N k)}
    (hq : j + 1 ≤ k → ∀ q ∈ coverCentres L N k M Ω (j + 1), Disjoint
      (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (4 * (M * L ^ j)))
      (torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
        (2 * (M * L ^ (j + 1)))))
    {x : ι → ZMod (towerSize L N k)}
    (hx : x ∈ torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (4 * (M * L ^ j))) :
    torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ)) ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x /
        √(torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x ^ 2 +
      (∑ β ∈ coverSurvivors L N k M Ω j c c (K * (M * L ^ j)),
          coverBump (M * L ^ β.1) β.2 x ^ 2 +
        ∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1 ∧
            β.1 = j + 1 ∧ ¬ Disjoint
              (torusBox (β.2 - fun _ ↦ ((M * L ^ β.1 : ℕ) : ZMod (towerSize L N k)))
                (2 * (M * L ^ β.1)))
              (torusBox (c - fun _ ↦ ((K * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
                (2 * (K * (M * L ^ j))))),
          coverBump (M * L ^ β.1) β.2 x ^ 2)) = 1 := by
  have hL := NeZero.pos L
  have hmR : (0 : ℝ) < ((M * L ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hM (pow_pos hL _)
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbp : torusRadialBump ((K + 3 / 4) * ((M * L ^ j : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ j : ℕ) : ℝ)) c x = 1 := by
    refine torusRadialBump_eq_one (mul_lt_mul_of_pos_right (by linarith) hmR) fun μ ↦ ?_
    rw [show 4 * (M * L ^ j) = 2 * (2 * (M * L ^ j)) by ring] at hx
    have h := (circleDist_sub_le_of_mem_torusBox hx μ).1
    have h' : (circleDist (x μ - c μ) : ℝ) ≤ 2 * ((M * L ^ j : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith
  rw [sum_coverSurvivors_add_sum_eq_zero_of_mem_torusBox hM hK hq hx, hbp]
  norm_num

/-- **The one-level domain sequence** `Ω₀ = (ℤ/n)^ι`, `Ω_j = ∅` for `j ≥ 1`, at every separation
(no site of `Ω_{j+1}` to separate). -/
theorem isDomainSequence_univ_empty :
    IsDomainSequence L N k M ϱ
      (fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L N k)))) where
  antitone j _ := by simp
  cubes j _ x y _ hx := by
    rcases j with _ | j
    · simp
    · simp at hx
  separated j _ x _ y hy := by simp at hy

/-- **The hypotheses of the first-case cover conditions are satisfiable**
(`one_le_sum_coverSurvivors_or_of_disjoint`, `one_le_sum_coverSurvivors_or_of_forall_disjoint` at
every `K`) for every `ι`, `L`, `N`, `k`, `ϱ` and `M ≥ 1`. On the domains
`isDomainSequence_univ_empty` the site `0` is the centre of a cube of `𝒟₀` (its big block
`[0, M)^ι` lies in `Λ₀`), `𝒟₁` is empty when `1 ≤ k`, so the first case holds, and `0 ∈ Ω₀`. -/
theorem not_forall_false_of_coverSurvivors_of_disjoint (hM : 0 < M) :
    ¬ ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N k)), IsDomainSequence L N k M ϱ Ω →
      ∀ c ∈ coverCentres L N k M Ω 0, (0 + 1 ≤ k → coverCentres L N k M Ω (0 + 1) = ∅) →
      ∀ x ∈ Ω 0, False := by
  intro H
  have hΩ : IsDomainSequence L N k M ϱ
      (fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L N k)))) :=
    isDomainSequence_univ_empty
  have hL := NeZero.pos L
  have hlay (x : ι → ZMod (towerSize L N k)) :
      Multiscale.layer k
        (fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L N k)))) x = 0 := by
    have h0 := Multiscale.layer_le k
      (fun j ↦ (if j = 0 then univ else ∅ : Finset (ι → ZMod (towerSize L N k)))) x
    rcases Nat.eq_zero_or_pos k with hk | hk
    · omega
    · by_contra hne
      have h1 := (hΩ.mem_iff_le_layer (j := 1) (by omega) (x := x) (by simp)).2 (by omega)
      simp at h1
  refine H _ hΩ 0 ?_ (fun hk ↦ ?_) 0 (by simp)
  · refine mem_coverCentres.2 ⟨fun μ ↦ by simp, 0, fun _ ↦ Or.inl rfl, fun y _ ↦ ?_⟩
    refine mem_filter.2 ⟨mem_univ y,
      (mem_levelSites_towerIndex_iff hΩ (Nat.sub_le k 0) y).2 ⟨by simp, ?_⟩⟩
    rw [hlay]
    omega
  · refine eq_empty_of_forall_notMem fun q hq ↦ ?_
    obtain ⟨-, ε, -, hsub⟩ := mem_coverCentres.1 hq
    have hb : q + ε ∈ torusBox (q + ε) (M * L ^ (0 + 1)) := by
      rw [mem_torusBox_iff_val]
      intro μ
      simpa using Nat.mul_pos hM (pow_pos hL (0 + 1))
    have h := (mem_levelSites_towerIndex_iff hΩ (Nat.sub_le k (0 + 1)) _).1
      (mem_filter.1 (hsub hb)).2
    rw [hlay] at h
    omega

end RepairCover

/-! ### CMP 96 (2.36) as printed is false -/

section ParentCounterexample

open Finset

variable {N M : ℕ} [NeZero N]

/-- **The rescaled bumps of `𝒟` square-sum to at least `2` at a shared vertex** (the defect of
CMP 96 (2.36)). For the domains `isDomainSequence_parentCounterexample` (`(ℤ/2N)⁴`, `L = 2`,
depth one, `Ω₀` the torus, `Ω₁ = A ∪ B`, `A = (2M)⁴ + [0, 2M)⁴`), the site `v = (2M)⁴` is the
centre of a cube of `𝒟₀` (its big block `[M, 2M)⁴` lies in `Λ₀`) and of a cube of `𝒟₁` (its big
block `A` lies in `Λ₁`); both bumps are `1` at `v`, so `W(v) ≥ 2`. -/
theorem two_le_coverWeight_parentCounterexample (hMN : M ∣ N) (hN : 4 * M ≤ N) :
    2 ≤ coverWeight 2 N 1 M (fun j ↦ if j = 0 then univ else if j = 1 then
      torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
        torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
          (2 * M) else ∅) (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) := by
  have hn : towerSize 2 N 1 = 2 * N := rfl
  have hN0 := NeZero.pos N
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)),
      Ω = fun j ↦ if j = 0 then univ
      else if j = 1 then torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
        torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
          (2 * M)
      else ∅ := ⟨_, rfl⟩
  rw [← hΩdef]
  have hΩ : IsDomainSequence 2 N 1 M 0 Ω :=
    hΩdef ▸ isDomainSequence_parentCounterexample hMN hN
  have hΩ0 : Ω 0 = univ := by rw [hΩdef]; simp
  have hΩ1 : Ω 1 = torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
      torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
        (2 * M) := by
    rw [hΩdef]; simp
  have hlay0 (x : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 1 x ∈ levelSites 2 N 1 Ω 1 ↔ x ∉ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hΩ le_rfl,
      hΩ.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ x), hΩ0]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ x, by omega⟩
  have hlay1 (x : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0 ↔ x ∈ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hΩ (Nat.zero_le 1),
      hΩ.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ x), hΩ0]
    have := Multiscale.layer_le 1 Ω x
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ x, by omega⟩
  have hval : (((2 * M : ℤ) : ZMod (towerSize 2 N 1)).val : ℤ) = 2 * M := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by rw [hn]; push_cast; omega)]
  have hdiv (P : ℕ) (hP : P ∣ 2 * M) (ν : Fin 4) :
      P ∣ ((fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ν).val :=
    Int.natCast_dvd_natCast.1 (by rw [hval]; exact_mod_cast hP)
  -- the cube of `𝒟₀` centred at `v`: its big block `[M, 2M)⁴` lies in `Λ₀`
  have hc0 : (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ∈ coverCentres 2 N 1 M Ω 0 := by
    refine mem_coverCentres.2 ⟨hdiv _ ⟨2, by ring⟩, fun _ ↦ -((M * 2 ^ 0 : ℕ) :
      ZMod (towerSize 2 N 1)), fun _ ↦ Or.inr rfl, fun x hx ↦ ?_⟩
    refine mem_filter.2 ⟨mem_univ x, (hlay0 x).2 fun hxΩ ↦ ?_⟩
    obtain ⟨t, ht, hx0⟩ := exists_intCast_eq_of_mem_torusBox hx 0 (A := M)
      (by simp only [Pi.add_apply]; push_cast; ring)
    rw [hΩ1, mem_union] at hxΩ
    rcases hxΩ with hA | hB
    · have := (val_sub_lt_iff_of_eq_intCast hx0 (A := 2 * M) rfl (by omega) (by omega)).1
        (mem_torusBox_iff_val.1 hA 0)
      omega
    · have := (val_sub_lt_iff_of_eq_intCast hx0 (A := 4 * M) (by simp) (by omega) (by omega)).1
        (mem_torusBox_iff_val.1 hB 0)
      omega
  -- the cube of `𝒟₁` centred at `v`: its big block `A` lies in `Λ₁`
  have hc1 : (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ∈ coverCentres 2 N 1 M Ω 1 := by
    refine mem_coverCentres.2 ⟨hdiv _ ⟨1, by ring⟩, 0, fun _ ↦ Or.inl rfl, fun x hx ↦ ?_⟩
    rw [add_zero, show M * 2 ^ 1 = 2 * M by ring] at hx
    exact mem_filter.2 ⟨mem_univ x, (hlay1 x).2 (hΩ1 ▸ mem_union_left _ hx)⟩
  have hS (j : ℕ) (hj : (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ∈
      coverCentres 2 N 1 M Ω j) : 1 ≤ ∑ c ∈ coverCentres 2 N 1 M Ω j,
        coverBump (M * 2 ^ j) c (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ^ 2 := by
    have h := single_le_sum (f := fun c ↦ coverBump (M * 2 ^ j) c
      (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ^ 2) (fun _ _ ↦ sq_nonneg _) hj
    simp only [coverBump_self, one_pow] at h
    exact h
  rw [coverWeight, sum_range_succ, sum_range_one]
  linarith [hS 0 hc0, hS 1 hc1]

/-- **CMP 96 (2.36) as printed is false**: the rescaled bumps of the cubes of `𝒟` do not
square-sum to one on `Ω₀` — on `(ℤ/2N)⁴`, `L = 2`, depth one, `M ∣ N`, `4M ≤ N`, every
separation `ϱ`, the domains `isDomainSequence_parentCounterexample` have `W ≥ 2` at `(2M)⁴`
(`two_le_coverWeight_parentCounterexample`). The corrected statement is
`sum_coverCutoff_sq_of_mem`. -/
theorem not_forall_coverWeight_eq_one {ϱ : ℝ} (hMN : M ∣ N) (hN : 4 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ x ∈ Ω 0, coverWeight 2 N 1 M Ω x = 1 := fun h ↦ by
  have h2 := two_le_coverWeight_parentCounterexample hMN hN
  have h1 := h _ (isDomainSequence_parentCounterexample hMN hN)
    (fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (by simp)
  linarith

/-- **The hypotheses of the second-branch cover condition are satisfiable**
(`one_le_sum_coverSurvivors_or`, `one_half_le_repairedWeight`) at `ι = Fin 4`, `L = 2`, depth one,
`j = 0`, every `ϱ` (so `13 · 4 · 2 M < ϱ` is allowed), every `M ≥ 1` with `M ∣ N`, `16M ≤ N`: a
domain sequence, a root of `𝒟₀`, a cube of `𝒟₁` meeting its enlarged cube, a closest parent in
`𝒟₁` and a site of `Ω₀` exist (those of `not_forall_false_of_closest_parent`). -/
theorem not_forall_false_of_coverSurvivors {ϱ : ℝ} (hM : 0 < M) (hMN : M ∣ N)
    (hN : 16 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ c ∈ coverCentres 2 N 1 M Ω 0,
      (∃ q ∈ coverCentres 2 N 1 M Ω (0 + 1),
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
            (4 * (M * 2 ^ 0)) ∩
          torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ (0 + 1)))).Nonempty) →
      ∀ p ∈ coverCentres 2 N 1 M Ω (0 + 1),
      (∃ y ∈ torusBox (p - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2 ^ (0 + 1))), ∀ q ∈ coverCentres 2 N 1 M Ω (0 + 1),
          ∀ y' ∈ torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ (0 + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y') →
      ∀ x ∈ Ω 0, False := by
  intro H
  have e : M * 2 ^ (0 + 1) = M * 2 ^ 0 * 2 := by ring
  refine not_forall_false_of_closest_parent (ϱ := ϱ) hM hMN hN
    fun Ω hΩ c hc hroot hq p hp hx ↦ ?_
  obtain ⟨q, hq1, hq2⟩ := hq
  obtain ⟨y, hy, hy'⟩ := hx
  have hc' : c ∈ coverCentres 2 N 1 M Ω 0 := mem_coverCentres.2 ⟨hc, hroot⟩
  obtain ⟨ε, -, hsub⟩ := hroot
  have hb : c + ε ∈ torusBox (c + ε) (M * 2 ^ 0) := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hM
  have hb0 := (mem_filter.1 (hsub hb)).2
  refine H Ω hΩ c hc' ⟨q, by rw [mem_coverCentres, e]; exact hq1, by rw [e]; exact hq2⟩ p
    (by rw [mem_coverCentres, e]; exact hp) ⟨y, by rw [e]; exact hy, fun q' hq' y' hy'' ↦ ?_⟩
    (c + ε) ((mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _) _).1 hb0).1
  rw [mem_coverCentres, e] at hq'
  rw [e] at hy''
  exact hy' q' hq' y' hy''

/-- **CMP 99b p. 412 is false in the second case, at the cutoffs of `𝒟′`** (rs62 §2; the exact
negation of the printed sentence at the carrier's objects). CMP 99b (1985) p. 411
(`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`): when the enlarged root
`□̃ = c + [−2m, 2m)^ι` meets a cube of `𝒟_{j+1}`, take a cube `p ∈ 𝒟_{j+1}` closest to `c`,
insert `□₀ = □̃₁² = p + [−3m_p, 3m_p)^ι`, delete the root and the cubes meeting
`□̃₁ = p + [−2m_p, 2m_p)^ι`, and construct the corresponding partition of unity `h′` of `𝒟′`.
p. 412 (scan-checked; `…md:93`) prints "by the construction of the partition `𝒟′` we have
`h′_{□₀} = 1` on `□̃`". Here `h′_{□₀} = b_p/√(b_p² + ∑_S b²)` (CMP 96 (2.36) on `𝒟′`; the survivors
`S` of `coverSurvivors` at deletion radius `2m_p`; the inserted bump
`b_p = ∏_μ θ_{(2+3/4)m_p, 3m_p}(|x_μ − p_μ|)`, rs61 (3.4), the reconstruction of the unprinted
profile). On `(ℤ/2N)⁴`, `L = 2`, depth one, `j = 0`, `M ≥ 1`, `M ∣ N`, `16M ≤ N`, every
separation `ϱ`, this fails, for every closest parent. Every cutoff supported in `□₀` fails too,
so the negation does not depend on the profile
(`not_forall_exists_support_subset_eq_one_on_torusBox`, `mem_torusBox_of_torusRadialBump_ne_zero`).
The first case is proved at the same cutoffs (`torusRadialBump_div_sqrt_eq_one_of_mem_torusBox`). -/
theorem not_forall_torusRadialBump_div_sqrt_eq_one_of_closest {ϱ : ℝ} (hM : 0 < M)
    (hMN : M ∣ N) (hN : 16 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ c ∈ coverCentres 2 N 1 M Ω 0,
      (∃ q ∈ coverCentres 2 N 1 M Ω (0 + 1),
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
            (4 * (M * 2 ^ 0)) ∩
          torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ (0 + 1)))).Nonempty) →
      ∀ p ∈ coverCentres 2 N 1 M Ω (0 + 1),
      (∃ y ∈ torusBox (p - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2 ^ (0 + 1))), ∀ q ∈ coverCentres 2 N 1 M Ω (0 + 1),
          ∀ y' ∈ torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ (0 + 1))), Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y') →
      ∀ x ∈ torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
          (4 * (M * 2 ^ 0)),
        torusRadialBump ((2 + 3 / 4) * ((M * 2 ^ (0 + 1) : ℕ) : ℝ))
            ((2 + 1) * ((M * 2 ^ (0 + 1) : ℕ) : ℝ)) p x /
          √(torusRadialBump ((2 + 3 / 4) * ((M * 2 ^ (0 + 1) : ℕ) : ℝ))
              ((2 + 1) * ((M * 2 ^ (0 + 1) : ℕ) : ℝ)) p x ^ 2 +
            ∑ β ∈ coverSurvivors 2 N 1 M Ω 0 c p (2 * (M * 2 ^ (0 + 1))),
              coverBump (M * 2 ^ β.1) β.2 x ^ 2) = 1 := by
  intro H
  have e0 : M * 2 ^ 0 = M := by ring
  have e1 : M * 2 ^ (0 + 1) = M * 2 := by ring
  refine not_forall_exists_support_subset_eq_one_on_torusBox (ϱ := ϱ) hM hMN hN
    fun Ω hΩ c hc hroot hq p hp hclose ↦ ?_
  obtain ⟨q, hq1, hq2⟩ := hq
  obtain ⟨y, hy, hy'⟩ := hclose
  have key := H Ω hΩ c (mem_coverCentres.2 ⟨by rw [e0]; exact hc, by rw [e0]; exact hroot⟩)
    ⟨q, by rw [mem_coverCentres, e1]; exact hq1, by rw [e0, e1]; exact hq2⟩ p
    (by rw [mem_coverCentres, e1]; exact hp)
    ⟨y, by rw [e1]; exact hy, fun q' hq' y' hy'' ↦ hy' q'
      (by rw [mem_coverCentres, e1] at hq'; exact hq') y' (by rw [e1] at hy''; exact hy'')⟩
  rw [e0, e1] at key
  refine ⟨_, fun x hx ↦ ?_, key⟩
  have hb : torusRadialBump ((2 + 3 / 4) * ((M * 2 : ℕ) : ℝ)) ((2 + 1) * ((M * 2 : ℕ) : ℝ)) p x ≠
      0 := fun h0 ↦ Function.mem_support.1 hx (by simp only [h0, zero_div])
  have hm : (0 : ℝ) ≤ ((M * 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := mem_torusBox_of_torusRadialBump_ne_zero (r := 3 * (M * 2)) (by nlinarith)
    (by push_cast; nlinarith) hb
  rwa [show 2 * (3 * (M * 2)) = 6 * (M * 2) by ring] at h

end ParentCounterexample


/-! ### The second modification at the root is false as printed -/

section SecondModification

open Finset

variable {N M : ℕ} [NeZero N]

/-- **The second modification at the root deletes a cube of `𝒟₁` reaching past the inserted
cube** (CMP 99b after (3.105), transcription
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:187`: in the first case
`□₀ = □̃²` is replaced by `□̃₀² = □̃⁴`, and the cubes meeting `□̃₀ = □̃³` are removed). Take the
domains `isDomainSequence_parentCounterexample` (`(ℤ/2N)⁴`, `L = 2`, depth one, `Ω₀` the torus,
`Ω₁ = [2M, 4M)⁴ ∪ [4M, 6M) × [0, 2M)³`), with `3 ≤ M`, `M ∣ N`, `16 M ≤ N`. The root
`c = (−3M, 2M, 2M, 2M)` is the centre of a cube of `𝒟₀` in the first case: `c + [−2M, 2M)⁴`
meets no cube of `𝒟₁`. At `x = (2M + ⌈3M/5⌉, 3M, 3M, 3M)` the bumps of `𝒟` square-sum to at
least `1`, but every bump of `coverSurvivors … c c (4M)` vanishes. Also `x` lies outside the
inserted cube `c + [−5M, 5M)⁴`, so every function supported there vanishes at `x`; the inserted
raw bump of rs61 (3.4) is one of them. -/
theorem sum_coverSurvivors_eq_zero_secondModification (hM : 3 ≤ M) (hMN : M ∣ N)
    (hN : 16 * M ≤ N) {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1))}
    (hΩ : Ω = fun j ↦ if j = 0 then univ else if j = 1 then
      torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
        torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
          (2 * M) else ∅)
    {c x : Fin 4 → ZMod (towerSize 2 N 1)}
    (hc : c = fun ν ↦ ((if ν = 0 then -(3 * M) else 2 * M : ℤ) : ZMod (towerSize 2 N 1)))
    (hx : x = fun ν ↦ ((if ν = 0 then 2 * M + ((3 * M + 4) / 5 : ℕ) else 3 * M : ℤ) :
      ZMod (towerSize 2 N 1))) :
    c ∈ coverCentres 2 N 1 M Ω 0 ∧
      (∀ q ∈ coverCentres 2 N 1 M Ω (0 + 1), Disjoint
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
          (4 * (M * 2 ^ 0)))
        (torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2 ^ (0 + 1))))) ∧
      ∑ β ∈ coverSurvivors 2 N 1 M Ω 0 c c (4 * (M * 2 ^ 0)),
        coverBump (M * 2 ^ β.1) β.2 x ^ 2 = 0 ∧
      x ∉ torusBox (c - fun _ ↦ ((5 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
        (2 * (5 * (M * 2 ^ 0))) ∧
      torusRadialBump ((4 + 3 / 4) * ((M * 2 ^ 0 : ℕ) : ℝ)) ((4 + 1) * ((M * 2 ^ 0 : ℕ) : ℝ))
        c x = 0 ∧
      1 ≤ coverWeight 2 N 1 M Ω x := by
  have hn : towerSize 2 N 1 = 2 * N := rfl
  have hnZ : ((towerSize 2 N 1 : ℕ) : ℤ) = 2 * N := by rw [hn]; push_cast; ring
  set u := (3 * M + 4) / 5 with hu
  have hu1 : 3 * M ≤ 5 * u := by omega
  have hu2 : 5 * u ≤ 4 * M := by
    rcases (show M = 3 ∨ 4 ≤ M by omega) with rfl | h4 <;> omega
  have hDS : IsDomainSequence 2 N 1 M 0 Ω :=
    hΩ ▸ isDomainSequence_parentCounterexample hMN (by omega)
  have hΩ0 : Ω 0 = univ := by rw [hΩ]; simp
  have hΩ1 : Ω 1 = torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
      torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
        (2 * M) := by
    rw [hΩ]; simp
  have hlay0 (y : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 1 y ∈ levelSites 2 N 1 Ω 1 ↔ y ∉ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hDS le_rfl,
      hDS.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ y), hΩ0]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ y, by omega⟩
  have hlay1 (y : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 0 y ∈ levelSites 2 N 1 Ω 0 ↔ y ∈ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hDS (Nat.zero_le 1),
      hDS.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ y), hΩ0]
    have := Multiscale.layer_le 1 Ω y
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ y, by omega⟩
  have hc0 : c 0 = ((-(3 * M) : ℤ) : ZMod (towerSize 2 N 1)) := by rw [hc]; simp
  have hcν (ν : Fin 4) (hν : ν ≠ 0) : c ν = ((2 * M : ℤ) : ZMod (towerSize 2 N 1)) := by
    rw [hc]; simp [hν]
  have hx0 : x 0 = ((2 * M + u : ℤ) : ZMod (towerSize 2 N 1)) := by rw [hx]; simp
  have hxν (ν : Fin 4) (hν : ν ≠ 0) : x ν = ((3 * M : ℤ) : ZMod (towerSize 2 N 1)) := by
    rw [hx]; simp [hν]
  have hMn : M ∣ towerSize 2 N 1 := hMN.trans (dvd_mul_left N 2)
  simp only [pow_zero, mul_one, zero_add, pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, one_le_coverWeight hDS (by omega) hMN (by omega)
    (by rw [hΩ0]; exact mem_univ x)⟩
  -- the root is a centre of `𝒟₀`: its big block `[−4M, −3M) × [M, 2M)³` misses `Ω₁`
  · refine mem_coverCentres.2 ⟨fun μ ↦ ?_, fun _ ↦ -((M * 2 ^ 0 : ℕ) : ZMod (towerSize 2 N 1)),
      fun _ ↦ Or.inr rfl, fun y hy ↦ mem_filter.2 ⟨mem_univ y, (hlay0 y).2 fun hyΩ ↦ ?_⟩⟩
    · rw [hc, pow_zero, mul_one]
      refine dvd_val_intCast hMn ?_
      split_ifs
      · exact ⟨-3, by ring⟩
      · exact ⟨2, by ring⟩
    · obtain ⟨t, ht, hy0⟩ := exists_intCast_eq_of_mem_torusBox hy 0 (A := -(4 * M))
        (by rw [Pi.add_apply, hc0]; push_cast; ring)
      rw [hΩ1, mem_union] at hyΩ
      rcases hyΩ with hA | hB
      · have := (val_sub_lt_iff_of_eq_intCast hy0 (A := 2 * M) rfl (by omega) (by omega)).1
          (mem_torusBox_iff_val.1 hA 0)
        omega
      · have := (val_sub_lt_iff_of_eq_intCast hy0 (A := 4 * M) (by simp) (by omega)
          (by omega)).1 (mem_torusBox_iff_val.1 hB 0)
        omega
  -- the first case: the cubes of `𝒟₁` lie in `[0, 10M)` in the first coordinate
  · intro q hq
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨-, ε', hε', hsub'⟩ := mem_coverCentres.1 hq
    have hb : q + ε' ∈ torusBox (q + ε') (M * 2 ^ 1) := by
      rw [mem_torusBox_iff_val]
      intro μ
      simpa using Nat.mul_pos (by omega : 0 < M) (by norm_num : 0 < 2 ^ 1)
    have hbΩ : q + ε' ∈ Ω 1 := (hlay1 _).1 (mem_filter.1 (hsub' hb)).2
    obtain ⟨B, hB1, hB2, hbB⟩ : ∃ B : ℤ, 2 * M ≤ B ∧ B < 6 * M ∧
        (q + ε') 0 = (B : ZMod (towerSize 2 N 1)) := by
      rw [hΩ1, mem_union] at hbΩ
      rcases hbΩ with hA | hB
      · obtain ⟨t, ht, h⟩ := exists_intCast_eq_of_mem_torusBox hA 0 (A := 2 * M) rfl
        exact ⟨2 * M + t, by omega, by omega, h⟩
      · obtain ⟨t, ht, h⟩ := exists_intCast_eq_of_mem_torusBox hB 0 (A := 4 * M) (by simp)
        exact ⟨4 * M + t, by omega, by omega, h⟩
    obtain ⟨Q, hQ1, hQ2, hqQ⟩ : ∃ Q : ℤ, 2 * M ≤ Q ∧ Q < 8 * M ∧
        q 0 = (Q : ZMod (towerSize 2 N 1)) := by
      have e : q 0 = (q + ε') 0 - ε' 0 := by simp
      rcases hε' 0 with h | h
      · exact ⟨B, hB1, by omega, by rw [e, h, sub_zero, hbB]⟩
      · refine ⟨B + 2 * M, by omega, by omega, ?_⟩
        rw [e, h, hbB]
        push_cast
        ring
    obtain ⟨t₁, ht₁, hy0⟩ := exists_intCast_eq_of_mem_torusBox hy1 0 (A := -(5 * M))
      (by rw [Pi.sub_apply, hc0]; push_cast; ring)
    have hq0 : ((q - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) :
        Fin 4 → ZMod (towerSize 2 N 1)) 0 =
        ((Q - 2 * M : ℤ) : ZMod (towerSize 2 N 1)) := by
      rw [Pi.sub_apply, hqQ]; push_cast; ring
    have := (val_sub_lt_iff_of_eq_intCast hy0 hq0 (by omega) (by omega)).1
      (mem_torusBox_iff_val.1 hy2 0)
    omega
  -- every surviving bump vanishes at `x`
  · refine sum_eq_zero fun β hβ ↦ ?_
    obtain ⟨j', c'⟩ := β
    simp only [coverSurvivors, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨⟨hj', hc'⟩, -, hdisj⟩ := hβ
    refine (pow_eq_zero_iff two_ne_zero).2 ?_
    by_contra hb
    have hm : 0 < M * 2 ^ j' := Nat.mul_pos (by omega) (by positivity)
    have hsmall (μ : Fin 4) : 5 * circleDist (x μ - c' μ) < 3 * (M * 2 ^ j') := by
      by_contra h
      exact hb (coverBump_eq_zero_of_le hm (not_lt.1 h))
    obtain ⟨hdc', ε, hε, hsub⟩ := mem_coverCentres.1 hc'
    rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl
    -- level `0`: the bump forces `c' = (3M)⁴`, whose big blocks lie in `Ω₁`
    · simp only [pow_zero, mul_one] at hsmall hdc' hε hsub
      have h3 (μ : Fin 4) : c' μ = ((3 * M : ℤ) : ZMod (towerSize 2 N 1)) := by
        have hs := hsmall μ
        have ha : M ∣ ((3 * M : ℤ) : ZMod (towerSize 2 N 1)).val :=
          dvd_val_intCast hMn ⟨3, by ring⟩
        rcases eq_or_ne μ 0 with rfl | hμ
        · refine eq_of_natAbs_add_circleDist_lt hMn (x := x 0) (D := (u : ℤ) - M) ?_ ha
            (hdc' 0) (by omega)
          rw [hx0]; push_cast; ring
        · refine eq_of_natAbs_add_circleDist_lt hMn (x := x μ) (D := 0) ?_ ha (hdc' μ) (by omega)
          rw [hxν μ hμ, sub_self, Int.cast_zero]
      have hbA : c' + ε ∈
          torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) := by
        rw [mem_torusBox_iff_val]
        intro μ
        rw [Pi.add_apply, h3 μ]
        rcases hε μ with h | h <;> rw [h]
        · exact (val_sub_lt_iff_of_eq_intCast (X := 3 * M) (by simp) rfl (by omega)
            (by omega)).2 (by omega)
        · exact (val_sub_lt_iff_of_eq_intCast (X := 2 * M) (by push_cast; ring) rfl (by omega)
            (by omega)).2 (by omega)
      have hb0 : c' + ε ∈ torusBox (c' + ε) M := by
        rw [mem_torusBox_iff_val]
        intro μ
        simpa using (by omega : 0 < M)
      exact (hlay0 _).1 (mem_filter.1 (hsub hb0)).2 (hΩ1 ▸ mem_union_left _ hbA)
    -- level `1`: the bump forces `c' 0 = 2M`, and the cube of `c'` meets `c + [−4M, 4M)⁴`
    · simp only [pow_one] at hsmall hdc' hdisj
      have hMn2 : M * 2 ∣ towerSize 2 N 1 := by
        rw [hn, mul_comm M]
        exact Nat.mul_dvd_mul_left 2 hMN
      have hc0' : c' 0 = ((2 * M : ℤ) : ZMod (towerSize 2 N 1)) := by
        have hs := hsmall 0
        refine eq_of_natAbs_add_circleDist_lt hMn2 (x := x 0) (D := (u : ℤ)) ?_
          (dvd_val_intCast hMn2 ⟨1, by push_cast; ring⟩) (hdc' 0) (by omega)
        rw [hx0]; push_cast; ring
      have hy : Function.update x 0 0 ∈
          torusBox (c' - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2)) := by
        rw [mem_torusBox_iff_val]
        intro μ
        rcases eq_or_ne μ 0 with rfl | hμ
        · rw [Function.update_self]
          exact (val_sub_lt_iff_of_eq_intCast (X := 0) (A := 0) (by simp)
            (by rw [Pi.sub_apply, hc0']; push_cast; ring) (by omega) (by omega)).2 (by omega)
        · rw [Function.update_of_ne hμ]
          have hs := hsmall μ
          exact val_sub_sub_lt_of_circleDist_lt (by omega)
      have hy' : Function.update x 0 0 ∈
          torusBox (c - fun _ ↦ ((4 * M : ℕ) : ZMod (towerSize 2 N 1))) (2 * (4 * M)) := by
        rw [mem_torusBox_iff_val]
        intro μ
        rcases eq_or_ne μ 0 with rfl | hμ
        · rw [Function.update_self]
          exact (val_sub_lt_iff_of_eq_intCast (X := 0) (A := -(7 * M)) (by simp)
            (by rw [Pi.sub_apply, hc0]; push_cast; ring) (by omega) (by omega)).2 (by omega)
        · rw [Function.update_of_ne hμ]
          exact (val_sub_lt_iff_of_eq_intCast (X := 3 * M) (A := -(2 * M)) (hxν μ hμ)
            (by rw [Pi.sub_apply, hcν μ hμ]; push_cast; ring) (by omega) (by omega)).2
            (by omega)
      exact Finset.disjoint_left.1 hdisj hy hy'
  -- `x` is outside the inserted cube `c + [−5M, 5M)⁴`
  · intro hxin
    have := (val_sub_lt_iff_of_eq_intCast hx0 (A := -(8 * M))
      (by rw [Pi.sub_apply, hc0]; push_cast; ring) (by omega) (by omega)).1
      (mem_torusBox_iff_val.1 hxin 0)
    omega
  -- hence the inserted raw bump of rs61 (3.4) vanishes at `x`
  · have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    refine torusRadialBump_eq_zero (μ := 0) (by linarith) ?_
    have e : x 0 - c 0 = ((5 * M + u : ℤ) : ZMod (towerSize 2 N 1)) := by
      rw [hx0, hc0]; push_cast; ring
    have hd : circleDist (x 0 - c 0) = 5 * M + u := by
      rw [e, circleDist_intCast_of_two_mul_abs_le
        (by rw [abs_of_nonneg (by positivity)]; omega)]
      omega
    rw [hd]
    push_cast
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    linarith

/-- **The second modification at the root is false as printed** (CMP 99b (1985) p. 415, after
(3.105), scan-checked; transcription
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:187`; the K = 4
analogue of `one_le_sum_coverSurvivors_or_of_disjoint`). The claim fails for `L = 2`, depth one,
`ι = Fin 4`, every separation `ϱ` (so `13 · 4 · 2 M < ϱ` is allowed) and every `M ≥ 3` with
`M ∣ N`, `16 M ≤ N`. Its hypotheses are a domain sequence, a root of `𝒟₀` in the first case and
a site of `Ω₀`. Its conclusion is that the bumps of `coverSurvivors … c c (4M)` (the root and the
cubes meeting `□̃₀ = □̃³ = c + [−4M, 4M)⁴` deleted) square-sum to at least `1`, or the inserted
raw bump of `□̃₀² = □̃⁴` is `1`. Counterexample: `sum_coverSurvivors_eq_zero_secondModification`,
where both vanish. The corrected construction restores the deleted cubes of `𝒟₁`
(`one_le_sum_coverSurvivors_add_sum_or`). -/
theorem not_forall_one_le_sum_coverSurvivors_or_of_disjoint {ϱ : ℝ} (hM : 3 ≤ M)
    (hMN : M ∣ N) (hN : 16 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ c ∈ coverCentres 2 N 1 M Ω 0, (∀ q ∈ coverCentres 2 N 1 M Ω (0 + 1), Disjoint
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
          (4 * (M * 2 ^ 0)))
        (torusBox (q - fun _ ↦ ((M * 2 ^ (0 + 1) : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2 ^ (0 + 1))))) →
      ∀ x ∈ Ω 0, 1 ≤ ∑ β ∈ coverSurvivors 2 N 1 M Ω 0 c c (4 * (M * 2 ^ 0)),
          coverBump (M * 2 ^ β.1) β.2 x ^ 2 ∨
        torusRadialBump ((4 + 3 / 4) * ((M * 2 ^ 0 : ℕ) : ℝ))
          ((4 + 1) * ((M * 2 ^ 0 : ℕ) : ℝ)) c x = 1 := fun H ↦ by
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ZMod (towerSize 2 N 1), x = fun ν ↦
      ((if ν = 0 then 2 * M + ((3 * M + 4) / 5 : ℕ) else 3 * M : ℤ) : ZMod (towerSize 2 N 1)) :=
    ⟨_, rfl⟩
  obtain ⟨hc, hq, hS, -, hb, -⟩ :=
    sum_coverSurvivors_eq_zero_secondModification hM hMN hN rfl rfl hx
  rcases H _ (isDomainSequence_parentCounterexample hMN (by omega)) _ hc hq x (by simp) with
    h | h
  · rw [hS] at h
    norm_num at h
  · rw [hb] at h
    norm_num at h

end SecondModification

/-! ### Differences of the normalised cutoffs -/

section CutoffDifferences

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The `ℓ¹` torus distance is symmetric.** -/
theorem Multiscale.torusNatDist_comm {n : ℕ} (x y : ι → ZMod n) :
    Multiscale.torusNatDist x y = Multiscale.torusNatDist y x :=
  sum_congr rfl fun μ _ ↦ by
    change circleDist (x μ - y μ) = circleDist (y μ - x μ)
    rw [← neg_sub, circleDist_neg]

/-- **A unit step moves one coordinate by one**: `∑_μ |(x + e_α)_μ − x_μ| ≤ 1`. -/
theorem sum_circleDist_add_single_sub_le {n : ℕ} [NeZero n] (x : ι → ZMod n) (α : ι) :
    ∑ μ, circleDist ((x + Pi.single α 1 : ι → ZMod n) μ - x μ) ≤ 1 := by
  rw [sum_eq_single α (fun μ _ hμ ↦ by simp [hμ, circleDist])
    (fun h ↦ absurd (mem_univ α) h)]
  simp only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
  exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := 1) (by simp)

/-- **The stencil of a mixed second difference lies within `ℓ¹` distance `2`**:
`|x + e_α + e_β − x|₁ ≤ 2`. -/
theorem torusNatDist_add_single_add_single_le {n : ℕ} [NeZero n] (x : ι → ZMod n) (α β : ι) :
    Multiscale.torusNatDist (x + Pi.single α 1 + Pi.single β 1) x ≤ 2 := by
  refine (Multiscale.torusNatDist_triangle _ (x + Pi.single α 1) x).trans ?_
  have h1 := sum_circleDist_add_single_sub_le (x + Pi.single α 1) β
  have h2 := sum_circleDist_add_single_sub_le x α
  exact add_le_add h1 h2

/-- **A grid site within circle distance `m` of `x` is one of the two grid sites around `x`**: for
`m ∣ n` and `m ∣ c`, `|x − c| < m` forces `c = ⌊x/m⌋ m` or `c = ⌊x/m⌋ m + m`. -/
theorem eq_or_eq_add_of_circleDist_sub_lt {n m : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ∣ n)
    {x c : ZMod n} (hc : m ∣ c.val) (h : circleDist (x - c) < m) :
    c = ((x.val / m * m : ℕ) : ZMod n) ∨ c = ((x.val / m * m + m : ℕ) : ZMod n) := by
  have hglt : x.val / m * m < n := lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt x)
  have hg : m ∣ ((x.val / m * m : ℕ) : ZMod n).val := by
    rw [ZMod.val_natCast_of_lt hglt]; exact Nat.dvd_mul_left _ _
  have hxg : x - ((x.val / m * m : ℕ) : ZMod n) = (((x.val % m : ℕ) : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div',
      ZMod.natCast_zmod_val]
  have hV : (((x - c).valMinAbs : ℤ) : ZMod n) = x - c := ZMod.coe_valMinAbs _
  have e : c - ((x.val / m * m : ℕ) : ZMod n) =
      ((((x.val % m : ℕ) : ℤ) - (x - c).valMinAbs : ℤ) : ZMod n) := by
    rw [Int.cast_sub, hV, ← hxg]; ring
  obtain ⟨t, ht⟩ := intCast_dvd_of_sub_eq hmn e hc hg
  have hr : ((x.val % m : ℕ) : ℤ) < m := by exact_mod_cast Nat.mod_lt _ hm
  have hr0 : (0 : ℤ) ≤ ((x.val % m : ℕ) : ℤ) := Nat.cast_nonneg _
  have hVabs : |(x - c).valMinAbs| < m := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  obtain ⟨hV1, hV2⟩ := abs_lt.1 hVabs
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have : (m : ℤ) * t ≤ -m := by nlinarith
    linarith
  have ht1 : t ≤ 1 := by
    by_contra hneg
    have : 2 * (m : ℤ) ≤ m * t := by nlinarith
    linarith
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · left
    rw [ht, mul_zero, Int.cast_zero] at e
    exact sub_eq_zero.1 e
  · right
    rw [ht, mul_one, Int.cast_natCast] at e
    rw [Nat.cast_add, ← e]; ring

/-- **At most `2^d` bumps of one grid are nonzero near a site**: for `m ∣ n`, a family `T` of
sites of the grid `m ℤ^ι / n` and `5R ≤ 2m`, at most `2^{|ι|}` members have their bump of radius
`m` (support radius `3m/5`) nonzero at some site within `ℓ¹` distance `R` of `x`. -/
theorem card_filter_grid_coverBump_ne_zero_le {n m : ℕ} [NeZero n] (hm : 0 < m) (hmn : m ∣ n)
    (T : Finset (ι → ZMod n)) (hT : ∀ c ∈ T, ∀ μ, m ∣ (c μ).val) (x : ι → ZMod n) {R : ℕ}
    (hR : 5 * R ≤ 2 * m) :
    #(T.filter fun c ↦ ∃ y, Multiscale.torusNatDist y x ≤ R ∧ coverBump m c y ≠ 0) ≤
      2 ^ Fintype.card ι := by
  let g : ι → ZMod n := fun μ ↦ (((x μ).val / m * m : ℕ) : ZMod n)
  let g' : ι → ZMod n := fun μ ↦ (((x μ).val / m * m + m : ℕ) : ZMod n)
  refine (card_le_card (t := Fintype.piFinset fun μ ↦ ({g μ, g' μ} : Finset (ZMod n)))
    fun c hc ↦ ?_).trans ?_
  · obtain ⟨hcT, y, hy, hb⟩ := mem_filter.1 hc
    rw [Fintype.mem_piFinset]
    intro μ
    have hcy : 5 * circleDist (y μ - c μ) < 3 * m := by
      by_contra h'
      exact hb (coverBump_eq_zero_of_le hm (not_lt.1 h'))
    have hyx : circleDist (y μ - x μ) ≤ R :=
      (single_le_sum (f := fun ν ↦ circleDist (y ν - x ν)) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ μ)).trans hy
    have hxy : circleDist (x μ - y μ) ≤ R := by rwa [← neg_sub, circleDist_neg]
    have htri := circleDist_sub_le (x μ) (y μ) (c μ)
    have hlt : circleDist (x μ - c μ) < m := by omega
    rcases eq_or_eq_add_of_circleDist_sub_lt hm hmn (hT c hcT μ) hlt with h | h
    · rw [h]; exact mem_insert_self _ _
    · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
  · rw [Fintype.card_piFinset]
    calc ∏ μ, ({g μ, g' μ} : Finset (ZMod n)).card ≤ ∏ _μ : ι, 2 :=
          prod_le_prod fun μ _ ↦ card_le_two
      _ = 2 ^ Fintype.card ι := by rw [prod_const, card_univ]

variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **A cube of `𝒟` near a site has level within one of the site's layer** (CMP 96 (2.2), the
separation `ϱ = R M`, used for the overlap of the cover, rs61 §3.1): for a domain sequence with
`13 |ι| M L < ϱ`, `0 < M`, a site `x ∈ Ω₀`, a cube `c' + [−m', m')^ι` of `𝒟_{j'}`
(`m' = M L^{j'}`, `j' ≤ k`) and a site `y` of it within `ℓ¹` distance `2` of `x`:
`j(x) ≤ j' + 1` and `j' ≤ j(x) + 1`, `j(x)` the layer of `x`. Below: the cube's big block lies in
`Λ_{j'}` and `x ∈ Ω_{j'+2}`; above: `IsDomainSequence.lt_torusNatDist_add_of_mem_coverCentres`. -/
theorem IsDomainSequence.layer_le_add_one_of_mem_coverCentres [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j' : ℕ} (hj'k : j' ≤ k) {c' x y : ι → ZMod (towerSize L N k)}
    (hc' : c' ∈ coverCentres L N k M Ω j')
    (hy : y ∈ torusBox (c' - fun _ ↦ ((M * L ^ j' : ℕ) : ZMod (towerSize L N k)))
      (2 * (M * L ^ j')))
    (hx : x ∈ Ω 0) (hxy : Multiscale.torusNatDist y x ≤ 2) :
    Multiscale.layer k Ω x ≤ j' + 1 ∧ j' ≤ Multiscale.layer k Ω x + 1 := by
  have hL := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hιR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hϱ0 : 0 < ϱ := lt_of_le_of_lt (by positivity) hϱ
  have hlk := Multiscale.layer_le k Ω x
  have hsep (a : ℕ) (ha : a < k) (u v : ι → ZMod (towerSize L N k)) (hu : u ∉ Ω a)
      (hv : v ∈ Ω (a + 1)) : ϱ * L ^ a < (Multiscale.torusNatDist u v : ℝ) := by
    rw [Multiscale.torusNatDist_eq_dist]
    exact hΩ.separated a ha u hu v hv
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc'
    have hm : 0 < M * L ^ j' := Nat.mul_pos hM (pow_pos hL _)
    have hb : c' + ε ∈ torusBox (c' + ε) (M * L ^ j') := by
      rw [mem_torusBox_iff_val]
      intro μ
      simpa using hm
    have hb0 := (mem_filter.1 (hsub hb)).2
    rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hb0
    obtain ⟨hb0z, hb0l⟩ := hb0
    have hz : c' + ε ∉ Ω (j' + 1) := fun h ↦ by
      have := (hΩ.mem_iff_le_layer (by omega) hb0z).1 h
      omega
    have hxj : x ∈ Ω (j' + 1 + 1) := (hΩ.mem_iff_le_layer (by omega) hx).2 (by omega)
    have h1 := hsep (j' + 1) (by omega) _ x hz hxj
    have hzy : Multiscale.torusNatDist (c' + ε) y ≤ Fintype.card ι * (2 * (M * L ^ j')) := by
      rw [Multiscale.torusNatDist_eq_dist]
      exact dist_le_of_mem_torusBox (torusBox_add_subset_torusBox_sub hε hb) hy
    have h2 : (Multiscale.torusNatDist (c' + ε) x : ℝ) ≤
        Fintype.card ι * (2 * (M * L ^ j')) + 2 := by
      have := (Multiscale.torusNatDist_triangle (c' + ε) y x).trans (add_le_add hzy hxy)
      exact_mod_cast this
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ j' := one_le_pow₀ hLR
    have h3 : ϱ * (L : ℝ) ^ j' ≤ ϱ * (L : ℝ) ^ (j' + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLR (Nat.le_succ _)) hϱ0.le
    have h4 : 13 * Fintype.card ι * M * L * (L : ℝ) ^ j' ≤ ϱ * (L : ℝ) ^ j' :=
      mul_le_mul_of_nonneg_right hϱ.le (by positivity)
    have h5 : (1 : ℝ) ≤ Fintype.card ι * M * (L : ℝ) ^ j' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hιR hMR) hP
    have h6 := mul_le_mul_of_nonneg_left hLR
      (by positivity : (0 : ℝ) ≤ 13 * Fintype.card ι * M * (L : ℝ) ^ j')
    linarith
  · by_contra hlt
    push Not at hlt
    have hz : x ∉ Ω (Multiscale.layer k Ω x + 1) := fun h ↦ by
      have := (hΩ.mem_iff_le_layer (by omega) hx).1 h
      omega
    have h2ϱ : 2 * (Fintype.card ι : ℝ) * M * L ≤ ϱ := by
      refine le_trans ?_ hϱ.le
      have : (0 : ℝ) ≤ Fintype.card ι * M * L := by positivity
      linarith
    have h1 := hΩ.lt_torusNatDist_add_of_mem_coverCentres hM h2ϱ (by omega) hj'k hc' hy hz
    rw [Multiscale.torusNatDist_comm] at h1
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ (Multiscale.layer k Ω x + 2) := one_le_pow₀ hLR
    have h4 : 13 * Fintype.card ι * M * L * (L : ℝ) ^ (Multiscale.layer k Ω x + 1) ≤
        ϱ * (L : ℝ) ^ (Multiscale.layer k Ω x + 1) :=
      mul_le_mul_of_nonneg_right hϱ.le (by positivity)
    have e : 13 * Fintype.card ι * M * L * (L : ℝ) ^ (Multiscale.layer k Ω x + 1) =
        13 * Fintype.card ι * M * (L : ℝ) ^ (Multiscale.layer k Ω x + 2) := by ring
    have h5 : (1 : ℝ) ≤ Fintype.card ι * M * (L : ℝ) ^ (Multiscale.layer k Ω x + 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hιR hMR) hP
    have h2 : ((Multiscale.torusNatDist y x + 2 * Fintype.card ι *
        (M * L ^ (Multiscale.layer k Ω x + 2)) : ℕ) : ℝ) ≤
        2 + 2 * Fintype.card ι * (M * (L : ℝ) ^ (Multiscale.layer k Ω x + 2)) := by
      push_cast
      have : (Multiscale.torusNatDist y x : ℝ) ≤ 2 := by exact_mod_cast hxy
      linarith
    linarith

/-- **The square sum of `𝒟` as one sum over the cubes** `(j, c)`, `j ≤ k`, `c ∈ 𝒟_j`. -/
theorem coverWeight_eq_sum_filter (x : ι → ZMod (towerSize L N k)) :
    coverWeight L N k M Ω x = ∑ β ∈ (range (k + 1) ×ˢ univ).filter
      (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1), coverBump (M * L ^ β.1) β.2 x ^ 2 := by
  rw [coverWeight]
  exact (sum_finset_product _ (range (k + 1)) (coverCentres L N k M Ω)
    (f := fun β ↦ coverBump (M * L ^ β.1) β.2 x ^ 2) fun β ↦ by
      simp [mem_filter, mem_product]).symm

/-- **The overlap of the cover is uniform in the depth** (CMP 96, p. 229 and (2.2); rs61 §3.1
"`ν` is any proved support-incidence bound"): for a domain sequence with `13 |ι| M L < ϱ`,
`5 ≤ M`, `M ∣ N`, and a site `x ∈ Ω₀`, at most `3 · 2^{|ι|}` cubes `(j, c)` of `𝒟` have their bump
nonzero at a site within `ℓ¹` distance `2` of `x`: their levels are within one of the layer of `x`
(`IsDomainSequence.layer_le_add_one_of_mem_coverCentres`, the separation) and each level
contributes at most `2^{|ι|}` (`card_filter_grid_coverBump_ne_zero_le`). -/
theorem IsDomainSequence.card_filter_coverBump_ne_zero_le [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 5 ≤ M) (hMN : M ∣ N)
    (hϱ : 13 * Fintype.card ι * M * L < ϱ) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0) :
    #(((range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
      fun β ↦ ∃ y, Multiscale.torusNatDist y x ≤ 2 ∧ coverBump (M * L ^ β.1) β.2 y ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := by
  have hL := NeZero.pos L
  set i := Multiscale.layer k Ω x
  let F : ℕ → Finset (ι → ZMod (towerSize L N k)) := fun j' ↦ (coverCentres L N k M Ω j').filter
    fun c ↦ ∃ y, Multiscale.torusNatDist y x ≤ 2 ∧ coverBump (M * L ^ j') c y ≠ 0
  let J : Finset ℕ := (Icc (i - 1) (i + 1)).filter (· ≤ k)
  refine (card_le_card (t := J.biUnion fun j' ↦ (F j').image (Prod.mk j')) fun β hβ ↦ ?_).trans ?_
  · obtain ⟨j', c'⟩ := β
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    obtain ⟨⟨hj', hc'⟩, y, hy, hb⟩ := hβ
    have hm : 0 < M * L ^ j' := Nat.mul_pos (by omega) (pow_pos hL _)
    have hcube := mem_torusBox_of_coverBump_ne_zero hm hb
    have hlev := hΩ.layer_le_add_one_of_mem_coverCentres (by omega) hϱ (by omega) hc' hcube hx hy
    refine mem_biUnion.2 ⟨j', mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩,
      mem_image.2 ⟨c', mem_filter.2 ⟨hc', y, hy, hb⟩, rfl⟩⟩
  · refine card_biUnion_le.trans ?_
    have hF : ∀ j' ∈ J, #((F j').image (Prod.mk j')) ≤ 2 ^ Fintype.card ι := fun j' hj' ↦ by
      have hj'k := (mem_filter.1 hj').2
      refine card_image_le.trans ?_
      have hdvd : M * L ^ j' ∣ towerSize L N k := by
        rw [towerSize_eq, mul_comm (L ^ k)]
        exact Nat.mul_dvd_mul hMN (pow_dvd_pow L hj'k)
      have hm : 0 < M * L ^ j' := Nat.mul_pos (by omega) (pow_pos hL _)
      have hm5 : 5 * 2 ≤ 2 * (M * L ^ j') := by
        have : M ≤ M * L ^ j' := Nat.le_mul_of_pos_right _ (pow_pos hL _)
        omega
      exact card_filter_grid_coverBump_ne_zero_le hm hdvd _
        (fun c hc ↦ (mem_coverCentres.1 hc).1) x hm5
    refine (sum_le_sum hF).trans ?_
    rw [sum_const, smul_eq_mul]
    have hJ : #J ≤ 3 := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact Nat.mul_le_mul_right _ hJ

/-- **The scale of a cube near a site**: for `j(x) ≤ j' + 1`, `C / (M L^{j'}) ≤ C L / (M L^{j(x)})`
(`0 ≤ C`). -/
theorem div_mul_pow_le_mul_div_mul_pow {C : ℝ} (hC : 0 ≤ C) {L M i j' : ℕ} (hL : 0 < L)
    (hM : 0 < M) (hij : i ≤ j' + 1) :
    C / ((M * L ^ j' : ℕ) : ℝ) ≤ C * L / (M * (L : ℝ) ^ i) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (L : ℝ) ^ i ≤ (L : ℝ) ^ j' * L := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hLR hij
  push_cast
  rw [show C / (M * (L : ℝ) ^ j') = C * L / (M * (L : ℝ) ^ j' * L) by
    field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hMR.le)

/-- **First differences of the normalised cutoffs of `𝒟`** (the input `|∂h_□| = O(M^{-1})` of
CMP 96 (2.40)–(2.44), CMP 99b (3.88)–(3.89), `balaban1985-2/sections/C. Generalized Random Walk
Expansions.md:29`, for the corrected cutoffs `ĥ_□ = b_□ / √W` of rs61 (3.1), NOT the source's
`h_□`, which CMP 96 (2.36) fixes by a false identity, `not_forall_coverWeight_eq_one`): one
`C ≥ 0` (for each `ι`) such that for every domain sequence with `13 |ι| M L < ϱ`, `5 ≤ M`,
`M ∣ N`, `2M ≤ N`, every cube `c ∈ 𝒟_j`, `j ≤ k`, and every unit step `x → x + e_α` in `Ω₀`,
`|ĥ_c(x + e_α) − ĥ_c(x)| ≤ C L / (M L^{j(x)})`, `j(x)` the layer of `x` (rs61 (3.6),
`H₁ = (1 + ν') 8 L²`; the source prints no constant). -/
theorem exists_abs_coverCutoff_sub_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 2 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ →
      ∀ {j : ℕ} {c : ι → ZMod (towerSize L N k)}, j ≤ k → c ∈ coverCentres L N k M Ω j →
      ∀ (x : ι → ZMod (towerSize L N k)) (α : ι), x ∈ Ω 0 → x + Pi.single α 1 ∈ Ω 0 →
      |coverCutoff L N k M Ω j c (x + Pi.single α 1) - coverCutoff L N k M Ω j c x| ≤
        C * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_div_sqrt_sum_sq_sub_le
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_coverBump_sub_le (ι := ι)
  refine ⟨Ch * ((3 * 2 ^ Fintype.card ι : ℕ) + 1) * Cb, by positivity,
    fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ {j c} hjk hc x α hx hxα ↦ ?_⟩
  have hL := NeZero.pos L
  have hM0 : 0 < M := by omega
  have hlev : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      ∀ y, Multiscale.torusNatDist y x ≤ 2 → coverBump (M * L ^ γ.1) γ.2 y ≠ 0 →
        Multiscale.layer k Ω x ≤ γ.1 + 1 := fun γ hγ y hy hb ↦ by
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hγ
    have hm : 0 < M * L ^ γ.1 := Nat.mul_pos hM0 (pow_pos hL _)
    exact (hΩ.layer_le_add_one_of_mem_coverCentres hM0 hϱ (by omega) hγ.2
      (mem_torusBox_of_coverBump_ne_zero hm hb) hx hy).1
  have hxx : Multiscale.torusNatDist x x ≤ 2 := by simp [Multiscale.torusNatDist]
  have hxu : Multiscale.torusNatDist (x + Pi.single α 1) x ≤ 2 :=
    (sum_circleDist_add_single_sub_le x α).trans (by norm_num)
  have ha0 : 0 ≤ Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by positivity
  have ha : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      coverBump (M * L ^ γ.1) γ.2 x ≠ 0 ∨ coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) ≠ 0 →
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) - coverBump (M * L ^ γ.1) γ.2 x| ≤
        Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := fun γ hγ hP ↦ by
    have hi : Multiscale.layer k Ω x ≤ γ.1 + 1 := by
      rcases hP with h | h
      · exact hlev γ hγ x hxx h
      · exact hlev γ hγ _ hxu h
    refine (hCb _ γ.2 _ x).trans ?_
    have hs : (∑ μ, (circleDist ((x + Pi.single α 1 : ι → ZMod (towerSize L N k)) μ - x μ) : ℝ))
        ≤ 1 := by exact_mod_cast sum_circleDist_add_single_sub_le x α
    calc Cb / ((M * L ^ γ.1 : ℕ) : ℝ) *
          ∑ μ, (circleDist ((x + Pi.single α 1 : ι → ZMod (towerSize L N k)) μ - x μ) : ℝ)
        ≤ Cb / ((M * L ^ γ.1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by rw [mul_one]; exact div_mul_pow_le_mul_div_mul_pow hCb0 hL hM0 hi
  have hmem : (j, c) ∈ (range (k + 1) ×ˢ univ).filter
      (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) := by
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true]
    exact ⟨by omega, hc⟩
  have hfa : |coverBump (M * L ^ j) c (x + Pi.single α 1) - coverBump (M * L ^ j) c x| ≤
      Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
    by_cases hP : coverBump (M * L ^ j) c x ≠ 0 ∨ coverBump (M * L ^ j) c (x + Pi.single α 1) ≠ 0
    · exact ha (j, c) hmem hP
    · push Not at hP
      rw [hP.1, hP.2, sub_zero, abs_zero]; exact ha0
  have hν : #(((range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
      fun γ ↦ coverBump (M * L ^ γ.1) γ.2 x ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) ≠ 0) ≤ 3 * 2 ^ Fintype.card ι := by
    refine (card_le_card (monotone_filter_right _ fun γ _ hP ↦ ?_)).trans
      (hΩ.card_filter_coverBump_ne_zero_le hM hMN hϱ hx)
    rcases hP with h | h
    · exact ⟨x, hxx, h⟩
    · exact ⟨_, hxu, h⟩
  have hW : ∀ y, y ∈ Ω 0 → (1 / 2 : ℝ) ≤ ∑ β ∈ (range (k + 1) ×ˢ univ).filter
      (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1), coverBump (M * L ^ β.1) β.2 y ^ 2 :=
    fun y hy ↦ by
      rw [← coverWeight_eq_sum_filter]
      linarith [one_le_coverWeight hΩ hM0 hMN hN hy]
  have h := hCh ((range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1))
    (fun β y ↦ coverBump (M * L ^ β.1) β.2 y) (coverBump (M * L ^ j) c) x (Pi.single α 1)
    (3 * 2 ^ Fintype.card ι) _
    (fun γ _ y ↦ by
      rw [abs_of_nonneg (coverBump_nonneg _ _ _)]; exact coverBump_le_one _ _ _)
    hν ha (by rw [abs_of_nonneg (coverBump_nonneg _ _ _)]; exact coverBump_le_one _ _ _) hfa
    (hW x hx) (hW _ hxα)
  beta_reduce at h
  have e1 : ∀ y, coverCutoff L N k M Ω j c y = coverBump (M * L ^ j) c y /
      √(∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
        coverBump (M * L ^ β.1) β.2 y ^ 2) := fun y ↦ by
    rw [coverCutoff, coverWeight_eq_sum_filter]
  rw [e1, e1]
  refine h.trans_eq ?_
  ring

/-- **The squared scale of a cube near a site**: for `j(x) ≤ j' + 1`,
`C / (M L^{j'})² ≤ C L² / (M L^{j(x)})²` (`0 ≤ C`). -/
theorem div_mul_pow_sq_le_mul_div_mul_pow_sq {C : ℝ} (hC : 0 ≤ C) {L M i j' : ℕ} (hL : 0 < L)
    (hM : 0 < M) (hij : i ≤ j' + 1) :
    C / ((M * L ^ j' : ℕ) : ℝ) ^ 2 ≤ C * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ i) ^ 2 := by
  have h1 := div_mul_pow_le_mul_div_mul_pow zero_le_one hL hM hij
  have h0 : (0 : ℝ) ≤ 1 / ((M * L ^ j' : ℕ) : ℝ) := by positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  rw [div_pow, one_pow, one_mul, div_pow] at h2
  calc C / ((M * L ^ j' : ℕ) : ℝ) ^ 2 = C * (1 / ((M * L ^ j' : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ C * ((L : ℝ) ^ 2 / (M * (L : ℝ) ^ i) ^ 2) := mul_le_mul_of_nonneg_left h2 hC
    _ = _ := by ring

/-- **Mixed second differences of the normalised cutoffs of `𝒟`** (the input
`|Δh_□| = O(M^{-2})` of CMP 96 (2.39)–(2.44), CMP 99b (3.88)–(3.89),
`balaban1985-2/sections/C. Generalized Random Walk Expansions.md:29`, for the corrected cutoffs
`ĥ_□ = b_□ / √W` of rs61 (3.1), NOT the source's `h_□`): one `C ≥ 0` (for each `ι`) such that for
every domain sequence with `13 |ι| M L < ϱ`, `5 ≤ M`, `M ∣ N`, `2M ≤ N`, every cube `c ∈ 𝒟_j`,
`j ≤ k`, and every stencil `x, x + e_α, x + e_β, x + e_α + e_β` in `Ω₀` (`α = β` included),
`|ĥ_c(x + e_α + e_β) − ĥ_c(x + e_α) − ĥ_c(x + e_β) + ĥ_c(x)| ≤ C L² / (M L^{j(x)})²`
(rs61 (3.6); the source prints no constant). -/
theorem exists_abs_coverCutoff_second_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 2 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ →
      ∀ {j : ℕ} {c : ι → ZMod (towerSize L N k)}, j ≤ k → c ∈ coverCentres L N k M Ω j →
      ∀ (x : ι → ZMod (towerSize L N k)) (α β : ι), x ∈ Ω 0 → x + Pi.single α 1 ∈ Ω 0 →
      x + Pi.single β 1 ∈ Ω 0 → x + Pi.single α 1 + Pi.single β 1 ∈ Ω 0 →
      |coverCutoff L N k M Ω j c (x + Pi.single α 1 + Pi.single β 1) -
          coverCutoff L N k M Ω j c (x + Pi.single α 1) -
          coverCutoff L N k M Ω j c (x + Pi.single β 1) + coverCutoff L N k M Ω j c x| ≤
        C * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_div_sqrt_sum_sq_second_le
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_coverBump_sub_le (ι := ι)
  obtain ⟨Cb2, hCb20, hCb2⟩ := exists_abs_coverBump_second_le (ι := ι)
  refine ⟨Ch * ((3 * 2 ^ Fintype.card ι : ℕ) + 1) ^ 2 * (Cb2 + Cb ^ 2), by positivity,
    fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ {j c} hjk hc x α β hx hxα hxβ hxαβ ↦ ?_⟩
  have hL := NeZero.pos L
  have hM0 : 0 < M := by omega
  set i := Multiscale.layer k Ω x
  set a : ℝ := Cb * L / (M * (L : ℝ) ^ i)
  set e : ℝ := Cb2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ i) ^ 2
  have ha0 : 0 ≤ a := by positivity
  have he0 : 0 ≤ e := by positivity
  have hlev : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      ∀ y, Multiscale.torusNatDist y x ≤ 2 → coverBump (M * L ^ γ.1) γ.2 y ≠ 0 →
        i ≤ γ.1 + 1 := fun γ hγ y hy hb ↦ by
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hγ
    have hm : 0 < M * L ^ γ.1 := Nat.mul_pos hM0 (pow_pos hL _)
    exact (hΩ.layer_le_add_one_of_mem_coverCentres hM0 hϱ (by omega) hγ.2
      (mem_torusBox_of_coverBump_ne_zero hm hb) hx hy).1
  have hxx : Multiscale.torusNatDist x x ≤ 2 := by simp [Multiscale.torusNatDist]
  have hxu : Multiscale.torusNatDist (x + Pi.single α 1) x ≤ 2 :=
    (sum_circleDist_add_single_sub_le x α).trans (by norm_num)
  have hxv : Multiscale.torusNatDist (x + Pi.single β 1) x ≤ 2 :=
    (sum_circleDist_add_single_sub_le x β).trans (by norm_num)
  have hxuv := torusNatDist_add_single_add_single_le x α β
  have hedge : ∀ γ : ℕ × (ι → ZMod (towerSize L N k)), i ≤ γ.1 + 1 →
      ∀ (y : ι → ZMod (towerSize L N k)) (δ : ι),
      |coverBump (M * L ^ γ.1) γ.2 (y + Pi.single δ 1) - coverBump (M * L ^ γ.1) γ.2 y| ≤ a :=
    fun γ hi y δ ↦ by
      refine (hCb _ γ.2 _ y).trans ?_
      have hs : (∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ))
          ≤ 1 := by exact_mod_cast sum_circleDist_add_single_sub_le y δ
      calc Cb / ((M * L ^ γ.1 : ℕ) : ℝ) *
            ∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ)
          ≤ Cb / ((M * L ^ γ.1 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := by rw [mul_one]; exact div_mul_pow_le_mul_div_mul_pow hCb0 hL hM0 hi
  have hsec : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      i ≤ γ.1 + 1 →
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) -
          coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) -
          coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) + coverBump (M * L ^ γ.1) γ.2 x| ≤ e :=
    fun γ hγ hi ↦ by
      simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hγ
      have hm : 0 < M * L ^ γ.1 := Nat.mul_pos hM0 (pow_pos hL _)
      have hn : 6 * (M * L ^ γ.1) + 20 ≤ 5 * towerSize L N k := by
        refine le_trans ?_ (le_of_eq (congrArg (5 * ·) (towerSize_eq (L := L) (N := N) k).symm))
        have h1 : M * L ^ γ.1 ≤ M * L ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))
        have h2 : M ≤ M * L ^ k := Nat.le_mul_of_pos_right _ (pow_pos hL _)
        have h3 : 2 * M * L ^ k ≤ N * L ^ k := Nat.mul_le_mul_right _ hN
        nlinarith
      exact (hCb2 _ hm hn γ.2 x α β).trans
        (div_mul_pow_sq_le_mul_div_mul_pow_sq hCb20 hL hM0 hi)
  have hact : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      (coverBump (M * L ^ γ.1) γ.2 x ≠ 0 ∨ coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) ≠ 0) → i ≤ γ.1 + 1 :=
    fun γ hγ hP ↦ by
      rcases hP with h | h | h | h
      · exact hlev γ hγ _ hxx h
      · exact hlev γ hγ _ hxu h
      · exact hlev γ hγ _ hxv h
      · exact hlev γ hγ _ hxuv h
  have hbd : ∀ γ ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
      (coverBump (M * L ^ γ.1) γ.2 x ≠ 0 ∨ coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) ≠ 0) →
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) - coverBump (M * L ^ γ.1) γ.2 x| ≤ a ∧
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) - coverBump (M * L ^ γ.1) γ.2 x| ≤ a ∧
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) -
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1)| ≤ a ∧
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) -
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1)| ≤ a ∧
      |coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) -
          coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) -
          coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) + coverBump (M * L ^ γ.1) γ.2 x| ≤ e :=
    fun γ hγ hP ↦ by
      have hi := hact γ hγ hP
      refine ⟨hedge γ hi x α, hedge γ hi x β, hedge γ hi _ β, ?_, hsec γ hγ hi⟩
      rw [add_right_comm x]
      exact hedge γ hi _ α
  have hmem : (j, c) ∈ (range (k + 1) ×ˢ univ).filter
      (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) := by
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true]
    exact ⟨by omega, hc⟩
  have hf : (|coverBump (M * L ^ j) c (x + Pi.single α 1) - coverBump (M * L ^ j) c x| ≤ a ∧
      |coverBump (M * L ^ j) c (x + Pi.single β 1) - coverBump (M * L ^ j) c x| ≤ a) ∧
      |coverBump (M * L ^ j) c (x + Pi.single α 1 + Pi.single β 1) -
          coverBump (M * L ^ j) c (x + Pi.single α 1) -
          coverBump (M * L ^ j) c (x + Pi.single β 1) + coverBump (M * L ^ j) c x| ≤ e := by
    by_cases hP : coverBump (M * L ^ j) c x ≠ 0 ∨ coverBump (M * L ^ j) c (x + Pi.single α 1) ≠ 0 ∨
        coverBump (M * L ^ j) c (x + Pi.single β 1) ≠ 0 ∨
        coverBump (M * L ^ j) c (x + Pi.single α 1 + Pi.single β 1) ≠ 0
    · obtain ⟨h1, h2, -, -, h5⟩ := hbd _ hmem hP
      exact ⟨⟨h1, h2⟩, h5⟩
    · push Not at hP
      obtain ⟨h0, h1, h2, h3⟩ := hP
      simp only [h0, h1, h2, h3, sub_zero, add_zero, abs_zero]
      exact ⟨⟨ha0, ha0⟩, he0⟩
  have hν : #(((range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
      fun γ ↦ coverBump (M * L ^ γ.1) γ.2 x ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single β 1) ≠ 0 ∨
        coverBump (M * L ^ γ.1) γ.2 (x + Pi.single α 1 + Pi.single β 1) ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := by
    refine (card_le_card (monotone_filter_right _ fun γ _ hP ↦ ?_)).trans
      (hΩ.card_filter_coverBump_ne_zero_le hM hMN hϱ hx)
    rcases hP with h | h | h | h
    · exact ⟨x, hxx, h⟩
    · exact ⟨_, hxu, h⟩
    · exact ⟨_, hxv, h⟩
    · exact ⟨_, hxuv, h⟩
  have hW : ∀ y, y ∈ Ω 0 → (1 / 2 : ℝ) ≤ ∑ β ∈ (range (k + 1) ×ˢ univ).filter
      (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1), coverBump (M * L ^ β.1) β.2 y ^ 2 :=
    fun y hy ↦ by
      rw [← coverWeight_eq_sum_filter]
      linarith [one_le_coverWeight hΩ hM0 hMN hN hy]
  have h := hCh ((range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1))
    (fun β y ↦ coverBump (M * L ^ β.1) β.2 y) (coverBump (M * L ^ j) c) x (Pi.single α 1)
    (Pi.single β 1) (3 * 2 ^ Fintype.card ι) a e
    (fun γ _ y ↦ by
      rw [abs_of_nonneg (coverBump_nonneg _ _ _)]; exact coverBump_le_one _ _ _)
    hν hbd (by rw [abs_of_nonneg (coverBump_nonneg _ _ _)]; exact coverBump_le_one _ _ _)
    hf.1.1 hf.1.2 hf.2 (hW x hx) (hW _ hxα) (hW _ hxβ) (hW _ hxαβ)
  beta_reduce at h
  have e1 : ∀ y, coverCutoff L N k M Ω j c y = coverBump (M * L ^ j) c y /
      √(∑ β ∈ (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1),
        coverBump (M * L ^ β.1) β.2 y ^ 2) := fun y ↦ by
    rw [coverCutoff, coverWeight_eq_sum_filter]
  rw [e1, e1, e1, e1]
  refine h.trans_eq ?_
  simp only [a, e]
  ring

omit [LinearOrder ι] [NeZero L] [NeZero N] in
variable (L N k M) in
/-- **The repaired raw bumps** of rs62 (3.7) (the corrected construction of the modification at
a root of CMP 99b p. 411, `balaban1985-2/sections/C. Generalized Random Walk Expansions.md:91`,
NOT the source's `h′`: row CMP99b-p412) at a root `c` of level `j`, a parent `p` of level `j + 1`
and the `K`-th modification: `none ↦ b̂₀ = 1 − (1 − b_p)(1 − χ)`, `some β ↦ b̂_β = (1 − χ) b_β`,
with `b_p = ∏_μ θ_{(K+3/4) m_p, (K+1) m_p}(|x_μ − p_μ|)` (`m_p = M L^{j+1}`),
`χ = ∏_μ θ_{3m/4, 7m/8}(|x_μ − c_μ|)` (`m = M L^j`) and `b_β` the bump of the cube `β`. Over
`insertNone` of the surviving cubes their square sum is the repaired weight of
`one_half_le_repairedWeight` (`sum_insertNone_repairedBump_sq`). -/
noncomputable def repairedBump (j K : ℕ) (c p : ι → ZMod (towerSize L N k)) :
    Option (ℕ × (ι → ZMod (towerSize L N k))) → (ι → ZMod (towerSize L N k)) → ℝ
  | none, x => 1 - (1 - torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x) *
      (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x)
  | some β, x => (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
      (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x) * coverBump (M * L ^ β.1) β.2 x

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The repaired weight is the square sum of the repaired bumps** over `insertNone` of the
surviving cubes: the expression of `one_half_le_repairedWeight`. -/
theorem sum_insertNone_repairedBump_sq (j K : ℕ) (c p : ι → ZMod (towerSize L N k))
    (S : Finset (ℕ × (ι → ZMod (towerSize L N k)))) (x : ι → ZMod (towerSize L N k)) :
    ∑ γ ∈ insertNone S, repairedBump L N k M j K c p γ x ^ 2 =
      (1 - (1 - torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
        ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x) *
        (1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
          c x)) ^ 2 +
      ∑ β ∈ S, ((1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
        (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x) * coverBump (M * L ^ β.1) β.2 x) ^ 2 := by
  rw [sum_insertNone]
  rfl

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The repaired bumps take values in `[0, 1]`.** -/
theorem repairedBump_mem_Icc (j K : ℕ) (c p : ι → ZMod (towerSize L N k))
    (γ : Option (ℕ × (ι → ZMod (towerSize L N k)))) (x : ι → ZMod (towerSize L N k)) :
    repairedBump L N k M j K c p γ x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := torusRadialBump_mem_Icc (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
    (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x
  cases γ with
  | none =>
    obtain ⟨g0, g1⟩ := torusRadialBump_mem_Icc ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x
    refine ⟨?_, ?_⟩ <;> simp only [repairedBump] <;> nlinarith
  | some β =>
    have b0 := coverBump_nonneg (M * L ^ β.1) β.2 x
    have b1 := coverBump_le_one (M * L ^ β.1) β.2 x
    refine ⟨?_, ?_⟩ <;> simp only [repairedBump] <;> nlinarith

/-- **A site near an enlarged cube of `𝒟_{j'}` has layer at most `j' + 1`** (the separation,
CMP 96 (2.2)): for a domain sequence with `13 |ι| M L < ϱ`, `0 < M`, a cube `c' ∈ 𝒟_{j'}`,
`j' ≤ k`, a radius `r ≤ 5 M L^{j'}`, a site `y ∈ c' + [−r, r)^ι` and `x ∈ Ω₀` within
`ℓ¹` distance `2` of `y`: `j(x) ≤ j' + 1`. The cube's big block lies in `Λ_{j'}`. -/
theorem IsDomainSequence.layer_le_add_one_of_mem_torusBox [Nonempty ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hM : 0 < M) (hϱ : 13 * Fintype.card ι * M * L < ϱ)
    {j' : ℕ} (hj'k : j' ≤ k) {c' x y : ι → ZMod (towerSize L N k)}
    (hc' : c' ∈ coverCentres L N k M Ω j') {r : ℕ} (hr5 : r ≤ 5 * (M * L ^ j'))
    (hy : y ∈ torusBox (c' - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r))
    (hx : x ∈ Ω 0) (hxy : Multiscale.torusNatDist y x ≤ 2) :
    Multiscale.layer k Ω x ≤ j' + 1 := by
  have hL := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hιR : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hϱ0 : 0 < ϱ := lt_of_le_of_lt (by positivity) hϱ
  have hlk := Multiscale.layer_le k Ω x
  by_contra hlt
  push Not at hlt
  obtain ⟨-, ε, hε, hsub⟩ := mem_coverCentres.1 hc'
  have hm : 0 < M * L ^ j' := Nat.mul_pos hM (pow_pos hL _)
  have hb : c' + ε ∈ torusBox (c' + ε) (M * L ^ j') := by
    rw [mem_torusBox_iff_val]
    intro μ
    simpa using hm
  have hb0 := (mem_filter.1 (hsub hb)).2
  rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le _ _)] at hb0
  obtain ⟨hb0z, hb0l⟩ := hb0
  have hz : c' + ε ∉ Ω (j' + 1) := fun h ↦ by
    have := (hΩ.mem_iff_le_layer (by omega) hb0z).1 h
    omega
  have hxj : x ∈ Ω (j' + 1 + 1) := (hΩ.mem_iff_le_layer (by omega) hx).2 (by omega)
  have h1 : ϱ * L ^ (j' + 1) < (Multiscale.torusNatDist (c' + ε) x : ℝ) := by
    rw [Multiscale.torusNatDist_eq_dist]
    exact hΩ.separated (j' + 1) (by omega) _ hz x hxj
  have hzc := torusBox_add_subset_torusBox_sub hε hb
  have hzy : Multiscale.torusNatDist (c' + ε) y ≤ Fintype.card ι * (M * L ^ j' + r) := by
    refine (Multiscale.torusNatDist_triangle (c' + ε) c' y).trans ?_
    rw [mul_add, Multiscale.torusNatDist, Multiscale.torusNatDist, ← sum_add_distrib]
    have := sum_le_card_nsmul univ (fun μ ↦ ((c' + ε) μ - c' μ).valMinAbs.natAbs +
      (c' μ - y μ).valMinAbs.natAbs) (M * L ^ j' + r) fun μ _ ↦
        add_le_add (circleDist_sub_le_of_mem_torusBox hzc μ).1
          (circleDist_sub_le_of_mem_torusBox hy μ).2
    rw [card_univ, smul_eq_mul, mul_add] at this
    exact this
  have h2 : (Multiscale.torusNatDist (c' + ε) x : ℝ) ≤
      Fintype.card ι * (6 * (M * L ^ j')) + 2 := by
    have h := (Multiscale.torusNatDist_triangle (c' + ε) y x).trans (add_le_add hzy hxy)
    have h' : Fintype.card ι * (M * L ^ j' + r) + 2 ≤ Fintype.card ι * (6 * (M * L ^ j')) + 2 :=
      by gcongr; omega
    exact_mod_cast h.trans h'
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ j' := one_le_pow₀ hLR
  have h3 : ϱ * (L : ℝ) ^ j' ≤ ϱ * (L : ℝ) ^ (j' + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLR (Nat.le_succ _)) hϱ0.le
  have h4 : 13 * Fintype.card ι * M * L * (L : ℝ) ^ j' ≤ ϱ * (L : ℝ) ^ j' :=
    mul_le_mul_of_nonneg_right hϱ.le (by positivity)
  have h5 : (1 : ℝ) ≤ Fintype.card ι * M * (L : ℝ) ^ j' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hιR hMR) hP
  have h6 := mul_le_mul_of_nonneg_left hLR
    (by positivity : (0 : ℝ) ≤ 13 * Fintype.card ι * M * (L : ℝ) ^ j')
  linarith

/-- **Unit-step differences of a radial transition about a cube of `𝒟`** (the root cutoff and the
inserted bump of rs62 (3.7)): one `C ≥ 0` (for each `ι`) such that for a domain sequence with
`13 |ι| M L < ϱ`, `0 < M`, a cube `c' ∈ 𝒟_{j'}` (`j' ≤ k`), `0 ≤ a < b ≤ r ≤ 5 M L^{j'}` with
`M L^{j'} ≤ 8 (b − a)`, a site `x ∈ Ω₀` and a unit step `y → y + e_δ`, `|y − x|₁ ≤ 1`:
`|B(y + e_δ) − B(y)| ≤ C L / (M L^{j(x)})`, `B = ∏_μ θ_{a,b}(|· − c'_μ|)`. `B` vanishes off
`c' + [−r, r)^ι`, where `j(x) ≤ j' + 1` (`IsDomainSequence.layer_le_add_one_of_mem_torusBox`). -/
theorem exists_abs_torusRadialBump_sub_le_of_mem_coverCentres [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 0 < M →
      13 * Fintype.card ι * M * L < ϱ → ∀ {j' : ℕ} {c' : ι → ZMod (towerSize L N k)}, j' ≤ k →
      c' ∈ coverCentres L N k M Ω j' → ∀ {a b : ℝ} {r : ℕ}, a < b → b ≤ r →
      r ≤ 5 * (M * L ^ j') → ((M * L ^ j' : ℕ) : ℝ) ≤ 8 * (b - a) →
      ∀ (x y : ι → ZMod (towerSize L N k)) (δ : ι), x ∈ Ω 0 → Multiscale.torusNatDist y x ≤ 1 →
      |torusRadialBump a b c' (y + Pi.single δ 1) - torusRadialBump a b c' y| ≤
        C * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
  obtain ⟨Cr, hCr0, hCr⟩ := exists_abs_torusRadialBump_sub_le (ι := ι)
  refine ⟨8 * Cr, by positivity, fun {L N k M} _ _ {ϱ Ω} hΩ hM hϱ {j' c'} hj'k hc' {a b r} hab
    hbr hr5 hw x y δ hx hy ↦ ?_⟩
  have hL := NeZero.pos L
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  by_cases h0 : torusRadialBump a b c' y = 0 ∧ torusRadialBump a b c' (y + Pi.single δ 1) = 0
  · rw [h0.1, h0.2, sub_zero, abs_zero]; positivity
  have hz : Multiscale.torusNatDist (y + Pi.single δ 1) x ≤ 2 :=
    (Multiscale.torusNatDist_triangle _ y x).trans
      (add_le_add (sum_circleDist_add_single_sub_le y δ) hy)
  obtain ⟨w, hwx, hw0⟩ : ∃ w, Multiscale.torusNatDist w x ≤ 2 ∧ torusRadialBump a b c' w ≠ 0 := by
    rcases not_and_or.1 h0 with h | h
    · exact ⟨y, hy.trans one_le_two, h⟩
    · exact ⟨_, hz, h⟩
  have hi := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hj'k hc' hr5
    (mem_torusBox_of_torusRadialBump_ne_zero hab.le hbr hw0) hx hwx
  have hs : (∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ))
      ≤ 1 := by exact_mod_cast sum_circleDist_add_single_sub_le y δ
  have hm : (0 : ℝ) < ((M * L ^ j' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM (pow_pos hL _)
  refine (hCr hab c' _ y).trans ?_
  calc Cr / (b - a) *
        ∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ)
      ≤ Cr / (b - a) * 1 := mul_le_mul_of_nonneg_left hs (div_nonneg hCr0 (by linarith))
    _ = 8 * Cr / (8 * (b - a)) := by field_simp
    _ ≤ 8 * Cr / ((M * L ^ j' : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hm hw
    _ ≤ _ := div_mul_pow_le_mul_div_mul_pow (by positivity) hL hM hi

/-- **Mixed second differences of a radial transition about a cube of `𝒟`**: one `C ≥ 0` (for
each `ι`) such that, in the setting of `exists_abs_torusRadialBump_sub_le_of_mem_coverCentres`
with `0 ≤ a` and `2b + 4 ≤ n` (`n` the side of the torus), at every stencil
`x, x + e_α, x + e_β, x + e_α + e_β` with `x ∈ Ω₀`:
`|B(x + e_α + e_β) − B(x + e_α) − B(x + e_β) + B(x)| ≤ C L² / (M L^{j(x)})²`. -/
theorem exists_abs_torusRadialBump_second_le_of_mem_coverCentres [Nonempty ι] :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 0 < M →
      13 * Fintype.card ι * M * L < ϱ → ∀ {j' : ℕ} {c' : ι → ZMod (towerSize L N k)}, j' ≤ k →
      c' ∈ coverCentres L N k M Ω j' → ∀ {a b : ℝ} {r : ℕ}, 0 ≤ a → a < b → b ≤ r →
      r ≤ 5 * (M * L ^ j') → ((M * L ^ j' : ℕ) : ℝ) ≤ 8 * (b - a) →
      2 * b + 4 ≤ (towerSize L N k : ℝ) →
      ∀ (x : ι → ZMod (towerSize L N k)) (α β : ι), x ∈ Ω 0 →
      |torusRadialBump a b c' (x + Pi.single α 1 + Pi.single β 1) -
          torusRadialBump a b c' (x + Pi.single α 1) - torusRadialBump a b c' (x + Pi.single β 1) +
          torusRadialBump a b c' x| ≤
        C * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
  obtain ⟨Cr, hCr0, hCr⟩ := exists_abs_torusRadialBump_second_le (ι := ι)
  refine ⟨64 * Cr, by positivity, fun {L N k M} _ _ {ϱ Ω} hΩ hM hϱ {j' c'} hj'k hc' {a b r} ha
    hab hbr hr5 hw hn x α β hx ↦ ?_⟩
  have hL := NeZero.pos L
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  by_cases h0 : torusRadialBump a b c' x = 0 ∧ torusRadialBump a b c' (x + Pi.single α 1) = 0 ∧
      torusRadialBump a b c' (x + Pi.single β 1) = 0 ∧
      torusRadialBump a b c' (x + Pi.single α 1 + Pi.single β 1) = 0
  · rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; simp only [sub_zero, add_zero, abs_zero]; positivity
  obtain ⟨w, hwx, hw0⟩ : ∃ w, Multiscale.torusNatDist w x ≤ 2 ∧ torusRadialBump a b c' w ≠ 0 := by
    simp only [not_and_or] at h0
    rcases h0 with h | h | h | h
    · exact ⟨x, by simp [Multiscale.torusNatDist], h⟩
    · exact ⟨_, (sum_circleDist_add_single_sub_le x α).trans (by norm_num), h⟩
    · exact ⟨_, (sum_circleDist_add_single_sub_le x β).trans (by norm_num), h⟩
    · exact ⟨_, torusNatDist_add_single_add_single_le x α β, h⟩
  have hi := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ hj'k hc' hr5
    (mem_torusBox_of_torusRadialBump_ne_zero hab.le hbr hw0) hx hwx
  have hm : (0 : ℝ) < ((M * L ^ j' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM (pow_pos hL _)
  have hw2 : ((M * L ^ j' : ℕ) : ℝ) ^ 2 ≤ 64 * (b - a) ^ 2 :=
    (pow_le_pow_left₀ hm.le hw 2).trans_eq (by ring)
  refine (hCr ha hab hn c' x α β).trans ?_
  calc Cr / (b - a) ^ 2 = 64 * Cr / (64 * (b - a) ^ 2) := by
        have : (b - a) ≠ 0 := by linarith
        field_simp
    _ ≤ 64 * Cr / ((M * L ^ j' : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hw2
    _ ≤ _ := div_mul_pow_sq_le_mul_div_mul_pow_sq (by positivity) hL hM hi

/-- **Unit-step differences of the repaired bumps** (rs62 (3.11)–(3.12), the corrected
construction, NOT a source statement): one `C ≥ 0` (for each `ι`) such that for every domain
sequence with `13 |ι| M L < ϱ`, `0 < M`, a root `c ∈ 𝒟_j`, a parent `p ∈ 𝒟_{j+1}` (`j + 1 ≤ k`),
`K ≤ 4`, a site `x ∈ Ω₀` and a unit step `y → y + e_δ` with `|y − x|₁ ≤ 1`, the repaired bump `γ`
(for `γ = some β` of level `j(x) − 1` or more) changes by at most `C L / (M L^{j(x)})`. The root
cutoff moves only near the root cube and the inserted bump only near the parent's enlarged cube,
where the layer of `x` is at most `j + 1`, resp. `j + 2` (the separation). -/
theorem exists_abs_repairedBump_sub_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 0 < M →
      13 * Fintype.card ι * M * L < ϱ → ∀ {j K : ℕ}, K ≤ 4 → j + 1 ≤ k →
      ∀ {c p : ι → ZMod (towerSize L N k)}, c ∈ coverCentres L N k M Ω j →
      p ∈ coverCentres L N k M Ω (j + 1) →
      ∀ (γ : Option (ℕ × (ι → ZMod (towerSize L N k)))) (x y : ι → ZMod (towerSize L N k))
        (δ : ι), x ∈ Ω 0 → Multiscale.torusNatDist y x ≤ 1 →
      (∀ β, γ = some β → Multiscale.layer k Ω x ≤ β.1 + 1) →
      |repairedBump L N k M j K c p γ (y + Pi.single δ 1) - repairedBump L N k M j K c p γ y| ≤
        C * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_torusRadialBump_sub_le_of_mem_coverCentres (ι := ι)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_coverBump_sub_le (ι := ι)
  refine ⟨2 * Cg + Cb, by positivity, fun {L N k M} _ _ {ϱ Ω} hΩ hM hϱ {j K} hK hjk {c p} hc hp
    γ x y δ hx hy hlev ↦ ?_⟩
  have hL := NeZero.pos L
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hs : (∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ))
      ≤ 1 := by exact_mod_cast sum_circleDist_add_single_sub_le y δ
  have hm : (0 : ℝ) ≤ ((M * L ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmp : (0 : ℝ) ≤ ((M * L ^ (j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the root cutoff
  have hχ := hCg hΩ hM hϱ (by omega) hc (a := 3 / 4 * ((M * L ^ j : ℕ) : ℝ))
    (b := 7 / 8 * ((M * L ^ j : ℕ) : ℝ)) (r := M * L ^ j)
    (by have : (0 : ℝ) < ((M * L ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM (pow_pos hL _)
        linarith) (by linarith) (by omega) (by linarith) x y δ hx hy
  -- the inserted bump
  have hb := hCg hΩ hM hϱ hjk hp (a := (K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
    (b := (K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) (r := (K + 1) * (M * L ^ (j + 1)))
    (by have : (0 : ℝ) < ((M * L ^ (j + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hM (pow_pos hL _)
        nlinarith) (by push_cast; exact le_rfl) (Nat.mul_le_mul_right _ (by omega))
    (by nlinarith) x y δ hx hy
  have hsplit : (2 * Cg + Cb) * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) =
      Cg * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) +
        Cg * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) +
        Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by ring
  have hCbD : 0 ≤ Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by positivity
  have hCgD : 0 ≤ Cg * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by positivity
  obtain ⟨χ0, χ1⟩ := torusRadialBump_mem_Icc (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
    (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c (y + Pi.single δ 1)
  cases γ with
  | none =>
    obtain ⟨p0, p1⟩ := torusRadialBump_mem_Icc ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p y
    simp only [repairedBump]
    generalize torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p (y + Pi.single δ 1) = P₁ at hb ⊢
    generalize torusRadialBump ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p y = P₀ at hb p0 p1 ⊢
    generalize torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
      c (y + Pi.single δ 1) = Q₁ at hχ χ0 χ1 ⊢
    generalize torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
      c y = Q₀ at hχ ⊢
    have e : 1 - (1 - P₁) * (1 - Q₁) - (1 - (1 - P₀) * (1 - Q₀)) =
        (1 - Q₁) * (P₁ - P₀) + (1 - P₀) * (Q₁ - Q₀) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q₁),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - P₀)]
    have h1 := mul_le_mul (by linarith : 1 - Q₁ ≤ 1) hb (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (by linarith : 1 - P₀ ≤ 1) hχ (abs_nonneg _) zero_le_one
    linarith
  | some β =>
    have hi := hlev β rfl
    have hbβ : |coverBump (M * L ^ β.1) β.2 (y + Pi.single δ 1) - coverBump (M * L ^ β.1) β.2 y| ≤
        Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
      refine (hCb _ β.2 _ y).trans ?_
      calc Cb / ((M * L ^ β.1 : ℕ) : ℝ) *
            ∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ)
          ≤ Cb / ((M * L ^ β.1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := by rw [mul_one]; exact div_mul_pow_le_mul_div_mul_pow hCb0 hL hM hi
    have b0 := coverBump_nonneg (M * L ^ β.1) β.2 y
    have b1 := coverBump_le_one (M * L ^ β.1) β.2 y
    simp only [repairedBump]
    generalize torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
      c (y + Pi.single δ 1) = Q₁ at hχ χ0 χ1 ⊢
    generalize torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ)) (7 / 8 * ((M * L ^ j : ℕ) : ℝ))
      c y = Q₀ at hχ ⊢
    generalize coverBump (M * L ^ β.1) β.2 (y + Pi.single δ 1) = B₁ at hbβ ⊢
    generalize coverBump (M * L ^ β.1) β.2 y = B₀ at hbβ b0 b1 ⊢
    have e : (1 - Q₁) * B₁ - (1 - Q₀) * B₀ = (1 - Q₁) * (B₁ - B₀) + B₀ * (Q₀ - Q₁) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q₁), abs_of_nonneg b0,
      abs_sub_comm Q₀]
    have h1 := mul_le_mul (by linarith : 1 - Q₁ ≤ 1) hbβ (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul b1 hχ (abs_nonneg _) zero_le_one
    linarith

/-- **First differences of the repaired cutoffs** `ĥ_γ = b̂_γ / √Ŵ` of rs62 (3.7) at the parent
selected by CMP 99b p. 411 (second case, `balaban1985-2/sections/C. Generalized Random Walk
Expansions.md:91`; the corrected construction, NOT the source's `h′`, row CMP99b-p412; rs62
(3.12) prints explicit constants, the source only `O(M^{-1})`, (3.89) `…md:29`): one `C ≥ 0`
(for each `ι`) such that for every domain sequence with `13 |ι| M L < ϱ`, `5 ≤ M`, `M ∣ N`,
`2M ≤ N`, every root `c ∈ 𝒟_j` whose `□̃` meets a cube of `𝒟_{j+1}`, every `ℓ¹`-closest parent
`p ∈ 𝒟_{j+1}` (`j + 1 ≤ k`, `K ≤ 4`, the hypotheses of `one_half_le_repairedWeight`), every
`γ ∈ insertNone S` (`S` the surviving cubes) and every unit step `x → x + e_α` in `Ω₀`,
`|ĥ_γ(x + e_α) − ĥ_γ(x)| ≤ C L / (M L^{j(x)})`. -/
theorem exists_abs_repairedBump_div_sqrt_sub_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 2 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ → ∀ {j K : ℕ}, K ≤ 4 → j + 1 ≤ k →
      ∀ {c p : ι → ZMod (towerSize L N k)}, c ∈ coverCentres L N k M Ω j →
      (∃ q ∈ coverCentres L N k M Ω (j + 1),
        (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
          (4 * (M * L ^ j)) ∩
          torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ (j + 1)))).Nonempty) →
      p ∈ coverCentres L N k M Ω (j + 1) →
      (∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
          ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ (j + 1))),
            Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y') →
      ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      ∀ (x : ι → ZMod (towerSize L N k)) (α : ι), x ∈ Ω 0 → x + Pi.single α 1 ∈ Ω 0 →
      |repairedBump L N k M j K c p γ (x + Pi.single α 1) /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' (x + Pi.single α 1) ^ 2) -
        repairedBump L N k M j K c p γ x /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' x ^ 2)| ≤
        C * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_div_sqrt_sum_sq_sub_le
  obtain ⟨Ce, hCe0, hCe⟩ := exists_abs_repairedBump_sub_le (ι := ι)
  refine ⟨Ch * ((3 * 2 ^ Fintype.card ι + 1 : ℕ) + 1) * Ce, by positivity,
    fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ {j K} hK hjk {c p} hc hq hp hclose γ₀ hγ₀ x α hx
      hxα ↦ ?_⟩
  have hL := NeZero.pos L
  have hM0 : 0 < M := by omega
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM0
    positivity
  have hSF : coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))) ⊆
      (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) :=
    filter_subset _ _
  have hxx : Multiscale.torusNatDist x x ≤ 1 := by simp [Multiscale.torusNatDist]
  have hxu : Multiscale.torusNatDist (x + Pi.single α 1) x ≤ 2 :=
    (sum_circleDist_add_single_sub_le x α).trans (by norm_num)
  have hlevS : ∀ β ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
      ∀ y, Multiscale.torusNatDist y x ≤ 2 → coverBump (M * L ^ β.1) β.2 y ≠ 0 →
        Multiscale.layer k Ω x ≤ β.1 + 1 := fun β hβ y hy hb ↦ by
    have hβ' := hSF hβ
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ'
    have hm : 0 < M * L ^ β.1 := Nat.mul_pos hM0 (pow_pos hL _)
    exact (hΩ.layer_le_add_one_of_mem_coverCentres hM0 hϱ (by omega) hβ'.2
      (mem_torusBox_of_coverBump_ne_zero hm hb) hx hy).1
  have hbne : ∀ (β : ℕ × (ι → ZMod (towerSize L N k))) (y : ι → ZMod (towerSize L N k)),
      repairedBump L N k M j K c p (some β) y ≠ 0 → coverBump (M * L ^ β.1) β.2 y ≠ 0 :=
    fun β y h ↦ (mul_ne_zero_iff.1 h).2
  have hact : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0 →
      ∀ β, γ = some β → Multiscale.layer k Ω x ≤ β.1 + 1 := fun γ hγ hP β hβ ↦ by
    subst hβ
    have hβS := some_mem_insertNone.1 hγ
    rcases hP with h | h
    · exact hlevS β hβS x (hxx.trans one_le_two) (hbne β x h)
    · exact hlevS β hβS _ hxu (hbne β _ h)
  have ha : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0 →
      |repairedBump L N k M j K c p γ (x + Pi.single α 1) - repairedBump L N k M j K c p γ x| ≤
        Ce * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := fun γ hγ hP ↦
    hCe hΩ hM0 hϱ hK hjk hc hp γ x x α hx hxx (hact γ hγ hP)
  have hfa : |repairedBump L N k M j K c p γ₀ (x + Pi.single α 1) -
      repairedBump L N k M j K c p γ₀ x| ≤ Ce * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by
    by_cases hP : repairedBump L N k M j K c p γ₀ x ≠ 0 ∨
        repairedBump L N k M j K c p γ₀ (x + Pi.single α 1) ≠ 0
    · exact ha γ₀ hγ₀ hP
    · push Not at hP
      rw [hP.1, hP.2, sub_zero, abs_zero]; positivity
  have hν : #((insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))))).filter
      fun γ ↦ repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0) ≤
      3 * 2 ^ Fintype.card ι + 1 := by
    refine (card_le_card (t := insertNone (((range (k + 1) ×ˢ univ).filter
      fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
        fun β ↦ ∃ y, Multiscale.torusNatDist y x ≤ 2 ∧ coverBump (M * L ^ β.1) β.2 y ≠ 0))
      fun γ hγ ↦ ?_).trans ?_
    · obtain ⟨hγS, hP⟩ := mem_filter.1 hγ
      cases γ with
      | none => exact none_mem_insertNone
      | some β =>
        refine some_mem_insertNone.2 (mem_filter.2 ⟨hSF (some_mem_insertNone.1 hγS), ?_⟩)
        rcases hP with h | h
        · exact ⟨x, hxx.trans one_le_two, hbne β x h⟩
        · exact ⟨_, hxu, hbne β _ h⟩
    · rw [card_insertNone]
      exact Nat.add_le_add_right (hΩ.card_filter_coverBump_ne_zero_le hM hMN hϱ hx) 1
  have hW : ∀ y, y ∈ Ω 0 → (1 / 2 : ℝ) ≤
      ∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
        repairedBump L N k M j K c p γ' y ^ 2 := fun y hy ↦ by
    rw [sum_insertNone_repairedBump_sq]
    exact (one_half_le_repairedWeight hΩ hM0 hMN hN hϱ hK hjk hc hq hp hclose hy).1
  have hb1 : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      ∀ y, |repairedBump L N k M j K c p γ y| ≤ 1 := fun γ _ y ↦ by
    obtain ⟨h0, h1⟩ := repairedBump_mem_Icc (M := M) j K c p γ y
    rw [abs_of_nonneg h0]; exact h1
  have h := hCh (insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))))
    (repairedBump L N k M j K c p) (repairedBump L N k M j K c p γ₀) x (Pi.single α 1)
    (3 * 2 ^ Fintype.card ι + 1) _ hb1 hν ha (hb1 γ₀ hγ₀ x) hfa (hW x hx) (hW _ hxα)
  refine h.trans_eq ?_
  ring

/-- **Mixed second differences of the repaired bumps** (rs62 (3.11)–(3.12), the corrected
construction, NOT a source statement): one `C ≥ 0` (for each `ι`) such that, in the setting of
`exists_abs_repairedBump_sub_le` with `5 ≤ M` and `11 M ≤ N` (the torus is large against the
enlarged parent cube), at every stencil `x, x + e_α, x + e_β, x + e_α + e_β` with `x ∈ Ω₀`
(`α = β` included) the repaired bump `γ` (for `γ = some β'` of level between `j(x) − 1` and `k`) has
`|Δ²b̂_γ| ≤ C L² / (M L^{j(x)})²` (`abs_one_sub_one_sub_mul_second_le`,
`abs_one_sub_mul_second_le`). -/
theorem exists_abs_repairedBump_second_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      11 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ → ∀ {j K : ℕ}, K ≤ 4 → j + 1 ≤ k →
      ∀ {c p : ι → ZMod (towerSize L N k)}, c ∈ coverCentres L N k M Ω j →
      p ∈ coverCentres L N k M Ω (j + 1) →
      ∀ (γ : Option (ℕ × (ι → ZMod (towerSize L N k)))) (x : ι → ZMod (towerSize L N k))
        (α β : ι), x ∈ Ω 0 →
      (∀ β', γ = some β' → Multiscale.layer k Ω x ≤ β'.1 + 1 ∧ β'.1 ≤ k) →
      |repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) -
          repairedBump L N k M j K c p γ (x + Pi.single α 1) -
          repairedBump L N k M j K c p γ (x + Pi.single β 1) +
          repairedBump L N k M j K c p γ x| ≤
        C * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_torusRadialBump_sub_le_of_mem_coverCentres (ι := ι)
  obtain ⟨Cg2, hCg20, hCg2⟩ := exists_abs_torusRadialBump_second_le_of_mem_coverCentres (ι := ι)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_coverBump_sub_le (ι := ι)
  obtain ⟨Cb2, hCb20, hCb2⟩ := exists_abs_coverBump_second_le (ι := ι)
  refine ⟨2 * Cg2 + 2 * Cg ^ 2 + 2 * Cg * Cb + Cb2, by positivity,
    fun {L N k M} _ _ {ϱ Ω} hΩ hM hN hϱ {j K} hK hjk {c p} hc hp γ x α β hx hlev ↦ ?_⟩
  have hL := NeZero.pos L
  have hM0 : 0 < M := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM0
    positivity
  have hxx : Multiscale.torusNatDist x x ≤ 1 := by simp [Multiscale.torusNatDist]
  have hxu : Multiscale.torusNatDist (x + Pi.single α 1) x ≤ 1 :=
    sum_circleDist_add_single_sub_le x α
  have hxv : Multiscale.torusNatDist (x + Pi.single β 1) x ≤ 1 :=
    sum_circleDist_add_single_sub_le x β
  have hcomm : x + Pi.single β 1 + Pi.single α 1 = x + Pi.single α 1 + Pi.single β 1 :=
    add_right_comm _ _ _
  -- the torus is large
  have hMk : ∀ j' ≤ k, ((M * L ^ j' : ℕ) : ℝ) ≤ M * (L : ℝ) ^ k := fun j' hj' ↦ by
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLR hj') (Nat.cast_nonneg _)
  have hn : (11 : ℝ) * M * (L : ℝ) ^ k ≤ (towerSize L N k : ℝ) := by
    rw [towerSize_eq]; push_cast
    have : (11 : ℝ) * M ≤ N := by exact_mod_cast hN
    nlinarith [pow_pos (show (0 : ℝ) < L by linarith) k]
  have hMLk : (5 : ℝ) ≤ M * (L : ℝ) ^ k := by
    have : (5 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [one_le_pow₀ (n := k) hLR]
  have hm : (0 : ℝ) < ((M * L ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM0 (pow_pos hL _)
  have hmp : (0 : ℝ) < ((M * L ^ (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hM0 (pow_pos hL _)
  have hmk := hMk j (by omega)
  have hmpk := hMk (j + 1) hjk
  -- the root cutoff `Q` and the inserted bump `P`
  have hQ := fun (y : ι → ZMod (towerSize L N k)) (δ : ι) (hy : Multiscale.torusNatDist y x ≤ 1) ↦
    hCg hΩ hM0 hϱ (by omega) hc (a := 3 / 4 * ((M * L ^ j : ℕ) : ℝ))
      (b := 7 / 8 * ((M * L ^ j : ℕ) : ℝ)) (r := M * L ^ j) (by linarith) (by linarith)
      (by omega) (by linarith) x y δ hx hy
  have hP := fun (y : ι → ZMod (towerSize L N k)) (δ : ι) (hy : Multiscale.torusNatDist y x ≤ 1) ↦
    hCg hΩ hM0 hϱ hjk hp (a := (K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      (b := (K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) (r := (K + 1) * (M * L ^ (j + 1)))
      (by nlinarith) (by push_cast; exact le_rfl) (Nat.mul_le_mul_right _ (by omega))
      (by nlinarith) x y δ hx hy
  have hQ2 := hCg2 hΩ hM0 hϱ (by omega) hc (a := 3 / 4 * ((M * L ^ j : ℕ) : ℝ))
    (b := 7 / 8 * ((M * L ^ j : ℕ) : ℝ)) (r := M * L ^ j) (by positivity) (by linarith)
    (by linarith) (by omega) (by linarith) (by nlinarith) x α β hx
  have hK' : (K : ℝ) ≤ 4 := by exact_mod_cast hK
  have hP2 := hCg2 hΩ hM0 hϱ hjk hp (a := (K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
    (b := (K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) (r := (K + 1) * (M * L ^ (j + 1)))
    (by positivity) (by nlinarith) (by push_cast; exact le_rfl)
    (Nat.mul_le_mul_right _ (by omega)) (by nlinarith) (by nlinarith) x α β hx
  have hQ32 := hQ (x + Pi.single β 1) α hxv
  have hP32 := hP (x + Pi.single β 1) α hxv
  rw [hcomm] at hQ32 hP32
  set A : ℝ := Cg * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x)
  have hA0 : 0 ≤ A := by positivity
  have hsq : A * A = Cg ^ 2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
    simp only [A]; ring
  have hT : 0 ≤ (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by positivity
  obtain ⟨Q₀0, Q₀1⟩ := torusRadialBump_mem_Icc (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
    (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x
  have hQ₀ : |1 - torusRadialBump (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
      (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  cases γ with
  | none =>
    obtain ⟨P₀0, P₀1⟩ := torusRadialBump_mem_Icc ((K + 3 / 4) * ((M * L ^ (j + 1) : ℕ) : ℝ))
      ((K + 1) * ((M * L ^ (j + 1) : ℕ) : ℝ)) p x
    obtain ⟨Q₃0, Q₃1⟩ := torusRadialBump_mem_Icc (3 / 4 * ((M * L ^ j : ℕ) : ℝ))
      (7 / 8 * ((M * L ^ j : ℕ) : ℝ)) c (x + Pi.single α 1 + Pi.single β 1)
    simp only [repairedBump]
    refine (abs_one_sub_one_sub_mul_second_le (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)).trans ?_
    have h1 := mul_le_mul (hP x β hxx) hQ32 (abs_nonneg _) hA0
    have h2 := mul_le_mul (hP x α hxx) (hQ (x + Pi.single α 1) β hxu) (abs_nonneg _) hA0
    have e : (2 * Cg2 + 2 * Cg ^ 2 + 2 * Cg * Cb + Cb2) * (L : ℝ) ^ 2 /
        (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 =
        Cg2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 + A * A + A * A +
        Cg2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 +
        (2 * Cg * Cb + Cb2) * ((L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2) := by
      rw [hsq]; ring
    have h3 : 0 ≤ (2 * Cg * Cb + Cb2) * ((L : ℝ) ^ 2 /
        (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2) := by positivity
    rw [e]
    linarith
  | some β' =>
    obtain ⟨hi, hβk⟩ := hlev β' rfl
    have hB : ∀ (y : ι → ZMod (towerSize L N k)) (δ : ι),
        |coverBump (M * L ^ β'.1) β'.2 (y + Pi.single δ 1) - coverBump (M * L ^ β'.1) β'.2 y| ≤
          Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := fun y δ ↦ by
      refine (hCb _ β'.2 _ y).trans ?_
      have hs : (∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) :
          ℝ)) ≤ 1 := by exact_mod_cast sum_circleDist_add_single_sub_le y δ
      calc Cb / ((M * L ^ β'.1 : ℕ) : ℝ) *
            ∑ μ, (circleDist ((y + Pi.single δ 1 : ι → ZMod (towerSize L N k)) μ - y μ) : ℝ)
          ≤ Cb / ((M * L ^ β'.1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ _ := by rw [mul_one]; exact div_mul_pow_le_mul_div_mul_pow hCb0 hL hM0 hi
    have hB2 : |coverBump (M * L ^ β'.1) β'.2 (x + Pi.single α 1 + Pi.single β 1) -
        coverBump (M * L ^ β'.1) β'.2 (x + Pi.single α 1) -
        coverBump (M * L ^ β'.1) β'.2 (x + Pi.single β 1) + coverBump (M * L ^ β'.1) β'.2 x| ≤
        Cb2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
      have hmβ : 0 < M * L ^ β'.1 := Nat.mul_pos hM0 (pow_pos hL _)
      have hnβ : 6 * (M * L ^ β'.1) + 20 ≤ 5 * towerSize L N k := by
        refine le_trans ?_ (le_of_eq (congrArg (5 * ·) (towerSize_eq (L := L) (N := N) k).symm))
        have h1 : M * L ^ β'.1 ≤ M * L ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hβk)
        have h2 : M ≤ M * L ^ k := Nat.le_mul_of_pos_right _ (pow_pos hL _)
        have h3 : 11 * M * L ^ k ≤ N * L ^ k := Nat.mul_le_mul_right _ hN
        nlinarith
      exact (hCb2 _ hmβ hnβ β'.2 x α β).trans
        (div_mul_pow_sq_le_mul_div_mul_pow_sq hCb20 hL hM0 hi)
    have hB32 := hB (x + Pi.single β 1) α
    rw [hcomm] at hB32
    have b3 : |coverBump (M * L ^ β'.1) β'.2 (x + Pi.single α 1 + Pi.single β 1)| ≤ 1 := by
      rw [abs_of_nonneg (coverBump_nonneg _ _ _)]; exact coverBump_le_one _ _ _
    simp only [repairedBump]
    refine (abs_one_sub_mul_second_le hQ₀ b3).trans ?_
    have hBA : 0 ≤ Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x) := by positivity
    have h1 := mul_le_mul (hQ x β hxx) hB32 (abs_nonneg _) hA0
    have h2 := mul_le_mul (hQ x α hxx) (hB (x + Pi.single α 1) β) (abs_nonneg _) hA0
    have e : (2 * Cg2 + 2 * Cg ^ 2 + 2 * Cg * Cb + Cb2) * (L : ℝ) ^ 2 /
        (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 =
        Cg2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 +
        A * (Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x)) +
        A * (Cb * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x)) +
        Cb2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 +
        (Cg2 + 2 * Cg ^ 2) * ((L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2) := by
      simp only [A]; ring
    have h3 : 0 ≤ (Cg2 + 2 * Cg ^ 2) * ((L : ℝ) ^ 2 /
        (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2) := by positivity
    rw [e]
    linarith

/-- **Mixed second differences of the repaired cutoffs** `ĥ_γ = b̂_γ / √Ŵ` of rs62 (3.7) at the
parent selected by CMP 99b p. 411 (second case, `balaban1985-2/sections/C. Generalized Random Walk
Expansions.md:91`; the corrected construction, NOT the source's `h′`, row CMP99b-p412; rs62
(3.12) prints explicit constants, the source only `O(M^{-1})`, (3.89) `…md:29`): one `C ≥ 0`
(for each `ι`) such that, under the hypotheses of `exists_abs_repairedBump_div_sqrt_sub_le` with
`11 M ≤ N` in place of `2M ≤ N`, for every `γ ∈ insertNone S` and every stencil
`x, x + e_α, x + e_β, x + e_α + e_β` in `Ω₀` (`α = β` included),
`|ĥ_γ(x + e_α + e_β) − ĥ_γ(x + e_α) − ĥ_γ(x + e_β) + ĥ_γ(x)| ≤ C L² / (M L^{j(x)})²`. -/
theorem exists_abs_repairedBump_div_sqrt_second_le [Nonempty ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}, IsDomainSequence L N k M ϱ Ω → 5 ≤ M →
      M ∣ N → 11 * M ≤ N → 13 * Fintype.card ι * M * L < ϱ → ∀ {j K : ℕ}, K ≤ 4 → j + 1 ≤ k →
      ∀ {c p : ι → ZMod (towerSize L N k)}, c ∈ coverCentres L N k M Ω j →
      (∃ q ∈ coverCentres L N k M Ω (j + 1),
        (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
          (4 * (M * L ^ j)) ∩
          torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ (j + 1)))).Nonempty) →
      p ∈ coverCentres L N k M Ω (j + 1) →
      (∃ y ∈ torusBox (p - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ (j + 1))), ∀ q ∈ coverCentres L N k M Ω (j + 1),
          ∀ y' ∈ torusBox (q - fun _ ↦ ((M * L ^ (j + 1) : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ (j + 1))),
            Multiscale.torusNatDist c y ≤ Multiscale.torusNatDist c y') →
      ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      ∀ (x : ι → ZMod (towerSize L N k)) (α β : ι), x ∈ Ω 0 → x + Pi.single α 1 ∈ Ω 0 →
      x + Pi.single β 1 ∈ Ω 0 → x + Pi.single α 1 + Pi.single β 1 ∈ Ω 0 →
      |repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' (x + Pi.single α 1 + Pi.single β 1) ^ 2) -
        repairedBump L N k M j K c p γ (x + Pi.single α 1) /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' (x + Pi.single α 1) ^ 2) -
        repairedBump L N k M j K c p γ (x + Pi.single β 1) /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' (x + Pi.single β 1) ^ 2) +
        repairedBump L N k M j K c p γ x /
          √(∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
            repairedBump L N k M j K c p γ' x ^ 2)| ≤
        C * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2 := by
  obtain ⟨Ch, hCh0, hCh⟩ := exists_abs_div_sqrt_sum_sq_second_le
  obtain ⟨Ce, hCe0, hCe⟩ := exists_abs_repairedBump_sub_le (ι := ι)
  obtain ⟨Ce2, hCe20, hCe2⟩ := exists_abs_repairedBump_second_le (ι := ι)
  refine ⟨Ch * ((3 * 2 ^ Fintype.card ι + 1 : ℕ) + 1) ^ 2 * (Ce2 + Ce ^ 2), by positivity,
    fun {L N k M} _ _ {ϱ Ω} hΩ hM hMN hN hϱ {j K} hK hjk {c p} hc hq hp hclose γ₀ hγ₀ x α β
      hx hxα hxβ hxαβ ↦ ?_⟩
  have hL := NeZero.pos L
  have hM0 : 0 < M := by omega
  have hD : (0 : ℝ) < M * (L : ℝ) ^ Multiscale.layer k Ω x := by
    have : (0 : ℝ) < M := by exact_mod_cast hM0
    positivity
  set a : ℝ := Ce * L / (M * (L : ℝ) ^ Multiscale.layer k Ω x)
  set e : ℝ := Ce2 * (L : ℝ) ^ 2 / (M * (L : ℝ) ^ Multiscale.layer k Ω x) ^ 2
  have ha0 : 0 ≤ a := by positivity
  have he0 : 0 ≤ e := by positivity
  have hSF : coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))) ⊆
      (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) :=
    filter_subset _ _
  have hxx : Multiscale.torusNatDist x x ≤ 1 := by simp [Multiscale.torusNatDist]
  have hxu : Multiscale.torusNatDist (x + Pi.single α 1) x ≤ 1 :=
    sum_circleDist_add_single_sub_le x α
  have hxv : Multiscale.torusNatDist (x + Pi.single β 1) x ≤ 1 :=
    sum_circleDist_add_single_sub_le x β
  have hxuv := torusNatDist_add_single_add_single_le x α β
  have hlevS : ∀ β' ∈ coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))),
      ∀ y, Multiscale.torusNatDist y x ≤ 2 → coverBump (M * L ^ β'.1) β'.2 y ≠ 0 →
        Multiscale.layer k Ω x ≤ β'.1 + 1 ∧ β'.1 ≤ k := fun β' hβ y hy hb ↦ by
    have hβ' := hSF hβ
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ'
    have hm : 0 < M * L ^ β'.1 := Nat.mul_pos hM0 (pow_pos hL _)
    exact ⟨(hΩ.layer_le_add_one_of_mem_coverCentres hM0 hϱ (by omega) hβ'.2
      (mem_torusBox_of_coverBump_ne_zero hm hb) hx hy).1, by omega⟩
  have hbne : ∀ (β' : ℕ × (ι → ZMod (towerSize L N k))) (y : ι → ZMod (towerSize L N k)),
      repairedBump L N k M j K c p (some β') y ≠ 0 → coverBump (M * L ^ β'.1) β'.2 y ≠ 0 :=
    fun β' y h ↦ (mul_ne_zero_iff.1 h).2
  have hact : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      (repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single β 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) ≠ 0) →
      ∀ β', γ = some β' → Multiscale.layer k Ω x ≤ β'.1 + 1 ∧ β'.1 ≤ k := fun γ hγ hP β' hβ ↦ by
    subst hβ
    have hβS := some_mem_insertNone.1 hγ
    rcases hP with h | h | h | h
    · exact hlevS β' hβS x (hxx.trans one_le_two) (hbne β' x h)
    · exact hlevS β' hβS _ (hxu.trans one_le_two) (hbne β' _ h)
    · exact hlevS β' hβS _ (hxv.trans one_le_two) (hbne β' _ h)
    · exact hlevS β' hβS _ hxuv (hbne β' _ h)
  have hcomm : x + Pi.single β 1 + Pi.single α 1 = x + Pi.single α 1 + Pi.single β 1 :=
    add_right_comm _ _ _
  have hbd : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      (repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single β 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) ≠ 0) →
      |repairedBump L N k M j K c p γ (x + Pi.single α 1) - repairedBump L N k M j K c p γ x| ≤
        a ∧
      |repairedBump L N k M j K c p γ (x + Pi.single β 1) - repairedBump L N k M j K c p γ x| ≤
        a ∧
      |repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) -
        repairedBump L N k M j K c p γ (x + Pi.single α 1)| ≤ a ∧
      |repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) -
        repairedBump L N k M j K c p γ (x + Pi.single β 1)| ≤ a ∧
      |repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) -
          repairedBump L N k M j K c p γ (x + Pi.single α 1) -
          repairedBump L N k M j K c p γ (x + Pi.single β 1) +
          repairedBump L N k M j K c p γ x| ≤ e := fun γ hγ hP ↦ by
    have hl := hact γ hγ hP
    have hl1 : ∀ β', γ = some β' → Multiscale.layer k Ω x ≤ β'.1 + 1 :=
      fun β' h ↦ (hl β' h).1
    have h4 := hCe hΩ hM0 hϱ hK hjk hc hp γ x (x + Pi.single β 1) α hx hxv hl1
    rw [hcomm] at h4
    exact ⟨hCe hΩ hM0 hϱ hK hjk hc hp γ x x α hx hxx hl1,
      hCe hΩ hM0 hϱ hK hjk hc hp γ x x β hx hxx hl1,
      hCe hΩ hM0 hϱ hK hjk hc hp γ x (x + Pi.single α 1) β hx hxu hl1, h4,
      hCe2 hΩ hM hN hϱ hK hjk hc hp γ x α β hx hl⟩
  have hf : (|repairedBump L N k M j K c p γ₀ (x + Pi.single α 1) -
        repairedBump L N k M j K c p γ₀ x| ≤ a ∧
      |repairedBump L N k M j K c p γ₀ (x + Pi.single β 1) -
        repairedBump L N k M j K c p γ₀ x| ≤ a) ∧
      |repairedBump L N k M j K c p γ₀ (x + Pi.single α 1 + Pi.single β 1) -
          repairedBump L N k M j K c p γ₀ (x + Pi.single α 1) -
          repairedBump L N k M j K c p γ₀ (x + Pi.single β 1) +
          repairedBump L N k M j K c p γ₀ x| ≤ e := by
    by_cases hP : repairedBump L N k M j K c p γ₀ x ≠ 0 ∨
        repairedBump L N k M j K c p γ₀ (x + Pi.single α 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ₀ (x + Pi.single β 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ₀ (x + Pi.single α 1 + Pi.single β 1) ≠ 0
    · obtain ⟨h1, h2, -, -, h5⟩ := hbd γ₀ hγ₀ hP
      exact ⟨⟨h1, h2⟩, h5⟩
    · push Not at hP
      obtain ⟨h0, h1, h2, h3⟩ := hP
      simp only [h0, h1, h2, h3, sub_zero, add_zero, abs_zero]
      exact ⟨⟨ha0, ha0⟩, he0⟩
  have hν : #((insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1))))).filter
      fun γ ↦ repairedBump L N k M j K c p γ x ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single β 1) ≠ 0 ∨
        repairedBump L N k M j K c p γ (x + Pi.single α 1 + Pi.single β 1) ≠ 0) ≤
      3 * 2 ^ Fintype.card ι + 1 := by
    refine (card_le_card (t := insertNone (((range (k + 1) ×ˢ univ).filter
      fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1).filter
        fun β ↦ ∃ y, Multiscale.torusNatDist y x ≤ 2 ∧ coverBump (M * L ^ β.1) β.2 y ≠ 0))
      fun γ hγ ↦ ?_).trans ?_
    · obtain ⟨hγS, hP⟩ := mem_filter.1 hγ
      cases γ with
      | none => exact none_mem_insertNone
      | some β' =>
        refine some_mem_insertNone.2 (mem_filter.2 ⟨hSF (some_mem_insertNone.1 hγS), ?_⟩)
        rcases hP with h | h | h | h
        · exact ⟨x, hxx.trans one_le_two, hbne β' x h⟩
        · exact ⟨_, hxu.trans one_le_two, hbne β' _ h⟩
        · exact ⟨_, hxv.trans one_le_two, hbne β' _ h⟩
        · exact ⟨_, hxuv, hbne β' _ h⟩
    · rw [card_insertNone]
      exact Nat.add_le_add_right (hΩ.card_filter_coverBump_ne_zero_le hM hMN hϱ hx) 1
  have hW : ∀ y, y ∈ Ω 0 → (1 / 2 : ℝ) ≤
      ∑ γ' ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
        repairedBump L N k M j K c p γ' y ^ 2 := fun y hy ↦ by
    rw [sum_insertNone_repairedBump_sq]
    exact (one_half_le_repairedWeight hΩ hM0 hMN (by omega) hϱ hK hjk hc hq hp hclose hy).1
  have hb1 : ∀ γ ∈ insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))),
      ∀ y, |repairedBump L N k M j K c p γ y| ≤ 1 := fun γ _ y ↦ by
    obtain ⟨h0, h1⟩ := repairedBump_mem_Icc (M := M) j K c p γ y
    rw [abs_of_nonneg h0]; exact h1
  have h := hCh (insertNone (coverSurvivors L N k M Ω j c p (K * (M * L ^ (j + 1)))))
    (repairedBump L N k M j K c p) (repairedBump L N k M j K c p γ₀) x (Pi.single α 1)
    (Pi.single β 1) (3 * 2 ^ Fintype.card ι + 1) a e hb1 hν hbd (hb1 γ₀ hγ₀ x) hf.1.1 hf.1.2
    hf.2 (hW x hx) (hW _ hxα) (hW _ hxβ) (hW _ hxαβ)
  refine h.trans_eq ?_
  simp only [a, e]
  ring

end CutoffDifferences

end LatticeGauge
