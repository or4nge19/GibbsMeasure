/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetPlainAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningFactorization
public import GibbsMeasure.Model.LatticeGauge.ComplexTransport
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.SubOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The contour factors of a near-identity complex field

YM3_main.tex @5d883a6: the contour factors of the free-pillar gauge comparison (I-93-66,
L39775–39798: "At level `i < q` the logarithm of its contour factor is bounded by
`C(L) L^{i+1-q} h_y`, by I-27-78") and of the restriction identity (I-93-104, L40465–40476: "Each
contour logarithm at level `q < j` is bounded by `C(L) L^{q-j} sup|H|`"), at the flat base. A
contour factor at a level is the transport along a comb of the complex average of the bare field at
that level (`τ_s(W) = (M^{n(y_s)} W)(Γ_{y_{s+1}, y_s})`, (I-3-99), L2580–2592), read here through
`finestComplexAverage` and `pathHolonomy` along any word `w`.

* `finestComplexAverage_sub_one_le_of_near_one`: Proposition I-27-78 at the flat base for the
  complex average of a link of level `i` (`complexLevelAverage_sub_one_le_of_near_one`);
* `norm_pathHolonomy_finestComplexAverage_le`: **a contour factor and its inverse**: if the bare
  field is special and within `ε < 1` of `1` on every bond, and `L^{K-i} ε/(1 - ε) ≤ t < c_plain`,
  the transport along `w` of the level-`i` complex average and its inverse have norm at most
  `e^{C_Q t |w|}`;
* `norm_pathHolonomy_finestComplexAverage_expField_le`: at `W = e^{iηH}`, `η = L^{-K}`,
  `H` traceless with `|H| ≤ s`: the bound `e^{4 C_Q |w| s L^{-i}}`, that is `e^{C(L) L^{q-j} s}`
  at the source's level `q = K - i` of a tower of depth `j = K` (`C(L) = 4 C_Q |w|`; a comb in a
  block has `|w| ≤ d (L - 1)/2`); `contourFactor_hypotheses_zero`: the witness of its hypotheses.

At a non-flat real base `U₀` (I-93-66, L39775–39792):

* `norm_units_le_exp_of_norm_mul_inv_sub_one_le`: a unit `Y` with `‖Y Z⁻¹ - 1‖ ≤ δ ≤ 1/2` for a
  unitary `Z`, and its inverse, have norm at most `e^{2δ}`;
* `norm_pathHolonomy_units_le_of_mem_pathLinks`: the transport bound `K^{|w|}` from bounds on the
  traversed links only;
* `norm_finestComplexAverage_expField_mul_le`: **a contour link of `e^{ia₀} U₀`**: under the
  hypotheses of I-27-78 relative to `U₀` (`plainAverage_relative_bound`) the complex average is
  defined and it and its inverse have norm at most `e^{C_Q τ}`;
* `freeAxialGaugeLevel_eq_one_of_mem_rowNodes`: the ascent recursion is `1` at the nodes;
* `norm_freeAxialGaugeLevel_one_le_of_mem`: the ascent product on a family closed under parents,
  from a bound at the top level and the comb bounds;
* `gauge_levelEmbedN_eq_of_recursion`: **(I-3-99)**, successive substitution: a gauge satisfying
  the recursion (I-3-98) on a free pillar with a node as top `y` is `𝒯_{F₀}⁻¹ v(y) 𝒯_F`;
  `gaugeRecursion_hypotheses_one`: the witness of its hypotheses;
* `norm_freeAxialGaugeLevel_finestComplexAverage_le`: **the first bound of (I-93-66) for the
  ascent product** of `W = e^{iηH} U₀` on a pillar of top level `i₀`: `|𝒯_W^{±1}| ≤ e^{c_u h_y}`,
  `c_u = d C_Q L/(L - 1)`, `h_y = ξ_y s`, `ξ_y = L^{-i₀}` (a reduction: the hypotheses are stated
  at the comb links of the pillar; its instance at the pillars of `𝐁^♭` is below);
  `freeAscent_hypotheses_one`: the witness of its hypotheses.

The pillars of the reduced determining set `𝐁^♭ = reducedRows Ω` (proof of I-3-96, L2525–2548;
lem:tower-top-nodes, L2604–2650; the free pillars, L39758–39759):

* `towerIndex_eq_of_mem_pathLinks_axialWord`: the comb links of a pillar site lie in the pillar;
* `levelEmbedN_mem_rowNodes_reducedRows`: **lem:tower-top-nodes, the separated clause**: for a
  region sequence separated from the bare level with `L ≤ R₁ 𝔐`, every site of `Λ_j`, `j ≥ 1`, is
  a node of `𝐁^♭` (`mem_of_towerIndex_eq_of_isSeparatedTower`,
  `torusSupDist_add_single_intCast_le`);
* `norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites`: **the first bound of
  (I-93-66) for the ascent product on a pillar of `𝐁^♭`**, at the source's
  `h_y = sup_{B^q(y)} ξ_y |ℋ|` and its proviso on the base curvature;
* `freeBranch_of_mem_pillar`, `gauge_levelEmbedN_eq_of_recursion_of_mem_levelSites`: **(I-3-99) on
  a free pillar of `𝐁^♭`**; `freePillar_hypotheses_univ`: the witness of the free-pillar hypotheses.

The covariance of the contour factors at a non-flat base (proof of I-3-96, L2556–2562, at complex
data near a real base):

* `finestComplexAverage_gaugeTransform_expField_mul`: the complex average of a link of
  `e^{ia₀} U₀` is covariant under a gauge `g = h₀ v`, `h₀` unitary, `v` near `1` on the blocks
  (`complexLevelAverage_gaugeTransform_unitary_mul_expField_mul`, PlainAverage);
* `finestComplexAverage_gaugeTransform_of_mem_pillar`: on a pillar, the complex average of `W^g`
  at every link of the pillar is defined and covariant;
* `pathHolonomy_map_gaugeTransform_of_mem_pathLinks`: the comb transports are then covariant;
* `pathHolonomy_finestComplexAverage_gaugeTransform_of_mem_pillar`: **on a pillar**, at
  `W = e^{iηH} U₀` under the hypotheses of the first bound of (I-93-66) with `2 ξ_y s/L < c_plain`
  and `g = h₀ v`, `v` near `1` on the pillar: `𝓜(W^g)(Γ_{z,x}) = g(z) 𝓜W(Γ_{z,x}) g(x)⁻¹` for
  every comb of the pillar; `gaugeCovariance_hypotheses_one`: the witness of the gauge hypotheses.

NOT here (owed, lgt Divergences YM3-STEP-PROGRAMME): the identification of the gauge `u(B)` of
I-93-66 (`v_q[U₀; ηℋ(B)](y)⁻¹ 𝒯_{W(B)}(x)`: `Φ(B) ∈ Ax°(𝐁^♭, I)` at complex `B`, i.e. the
recursion (I-3-98) for `u_B`, and the axial normalisation of Theorem I-58-22 / Lemma I-82-15), the
bound `|v_q^{±1}| ≤ e^{c h_y}` on the top factor (the accumulated factors at a non-flat base,
I-39-36), the choice of `r_G` (`c_u B^♯ r_G ≤ 2/25`), the level-zero and `Ω₀ = T_ℓ` clauses of
lem:tower-top-nodes (not used on a free pillar), and the gauge `w` of I-93-104 (the restriction
identity, Lemma II-8-36). The complex ascent product `𝒯_W` of (I-3-99) is
`freeAxialGaugeLevel L N K o Ω R 1 F` at the complex averages `F i = finestComplexAverage W`
(ReducedRows; `u = 𝒯_{U₀}⁻¹ 𝒯_U` is `freeAxialGaugeLevel_eq_inv_mul`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Proposition I-27-78 at the flat base for the complex average of a link** (YM3 L38786–38820
at `U₀ = 1`; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): if the bare field `W` is special and
within `ε < 1` of `1` on the links with both end points in the blocks of the end points of a link
`c` of level `i ≤ K` (the determining links `𝖣_{K-i}(c)`) and `L^{K-i} ε/(1 - ε) ≤ τ < c_plain`,
then `finestComplexAverage W` is defined at `c` and within `C_Q τ/2` of `1`. -/
theorem finestComplexAverage_sub_one_le_of_near_one {L N : ℕ} [NeZero L] [NeZero N] (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (hi : i ≤ K)
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {ε τ : ℝ}
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      (W l : Matrix n n ℂ).det = 1 ∧ ‖(W l : Matrix n n ℂ) - 1‖ ≤ ε)
    (hε : ε < 1) (hτ : (L : ℝ) ^ (K - i) * (ε / (1 - ε)) ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    finestComplexAverageDefined L N K i W c ∧
      ‖((finestComplexAverage L N K i W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        plainAverageConstant (Fintype.card ι) L * τ / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  rw [Nat.add_sub_cancel_left] at hτ
  have key := complexLevelAverage_sub_one_le_of_near_one hN hd hn hL i k (W := W) (c := c)
    (fun l hl ↦ hW l hl.1 hl.2) hε hτ hτc
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverageDefined (Matrix n n ℂ) L N i k' (cast e W) c ∧
        ‖((complexLevelAverage L N i k' (cast e W) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          plainAverageConstant (Fintype.card ι) L * τ / 2 := by
    rintro k' rfl e
    simpa only [cast_eq] using key
  exact gen (i + k - i) (by omega) _

/-- **A contour factor and its inverse** (I-93-66, L39785–39788; I-93-104, L40474–40476; at the
flat base, three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): if the bare field `W` is special and
within `ε < 1` of `1` on every bond and `L^{K-i} ε/(1 - ε) ≤ t < c_plain`, then the transport
along any word `w` of the complex average of `W` at level `i ≤ K` (`finestComplexAverage`, every
link within `C_Q t/2 ≤ 1/2` of `1`) and its inverse have norm at most `e^{C_Q t |w|}`. -/
theorem norm_pathHolonomy_finestComplexAverage_le {L N : ℕ} [NeZero L] [NeZero N] (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (hi : i ≤ K)
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ} {ε t : ℝ}
    (hW : ∀ l, (W l : Matrix n n ℂ).det = 1 ∧ ‖(W l : Matrix n n ℂ) - 1‖ ≤ ε) (hε : ε < 1)
    (ht : (L : ℝ) ^ (K - i) * (ε / (1 - ε)) ≤ t)
    (htc : t < plainAveragePerturbationRadius (Fintype.card ι) L)
    (x : ι → ZMod (towerSize L N i)) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestComplexAverage L N K i W b) x w :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * t * w.length) ∧
      ‖(((pathHolonomy (Pi.single · 1) (fun b ↦ finestComplexAverage L N K i W b) x w)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * t * w.length) := by
  have hCQ := plainAverageConstant_pos (Fintype.card ι) L
  have hcinv := plainAveragePerturbationRadius_le_inv (Fintype.card ι) L
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hW ⟨0, Classical.arbitrary ι⟩).2
  have hq0 : 0 ≤ ε / (1 - ε) := div_nonneg hε0 (by linarith)
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (by positivity) hq0) ht
  have hδ : plainAverageConstant (Fintype.card ι) L * t ≤ 1 :=
    calc plainAverageConstant (Fintype.card ι) L * t ≤
          plainAverageConstant (Fintype.card ι) L * (plainAverageConstant (Fintype.card ι) L)⁻¹ :=
          mul_le_mul_of_nonneg_left (htc.le.trans hcinv) hCQ.le
      _ = 1 := mul_inv_cancel₀ hCQ.ne'
  have hK : ∀ b, ‖((finestComplexAverage L N K i W b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * t) ∧
      ‖(((finestComplexAverage L N K i W b)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * t) := by
    intro b
    obtain ⟨-, hb⟩ := finestComplexAverage_sub_one_le_of_near_one hN hd hn hL hi (c := b)
      (fun l _ _ ↦ hW l) hε ht htc
    have hδ0 : 0 ≤ plainAverageConstant (Fintype.card ι) L * t / 2 := by positivity
    have h2 := Units.norm_inv_sub_one_le (finestComplexAverage L N K i W b) hb (by linarith)
    have h3 : plainAverageConstant (Fintype.card ι) L * t / 2 /
        (1 - plainAverageConstant (Fintype.card ι) L * t / 2) ≤
          plainAverageConstant (Fintype.card ι) L * t := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := Real.add_one_le_exp (plainAverageConstant (Fintype.card ι) L * t)
    have h5 := norm_le_norm_sub_add
      ((finestComplexAverage L N K i W b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) 1
    have h6 := norm_le_norm_sub_add
      (((finestComplexAverage L N K i W b)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) 1
    rw [norm_one] at h5 h6
    exact ⟨by linarith, by linarith⟩
  have key := norm_pathHolonomy_units_le (e := (Pi.single · 1))
    (U := fun b ↦ finestComplexAverage L N K i W b) (Real.one_le_exp (by positivity)) hK x w
  rw [← Real.exp_nat_mul] at key
  have he : (w.length : ℝ) * (plainAverageConstant (Fintype.card ι) L * t) =
      plainAverageConstant (Fintype.card ι) L * t * w.length := by ring
  rw [he] at key
  exact key

/-- **A contour factor of `e^{iηH}`** (I-93-104, L40474–40476: "Each contour logarithm at level
`q < j` is bounded by `C(L) L^{q-j} sup|H|`"; I-93-66 at the flat base; three directions,
`#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): for a traceless complex form `H` on the bare bonds with `|H| ≤ s`
and `W = e^{iηH}` at the bare spacing `η = L^{-K}` (`expField`), if `4 s L^{-i} < c_plain`, the
transport along any word `w` of the complex average of `W` at level `i ≤ K` and its inverse have
norm at most `e^{4 C_Q |w| s L^{-i}}`; at the source's level `q = K - i` of a tower of depth
`j = K` this is `e^{C(L) L^{q-j} s}`. -/
theorem norm_pathHolonomy_finestComplexAverage_expField_le {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ}
    (hi : i ≤ K) {H : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {s : ℝ}
    (hH : ∀ l, (H l).trace = 0 ∧ ‖H l‖ ≤ s)
    (hs : 4 * s / (L : ℝ) ^ i < plainAveragePerturbationRadius (Fintype.card ι) L)
    (x : ι → ZMod (towerSize L N i)) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestComplexAverage L N K i
        (expField fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • H l) b) x w :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * (4 * s / (L : ℝ) ^ i) * w.length) ∧
      ‖(((pathHolonomy (Pi.single · 1) (fun b ↦ finestComplexAverage L N K i
        (expField fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • H l) b) x w)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * (4 * s / (L : ℝ) ^ i) * w.length) := by
  have hCQ8 := eight_le_plainAverageConstant (Fintype.card ι) L
  have hcinv := plainAveragePerturbationRadius_le_inv (Fintype.card ι) L
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hH ⟨0, Classical.arbitrary ι⟩).2
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLi : (0 : ℝ) < (L : ℝ) ^ i := by positivity
  have hLK : (L : ℝ) ^ K = (L : ℝ) ^ (K - i) * (L : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  -- `u = η s ≤ s L^{-i} < 1/32`
  have hsi : s / (L : ℝ) ^ i < 1 / 32 := by
    have h1 : (plainAverageConstant (Fintype.card ι) L)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h2 : 4 * s / (L : ℝ) ^ i = 4 * (s / (L : ℝ) ^ i) := by ring
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = levelSpacing L K * s := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu, levelSpacing]; positivity
  have huK : (L : ℝ) ^ (K - i) * u = s / (L : ℝ) ^ i := by
    rw [hu, levelSpacing, hLK]
    field_simp
  have hu1 : u ≤ s / (L : ℝ) ^ i := by
    rw [← huK]
    exact le_mul_of_one_le_left hu0 (one_le_pow₀ hL1)
  -- `ε = e^u - 1 ≤ 2u ≤ 1/16`
  have hεu : Real.exp u - 1 ≤ 2 * u := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)
    have h2 : 1 / (1 - u) - 1 ≤ 2 * u := by
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hε0 : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hW : ∀ l, ((expField (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • H l) l :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 ∧
      ‖((expField (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • H l) l : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp u - 1 := by
    intro l
    refine ⟨det_coe_expField_eq_one (fun l ↦ by rw [Matrix.trace_smul, (hH l).1, smul_zero]) l,
      ?_⟩
    rw [coe_expField]
    refine (norm_exp_sub_one_le _).trans ?_
    have hη : 0 ≤ levelSpacing L K := (levelSpacing_pos (NeZero.pos L) K).le
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hη]
    have : levelSpacing L K * ‖H l‖ ≤ u := by
      rw [hu]
      exact mul_le_mul_of_nonneg_left (hH l).2 hη
    linarith [Real.exp_le_exp.2 this]
  have ht : (L : ℝ) ^ (K - i) * ((Real.exp u - 1) / (1 - (Real.exp u - 1))) ≤
      4 * s / (L : ℝ) ^ i := by
    have h1 : (Real.exp u - 1) / (1 - (Real.exp u - 1)) ≤ 4 * u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (L : ℝ) ^ (K - i) * ((Real.exp u - 1) / (1 - (Real.exp u - 1)))
        ≤ (L : ℝ) ^ (K - i) * (4 * u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * ((L : ℝ) ^ (K - i) * u) := by ring
      _ = 4 * s / (L : ℝ) ^ i := by rw [huK]; ring
  exact norm_pathHolonomy_finestComplexAverage_le hN hd hn hL hi hW (by linarith) ht hs x w

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- **Witness of the hypotheses of `norm_pathHolonomy_finestComplexAverage_expField_le`**: the
form `H = 0` is traceless with `|H| ≤ 0`, and `4 · 0 · L^{-i} < c_plain`. -/
theorem contourFactor_hypotheses_zero {X : Type*} (L i : ℕ) [NeZero L] (d : ℕ) :
    (∀ l : LatticeLink X ι, ((0 : LatticeLink X ι → Matrix n n ℂ) l).trace = 0 ∧
      ‖(0 : LatticeLink X ι → Matrix n n ℂ) l‖ ≤ 0) ∧
      4 * 0 / (L : ℝ) ^ i < plainAveragePerturbationRadius d L :=
  ⟨fun _ ↦ ⟨Matrix.trace_zero n ℂ, by simp⟩, by
    simpa using plainAveragePerturbationRadius_pos d L⟩

/-! ### The contour factors of `e^{iηH} U₀` at a non-flat base and the ascent product -/

/-- **A unit near a unitary and its inverse are bounded** (I-93-66, L39785–39790): for units `Y`,
`Z` of a C⋆-ring with `Z` unitary and `‖Y Z⁻¹ - 1‖ ≤ δ ≤ 1/2`, `‖Y‖ ≤ e^{2δ}` and
`‖Y⁻¹‖ ≤ e^{2δ}`. -/
theorem norm_units_le_exp_of_norm_mul_inv_sub_one_le {A : Type*} [NormedRing A] [StarRing A]
    [CStarRing A] [NormOneClass A] {Y Z : Aˣ} (hZ : (Z : A) ∈ unitary A) {δ : ℝ}
    (hY : ‖((Y * Z⁻¹ : Aˣ) : A) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    ‖(Y : A)‖ ≤ Real.exp (2 * δ) ∧ ‖((Y⁻¹ : Aˣ) : A)‖ ≤ Real.exp (2 * δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hY
  have hZi : ((Z⁻¹ : Aˣ) : A) ∈ unitary A := by
    rw [Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hZ)]
    exact Unitary.star_mem hZ
  have h1 : (Y : A) = ((Y * Z⁻¹ : Aˣ) : A) * (Z : A) := by
    rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have h2 : ((Y⁻¹ : Aˣ) : A) = ((Z⁻¹ : Aˣ) : A) * (((Y * Z⁻¹)⁻¹ : Aˣ) : A) := by
    rw [← Units.val_mul, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  have hn1 := norm_le_norm_sub_add ((Y * Z⁻¹ : Aˣ) : A) 1
  have hn2 := norm_le_norm_sub_add (((Y * Z⁻¹)⁻¹ : Aˣ) : A) 1
  rw [norm_one] at hn1 hn2
  have hinv := Units.norm_inv_sub_one_le (Y * Z⁻¹) hY (by linarith)
  have h3 : δ / (1 - δ) ≤ 2 * δ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have he := Real.add_one_le_exp (2 * δ)
  refine ⟨?_, ?_⟩
  · rw [h1, CStarRing.norm_mul_mem_unitary _ hZ]
    linarith
  · rw [h2, CStarRing.norm_mem_unitary_mul _ hZi]
    linarith

omit [Fintype ι] [LinearOrder ι] in
/-- **A transport and its inverse have norm at most `K^{|w|}`**, path-locally: the bounds are
needed only on the links the path traverses (`pathLinks`; the field off the path is irrelevant,
`pathHolonomy_congr`). -/
theorem norm_pathHolonomy_units_le_of_mem_pathLinks {X A : Type*} [AddGroup X] [CStarAlgebra A]
    {e : ι → X} {U : LatticeLink X ι → Aˣ} {K : ℝ} (hK1 : 1 ≤ K) (x : X) (w : List (ι × Bool))
    (hK : ∀ l ∈ pathLinks e x w, ‖((U l : Aˣ) : A)‖ ≤ K ∧ ‖(((U l)⁻¹ : Aˣ) : A)‖ ≤ K) :
    ‖((pathHolonomy e U x w : Aˣ) : A)‖ ≤ K ^ w.length ∧
      ‖(((pathHolonomy e U x w)⁻¹ : Aˣ) : A)‖ ≤ K ^ w.length := by
  classical
  have hV : pathHolonomy e U x w =
      pathHolonomy e (fun l ↦ if l ∈ pathLinks e x w then U l else 1) x w :=
    pathHolonomy_congr fun l hl ↦ (ite_eq_left hl).symm
  rw [hV]
  refine norm_pathHolonomy_units_le hK1 (fun l ↦ ?_) x w
  by_cases hl : l ∈ pathLinks e x w
  · simp only [hl, ↓reduceIte]
    exact hK l hl
  · simp only [hl, ↓reduceIte, inv_one, Units.val_one]
    exact ⟨norm_one_le_one.trans hK1, norm_one_le_one.trans hK1⟩

/-- **A contour link of `e^{ia₀} U₀` at a non-flat base and its inverse** (I-93-66, L39787–39789:
"At level `i < q` the logarithm of its contour factor is bounded […] by I-27-78"; three directions,
`#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the hypotheses of Proposition I-27-78 relative to a real base
`U₀` on the endpoint double-block tower of a link `c` of level `i ≤ K` (curvature of `U₀` at most
`a_plain L^{-2(K-i)}` on the box of `c`, `L^{K-i} |a₀| ≤ τ < c_plain` on `𝖣_{K-i}(c)`;
`plainAverage_relative_bound`), the complex average of `e^{ia₀} U₀` at `c` is defined and it and
its inverse have norm at most `e^{C_Q τ}` (the relative product is within `C_Q τ/2` of `1` and
`𝓜^{K-i} U₀(c)` is unitary). -/
theorem norm_finestComplexAverage_expField_mul_le {L N : ℕ} [NeZero L] [NeZero N] (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (hi : i ≤ K)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)))
    {a₀ : Form ι n (ι → ZMod (towerSize L N K))} {τ : ℝ}
    (hτ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      (L : ℝ) ^ (K - i) * ‖a₀ l‖ ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    finestComplexAverageDefined L N K i (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c ∧
      ‖((finestComplexAverage L N K i (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * τ) ∧
      ‖(((finestComplexAverage L N K i (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) c)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (plainAverageConstant (Fintype.card ι) L * τ) := by
  have hCQ := plainAverageConstant_pos (Fintype.card ι) L
  have hcinv := plainAveragePerturbationRadius_le_inv (Fintype.card ι) L
  have hδ : plainAverageConstant (Fintype.card ι) L * τ / 2 ≤ 1 / 2 := by
    have h1 : plainAverageConstant (Fintype.card ι) L * τ ≤
        plainAverageConstant (Fintype.card ι) L * (plainAverageConstant (Fintype.card ι) L)⁻¹ :=
      mul_le_mul_of_nonneg_left (hτc.le.trans hcinv) hCQ.le
    rw [mul_inv_cancel₀ hCQ.ne'] at h1
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  rw [Nat.add_sub_cancel_left] at hϖ hτ
  obtain ⟨-, hdef, hR, -, hunit, -⟩ := plainAverage_relative_bound hN hd hn hL i k hU hϖ
    (a₀ := a₀) (fun l hl ↦ hτ l hl.1 hl.2) hτc
  have hb := norm_units_le_exp_of_norm_mul_inv_sub_one_le hunit hR hδ
  rw [show 2 * (plainAverageConstant (Fintype.card ι) L * τ / 2) =
    plainAverageConstant (Fintype.card ι) L * τ by ring] at hb
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverageDefined (Matrix n n ℂ) L N i k'
        (cast e (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c ∧
      ‖((complexLevelAverage L N i k'
        (cast e (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)‖ ≤ Real.exp (plainAverageConstant (Fintype.card ι) L * τ) ∧
      ‖(((complexLevelAverage L N i k'
        (cast e (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)‖ ≤ Real.exp (plainAverageConstant (Fintype.card ι) L * τ) := by
    rintro k' rfl e
    simpa only [cast_eq] using ⟨hdef, hb⟩
  exact gen (i + k - i) (by omega) _

/-- **The ascent recursion is `1` at a node** (YM3 Proposition I-3-96, L2498–2500: "`u = 1` at the
nodes"; Definition I-3-95, L2463–2465: the free part of an ascent "stops at the first node"): at a
site of level `i ≤ K` whose finest embedding (`levelEmbedN`) is a node of `R` (`rowNodes`),
`freeAxialGaugeLevel` is `1`, for every pair of families. In particular the ascent product `𝒯_F`
is `1` at a top that is a node (every top of a pillar of `𝐁^♭` of level `≥ 1` of a separated
sequence, lem:tower-top-nodes, `levelEmbedN_mem_rowNodes_reducedRows`). -/
theorem freeAxialGaugeLevel_eq_one_of_mem_rowNodes {L N K : ℕ} {G : Type*} [Group G]
    (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F₀ F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) :
    ∀ (i : ℕ), i ≤ K → ∀ w : ι → ZMod (towerSize L N i),
      levelEmbedN L N K i w ∈ rowNodes L N K R → freeAxialGaugeLevel L N K o Ω R F₀ F i w = 1
  | 0, _, _, _ => rfl
  | i + 1, hi, w, hw => by
    simp only [freeAxialGaugeLevel]
    split_ifs with h1 h2
    · refine freeAxialGaugeLevel_eq_one_of_mem_rowNodes o Ω R F₀ F i (by omega) _ ?_
      have e := levelEmbedN_succ_torusBlockCenter (L := L) (N := N) (K := K) (show i < K by omega)
        (torusBlockIndex L (towerSize L N i) w)
      rw [← e, ← h1]
      exact hw
    · exact absurd hw h2.2
    · rfl

/-- **The ascent product on a family closed under parents** (YM3 L39787–39792: the product
`𝒯_F(x) = τ_{f-1} ⋯ τ_0` of (I-3-99) along the ascent from `x` to a top of level `i₀`, "Summing"):
let `P` be a family of sites of the levels `i₀ ≤ i ≤ M`, closed under taking the block
(`torusBlockIndex`, the parent of the source's ascent), on which `𝒯_F = freeAxialGaugeLevel 1 F`
and its inverse have norm at most `e^{c₀}` at the level `i₀`; if on every level `j + 1`,
`i₀ ≤ j < M`, the transport of `F (j + 1)` along the comb from the block centre of every site of
`P (j + 1)`, and its inverse, have norm at most `e^{c_j}` (`c₀, c_j ≥ 0`), then `𝒯_F` and its
inverse have norm at most `e^{c₀ + ∑_{i₀ ≤ j < i} c_j}` on `P i`. At `i₀ = 0`, `P = univ`,
`c₀ = 0` this is `norm_freeAxialGaugeLevel_one_le`. -/
theorem norm_freeAxialGaugeLevel_one_le_of_mem {L N K : ℕ} {A : Type*} [NormedRing A]
    [NormOneClass A] (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ) {c : ℕ → ℝ}
    (hc : ∀ j, 0 ≤ c j) {i₀ M : ℕ} {P : (i : ℕ) → Set (ι → ZMod (towerSize L N i))}
    (hP : ∀ j, i₀ ≤ j → j < M → ∀ w ∈ P (j + 1), torusBlockIndex L (towerSize L N j) w ∈ P j)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h₀ : ∀ y ∈ P i₀, ‖((freeAxialGaugeLevel L N K o Ω R 1 F i₀ y : Aˣ) : A)‖ ≤ Real.exp c₀ ∧
      ‖(((freeAxialGaugeLevel L N K o Ω R 1 F i₀ y)⁻¹ : Aˣ) : A)‖ ≤ Real.exp c₀)
    (hF : ∀ j, i₀ ≤ j → j < M → ∀ w ∈ P (j + 1),
      ‖((pathHolonomy (Pi.single · 1) (F (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)) : Aˣ) : A)‖ ≤ Real.exp (c j) ∧
        ‖(((pathHolonomy (Pi.single · 1) (F (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ : Aˣ) : A)‖ ≤
          Real.exp (c j)) :
    ∀ i, i₀ ≤ i → i ≤ M → ∀ w ∈ P i,
      ‖((freeAxialGaugeLevel L N K o Ω R 1 F i w : Aˣ) : A)‖ ≤
          Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ i, c j) ∧
        ‖(((freeAxialGaugeLevel L N K o Ω R 1 F i w)⁻¹ : Aˣ) : A)‖ ≤
          Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ i, c j) := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ y hy
    rw [Finset.Ico_self, Finset.sum_empty, add_zero]
    exact h₀ y hy
  | succ i hi ih =>
    intro hiM w hw
    have hS := Finset.sum_Ico_succ_top hi c
    have hmono : Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ i, c j) ≤
        Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ (i + 1), c j) :=
      Real.exp_le_exp.2 (by rw [hS]; linarith [hc i])
    have hsplit : Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ (i + 1), c j) =
        Real.exp (c₀ + ∑ j ∈ Finset.Ico i₀ i, c j) * Real.exp (c i) := by
      rw [hS, ← add_assoc, Real.exp_add]
    have h0 : 0 ≤ c₀ + ∑ j ∈ Finset.Ico i₀ (i + 1), c j :=
      add_nonneg hc₀ (Finset.sum_nonneg fun j _ ↦ hc j)
    obtain ⟨h1, h2⟩ := ih (by omega) _ (hP i hi (by omega) w hw)
    obtain ⟨h3, h4⟩ := hF i hi (by omega) w hw
    have h1Γ : pathHolonomy (Pi.single · 1)
        ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → Aˣ) (i + 1))
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
        (axialWord o (torusBlockOffset L (towerSize L N i) w)) = 1 :=
      pathHolonomy_one _ _ _
    simp only [freeAxialGaugeLevel, h1Γ, inv_one, one_mul]
    split_ifs
    · exact ⟨h1.trans hmono, h2.trans hmono⟩
    · rw [hsplit, mul_inv_rev, Units.val_mul, Units.val_mul]
      exact ⟨(norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (Real.exp_pos _).le),
        (norm_mul_le _ _).trans ((mul_le_mul h4 h2 (norm_nonneg _) (Real.exp_pos _).le).trans
          (le_of_eq (mul_comm _ _)))⟩
    · simp only [inv_one, Units.val_one, norm_one]
      exact ⟨Real.one_le_exp h0, Real.one_le_exp h0⟩

/-- **(I-3-99): successive substitution along a free pillar** (YM3 L2580–2592: "For any gauge `v`
satisfying the recursion with `v` in place of `u`, successive substitution gives
`v(x) = 𝒯_{U₀}(x)⁻¹ v(y_f) 𝒯_U(x)`"): let `P` be a family of sites of the levels `i₀ ≤ i ≤ M ≤ K`
closed under parents, with the single top `y` on the level `i₀`, a node of `R`, and every
non-centre site of `P (j + 1)` free (in the pillar of a site of `Λ_{j'}`, `j' > K - j - 1`, and
not a node: the free branch of `freeAxialGaugeLevel`). If a gauge `v` on the bare sites satisfies
the recursion (I-3-98) `v(x) = F₀(Γ_{z,x})⁻¹ v(z) F(Γ_{z,x})` at every non-centre site of `P`, then
`v(x) = 𝒯_{F₀}(x)⁻¹ v(y) 𝒯_F(x)` on `P`, `𝒯_F = freeAxialGaugeLevel 1 F` the ascent product. -/
theorem gauge_levelEmbedN_eq_of_recursion {L N K : ℕ} {G : Type*} [Group G] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F₀ F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G)
    (v : BareSite ι L N K → G) {i₀ M : ℕ} (hMK : M ≤ K)
    {P : (i : ℕ) → Set (ι → ZMod (towerSize L N i))} {y : ι → ZMod (towerSize L N i₀)}
    (hP : ∀ j, i₀ ≤ j → j < M → ∀ w ∈ P (j + 1), torusBlockIndex L (towerSize L N j) w ∈ P j)
    (hP₀ : ∀ y' ∈ P i₀, y' = y) (hy : levelEmbedN L N K i₀ y ∈ rowNodes L N K R)
    (hfree : ∀ j, i₀ ≤ j → j < M → ∀ w ∈ P (j + 1),
      w ≠ torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w) →
      (∃ j', K - j ≤ j' ∧ j' ≤ K ∧ towerIndex L N K (K - j')
        (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) w)) ∈
          levelSites L N K Ω (K - j')) ∧ levelEmbedN L N K (j + 1) w ∉ rowNodes L N K R)
    (hv : ∀ j, i₀ ≤ j → j < M → ∀ w ∈ P (j + 1),
      w ≠ torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w) →
      v (levelEmbedN L N K (j + 1) w) =
        (pathHolonomy (Pi.single · 1) (F₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ *
          v (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) w)) *
          pathHolonomy (Pi.single · 1) (F (j + 1))
            (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
            (axialWord o (torusBlockOffset L (towerSize L N j) w))) :
    ∀ i, i₀ ≤ i → i ≤ M → ∀ x ∈ P i,
      v (levelEmbedN L N K i x) = (freeAxialGaugeLevel L N K o Ω R 1 F₀ i x)⁻¹ *
        v (levelEmbedN L N K i₀ y) * freeAxialGaugeLevel L N K o Ω R 1 F i x := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro hM x hx
    obtain rfl := hP₀ x hx
    rw [freeAxialGaugeLevel_eq_one_of_mem_rowNodes o Ω R 1 F₀ i₀ (by omega) x hy,
      freeAxialGaugeLevel_eq_one_of_mem_rowNodes o Ω R 1 F i₀ (by omega) x hy, inv_one, one_mul,
      mul_one]
  | succ i hi ih =>
    intro hiM w hw
    have IH := ih (by omega) _ (hP i hi (by omega) w hw)
    by_cases hc : w = torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w)
    · have e := levelEmbedN_succ_torusBlockCenter (L := L) (N := N) (K := K) (show i < K by omega)
        (torusBlockIndex L (towerSize L N i) w)
      have e' : levelEmbedN L N K (i + 1) w =
          levelEmbedN L N K i (torusBlockIndex L (towerSize L N i) w) := by
        rw [← e, ← hc]
      have hT : ∀ F' : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G,
          freeAxialGaugeLevel L N K o Ω R 1 F' (i + 1) w =
            freeAxialGaugeLevel L N K o Ω R 1 F' i (torusBlockIndex L (towerSize L N i) w) := by
        intro F'
        simp only [freeAxialGaugeLevel]
        exact ite_eq_left hc
      rw [e', IH, hT F₀, hT F]
    · have hf := hfree i hi (by omega) w hw hc
      have hT : ∀ F' : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G,
          freeAxialGaugeLevel L N K o Ω R 1 F' (i + 1) w =
            freeAxialGaugeLevel L N K o Ω R 1 F' i (torusBlockIndex L (towerSize L N i) w) *
              pathHolonomy (Pi.single · 1) (F' (i + 1))
                (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
                (axialWord o (torusBlockOffset L (towerSize L N i) w)) := by
        intro F'
        have h1Γ : pathHolonomy (Pi.single · 1)
            ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) (i + 1))
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) w))
            (axialWord o (torusBlockOffset L (towerSize L N i) w)) = 1 :=
          pathHolonomy_one _ _ _
        simp only [freeAxialGaugeLevel, h1Γ, inv_one, one_mul]
        rw [ite_eq_right hc, ite_eq_left hf]
      rw [hv i hi (by omega) w hw hc, IH, hT F₀, hT F]
      group

omit [Fintype ι] in
/-- **Witness of the hypotheses of `gauge_levelEmbedN_eq_of_recursion`**: the end points of the
rows of `R` are nodes (`rowNodes`; the top of a pillar of `𝐁^♭` is one, lem:tower-top-nodes), and
the flat gauge `v = 1` satisfies the recursion (I-3-98) for the flat families `F₀ = F = 1` at
every site. -/
theorem gaugeRecursion_hypotheses_one {L N K : ℕ} {G : Type*} [Group G] (o : List ι)
    (R : RowFamily ι L N K) :
    (∀ (i : Fin (K + 1)), ∀ b ∈ R i, levelEmbedN L N K i b.site ∈ rowNodes L N K R) ∧
    ∀ j (w : ι → ZMod (towerSize L N (j + 1))),
      (1 : BareSite ι L N K → G) (levelEmbedN L N K (j + 1) w) =
        (pathHolonomy (Pi.single · 1)
          ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ *
          (1 : BareSite ι L N K → G)
            (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) w)) *
          pathHolonomy (Pi.single · 1)
            ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) (j + 1))
            (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
            (axialWord o (torusBlockOffset L (towerSize L N j) w)) :=
  ⟨fun i b hb ↦ ⟨i, b, hb, Or.inl rfl⟩, fun _ _ ↦ by
    simp only [Pi.one_apply, mul_one, inv_mul_cancel]⟩

/-- **The first bound of (I-93-66) for the ascent product of `W = e^{iηH} U₀`** (YM3 L39775–39792;
a reduction: the gauge `u(B) = v_q⁻¹ 𝒯_{W(B)}` and the top factor `v_q` are owed, module doc; its
instance at the pillars of `𝐁^♭` is
`norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites`; three directions, `#n ≤ 3`,
`L ≥ 2`, `N ≥ 3`). Let `U₀` be a real base on the bare level `K`, `P` a family of sites of the
levels `i₀ ≤ i ≤ K` closed under parents (a pillar with top level `i₀`,
YM3's level `q = K - i₀`) on whose tops the ascent product is `1` (the empty ascent), `H` a
traceless form with `|H| ≤ s` on the determining links of every comb link of `P`, the base
curvature in the averaging domain on their boxes ("provided the base curvature there is in the
averaging domain"), and `h_y/L < c_plain`, `h_y = ξ_y s`, `ξ_y = L^{-i₀}` (every contour logarithm
in its domain). Then on `P i` the ascent product `𝒯_W = freeAxialGaugeLevel 1 (M W)` of
`W = e^{iηH} U₀`, `η = L^{-K}`, and its inverse have norm at most `e^{c_u h_y}`,
`c_u = d C_Q L/(L - 1)`: the contour factor at level `j + 1` (YM3's `i = K - j - 1 < q`) and its
inverse have norm at most `e^{d C_Q L^{-j} s} = e^{C(L) L^{i+1-q} h_y}`, `C(L) = d C_Q`, by I-27-78
relative to `U₀` (`norm_finestComplexAverage_expField_mul_le`; a comb has at most `d L` steps),
and `∑_{i<q} L^{i-q} ≤ (L - 1)⁻¹` (`geom_sum_Ico_le_of_lt_one`). -/
theorem norm_freeAxialGaugeLevel_finestComplexAverage_le {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ}
    {o : List ι} (ho : o.Nodup) (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {H : Form ι n (ι → ZMod (towerSize L N K))} {s : ℝ} (hs0 : 0 ≤ s) {i₀ : ℕ}
    {P : (i : ℕ) → Set (ι → ZMod (towerSize L N i))}
    (hP : ∀ j, i₀ ≤ j → j < K → ∀ w ∈ P (j + 1), torusBlockIndex L (towerSize L N j) w ∈ P j)
    (htop : ∀ y ∈ P i₀, freeAxialGaugeLevel L N K o Ω R 1 (fun m ↦ finestComplexAverage L N K m
      (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) i₀ y = 1)
    (hϖ : ∀ j, i₀ ≤ j → j < K → ∀ w ∈ P (j + 1),
      ∀ c ∈ pathLinks (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
        (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
        (axialWord o (torusBlockOffset L (towerSize L N j) w)),
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - (j + 1))) c.site)
        (blockBoxHigh (L ^ (K - (j + 1))) c.site c.dir (L ^ (K - (j + 1)))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - (j + 1))) c.site)
          (blockBoxHigh (L ^ (K - (j + 1))) c.site c.dir (L ^ (K - (j + 1)))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - (j + 1))))
    (hH : ∀ j, i₀ ≤ j → j < K → ∀ w ∈ P (j + 1),
      ∀ c ∈ pathLinks (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
        (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
        (axialWord o (torusBlockOffset L (towerSize L N j) w)),
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K (j + 1) l.site = c.site ∨
        towerIndex L N K (j + 1) l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K (j + 1) (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K (j + 1) (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      ‖H l‖ ≤ s)
    (hs : levelSpacing L i₀ * s / L < plainAveragePerturbationRadius (Fintype.card ι) L) :
    ∀ i, i₀ ≤ i → i ≤ K → ∀ x ∈ P i,
      ‖((freeAxialGaugeLevel L N K o Ω R 1 (fun m ↦ finestComplexAverage L N K m
        (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) i x :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp ((Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * L /
          ((L : ℝ) - 1) * (levelSpacing L i₀ * s)) ∧
      ‖(((freeAxialGaugeLevel L N K o Ω R 1 (fun m ↦ finestComplexAverage L N K m
        (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) i x)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp ((Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * L /
          ((L : ℝ) - 1) * (levelSpacing L i₀ * s)) := by
  have hCQ := plainAverageConstant_pos (Fintype.card ι) L
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hL0 : (0 : ℝ) < L := by linarith
  have e1 : levelSpacing L i₀ * s / L = s / (L : ℝ) ^ (i₀ + 1) := by
    rw [levelSpacing, pow_succ]
    field_simp
  rw [e1] at hs
  have hcomb : ∀ j, i₀ ≤ j → j < K → ∀ w ∈ P (j + 1),
      ‖((pathHolonomy (Pi.single · 1) (finestComplexAverage L N K (j + 1)
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)) : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)‖ ≤ Real.exp ((Fintype.card ι : ℝ) *
              plainAverageConstant (Fintype.card ι) L * s * ((L : ℝ)⁻¹) ^ j) ∧
        ‖(((pathHolonomy (Pi.single · 1) (finestComplexAverage L N K (j + 1)
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ)‖ ≤ Real.exp ((Fintype.card ι : ℝ) *
              plainAverageConstant (Fintype.card ι) L * s * ((L : ℝ)⁻¹) ^ j) := by
    intro j hj hjK w hw
    have hτc : s / (L : ℝ) ^ (j + 1) < plainAveragePerturbationRadius (Fintype.card ι) L :=
      lt_of_le_of_lt (div_le_div_of_nonneg_left hs0 (by positivity)
        (pow_le_pow_right₀ hL1.le (by omega))) hs
    have hlink : ∀ c ∈ pathLinks (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
        (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
        (axialWord o (torusBlockOffset L (towerSize L N j) w)),
        ‖((finestComplexAverage L N K (j + 1)
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U) c :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
          Real.exp (plainAverageConstant (Fintype.card ι) L * (s / (L : ℝ) ^ (j + 1))) ∧
        ‖(((finestComplexAverage L N K (j + 1)
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U) c)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
          Real.exp (plainAverageConstant (Fintype.card ι) L * (s / (L : ℝ) ^ (j + 1))) := by
      intro c hc
      have hLK : (L : ℝ) ^ K = (L : ℝ) ^ (K - (j + 1)) * (L : ℝ) ^ (j + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hτ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          (towerIndex L N K (j + 1) l.site = c.site ∨
            towerIndex L N K (j + 1) l.site = c.site + Pi.single c.dir 1) →
          (towerIndex L N K (j + 1) (l.site + Pi.single l.dir 1) = c.site ∨
            towerIndex L N K (j + 1) (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
          (L : ℝ) ^ (K - (j + 1)) * ‖(((levelSpacing L K : ℝ) : ℂ) • H) l‖ ≤
            s / (L : ℝ) ^ (j + 1) := by
        intro l h1 h2
        have hHl := hH j hj hjK w hw c hc l h1 h2
        rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (levelSpacing_pos (NeZero.pos L) K).le, levelSpacing, hLK]
        have hA : (0 : ℝ) < (L : ℝ) ^ (K - (j + 1)) := by positivity
        have hB : (0 : ℝ) < (L : ℝ) ^ (j + 1) := by positivity
        calc (L : ℝ) ^ (K - (j + 1)) * (((L : ℝ) ^ (K - (j + 1)) * (L : ℝ) ^ (j + 1))⁻¹ * ‖H l‖)
            = ‖H l‖ / (L : ℝ) ^ (j + 1) := by field_simp
          _ ≤ s / (L : ℝ) ^ (j + 1) := div_le_div_of_nonneg_right hHl hB.le
      obtain ⟨-, h1, h2⟩ := norm_finestComplexAverage_expField_mul_le hN hd hn hL (K := K)
        (i := j + 1) (by omega) hU (hϖ j hj hjK w hw c hc) hτ hτc
      exact ⟨h1, h2⟩
    have hK1 : 1 ≤ Real.exp (plainAverageConstant (Fintype.card ι) L * (s / (L : ℝ) ^ (j + 1))) :=
      Real.one_le_exp (by positivity)
    obtain ⟨h1, h2⟩ := norm_pathHolonomy_units_le_of_mem_pathLinks hK1 _ _ hlink
    rw [← Real.exp_nat_mul] at h1 h2
    have hlen : ((axialWord o (torusBlockOffset L (towerSize L N j) w)).length : ℝ) ≤
        Fintype.card ι * L := by
      exact_mod_cast length_axialWord_le ho fun ν ↦ natAbs_torusBlockOffset_le w ν
    have hexp : ((axialWord o (torusBlockOffset L (towerSize L N j) w)).length : ℝ) *
        (plainAverageConstant (Fintype.card ι) L * (s / (L : ℝ) ^ (j + 1))) ≤
        (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * s * ((L : ℝ)⁻¹) ^ j := by
      calc _ ≤ (Fintype.card ι * L) *
            (plainAverageConstant (Fintype.card ι) L * (s / (L : ℝ) ^ (j + 1))) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = _ := by
            rw [inv_pow, pow_succ]
            field_simp
    exact ⟨h1.trans (Real.exp_le_exp.2 hexp), h2.trans (Real.exp_le_exp.2 hexp)⟩
  have key := norm_freeAxialGaugeLevel_one_le_of_mem o Ω R (fun m ↦ finestComplexAverage L N K m
      (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U))
    (c := fun j ↦ (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * s *
      ((L : ℝ)⁻¹) ^ j) (fun j ↦ by positivity) (M := K) hP le_rfl
    (fun y hy ↦ by rw [htop y hy]; simp) hcomb
  intro i hi hiK x hx
  obtain ⟨h1, h2⟩ := key i hi hiK x hx
  have hg := geom_sum_Ico_le_of_lt_one (x := (L : ℝ)⁻¹) (m := i₀) (n := i) (by positivity)
    (inv_lt_one_of_one_lt₀ hL1)
  have hsum : 0 + ∑ j ∈ Finset.Ico i₀ i, (Fintype.card ι : ℝ) *
      plainAverageConstant (Fintype.card ι) L * s * ((L : ℝ)⁻¹) ^ j ≤
      (Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * L / ((L : ℝ) - 1) *
        (levelSpacing L i₀ * s) := by
    rw [zero_add, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans (le_of_eq ?_)
    have hL1' : (L : ℝ) - 1 ≠ 0 := (sub_pos.2 hL1).ne'
    have e2 : (1 : ℝ) - (L : ℝ)⁻¹ = ((L : ℝ) - 1) / L := by
      field_simp
    rw [e2, levelSpacing, inv_pow]
    field_simp
  exact ⟨h1.trans (Real.exp_le_exp.2 hsum), h2.trans (Real.exp_le_exp.2 hsum)⟩

omit [Nonempty n] in
/-- **Witness of the hypotheses of `norm_freeAxialGaugeLevel_finestComplexAverage_le`** at the flat
base `U₀ = 1`, the form `H = 0` with `s = 0`, the top level `i₀ = 0` and the family `P = univ`:
`P` is closed under parents, the ascent product is `1` on level `0`, the curvature of `1` vanishes
on every box, `|0| ≤ 0` and `ξ_y · 0 / L < c_plain`. -/
theorem freeAscent_hypotheses_one {L N K : ℕ} [NeZero L] [NeZero N] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (R : RowFamily ι L N K)
    (F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → (Matrix n n ℂ)ˣ) (m : ℕ) :
    (∀ j, ∀ w ∈ (Set.univ : Set (ι → ZMod (towerSize L N (j + 1)))),
      torusBlockIndex L (towerSize L N j) w ∈ (Set.univ : Set (ι → ZMod (towerSize L N j)))) ∧
    (∀ y, freeAxialGaugeLevel L N K o Ω R 1 F 0 y = 1) ∧
    (∀ p : LatticePlaquette (ι → ℤ) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
            ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * m)) ∧
    (∀ l, ‖(0 : Form ι n (ι → ZMod (towerSize L N K))) l‖ ≤ 0) ∧
    levelSpacing L 0 * 0 / L < plainAveragePerturbationRadius (Fintype.card ι) L := by
  refine ⟨fun _ _ _ ↦ Set.mem_univ _, fun _ ↦ rfl, fun p ↦ ?_, fun _ ↦ by simp,
    by simpa using plainAveragePerturbationRadius_pos (Fintype.card ι) L⟩
  have h1 : (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      Matrix.specialUnitaryGroup.toUnitary
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ) l)) =
        1 :=
    funext fun _ ↦ map_one _
  rw [h1]
  simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
    OneMemClass.coe_one, sub_self, norm_zero]
  exact div_nonneg (plainAverageCurvatureRadius_pos _ L).le (by positivity)

/-! ### The pillars of the reduced determining set (proof of I-3-96; lem:tower-top-nodes) -/

omit [LinearOrder ι] in
/-- A shift by `σ ∈ ℤ` along one direction moves a site by at most `|σ|` in the torus sup
distance. -/
theorem torusSupDist_add_single_intCast_le {T : ℕ} [NeZero T] [DecidableEq ι] (x : ι → ZMod T)
    (μ : ι) (σ : ℤ) : ZMod.torusSupDist x (x + Pi.single μ (σ : ZMod T)) ≤ σ.natAbs := by
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
  by_cases h : ν = μ
  · subst h
    exact (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := -σ) (by simp)).trans_eq
      (Int.natAbs_neg σ)
  · simp [Pi.single_eq_of_ne h]

omit [LinearOrder ι] in
/-- **Two fine sites in one block of a separated region sequence** (`IsSeparatedTower` from the
bare level, YM3 L2246–2253: every member `Ω_t` is a union of `𝔐`-cubes of level `t`): if two fine
sites have the same site of level `m` and `K - m ≤ t ≤ K`, one lies in `Ω t` iff the other does
(the block of side `L^{K-m}` lies in one `𝔐`-cube of level `t`). -/
theorem mem_of_towerIndex_eq_of_isSeparatedTower {L N K 𝔐 R₁ : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    {m t : ℕ} (hm : m ≤ K) (ht : t ≤ K) (hmt : K - m ≤ t) {x x' : BareSite ι L N K}
    (hxx : towerIndex L N K m x' = towerIndex L N K m x) (hx : x ∈ Ω t) : x' ∈ Ω t := by
  refine (hΩ.2.1 t ht).1 x hx x' fun μ ↦ div_eq_div_of_dvd (a := L ^ (K - m)) ?_ ?_
  · rw [Nat.zero_add]
    exact Dvd.dvd.mul_left (pow_dvd_pow L hmt) 𝔐
  · have h := congrFun hxx μ
    rw [← (ZMod.val_injective _).eq_iff, val_towerIndex hm, val_towerIndex hm] at h
    exact h

omit [Fintype ι] in
/-- **The comb links of a pillar site lie in the pillar** (YM3 proof of Proposition I-3-96,
L2525–2548: "the parent exists uniquely and belongs to the same pillar […] For a triple belonging to
`B^j(x_j)`, the comb lies in `B(z) ⊂ B^{j-n}(x_j)`"): for a site `w` of level `j + 1` in the pillar
of a site `y` of level `i₀ ≤ j` (`towerIndex (j + 1) i₀ w = y`), both end points of every link of
the comb `Γ_{z,w}` from the centre `z` of its block (`axialWord o` of the offset, `o` without
repetition) lie in the pillar. -/
theorem towerIndex_eq_of_mem_pathLinks_axialWord [Finite ι] {L N : ℕ} [NeZero L] [NeZero N]
    {o : List ι}
    (ho : o.Nodup) {i₀ j : ℕ} (hj : i₀ ≤ j) {y : ι → ZMod (towerSize L N i₀)}
    {w : ι → ZMod (towerSize L N (j + 1))} (hw : towerIndex L N (j + 1) i₀ w = y)
    {c : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι}
    (hc : c ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
      (axialWord o (torusBlockOffset L (towerSize L N j) w))) :
    towerIndex L N (j + 1) i₀ c.site = y ∧
      towerIndex L N (j + 1) i₀ (c.site + Pi.single c.dir 1) = y := by
  obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho
    (torusBlockIndex L (towerSize L N j) w) (fun ν ↦ torusBlockOffset_mem_box w ν) hc
  have e : ∀ v : ι → ZMod (towerSize L N (j + 1)), towerIndex L N (j + 1) i₀ v =
      towerIndex L N j i₀ (torusBlockIndex L (towerSize L N j) v) :=
    fun v ↦ towerIndex_succ_eq_towerIndex_torusBlockIndex hj v
  exact ⟨(e _).trans ((congrArg (towerIndex L N j i₀) h1).trans ((e w).symm.trans hw)),
    (e _).trans ((congrArg (towerIndex L N j i₀) h2).trans ((e w).symm.trans hw))⟩

/-- **lem:tower-top-nodes, the separated clause** (YM3 L2604–2650: "Condition (I-3-97) holds […]
for every bond set of a decreasing sequence satisfying eq:tower-separation"; at `j ≥ 1`): for a
region sequence separated from the bare level (`IsSeparatedTower`) with `L ≤ R₁ 𝔐` (the source's
`R₁ ≥ L`) and `L ≥ 2`, every site `y` of `Λ_j` (`levelSites`, carrier level `i₀ = K - j < K`) is a
node of the reduced determining set `𝐁^♭` (`rowNodes (reducedRows …)`). The bond from `y` to its
neighbour `y ± e_μ` in the same block of the next level is a reduced row: the neighbour is not in
`Ω_{j+1}`, a union of next-level cubes (L2622–2625), and a fine site of it at distance `L^j` from a
fine site of `y` lies in `Ω_{j-1} ⊂ Ω₀` by the separation (L2633–2637). -/
theorem levelEmbedN_mem_rowNodes_reducedRows {L N K 𝔐 R₁ : ℕ} [NeZero L] [NeZero N] [Nonempty ι]
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω)
    (hL : 2 ≤ L) (hR : L ≤ R₁ * 𝔐) {i₀ : ℕ} (hi₀ : i₀ < K) {y : ι → ZMod (towerSize L N i₀)}
    (hy : y ∈ levelSites L N K Ω i₀) :
    levelEmbedN L N K i₀ y ∈ rowNodes L N K (reducedRows L N K Ω) := by
  obtain ⟨x₀, hx₀f, hx₀y⟩ := Finset.mem_image.1 hy
  obtain ⟨hx₀0, hx₀l⟩ := Finset.mem_filter.1 hx₀f
  have hx₀j : x₀ ∈ Ω (K - i₀) := Nat.findGreatest_of_ne_zero hx₀l (by omega)
  have hanti : ∀ a b, a ≤ b → b ≤ K → Ω b ⊆ Ω a := by
    intro a b hab hbK
    induction b, hab using Nat.le_induction with
    | base => exact subset_rfl
    | succ b hab ih => exact (hΩ.1 b (by omega)).trans (ih (by omega))
  -- a fine site within `L^j` of `x₀` lies in `Ω_{j-1} ⊂ Ω₀`
  have hnb : ∀ (μ : ι) (σ : ℤ), σ.natAbs ≤ L ^ (K - i₀) →
      x₀ + Pi.single μ (σ : ZMod (towerSize L N K)) ∈ Ω 0 := by
    intro μ σ hσ
    by_contra hx
    have hxj : x₀ + Pi.single μ (σ : ZMod (towerSize L N K)) ∉ Ω (K - i₀ - 1) :=
      fun h ↦ hx (hanti 0 (K - i₀ - 1) (Nat.zero_le _) (by omega) h)
    have hsep := hΩ.2.2 (K - i₀ - 1) (by omega) x₀
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ K - i₀)]; exact hx₀j) _ hxj
    have hd := (torusSupDist_add_single_intCast_le x₀ μ σ).trans hσ
    have hLj : L ^ (K - i₀) ≤ R₁ * 𝔐 * L ^ (0 + (K - i₀ - 1)) := by
      rw [Nat.zero_add]
      calc L ^ (K - i₀) = L * L ^ (K - i₀ - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K - i₀)]
        _ ≤ R₁ * 𝔐 * L ^ (K - i₀ - 1) := Nat.mul_le_mul_right _ hR
    omega
  have himg₀ : y ∈ (Ω 0).image (towerIndex L N K i₀) := Finset.mem_image.2 ⟨x₀, hx₀0, hx₀y⟩
  have himgP : ∀ μ : ι, y + Pi.single μ 1 ∈ (Ω 0).image (towerIndex L N K i₀) := by
    intro μ
    refine Finset.mem_image.2 ⟨_, hnb μ ((L ^ (K - i₀) : ℕ) : ℤ) (by simp), ?_⟩
    rw [Int.cast_natCast, towerIndex_add_single_pow hi₀.le, hx₀y]
  have himgM : ∀ μ : ι, y - Pi.single μ 1 ∈ (Ω 0).image (towerIndex L N K i₀) := by
    intro μ
    have hx := hnb μ (-((L ^ (K - i₀) : ℕ) : ℤ)) (by simp)
    rw [Int.cast_neg, Int.cast_natCast] at hx
    refine Finset.mem_image.2 ⟨_, hx, ?_⟩
    have h := towerIndex_add_single_pow (L := L) (N := N) hi₀.le
      (x₀ + Pi.single μ (-((L ^ (K - i₀) : ℕ) : ZMod (towerSize L N K)))) μ
    rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero, hx₀y] at h
    exact eq_sub_of_add_eq h.symm
  obtain ⟨μ⟩ := ‹Nonempty ι›
  cases i₀ with
  | zero =>
    -- no site of level `0` lies in a further domain
    have h0 : levelInnerSites L N K Ω 0 = ∅ := levelInnerSites_zero
    refine ⟨⟨0, by omega⟩, ⟨y, μ⟩, mem_reducedRows.2 ⟨mem_retainedBonds.2 ⟨Or.inl hy, ?_, ?_⟩,
      himg₀, himgP μ⟩, Or.inl rfl⟩
    · change y ∉ levelInnerSites L N K Ω 0
      rw [h0]
      exact Finset.notMem_empty _
    · change y + Pi.single μ 1 ∉ levelInnerSites L N K Ω 0
      rw [h0]
      exact Finset.notMem_empty _
  | succ m =>
    -- a site in the block of level `m` of `y` is not in `Ω_{j+1}`
    have hni : ∀ v : ι → ZMod (towerSize L N (m + 1)),
        torusBlockIndex L (towerSize L N m) v = torusBlockIndex L (towerSize L N m) y →
        v ∉ levelInnerSites L N K Ω (m + 1) := by
      intro v hv hin
      obtain ⟨x₁, hx₁f, hx₁v⟩ := Finset.mem_image.1 hin
      obtain ⟨-, hx₁l⟩ := Finset.mem_filter.1 hx₁f
      have hx₁m : Multiscale.layer K Ω x₁ = Multiscale.layer K Ω x₁ := rfl
      have hx₁t : x₁ ∈ Ω (K - m) := hanti (K - m) (Multiscale.layer K Ω x₁) (by omega)
        (Multiscale.layer_le K Ω x₁) (Nat.findGreatest_of_ne_zero hx₁m (by omega))
      have he : towerIndex L N K m x₀ = towerIndex L N K m x₁ := by
        rw [← towerIndex_towerIndex (Nat.le_succ m) (by omega) x₀,
          ← towerIndex_towerIndex (Nat.le_succ m) (by omega) x₁, hx₀y, hx₁v,
          towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl,
          towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self, towerIndex_self,
          hv]
      have hx₀t := mem_of_towerIndex_eq_of_isSeparatedTower hΩ (by omega) (by omega) le_rfl he
        hx₁t
      have h2 : K - m ≤ Multiscale.layer K Ω x₀ :=
        Nat.le_findGreatest (P := fun j ↦ x₀ ∈ Ω j) (by omega) hx₀t
      omega
    have hT : (1 : ZMod (towerSize L N (m + 1))).val = 1 := by
      have h0 := towerSize_pos (L := L) (N := N) m
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt]
      rw [towerSize_succ]
      exact lt_of_lt_of_le (by omega : 1 < 2 * 1) (Nat.mul_le_mul hL h0)
    have hTL : L ∣ towerSize L N (m + 1) := ⟨towerSize L N m, rfl⟩
    by_cases hμ : (y μ).val % L = L - 1
    · -- the neighbour `y - e_μ` is in the block of `y`
      obtain ⟨v, hv⟩ : ∃ v : ι → ZMod (towerSize L N (m + 1)), v + Pi.single μ 1 = y :=
        ⟨y - Pi.single μ 1, sub_add_cancel y _⟩
      have h1 : ¬ (v μ).val % L = L - 1 := by
        intro hc
        have hyv : (y μ).val = ((v μ).val + 1) % towerSize L N (m + 1) := by
          rw [← hv, Pi.add_apply, Pi.single_eq_same, ZMod.val_add, hT]
        have h2 : (y μ).val % L = 0 := by
          rw [hyv, Nat.mod_mod_of_dvd _ hTL, Nat.add_mod, hc, Nat.mod_eq_of_lt (by omega : 1 < L),
            Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
        omega
      have hb0 := torusBlockIndex_add_single (L := L) (M := towerSize L N m) v μ
      have hb : torusBlockIndex L (towerSize L N m) v = torusBlockIndex L (towerSize L N m) y := by
        split_ifs at hb0 with hc
        · exact absurd hc h1
        · exact ((add_zero _).symm.trans hb0.symm).trans
            (congrArg (torusBlockIndex L (towerSize L N m)) hv)
      have hv' : v = y - Pi.single μ 1 := eq_sub_of_add_eq hv
      refine ⟨⟨m + 1, by omega⟩, ⟨v, μ⟩, mem_reducedRows.2
        ⟨mem_retainedBonds.2 ⟨Or.inr ?_, hni v hb, ?_⟩, ?_, ?_⟩, Or.inr ?_⟩
      · change v + Pi.single μ 1 ∈ levelSites L N K Ω (m + 1)
        rw [hv]
        exact hy
      · change v + Pi.single μ 1 ∉ levelInnerSites L N K Ω (m + 1)
        rw [hv]
        exact hni y rfl
      · change v ∈ (Ω 0).image (towerIndex L N K (m + 1))
        rw [hv']
        exact himgM μ
      · change v + Pi.single μ 1 ∈ (Ω 0).image (towerIndex L N K (m + 1))
        rw [hv]
        exact himg₀
      · change levelEmbedN L N K (m + 1) y = levelEmbedN L N K (m + 1) (v + Pi.single μ 1)
        rw [hv]
    · -- the neighbour `y + e_μ` is in the block of `y`
      have hb0 := torusBlockIndex_add_single (L := L) (M := towerSize L N m) y μ
      have hb : torusBlockIndex L (towerSize L N m) (y + Pi.single μ 1) =
          torusBlockIndex L (towerSize L N m) y := by
        split_ifs at hb0 with hc
        · exact absurd hc hμ
        · exact hb0.trans (add_zero _)
      exact ⟨⟨m + 1, by omega⟩, ⟨y, μ⟩, mem_reducedRows.2
        ⟨mem_retainedBonds.2 ⟨Or.inl hy, hni y rfl, hni _ hb⟩, himg₀, himgP μ⟩, Or.inl rfl⟩

/-- **The first bound of (I-93-66) for the ascent product on a pillar of `𝐁^♭`** (YM3
L39758–39792 at the source's `h_y = sup_{B^q(y)} ξ_y |ℋ(B)|`; a reduction for the gauge `u(B)`,
whose top factor `v_q` and identification `Φ(B) = W(B)^{u(B)}` are owed, module doc; three
directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`). Let `Ω` be a region sequence separated from the bare level
(`IsSeparatedTower`, eq:tower-separation) with `L ≤ R₁ 𝔐`, `y ∈ Λ_q` a site of carrier level
`i₀ = K - q < K` (`levelSites`, `q ≥ 1`), and `B^q(y)` its pillar: the sites `x` of the levels
`i₀ ≤ i ≤ K` with `towerIndex i i₀ x = y`. If `|H| ≤ s` on the bare bonds of the pillar, the base
curvature is in the averaging domain on every link of the pillar ("provided the base curvature
there is in the averaging domain": at most `a_plain L^{-2(K-i)}` on the box of a link of level `i`)
and `ξ_y s / L < c_plain` (every contour logarithm in its domain), then on the pillar the ascent
product `𝒯_W = freeAxialGaugeLevel 1 (M W)` of `W = e^{iηH} U₀` for `𝐁^♭ = reducedRows Ω` and its
inverse have norm at most `e^{c_u h_y}`, `c_u = d C_Q L/(L - 1)`, `h_y = ξ_y s`. The pillar is
closed under parents, the determining links of its comb links are bare bonds of the pillar
(`towerIndex_eq_of_mem_pathLinks_axialWord`, proof of I-3-96), and its top is a node
(`levelEmbedN_mem_rowNodes_reducedRows`, lem:tower-top-nodes), where `𝒯_W = 1`; then
`norm_freeAxialGaugeLevel_finestComplexAverage_le`. The bound holds on every pillar of level
`q ≥ 1`, in particular on the free ones (L39758–39759). -/
theorem norm_freeAxialGaugeLevel_finestComplexAverage_le_of_mem_levelSites {L N : ℕ} [NeZero L]
    [NeZero N] (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    {K 𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : L ≤ R₁ * 𝔐) {o : List ι}
    (ho : o.Nodup)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {H : Form ι n (ι → ZMod (towerSize L N K))} {s : ℝ} (hs0 : 0 ≤ s) {i₀ : ℕ} (hi₀ : i₀ < K)
    {y : ι → ZMod (towerSize L N i₀)} (hy : y ∈ levelSites L N K Ω i₀)
    (hϖ : ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i i₀ c.site = y → towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)))
    (hH : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i₀ l.site = y →
      towerIndex L N K i₀ (l.site + Pi.single l.dir 1) = y → ‖H l‖ ≤ s)
    (hs : levelSpacing L i₀ * s / L < plainAveragePerturbationRadius (Fintype.card ι) L) :
    ∀ i, i₀ ≤ i → i ≤ K → ∀ x : ι → ZMod (towerSize L N i), towerIndex L N i i₀ x = y →
      ‖((freeAxialGaugeLevel L N K o Ω (reducedRows L N K Ω) 1
        (fun m ↦ finestComplexAverage L N K m
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) i x :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp ((Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * L /
          ((L : ℝ) - 1) * (levelSpacing L i₀ * s)) ∧
      ‖(((freeAxialGaugeLevel L N K o Ω (reducedRows L N K Ω) 1
        (fun m ↦ finestComplexAverage L N K m
          (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) i x)⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp ((Fintype.card ι : ℝ) * plainAverageConstant (Fintype.card ι) L * L /
          ((L : ℝ) - 1) * (levelSpacing L i₀ * s)) := by
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hnode := levelEmbedN_mem_rowNodes_reducedRows hΩ hL hR hi₀ hy
  intro i hi hiK x hx
  refine norm_freeAxialGaugeLevel_finestComplexAverage_le hN hd hn hL ho Ω
    (reducedRows L N K Ω) hU hs0 (P := fun i ↦ {w | towerIndex L N i i₀ w = y})
    (fun j hj _ w hw ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hj w).symm.trans hw)
    (fun y' hy' ↦ ?_) (fun j hj hjK w hw c hc ↦ ?_) (fun j hj hjK w hw c hc l h₁ h₂ ↦ ?_) hs
    i hi hiK x hx
  · have e : y' = y := (towerIndex_self y').symm.trans hy'
    subst e
    exact freeAxialGaugeLevel_eq_one_of_mem_rowNodes o Ω _ 1 _ i₀ hi₀.le y' hnode
  · obtain ⟨hc₁, hc₂⟩ := towerIndex_eq_of_mem_pathLinks_axialWord ho hj hw hc
    exact hϖ (j + 1) (by omega) (by omega) c hc₁ hc₂
  · obtain ⟨hc₁, hc₂⟩ := towerIndex_eq_of_mem_pathLinks_axialWord ho hj hw hc
    have e : ∀ v : ι → ZMod (towerSize L N K), (towerIndex L N K (j + 1) v = c.site ∨
        towerIndex L N K (j + 1) v = c.site + Pi.single c.dir 1) → towerIndex L N K i₀ v = y := by
      intro v hv
      rw [← towerIndex_towerIndex (by omega : i₀ ≤ j + 1) (by omega : j + 1 ≤ K) v]
      rcases hv with hv | hv <;> rw [hv]
      exacts [hc₁, hc₂]
    exact hH l (e _ h₁) (e _ h₂)

/-- **The non-centre sites of a free pillar are free** (YM3 L39758–39759: "A pillar `B^q(y)` of
`𝐁^♭` is free if `q ≥ 1` and it contains no node of `𝐁^♭` other than its top `y`"; Definition
I-3-95, L2459–2465): if the pillar of `y ∈ Λ_q` (`levelSites`, carrier level `i₀`) contains no
node of `R` other than its top (`hfree`, on the bare sites), every site `w` of a level `j + 1`,
`i₀ ≤ j < K`, of the pillar other than the centre of its block is in the free branch of
`freeAxialGaugeLevel`: its parent lies in the pillar of a site of `Λ_q`, `q > K - j - 1`, and `w`
is not a node (a node there would be the top, the embedding of a coarser site, which is a block
centre at every finer level, `towerRoots_subset`). -/
theorem freeBranch_of_mem_pillar {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (BareSite ι L N K)} {R : RowFamily ι L N K} {i₀ j : ℕ} (hj : i₀ ≤ j)
    (hjK : j < K) {y : ι → ZMod (towerSize L N i₀)} (hy : y ∈ levelSites L N K Ω i₀)
    (hfree : ∀ x : BareSite ι L N K, towerIndex L N K i₀ x = y → x ∈ rowNodes L N K R →
      x = levelEmbedN L N K i₀ y)
    {w : ι → ZMod (towerSize L N (j + 1))} (hw : towerIndex L N (j + 1) i₀ w = y)
    (hc : w ≠ torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w)) :
    (∃ j', K - j ≤ j' ∧ j' ≤ K ∧ towerIndex L N K (K - j')
        (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) w)) ∈
          levelSites L N K Ω (K - j')) ∧ levelEmbedN L N K (j + 1) w ∉ rowNodes L N K R := by
  refine ⟨⟨K - i₀, by omega, by omega, ?_⟩, fun hn ↦ ?_⟩
  · have e : K - (K - i₀) = i₀ := by omega
    rw [e, ← towerIndex_towerIndex hj hjK.le, towerIndex_levelEmbedN hjK.le,
      ← towerIndex_succ_eq_towerIndex_torusBlockIndex hj w, hw]
    exact hy
  · have hx := hfree _ (by
      rw [← towerIndex_towerIndex (by omega : i₀ ≤ j + 1) (by omega : j + 1 ≤ K),
        towerIndex_levelEmbedN (by omega), hw]) hn
    have hroot : levelEmbedN L N K i₀ y ∈ towerRoots L N K (K - j) :=
      towerRoots_subset (by omega : K - j ≤ K - i₀) (by omega)
        ((mem_towerRoots_iff (by omega : K - (K - i₀) = i₀)).2 ⟨y, rfl⟩)
    obtain ⟨u, hu⟩ := (mem_towerRoots_iff (by omega : K - (K - j) = j)).1 hroot
    have h4 : w = torusBlockCenter L (towerSize L N j) u := levelEmbedN_injective (by omega)
      (hx.trans (hu.symm.trans (levelEmbedN_succ_torusBlockCenter hjK u).symm))
    exact hc (h4.trans (congrArg (torusBlockCenter L (towerSize L N j))
      ((torusBlockIndex_torusBlockCenter u).symm.trans
        (congrArg (torusBlockIndex L (towerSize L N j)) h4.symm))))

/-- **(I-3-99) on a free pillar of `𝐁^♭`** (YM3 L2580–2592 at the free pillars of L39758–39759;
the substitution behind the gauge `u(B)` of I-93-66, L39784–39786): for a region sequence
separated from the bare level with `L ≤ R₁ 𝔐`, `L ≥ 2`, and a free pillar `B^q(y)` of
`𝐁^♭ = reducedRows Ω` (`y ∈ Λ_q`, carrier level `i₀ = K - q < K`, no node other than its top),
every gauge `v` satisfying the recursion (I-3-98) at the non-centre sites of the pillar is
`v(x) = 𝒯_{F₀}(x)⁻¹ v(y) 𝒯_F(x)` on the pillar: `gauge_levelEmbedN_eq_of_recursion` with its
geometric hypotheses discharged (the pillar is closed under parents, its top is a node,
`levelEmbedN_mem_rowNodes_reducedRows`, and its non-centre sites are free,
`freeBranch_of_mem_pillar`). -/
theorem gauge_levelEmbedN_eq_of_recursion_of_mem_levelSites {L N K 𝔐 R₁ : ℕ} [NeZero L]
    [NeZero N] [Nonempty ι] {G : Type*} [Group G] (o : List ι) {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hL : 2 ≤ L) (hR : L ≤ R₁ * 𝔐)
    (F₀ F : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G)
    (v : BareSite ι L N K → G) {i₀ : ℕ} (hi₀ : i₀ < K) {y : ι → ZMod (towerSize L N i₀)}
    (hy : y ∈ levelSites L N K Ω i₀)
    (hfree : ∀ x : BareSite ι L N K, towerIndex L N K i₀ x = y →
      x ∈ rowNodes L N K (reducedRows L N K Ω) → x = levelEmbedN L N K i₀ y)
    (hv : ∀ j, i₀ ≤ j → j < K → ∀ w : ι → ZMod (towerSize L N (j + 1)),
      towerIndex L N (j + 1) i₀ w = y →
      w ≠ torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w) →
      v (levelEmbedN L N K (j + 1) w) =
        (pathHolonomy (Pi.single · 1) (F₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
          (axialWord o (torusBlockOffset L (towerSize L N j) w)))⁻¹ *
          v (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) w)) *
          pathHolonomy (Pi.single · 1) (F (j + 1))
            (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) w))
            (axialWord o (torusBlockOffset L (towerSize L N j) w))) :
    ∀ i, i₀ ≤ i → i ≤ K → ∀ x : ι → ZMod (towerSize L N i), towerIndex L N i i₀ x = y →
      v (levelEmbedN L N K i x) =
        (freeAxialGaugeLevel L N K o Ω (reducedRows L N K Ω) 1 F₀ i x)⁻¹ *
          v (levelEmbedN L N K i₀ y) *
            freeAxialGaugeLevel L N K o Ω (reducedRows L N K Ω) 1 F i x :=
  fun i hi hiK x hx ↦ gauge_levelEmbedN_eq_of_recursion o Ω (reducedRows L N K Ω) F₀ F v le_rfl
    (P := fun i ↦ {w | towerIndex L N i i₀ w = y})
    (fun _ hj _ w hw ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hj w).symm.trans hw)
    (fun y' hy' ↦ (towerIndex_self y').symm.trans hy')
    (levelEmbedN_mem_rowNodes_reducedRows hΩ hL hR hi₀ hy)
    (fun _ hj hjK _ hw hc ↦ freeBranch_of_mem_pillar hj hjK hy hfree hw hc) hv i hi hiK x hx

/-- **Witness of the free-pillar hypotheses**: for the constant whole-torus sequence every site `y`
of the coarsest level lies in `Λ_K` (every bare site has layer `K`), and its pillar contains no
node of `𝐁^♭` other than its top (the reduced rows are the bonds of level `0`, `reducedRows_univ`,
`retainedBonds_univ`, whose end points are the embedded level-`0` sites). -/
theorem freePillar_hypotheses_univ {L N K : ℕ} [NeZero L] [NeZero N]
    (y : ι → ZMod (towerSize L N 0)) :
    y ∈ levelSites L N K (fun _ ↦ Finset.univ) 0 ∧
      ∀ x : BareSite ι L N K, towerIndex L N K 0 x = y →
        x ∈ rowNodes L N K (reducedRows L N K (fun _ ↦ Finset.univ)) →
          x = levelEmbedN L N K 0 y := by
  have hlay : Multiscale.layer K (fun _ ↦ (Finset.univ : Finset (BareSite ι L N K)))
      (levelEmbedN L N K 0 y) = K := Nat.findGreatest_eq (Finset.mem_univ _)
  refine ⟨Finset.mem_image.2 ⟨levelEmbedN L N K 0 y, Finset.mem_filter.2
    ⟨Finset.mem_univ _, hlay.trans (Nat.sub_zero K).symm⟩,
      towerIndex_levelEmbedN (Nat.zero_le K) y⟩, ?_⟩
  rintro x hx ⟨⟨_ | i, hi⟩, b, hb, hxb⟩
  · have key : ∀ z : ι → ZMod (towerSize L N 0), x = levelEmbedN L N K 0 z →
        x = levelEmbedN L N K 0 y := by
      intro z hz
      rw [hz] at hx ⊢
      rw [towerIndex_levelEmbedN (Nat.zero_le K)] at hx
      rw [hx]
    rcases hxb with h | h
    · exact key _ h
    · exact key _ h
  · rw [reducedRows_univ, retainedBonds_univ] at hb
    simp at hb

/-! ### The covariance of the contour factors at a non-flat base -/

/-- **The complex average of a link at a non-flat base is covariant under a complex gauge near
the real gauges** (YM3 L2556–2562, "Gauge covariance and cancellation of the factors at internal
vertices give `(𝓜^n(U^v))(Γ_{z,x}) = v(z) (𝓜^n U)(Γ_{z,x}) v(x)⁻¹`", at complex data near a real
base; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): for a link `c` of level `i ≤ K`, under the
hypotheses of I-27-78 relative to a real base `U₀` on its box (as in
`norm_finestComplexAverage_expField_mul_le`, with `2 τ < c_plain`), and a gauge `g = h₀ v` of the
bare sites, `h₀` unitary and `v` within `e^s - 1` of `1` on the blocks of the end points of `c`
(`8 s ≤ r_st`), the complex average of `(e^{ia₀} U₀)^g` is defined at `c` and equals
`g(x₋) 𝓜(e^{ia₀} U₀)(c) g(x₊)⁻¹`, `x_±` the iterated block centres of `c_±`
(`complexLevelAverage_gaugeTransform_unitary_mul_expField_mul`). -/
theorem finestComplexAverage_gaugeTransform_expField_mul {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ}
    (hi : i ≤ K) {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)))
    {a₀ : Form ι n (ι → ZMod (towerSize L N K))} {τ : ℝ}
    (hτ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      (L : ℝ) ^ (K - i) * ‖a₀ l‖ ≤ τ)
    (hτc : 2 * τ < plainAveragePerturbationRadius (Fintype.card ι) L)
    (h₀ : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
    {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ y, (towerIndex L N K i y = c.site ∨
        towerIndex L N K i y = c.site + Pi.single c.dir 1) →
      ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    finestComplexAverageDefined L N K i
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c ∧
      finestComplexAverage L N K i
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ ((Unitary.toUnits ∘ h₀) * v) (levelEmbedN L N K i y))
          (finestComplexAverage L N K i (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) c := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, by omega⟩
  rw [Nat.add_sub_cancel_left] at hϖ hτ
  have key := complexLevelAverage_gaugeTransform_unitary_mul_expField_mul hN hd hn hL i k hU hϖ
    (a₀ := a₀) (fun l hl ↦ hτ l hl.1 hl.2) hτc h₀ hs hv hsr
  have hF : finestComplexAverage L N (i + k) i (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U) =
      complexLevelAverage L N i (i + k - i) (cast (levelFieldUnits_cast_eq L N hi)
        (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U)) := by
    funext b
    simp only [finestComplexAverage, hi, ↓reduceDIte]
  rw [hF]
  simp only [finestComplexAverage, finestComplexAverageDefined, hi, ↓reduceDIte]
  have gen : ∀ (k' : ℕ), k = k' → ∀ (e : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι →
      (Matrix n n ℂ)ˣ) = (LatticeLink (ι → ZMod (towerSize L N (i + k'))) ι → (Matrix n n ℂ)ˣ)),
      complexLevelAverageDefined (Matrix n n ℂ) L N i k'
        (cast e (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U))) c ∧
      complexLevelAverage L N i k'
          (cast e (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            ((Unitary.toUnits ∘ h₀) * v) (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U))) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ ((Unitary.toUnits ∘ h₀) * v) (levelEmbedN L N (i + k) i y))
          (complexLevelAverage L N i k'
            (cast e (expField (fun l ↦ (a₀ l : Matrix n n ℂ)) * U))) c := by
    rintro k' rfl e
    simpa only [cast_eq] using key
  exact gen (i + k - i) (by omega) _

omit [Fintype ι] in
/-- **The comb transports are covariant when the averages of their links are** (YM3 L2556–2562:
"cancellation of the factors at internal vertices"): for any averaging map `F` from the bare
level to the level `i` (e.g. `finestComplexAverage L N K i`), if on every link of the path from
`x` along `w` the average of `W^g` is the gauge transform of that of `W` by `g` at the iterated
block centres (`finestComplexAverage_gaugeTransform_expField_mul`), then
`(F W^g)(Γ) = g(x) (F W)(Γ) g(pathEnd x w)⁻¹` (`pathHolonomy_gaugeTransform`). -/
theorem pathHolonomy_map_gaugeTransform_of_mem_pathLinks {L N K i : ℕ} {G : Type*} [Group G]
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) →
      LatticeLink (ι → ZMod (towerSize L N i)) ι → G)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (g : BareSite ι L N K → G)
    (x : ι → ZMod (towerSize L N i)) (w : List (ι × Bool))
    (h : ∀ c ∈ pathLinks (Pi.single · 1) x w,
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ g (levelEmbedN L N K i y)) (F W) c) :
    pathHolonomy (Pi.single · 1)
        (F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W)) x w =
      g (levelEmbedN L N K i x) * pathHolonomy (Pi.single · 1) (F W) x w *
        (g (levelEmbedN L N K i (pathEnd (Pi.single · 1) x w)))⁻¹ :=
  (pathHolonomy_congr h).trans (pathHolonomy_gaugeTransform (F W) _ x w)

/-- **The complex averages on a pillar are defined and covariant under a complex gauge near the
real gauges** (YM3 L2556–2562 and the partial-domain criterion of L2550–2554, at the complex field
`W = e^{iηH} U₀` near a real base `U₀`, `η = L^{-K}`; three directions, `#n ≤ 3`, `L ≥ 2`,
`N ≥ 3`): on the pillar of a site `y` of level `i₀`, under the hypotheses of
`pathHolonomy_finestComplexAverage_gaugeTransform_of_mem_pillar`, at every link `c` of a level
`i > i₀` with both end points in the pillar the complex average of `W^g` is defined and equals
`g(c₋) 𝓜W(c) g(c₊)⁻¹` at the iterated block centres
(`finestComplexAverage_gaugeTransform_expField_mul` at `τ = s L^{-i}`:
`2 τ ≤ 2 ξ_y s / L < c_plain`). -/
theorem finestComplexAverage_gaugeTransform_of_mem_pillar {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    {K : ℕ} {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {H : Form ι n (ι → ZMod (towerSize L N K))} {s : ℝ} (hs0 : 0 ≤ s) {i₀ : ℕ}
    {y : ι → ZMod (towerSize L N i₀)}
    (hϖ : ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i i₀ c.site = y → towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)))
    (hH : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i₀ l.site = y →
      towerIndex L N K i₀ (l.site + Pi.single l.dir 1) = y → ‖H l‖ ≤ s)
    (hs : 2 * (levelSpacing L i₀ * s / L) < plainAveragePerturbationRadius (Fintype.card ι) L)
    (h₀ : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
    {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ} {s' : ℝ} (hs' : 0 ≤ s')
    (hv : ∀ x : BareSite ι L N K, towerIndex L N K i₀ x = y →
      ‖(v x : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1 ∧
        ‖(↑(v x)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) L) :
    ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i i₀ c.site = y → towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y →
      finestComplexAverageDefined L N K i
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            ((Unitary.toUnits ∘ h₀) * v)
            (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) c ∧
        finestComplexAverage L N K i
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              ((Unitary.toUnits ∘ h₀) * v)
              (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)) c =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun y ↦ ((Unitary.toUnits ∘ h₀) * v) (levelEmbedN L N K i y))
            (finestComplexAverage L N K i
              (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U))
            c := by
  intro i hi hiK c hc₁ hc₂
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have hτc : 2 * (s / (L : ℝ) ^ i) < plainAveragePerturbationRadius (Fintype.card ι) L := by
    have e1 : levelSpacing L i₀ * s / L = s / (L : ℝ) ^ (i₀ + 1) := by
      rw [levelSpacing, pow_succ]
      field_simp
    rw [e1] at hs
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs0
      (by positivity) (pow_le_pow_right₀ hL1.le (by omega))) (by norm_num)) hs
  -- the bare sites over the end points of `c` lie in the pillar
  have e : ∀ v' : BareSite ι L N K, (towerIndex L N K i v' = c.site ∨
      towerIndex L N K i v' = c.site + Pi.single c.dir 1) → towerIndex L N K i₀ v' = y := by
    intro v' hv'
    rw [← towerIndex_towerIndex hi.le hiK v']
    rcases hv' with hv' | hv' <;> rw [hv']
    exacts [hc₁, hc₂]
  refine finestComplexAverage_gaugeTransform_expField_mul hN hd hn hL hiK hU
    (hϖ i hi hiK c hc₁ hc₂) (τ := s / (L : ℝ) ^ i) (fun l h₁ h₂ ↦ ?_) hτc h₀ hs'
    (fun v' hv' ↦ hv v' (e v' hv')) hsr
  have hHl := hH l (e _ h₁) (e _ h₂)
  have hLK : (L : ℝ) ^ K = (L : ℝ) ^ (K - i) * (L : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiK]
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (levelSpacing_pos (NeZero.pos L) K).le, levelSpacing, hLK]
  have hA : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hB : (0 : ℝ) < (L : ℝ) ^ i := by positivity
  calc (L : ℝ) ^ (K - i) * (((L : ℝ) ^ (K - i) * (L : ℝ) ^ i)⁻¹ * ‖H l‖)
      = ‖H l‖ / (L : ℝ) ^ i := by field_simp
    _ ≤ s / (L : ℝ) ^ i := div_le_div_of_nonneg_right hHl hB.le

/-- **The comb transports on a pillar are covariant under a complex gauge near the real gauges**
(YM3 L2556–2562: `(𝓜^n(U^v))(Γ_{z,x}) = v(z) (𝓜^n U)(Γ_{z,x}) v(x)⁻¹`, at the complex field
`W = e^{iηH} U₀` near a real base `U₀`, `η = L^{-K}`; three directions, `#n ≤ 3`, `L ≥ 2`,
`N ≥ 3`): on the pillar of a site `y` of level `i₀` (the sites `x` with `towerIndex i i₀ x = y`),
if the base curvature is in the averaging domain on every link of the pillar, `|H| ≤ s` on its
bare bonds with `2 ξ_y s / L < c_plain`, and `g = h₀ v` with `h₀` unitary and `v` within
`e^{s'} - 1` of `1` on its bare sites (`8 s' ≤ r_st`), then for every site `x` of a level
`j + 1 > i₀` of the pillar and the comb `Γ_{z,x}` from the centre `z` of its block (a full comb
order `o`), `𝓜(W^g)(Γ_{z,x}) = g(z) 𝓜W(Γ_{z,x}) g(x)⁻¹`, `z` read at its finest embedding. The
links of the comb lie in the pillar (`towerIndex_eq_of_mem_pathLinks_axialWord`); then
`finestComplexAverage_gaugeTransform_expField_mul` and
`pathHolonomy_map_gaugeTransform_of_mem_pathLinks`. -/
theorem pathHolonomy_finestComplexAverage_gaugeTransform_of_mem_pillar {L N : ℕ} [NeZero L]
    [NeZero N] (hN : 3 ≤ N) (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    {K : ℕ} {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {H : Form ι n (ι → ZMod (towerSize L N K))} {s : ℝ} (hs0 : 0 ≤ s) {i₀ : ℕ}
    {y : ι → ZMod (towerSize L N i₀)}
    (hϖ : ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i i₀ c.site = y → towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)))
    (hH : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K i₀ l.site = y →
      towerIndex L N K i₀ (l.site + Pi.single l.dir 1) = y → ‖H l‖ ≤ s)
    (hs : 2 * (levelSpacing L i₀ * s / L) < plainAveragePerturbationRadius (Fintype.card ι) L)
    (h₀ : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ))
    {v : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ} {s' : ℝ} (hs' : 0 ≤ s')
    (hv : ∀ x : BareSite ι L N K, towerIndex L N K i₀ x = y →
      ‖(v x : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1 ∧
        ‖(↑(v x)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1)
    (hsr : 8 * s' ≤ straighteningRadius (Fintype.card ι) L) :
    ∀ j, i₀ ≤ j → j < K → ∀ x : ι → ZMod (towerSize L N (j + 1)),
      towerIndex L N (j + 1) i₀ x = y →
      pathHolonomy (Pi.single · 1) (finestComplexAverage L N K (j + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            ((Unitary.toUnits ∘ h₀) * v)
            (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)))
          (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
          (axialWord o (torusBlockOffset L (towerSize L N j) x)) =
        ((Unitary.toUnits ∘ h₀) * v)
            (levelEmbedN L N K j (torusBlockIndex L (towerSize L N j) x)) *
          pathHolonomy (Pi.single · 1) (finestComplexAverage L N K (j + 1)
            (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U))
            (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
            (axialWord o (torusBlockOffset L (towerSize L N j) x)) *
          (((Unitary.toUnits ∘ h₀) * v) (levelEmbedN L N K (j + 1) x))⁻¹ := by
  intro j hj hjK x hx
  have hend : pathEnd (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
      (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
      (axialWord o (torusBlockOffset L (towerSize L N j) x)) = x := by
    refine (pathEnd_axialWord_of_nodup ho ho' _ _).trans ?_
    refine (congrArg (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x) +
      ·) (sum_zsmul_single_one _)).trans ?_
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  refine (pathHolonomy_map_gaugeTransform_of_mem_pathLinks (finestComplexAverage L N K (j + 1))
    (expField (fun l ↦ ((((levelSpacing L K : ℝ) : ℂ) • H) l : Matrix n n ℂ)) * U)
    ((Unitary.toUnits ∘ h₀) * v)
    (torusBlockCenter L (towerSize L N j) (torusBlockIndex L (towerSize L N j) x))
    (axialWord o (torusBlockOffset L (towerSize L N j) x)) fun c hc ↦ ?_).trans ?_
  · obtain ⟨hc₁, hc₂⟩ := towerIndex_eq_of_mem_pathLinks_axialWord ho hj hx hc
    exact (finestComplexAverage_gaugeTransform_of_mem_pillar hN hd hn hL hU hs0 hϖ hH hs h₀ hs'
      hv hsr (j + 1) (by omega) (by omega) c hc₁ hc₂).2
  · rw [hend, levelEmbedN_succ_torusBlockCenter hjK]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- **Witness of the gauge hypotheses of `finestComplexAverage_gaugeTransform_expField_mul`** (and
of `complexLevelAverage_gaugeTransform_expField_mul`): the radius `τ = 0` satisfies
`2 τ < c_plain`, and the gauge `v = 1` is within `e^0 - 1` of `1` with `8 · 0 ≤ r_st`; the base
`U₀ = 1` satisfies the curvature hypothesis on every box (`freeAscent_hypotheses_one`). -/
theorem gaugeCovariance_hypotheses_one {X : Type*} (d L : ℕ) [NeZero L] :
    2 * (0 : ℝ) < plainAveragePerturbationRadius d L ∧
      (∀ y : X, ‖(((1 : X → (Matrix n n ℂ)ˣ) y : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          Real.exp 0 - 1 ∧
        ‖(↑((1 : X → (Matrix n n ℂ)ˣ) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp 0 - 1) ∧
      8 * (0 : ℝ) ≤ straighteningRadius d L :=
  ⟨by simpa using plainAveragePerturbationRadius_pos d L, fun _ ↦ by simp,
    by simpa using straighteningRadius_nonneg d L⟩

end LatticeGauge.LargeField
