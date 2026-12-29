/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverage

/-!
# The accumulated top factor on a pillar

YM3/YM3_main.tex @5d883a6, I-93-66 (L39783–39792): "The gauge is
`u(B)(x) = v_q[U₀; ηℋ(B)](y)⁻¹ 𝒯_{W(B)}(x)` […] At level `i < q` the logarithm of its contour
factor is bounded by `C(L) L^{i+1-q} h_y`, by I-27-78; the accumulated top factor satisfies the
same geometric sum bound." The bound is printed in the proof of (II-8-18) (L44684–44697):
"`u_B(y)⁻¹ = v_q[ℋ(B)](y)`. This factor depends only on the pillar of `y`. On the ball
`ξ_y sup|a| < c_𝒬`, its factors have logarithms `Y_m` with `|Y_m| ≤ 2κ₆ L^{m-q} ξ_y sup|a|`,
`∑_{m<q} |Y_m| ≤ 2κ₆/(L-1) ξ_y sup|a|`. These are the one-step contour estimate and the
centered averaging bounds used in I-27-78."

The accumulated factor `v_k[𝐔; a](y)` (`accumulatedFactor`, L28044–28049) is the product of
the one-step vertices `𝗏(W_j, a_j)` along the straightened iterates; its bound at a non-flat real
base is obtained in the comb frame of the pillar:

* `norm_accumulatedFactor_expField_sub_one_le`: **at a flat complex base** `e^{iηA'}`
  (prop:flat-complex-averaging): `v_k[e^{iηA'}; ηA]^{±1}` within
  `exp (2 κ_st η ‖A‖ ∑_{j<k} L^j) - 1` of `1`, each factor `𝗏(W_j, a_j)` at the base
  `W_j = e^{iB_j}` with `‖a_j‖ ≤ 2 L^j η ‖A‖` (`straighteningVertex_bounds`);
* `torusBlockIndex_of_mem_pathLinks_contourFamily`, `straighteningVertex_congr_of_block`,
  `accumulatedFactor_congr_of_pillar`: **locality** — the contours of a block stay in the block,
  the vertex reads the block only, and `v_k(y)` reads the pillar `B^k(y)` only (L44686: "This
  factor depends only on the pillar of `y`");
* `straighteningVertex_gaugeTransform_of_stepDefined`, `accumulatedFactor_succ`,
  `accumulatedFactor_gaugeTransform`: **covariance** under a unitary gauge on the domain of the
  straightened iterates, `v_k[U^g; Ad(g) a](y) = g(x_y) v_k[U; a](y) g(x_y)⁻¹`
  (eq:straightening-covariance at every step);
* `exists_lift_of_towerIndex_eq`, `norm_gaugeTransform_combGauge_sub_one_le_of_towerIndex_eq`,
  `exists_form_combGauge_eq_expField_of_pillar`: **the comb frame of a pillar** (Lemma I-10-51
  on the box of `B^k(y)`): `U₀^h = e^{iB}` on the pillar, `‖B‖ ≤ 8 α L^{-k}` for curvature
  `≤ α L^{-2k}` on the box;
* `blockBoxLow_apply`, `blockBoxHigh_apply`, `mem_pillarBox_of_mem_blockBox`,
  `norm_plaquetteHolonomy_sub_one_le_of_pillarBox`: the double blocks of a pillar lie in the box
  of the pillar, so the curvature proviso on the pillar box gives the provisos of I-27-78 on
  every double block of the pillar;
* `norm_accumulatedFactor_sub_one_le_of_pillar`: **the top factor at a non-flat real base**:
  `|v_k[U₀; a](y)^{±1} - 1| ≤ exp (2 κ_st t/(L - 1)) - 1` for `L^k |a| ≤ t < c_av` on the pillar
  and curvature `≤ α L^{-2k}` on its box, `8 α < c_av` (the source's
  `∑_{m<q} |Y_m| ≤ 2κ₆/(L-1) ξ_y sup|a|`, `κ₆ = κ_st`); `accumulatedTopFactor_hypotheses_one`:
  the witness of its hypotheses;
* `exists_straighteningVertex_eq_expUnit_of_gaugeTransform`,
  `exists_endpointTwist_eq_expUnit_of_gaugeTransform`,
  `norm_inverseDatumTwist_le_of_gaugeTransform`:
  **the end point factor of the inverse datum twist in a local unitary gauge** (YM3 L28083–28093,
  L30113–30128): if `W = (e^{ib})^g` on the block of `z` (`g` unitary, `sup|b| < r_st`), then
  `𝗏(W, a)(z) = e^{iζ}` with `|ζ| ≤ κ_st sup|a|`; hence `θ_z(B) = e^{iζ}`, `|ζ| ≤ κ_st sup|B|`, and
  `sup|B♮| ≤ 4 (1 + κ_st) sup|B|` on `8 (1 + κ_st) sup|B| ≤ 1` at a reference whose reference
  averages have that local gauge form at the outer end points and whose reference data are
  unitary (REDUCTION to these two inputs, discharged below at a special unitary reference);
  witness `inverseDatumTwist_gauge_hypotheses_one`;
* `coe_referenceAverage_mem_unitary`: **the reference data are unitary at a real reference**
  (the hypothesis `hV` above): for a special unitary bare reference whose plaquettes in the box of
  `B^{K-i}(c₋) ∪ B^{K-i}(c₊)` are within `a_plain L^{-2(K-i)}` of `1`, `V₀(c)` is unitary
  (Proposition I-27-78, `plainAverage_relative_bound`); witness
  `referenceAverage_unitary_hypotheses_one`;
* `exists_referenceAverage_eq_gaugeTransform_expField`: **the local unitary gauge** (L28086–28090):
  under a curvature proviso on the pillar box of `z`, `W_{0,K-i-1} = (e^{ib})^g` on the block of
  `z`, `sup|b| < r_st/16` (`b` not shown real); assembled at a special unitary reference with the
  provisos of I-27-78 (`hϖV`) and of the pillar (`hϖg`):
  `norm_inverseDatumTwist_le_of_specialUnitary` (`C_tw = 4 (1 + κ_st)`), and with
  `det θ_z(B) = 1` (`det_straighteningVertex_eq_one_of_gaugeTransform`,
  `endpointTwist_specialUnitary`) the printed `C_tw = 2 (1 + κ_st)`
  (`norm_inverseDatumTwist_le_two_of_specialUnitary`) and the involution `(B♮)^♮ = B`
  (`datumTwist_inverseDatumTwist_of_specialUnitary`); witness
  `inverseDatumTwist_specialUnitary_hypotheses_one`;
* `coe_straighteningVertex_expField_mem_unitary`,
  `coe_straighteningVertex_mem_unitary_of_gaugeTransform`,
  `coe_referenceAverage_mem_unitary_of_pillar`, `coe_endpointTwist_mem_unitary_of_specialUnitary`,
  `star_inverseDatumTwist_of_specialUnitary`: **reality** (L30113–30128, L28085–28093): `𝗏` is
  unitary at real data, the reference averages are unitary on the block of an end point
  (`α ≤ a_plain`), `θ_z(B)` is unitary at real `B`, and `B♮` is real at real `B`; witness
  `inverseDatumTwist_reality_hypotheses_zero`.

The constants close: the straightened iterates obey the flat-base bound `|a_j| ≤ 2 L^j η |A|`
of prop:flat-complex-averaging (ii) in the frame (no accumulated gauge enters their recursion),
and the vertex constant `κ_st = r_st⁻¹` (`straighteningVertex_bounds`) multiplies the geometric
sum `∑_{j<k} L^j η ≤ η L^k/(L - 1)`; no smallness of `κ_st L/(L - 1)` is needed.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-! ### The accumulated factors at a flat complex base -/

section Flat

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

omit [Nonempty n] in
/-- A form carried along an equality of levels keeps its norm. -/
theorem exists_heq_form_norm_eq {p p' : ℕ} (h : p = p')
    (A : Form ι n (ι → ZMod (towerSize L N p))) :
    ∃ A' : Form ι n (ι → ZMod (towerSize L N p')), HEq A A' ∧ ‖A'‖ = ‖A‖ := by
  subst h
  exact ⟨A, HEq.rfl, rfl⟩

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- The flat field `e^{itA}` and the form `tA` carried along an equality of levels. -/
theorem heq_expField_smul {p p' : ℕ} (h : p = p')
    {A : Form ι n (ι → ZMod (towerSize L N p))} {A' : Form ι n (ι → ZMod (towerSize L N p'))}
    (hA : HEq A A') (t : ℝ) :
    HEq (expField fun l ↦ ((t • A) l : Matrix n n ℂ))
        (expField fun l ↦ ((t • A') l : Matrix n n ℂ)) ∧ HEq (t • A) (t • A') := by
  subst h
  obtain rfl := eq_of_heq hA
  exact ⟨HEq.rfl, HEq.rfl⟩

omit [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero N] in
/-- The radius facts used below: under `c_av`, `16 D x < r_st`, `x < c_♯`, `8 ≤ D`. -/
theorem flatAveragingRadius_lt_facts {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < flatAveragingRadius (Fintype.card ι) L) :
    x * (16 * flatBaseConstant (Fintype.card ι) L) < straighteningRadius (Fintype.card ι) L ∧
      x < flatSharpRadius (Fintype.card ι) L ∧ 8 ≤ flatBaseConstant (Fintype.card ι) L := by
  have h1 := (flatAveragingRadius_facts (L := L) hx).1
  have h2 : flatAveragingRadius (Fintype.card ι) L ≤ flatSharpRadius (Fintype.card ι) L / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa
    exact inv_nonneg.2 (straighteningRadius_pos _ L).le
  refine ⟨h1, by linarith, ?_⟩
  unfold flatBaseConstant
  linarith

/-- **The accumulated factors at a flat complex base** (the bound in the proof of (II-8-18), YM3
L44690–44697, at the flat base of prop:flat-complex-averaging; `#n ≤ 3`, `L ≥ 2`): for bare
forms `A', A` of level `m + k` with `‖A'‖_∞, ‖A‖_∞ < c_av` and `η = L^{-K}`, `k ≤ K`, the
accumulated factor `v_k[e^{iηA'}; ηA](y)` (`accumulatedFactor`) and its inverse are within
`exp (2 κ_st η ‖A‖_∞ ∑_{j<k} L^j) - 1` of `1`. Its factor of level `j` is `𝗏(W_j, a_j)` at the
base `W_j = e^{iB_j}` (prop:flat-complex-averaging (i), `flatComplexAveraging_bases`) with
`‖a_j‖_∞ ≤ 2 L^j η ‖A‖_∞` ((ii), `flatComplexAveraging_iterates`), within `e^{κ_st ‖a_j‖} - 1`
of `1` (`straighteningVertex_bounds`). -/
theorem norm_accumulatedFactor_expField_sub_one_le (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (K : ℕ) : ∀ (k m : ℕ), k ≤ K → ∀ (A' A : Form ι n (ι → ZMod (towerSize L N (m + k)))),
    ‖A'‖ < flatAveragingRadius (Fintype.card ι) L → ‖A‖ < flatAveragingRadius (Fintype.card ι) L →
    ∀ y : ι → ZMod (towerSize L N m),
      ‖(accumulatedFactor L N m k (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ K)⁻¹ • A) y : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ K)⁻¹ * ‖A‖) *
          ∑ j ∈ range k, (L : ℝ) ^ j)) - 1 ∧
      ‖(↑(accumulatedFactor L N m k
          (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ K)⁻¹ • A) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ K)⁻¹ * ‖A‖) *
          ∑ j ∈ range k, (L : ℝ) ^ j)) - 1
  | 0, m, _, A', A, _, _, y => by
    change ‖((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ _ ∧
      ‖(↑(1 : (Matrix n n ℂ)ˣ)⁻¹ : Matrix n n ℂ) - 1‖ ≤ _
    simp
  | k + 1, m, hk, A', A, hA', hA, y => by
    have hmk : m + (k + 1) = m + 1 + k := by omega
    obtain ⟨A₁, hA₁, hn₁⟩ := exists_heq_form_norm_eq L N hmk A'
    obtain ⟨A₂, hA₂, hn₂⟩ := exists_heq_form_norm_eq L N hmk A
    have hA₁' : ‖A₁‖ < flatAveragingRadius (Fintype.card ι) L := by rw [hn₁]; exact hA'
    have hA₂' : ‖A₂‖ < flatAveragingRadius (Fintype.card ι) L := by rw [hn₂]; exact hA
    rw [accumulatedFactor_succ_left L N m k _ _ _ _
      (heq_expField_smul L N hmk hA₁ (((L : ℝ) ^ K)⁻¹)).1
      (heq_expField_smul L N hmk hA₂ (((L : ℝ) ^ K)⁻¹)).2 y]
    have ih := norm_accumulatedFactor_expField_sub_one_le hn hL K k (m + 1) (by omega) A₁ A₂
      hA₁' hA₂' (torusBlockCenter L (towerSize L N m) y)
    obtain ⟨f1, f2, f3⟩ := flatAveragingRadius_lt_facts (ι := ι) L (norm_nonneg A₁) hA₁'
    obtain ⟨g1, -, -⟩ := flatAveragingRadius_lt_facts (ι := ι) L (norm_nonneg A₂) hA₂'
    obtain ⟨-, B, -, hWB, hB⟩ := flatComplexAveraging_bases L hn hL N (m + 1) k K (by omega)
      (A := A₁) f2
    have hb := (flatComplexAveraging_iterates L hn hL N (m + 1) k K (by omega) hA₁' hA₂').2
    rw [hWB]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := by positivity
    have hθ : ((L : ℝ) ^ K)⁻¹ * (L : ℝ) ^ k ≤ 1 := by
      rw [inv_mul_le_iff₀ hLK, mul_one]
      exact pow_le_pow_right₀ hL1 (by omega)
    have hθ0 : 0 ≤ ((L : ℝ) ^ K)⁻¹ * (L : ℝ) ^ k := by positivity
    have hBr : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
      have : flatBaseConstant (Fintype.card ι) L * (L : ℝ) ^ k * ((L : ℝ) ^ K)⁻¹ * ‖A₁‖ ≤
          flatBaseConstant (Fintype.card ι) L * ‖A₁‖ := by
        have h := mul_le_mul_of_nonneg_left hθ
          (mul_nonneg (by linarith : (0 : ℝ) ≤ flatBaseConstant (Fintype.card ι) L)
            (norm_nonneg A₁))
        nlinarith
      nlinarith [norm_nonneg A₁]
    have hbb : ‖straightenedIterate L N (m + 1) k
        (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A₁) l : Matrix n n ℂ)) (((L : ℝ) ^ K)⁻¹ • A₂)‖ ≤
        2 * (((L : ℝ) ^ K)⁻¹ * ‖A‖ * (L : ℝ) ^ k) := by
      refine hb.trans (le_of_eq ?_)
      rw [hn₂]
      ring
    have hbr : ‖straightenedIterate L N (m + 1) k
        (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A₁) l : Matrix n n ℂ)) (((L : ℝ) ^ K)⁻¹ • A₂)‖ <
        straighteningRadius (Fintype.card ι) L := by
      have h2 : 2 * (((L : ℝ) ^ K)⁻¹ * ‖A‖ * (L : ℝ) ^ k) ≤ 2 * ‖A₂‖ := by
        rw [hn₂]
        nlinarith [norm_nonneg A]
      nlinarith [norm_nonneg A₂]
    obtain ⟨hv, -⟩ := straighteningVertex_bounds L hn (N' := towerSize L N m) (b := B) hBr hbr y
    have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
      unfold straighteningKappa
      exact inv_nonneg.2 (straighteningRadius_pos _ L).le
    have hmono : Real.exp (straighteningKappa (Fintype.card ι) L * ‖straightenedIterate L N (m + 1)
        k (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A₁) l : Matrix n n ℂ))
          (((L : ℝ) ^ K)⁻¹ • A₂)‖) - 1 ≤ Real.exp (2 * straighteningKappa (Fintype.card ι) L *
            (((L : ℝ) ^ K)⁻¹ * ‖A‖ * (L : ℝ) ^ k)) - 1 := by
      have := mul_le_mul_of_nonneg_left hbb hκ
      linarith [Real.exp_le_exp.2 (show straighteningKappa (Fintype.card ι) L *
        ‖straightenedIterate L N (m + 1) k
          (expField fun l ↦ ((((L : ℝ) ^ K)⁻¹ • A₁) l : Matrix n n ℂ))
          (((L : ℝ) ^ K)⁻¹ • A₂)‖ ≤ 2 * straighteningKappa (Fintype.card ι) L *
            (((L : ℝ) ^ K)⁻¹ * ‖A‖ * (L : ℝ) ^ k) by linarith)]
    have hprod := norm_units_mul_sub_one_le_exp ih ⟨hv.1.trans hmono, hv.2.trans hmono⟩
    have hsum : 2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ K)⁻¹ * ‖A₂‖) *
        ∑ j ∈ range k, (L : ℝ) ^ j) + 2 * straighteningKappa (Fintype.card ι) L *
          (((L : ℝ) ^ K)⁻¹ * ‖A‖ * (L : ℝ) ^ k) =
        2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ K)⁻¹ * ‖A‖) *
          ∑ j ∈ range (k + 1), (L : ℝ) ^ j) := by
      rw [sum_range_succ, hn₂]
      ring
    rw [hsum] at hprod
    exact hprod

end Flat

/-! ### Locality and gauge covariance of the accumulated factors on a pillar -/

section Pillar

variable (L : ℕ) [NeZero L] {N : ℕ} [NeZero N]

omit [Fintype n] [DecidableEq n] [Nonempty n] [NeZero N] in
/-- **The contours of a block offset stay in the block**: both end points of every link of a
contour of `contourFamily m`, `m` a block offset, from the centre of the block `z` lie in `z`
(`torusBlockIndex_of_mem_pathLinks_axialWord`). -/
theorem torusBlockIndex_of_mem_pathLinks_contourFamily {M : ℕ} [NeZero M] (z : ι → ZMod M)
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ) :
    torusBlockIndex L M l.site = z ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) = z := by
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  exact torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hm) hl

omit [Nonempty n] [NeZero N] in
/-- **The vertex `𝗏(W, a)(z)` reads `W` and `a` only on the links of the block `z`** (YM3
eq:straightening-maps, L18741–18745: the contours from the centre of `B(z)`). -/
theorem straighteningVertex_congr_of_block {M : ℕ} [NeZero M]
    {W W' : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ}
    {a a' : Form ι n (ι → ZMod (L * M))} {z : ι → ZMod M}
    (hW : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z → W l = W' l)
    (ha : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z → a l = a' l) :
    straighteningVertex L M W a z = straighteningVertex L M W' a' z := by
  have hs : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L M W a z m =
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L M W' a' z m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hc : ∀ Γ ∈ contourFamily m, ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        W l = W' l ∧ a l = a' l := fun Γ hΓ l hl ↦ by
      obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_contourFamily L z hm hΓ hl
      exact ⟨hW l h1 h2, ha l h1 h2⟩
    have e1 := complexContourMean_congr (e := (Pi.single · 1)) (U := W) (U' := W')
      (y := torusBlockCenter L M z) (m := m) fun Γ hΓ l hl ↦ (hc Γ hΓ l hl).1
    have e2 := complexContourMean_congr (e := (Pi.single · 1))
      (U := expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
      (U' := expField (fun l ↦ (a' l : Matrix n n ℂ)) * W') (y := torusBlockCenter L M z)
      (m := m) fun Γ hΓ l hl ↦ by
        simp only [Pi.mul_apply, expField, (hc Γ hΓ l hl).1, (hc Γ hΓ l hl).2]
    simp only [straighteningAngle, e1, e2]
  simp only [straighteningVertex, hs]

omit [Nonempty n] in
/-- **The accumulated factor at `y` reads `U` and `a` only on the pillar of `y`** (YM3 L44686:
"This factor depends only on the pillar of `y`"): fields and forms of level `m + k` agreeing on
the links with both end points in the pillar `B^k(y)` (`towerIndex`) have the same accumulated
factor `v_k(y)` (`accumulatedFactor`). -/
theorem accumulatedFactor_congr_of_pillar (m : ℕ) : ∀ (k : ℕ)
    {U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {a a' : Form ι n (ι → ZMod (towerSize L N (m + k)))} {y : ι → ZMod (towerSize L N m)},
    (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      towerIndex L N (m + k) m l.site = y →
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y → U l = U' l) →
    (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      towerIndex L N (m + k) m l.site = y →
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y → a l = a' l) →
    accumulatedFactor L N m k U a y = accumulatedFactor L N m k U' a' y
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, U, U', a, a', y, hU, ha => by
    have e (v : ι → ZMod (towerSize L N (m + (k + 1)))) : towerIndex L N (m + (k + 1)) m v =
        towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) v) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (t := m) (i := m + k) (Nat.le_add_right m k) v
    have hz : towerIndex L N (m + k) m (levelEmbedN L N (m + k) m y) = y :=
      towerIndex_levelEmbedN (by omega) y
    have hv : straighteningVertex L (towerSize L N (m + k)) U a (levelEmbedN L N (m + k) m y) =
        straighteningVertex L (towerSize L N (m + k)) U' a' (levelEmbedN L N (m + k) m y) :=
      straighteningVertex_congr_of_block L
        (fun l h1 h2 ↦ hU l ((e _).trans ((congrArg (towerIndex L N (m + k) m) h1).trans hz))
          ((e _).trans ((congrArg (towerIndex L N (m + k) m) h2).trans hz)))
        (fun l h1 h2 ↦ ha l ((e _).trans ((congrArg (towerIndex L N (m + k) m) h1).trans hz))
          ((e _).trans ((congrArg (towerIndex L N (m + k) m) h2).trans hz)))
    have hread (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
        (h1 : towerIndex L N (m + k) m l.site = y)
        (h2 : towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y)
        (l' : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι)
        (hl' : l' ∈ blockAverageReadLinks L (towerSize L N (m + k)) l) :
        towerIndex L N (m + (k + 1)) m l'.site = y ∧
          towerIndex L N (m + (k + 1)) m (l'.site + Pi.single l'.dir 1) = y := by
      obtain ⟨g1, g2⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl'
      have hl1 : towerIndex L N (m + k) m
          (torusBlockIndex L (towerSize L N (m + k)) l'.site) = y := by
        rcases g1 with g | g
        · exact (congrArg (towerIndex L N (m + k) m) g).trans h1
        · exact (congrArg (towerIndex L N (m + k) m) g).trans h2
      have hl2 : towerIndex L N (m + k) m
          (torusBlockIndex L (towerSize L N (m + k)) (l'.site + Pi.single l'.dir 1)) = y := by
        rcases g2 with g | g
        · exact (congrArg (towerIndex L N (m + k) m) g).trans h1
        · exact (congrArg (towerIndex L N (m + k) m) g).trans h2
      exact ⟨(e _).trans hl1, (e _).trans hl2⟩
    have hM : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
        towerIndex L N (m + k) m l.site = y →
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y →
        complexBlockAverage L (towerSize L N (m + k)) U l =
          complexBlockAverage L (towerSize L N (m + k)) U' l := fun l h1 h2 ↦
      complexBlockAverage_congr_of_readLinks fun l' hl' ↦
        hU l' (hread l h1 h2 l' hl').1 (hread l h1 h2 l' hl').2
    have hS : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
        towerIndex L N (m + k) m l.site = y →
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y →
        straighteningStep L (towerSize L N (m + k)) U a l =
          straighteningStep L (towerSize L N (m + k)) U' a' l := fun l h1 h2 ↦
      (straighteningStep_congr_field L
        (fun l' hl' ↦ hU l' (hread l h1 h2 l' hl').1 (hread l h1 h2 l' hl').2)
        (fun l' hl' ↦ ha l' (hread l h1 h2 l' hl').1 (hread l h1 h2 l' hl').2)).1
    change straighteningVertex L (towerSize L N (m + k)) U a (levelEmbedN L N (m + k) m y) *
        accumulatedFactor L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (straighteningStep L (towerSize L N (m + k)) U a) y =
      straighteningVertex L (towerSize L N (m + k)) U' a' (levelEmbedN L N (m + k) m y) *
        accumulatedFactor L N m k (complexBlockAverage L (towerSize L N (m + k)) U')
          (straighteningStep L (towerSize L N (m + k)) U' a') y
    rw [hv, accumulatedFactor_congr_of_pillar m k hM hS]

omit [NeZero L] [NeZero N] in
/-- **eq:straightening-covariance, second line, on the domain of `𝒬¹`** (YM3 L18910–18911): on
`straighteningStepDefined L N W a c`, for a unitary gauge `h`,
`𝗏(W^h, Ad(h) a)(c₋) = h(x) 𝗏(W, a)(c₋) h(x)⁻¹`, `x` the centre of the block of `c₋` (the
diameters of the contour families at `x` are read from `𝒪'_c`); `b = Ad(h) a` is any form equal
to it at every link. -/
theorem straighteningVertex_gaugeTransform_of_stepDefined
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {a b : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (hdef : straighteningStepDefined L N W a c) {z : ι → ZMod N} (hz : c.site = z)
    (hb : ∀ l, b l = tracelessConj n (h l.site : Matrix n n ℂ) (a l)) :
    straighteningVertex L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) W) b z =
      Unitary.toUnits (h (torusBlockCenter L N z)) * straighteningVertex L N W a z *
        (Unitary.toUnits (h (torusBlockCenter L N z)))⁻¹ := by
  subst hz
  obtain rfl : b = fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l) := funext hb
  exact straighteningVertex_gaugeTransform L h W a c.site fun m hm ↦
    ⟨fun Γ hΓ Γ' hΓ' ↦ ((hdef.1 m hm).1 Γ hΓ Γ' hΓ').le,
      fun Γ hΓ Γ' hΓ' ↦ ((hdef.2.1 m hm).1 Γ hΓ Γ' hΓ').le⟩

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- The recursion of the accumulated factors, finest step first (`accumulatedFactor`). -/
theorem accumulatedFactor_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) (y : ι → ZMod (towerSize L N m)) :
    accumulatedFactor L N m (k + 1) U a y =
      straighteningVertex L (towerSize L N (m + k)) U a (levelEmbedN L N (m + k) m y) *
        accumulatedFactor L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (straighteningStep L (towerSize L N (m + k)) U a) y :=
  rfl

/-- **eq:straightening-covariance along the accumulated factors** (YM3 L26819–26827 at every
step; lem:one-step-straightening L18905–18917; L28044–28049): on the domain of the straightened
iterates at a link `⟨y, μ⟩` of level `m`, for a unitary gauge `g` of level `m + k`,
`v_k[U^g; Ad(g) a](y) = g(x_y) v_k[U; a](y) g(x_y)⁻¹`, `x_y` the iterated block centre of `y`
(`levelEmbedN`). The factors are covariant on the domain
(`straighteningVertex_gaugeTransform_of_stepDefined`), the averages and the one-step iterates on
the pillar of `y` (`complexBlockAverage_gaugeTransform_unitary`,
`straighteningStep_gaugeTransform`), and the accumulated factor reads only the pillar
(`accumulatedFactor_congr_of_pillar`). -/
theorem accumulatedFactor_gaugeTransform (m : ℕ) : ∀ (k : ℕ)
    (g : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (towerSize L N (m + k)))} {y : ι → ZMod (towerSize L N m)} {μ : ι},
    straightenedIterateDefined L N m k U a ⟨y, μ⟩ →
    accumulatedFactor L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U)
        (fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a l)) y =
      Unitary.toUnits (g (levelEmbedN L N (m + k) m y)) * accumulatedFactor L N m k U a y *
        (Unitary.toUnits (g (levelEmbedN L N (m + k) m y)))⁻¹
  | 0, g, U, a, y, μ, _ => by
    change (1 : (Matrix n n ℂ)ˣ) = Unitary.toUnits (g (levelEmbedN L N m m y)) * 1 *
      (Unitary.toUnits (g (levelEmbedN L N m m y)))⁻¹
    rw [mul_one, mul_inv_cancel]
  | k + 1, g, U, a, y, μ, hdef => by
    obtain ⟨hst, hdef'⟩ := hdef
    have hz := levelEmbedN_link_mem_determiningLinks (L := L) (N := N) m k
      (⟨y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    have hpil (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
        (h1 : towerIndex L N (m + k) m l.site = y)
        (h2 : towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y) :
        l ∈ determiningLinks L N m k ⟨y, μ⟩ := mem_determiningLinks.2 ⟨Or.inl h1, Or.inl h2⟩
    have hM : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
        towerIndex L N (m + k) m l.site = y →
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y →
        complexBlockAverage L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ fun x ↦ g (torusBlockCenter L (towerSize L N (m + k)) x))
          (complexBlockAverage L (towerSize L N (m + k)) U) l := fun l h1 h2 ↦ by
      refine (complexBlockAverage_gaugeTransform_unitary g (hst l (hpil l h1 h2)).1).2.trans ?_
      rw [gaugeTransform_apply]
      simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
      rfl
    have hS : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
        towerIndex L N (m + k) m l.site = y →
          towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y →
        straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U)
          (fun l' : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι ↦
            tracelessConj n (g l'.site : Matrix n n ℂ) (a l')) l =
        tracelessConj n (g (torusBlockCenter L (towerSize L N (m + k)) l.site) : Matrix n n ℂ)
          (straighteningStep L (towerSize L N (m + k)) U a l) := fun l h1 h2 ↦
      (straighteningStep_gaugeTransform L g (hst l (hpil l h1 h2))).2
    have hc := accumulatedFactor_congr_of_pillar L m k hM hS
    have ih := accumulatedFactor_gaugeTransform m k
      (fun x ↦ g (torusBlockCenter L (towerSize L N (m + k)) x)) hdef'
    rw [accumulatedFactor_succ, accumulatedFactor_succ, levelEmbedN_add_succ]
    refine (congrArg₂ (· * ·) (straighteningVertex_gaugeTransform_of_stepDefined L
      (N := towerSize L N (m + k)) g (hst _ hz) (z := levelEmbedN L N (m + k) m y) rfl ?hb)
        (hc.trans ih)).trans ?main
    case hb => exact fun l ↦ rfl
    case main => group

end Pillar

/-! ### The comb frame of a real base on a pillar -/

section Comb

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- **The links of a pillar lift to the box of its block** (`N ≥ 3`, so the block does not
wrap): a link `l` of level `m + j` with both end points in the block `B^j(y)` of a site `y` of
level `m` (`towerIndex`) is the image of a link of `ℤ^ι` with both end points in the integer
box `[L^j y, L^j y + L^j - 1]` of `B^j(y)` (`blockBoxLow (L^j) y`): the lift of a site `x` is
`L^j y + D x`, `D x = (x - L^j y) mod K` coordinatewise, `K = L^{m+j} N` (the one-block case of
`exists_lift_of_mem_determiningLinks`). -/
theorem exists_lift_of_towerIndex_eq (hN : 3 ≤ N) {m j : ℕ} {y : ι → ZMod (towerSize L N m)}
    {l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι}
    (h₁ : towerIndex L N (m + j) m l.site = y)
    (h₂ : towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y) :
    ∃ p : ι → ℤ,
      p ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) ∧
      p + Pi.single l.dir 1 ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) ∧
      ZMod.torusCast (towerSize L N (m + j)) p = l.site := by
  classical
  have hB : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hKBM : towerSize L N (m + j) = L ^ j * towerSize L N m := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  have hM : 3 ≤ towerSize L N m := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have hKB : ((towerSize L N (m + j) : ℕ) : ℤ) ≥ 3 * ((L ^ j : ℕ) : ℤ) := by
    have h3 : ((L ^ j * 3 : ℕ) : ℤ) ≤ ((L ^ j * towerSize L N m : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (L ^ j) hM
    rw [hKBM]
    push_cast at h3 ⊢
    linarith
  have hval (x : ι → ZMod (towerSize L N (m + j))) (ν : ι) :
      (towerIndex L N (m + j) m x ν).val = (x ν).val / L ^ j := by
    rw [val_towerIndex (Nat.le_add_right m j), Nat.add_sub_cancel_left]
  have hlow : ∀ ν, blockBoxLow (L ^ j) y ν = ((L ^ j : ℕ) : ℤ) * (y ν).val := by
    intro ν
    simp only [blockBoxLow, blockCentreLift]
    push_cast
    ring
  let D : (ι → ZMod (towerSize L N (m + j))) → ι → ℤ := fun x ν ↦
    (((x ν).val : ℤ) - ((L ^ j : ℕ) : ℤ) * (y ν).val) % (towerSize L N (m + j) : ℕ)
  have hbox : ∀ x : ι → ZMod (towerSize L N (m + j)), towerIndex L N (m + j) m x = y →
      ∀ ν, (0 : ℤ) ≤ D x ν ∧ D x ν < ((L ^ j : ℕ) : ℤ) := by
    intro x hx ν
    have hq : (x ν).val / L ^ j = ((y ν).val + 0) % towerSize L N m := by
      rw [← hval, hx, add_zero, Nat.mod_eq_of_lt (ZMod.val_lt (y ν))]
    have h := emod_mem_of_div_eq hKBM hB hM (ZMod.val_lt (x ν)) (ZMod.val_lt (y ν))
      (Nat.zero_le 1) hq
    simp only [D]
    simp only [Nat.cast_zero, mul_zero, zero_add] at h
    exact ⟨by omega, by omega⟩
  have hmem : ∀ x : ι → ZMod (towerSize L N (m + j)), towerIndex L N (m + j) m x = y →
      blockBoxLow (L ^ j) y + D x ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) := by
    intro x hx ν
    have h := hbox x hx ν
    simp only [Pi.add_apply]
    constructor <;> omega
  have hcast : ∀ x : ι → ZMod (towerSize L N (m + j)),
      ZMod.torusCast (towerSize L N (m + j)) (blockBoxLow (L ^ j) y + D x) = x :=
    fun x ↦ funext fun ν ↦ by
      simp only [D]
      rw [ZMod.torusCast_apply, Pi.add_apply, hlow, Int.cast_add, ZMod.intCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hD : D (l.site + Pi.single l.dir 1) = D l.site + Pi.single l.dir 1 := funext fun ν ↦ by
    set v := (l.site ν).val
    set P : ℤ := ((L ^ j : ℕ) : ℤ) * (y ν).val
    set δ : ℤ := (Pi.single l.dir (1 : ℤ) : ι → ℤ) ν
    have hδ : δ = 0 ∨ δ = 1 := by
      by_cases hν : ν = l.dir
      · subst hν; simp [δ]
      · simp [δ, Pi.single_eq_of_ne hν]
    have hval' : (((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν).val : ℤ) =
        ((v : ℤ) + δ) % (towerSize L N (m + j) : ℕ) := by
      have e : (l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν =
          (((v : ℤ) + δ : ℤ) : ZMod (towerSize L N (m + j))) := by
        have hδc : ((δ : ℤ) : ZMod (towerSize L N (m + j))) =
            (Pi.single l.dir (1 : ZMod (towerSize L N (m + j))) : ι → _) ν := by
          by_cases hν : ν = l.dir
          · subst hν; simp [δ]
          · simp [δ, Pi.single_eq_of_ne hν]
        rw [Int.cast_add, hδc, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply]
      rw [e, ZMod.val_intCast]
    have hb := hbox l.site h₁ ν
    change ((((l.site + Pi.single l.dir 1 : ι → ZMod (towerSize L N (m + j))) ν).val : ℤ) - P) %
      (towerSize L N (m + j) : ℕ) = (v - P) % (towerSize L N (m + j) : ℕ) + δ
    rw [hval']
    have key : ((v + δ) % (towerSize L N (m + j) : ℕ) - P) % (towerSize L N (m + j) : ℕ) =
        ((v - P) % (towerSize L N (m + j) : ℕ) + δ) % (towerSize L N (m + j) : ℕ) := by
      change Int.ModEq _ _ _
      calc (v + δ) % (towerSize L N (m + j) : ℕ) - P ≡ v + δ - P
            [ZMOD (towerSize L N (m + j) : ℕ)] := (Int.mod_modEq _ _).sub_right _
        _ = (v - P) + δ := by ring
        _ ≡ (v - P) % (towerSize L N (m + j) : ℕ) + δ [ZMOD (towerSize L N (m + j) : ℕ)] :=
            ((Int.mod_modEq _ _).symm).add_right _
    have hb' : (0 : ℤ) ≤ (v - P) % (towerSize L N (m + j) : ℕ) ∧
        (v - P) % (towerSize L N (m + j) : ℕ) < ((L ^ j : ℕ) : ℤ) := hb
    rw [key, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨blockBoxLow (L ^ j) y + D l.site, hmem _ h₁, ?_, hcast _⟩
  rw [add_assoc, ← hD]
  convert hmem _ h₂ using 2

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- **The comb frame on a pillar** (Lemma I-10-51, (I-10-52), at `s = L^j`; three directions,
`N ≥ 3`): for a unitary field `W` of level `m + j` whose plaquettes in the box of the block
`B^j(y)` are within `ϖ` of `1`, the comb gauge from the centre of `B^j(y)` gives
`|W^h(l) - 1| ≤ 2 L^j ϖ` on every link `l` with both end points in `B^j(y)` (the one-block case
of `norm_gaugeTransform_combGauge_sub_one_le_of_mem_determiningLinks`). -/
theorem norm_gaugeTransform_combGauge_sub_one_le_of_towerIndex_eq (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) {A : Type*} [CStarAlgebra A] {m j : ℕ}
    {W : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → unitary A} {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    {y : ι → ZMod (towerSize L N m)}
    (hW : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary A) : A) - 1‖ ≤ ϖ)
    {l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι}
    (h₁ : towerIndex L N (m + j) m l.site = y)
    (h₂ : towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge Finset.univ.toList
          (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) y)) W) W l :
            unitary A) : A) - 1‖ ≤ 2 * (L : ℝ) ^ j * ϖ := by
  classical
  obtain ⟨p, hp, hp', hcast⟩ := exists_lift_of_towerIndex_eq hN h₁ h₂
  have hB : 0 < L ^ j := pow_pos (NeZero.pos L) j
  have hKBM : towerSize L N (m + j) = L ^ j * towerSize L N m := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  have hM : 3 ≤ towerSize L N m := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
  have hKB : ((towerSize L N (m + j) : ℕ) : ℤ) ≥ 3 * ((L ^ j : ℕ) : ℤ) := by
    have h3 : ((L ^ j * 3 : ℕ) : ℤ) ≤ ((L ^ j * towerSize L N m : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left (L ^ j) hM
    rw [hKBM]
    push_cast at h3 ⊢
    linarith
  have hB1' : (1 : ℤ) ≤ ((L ^ j : ℕ) : ℤ) := by exact_mod_cast hB
  have hhalf : 2 * ((L ^ j / 2 : ℕ) : ℤ) ≤ ((L ^ j : ℕ) : ℤ) ∧
      ((L ^ j : ℕ) : ℤ) ≤ 2 * ((L ^ j / 2 : ℕ) : ℤ) + 1 := by
    constructor <;> omega
  have hlowc : ∀ ν, blockCentreLift (L ^ j) y ν =
      blockBoxLow (L ^ j) y ν + ((L ^ j / 2 : ℕ) : ℤ) := by
    intro ν
    simp only [blockBoxLow]
    ring
  have hy : blockCentreLift (L ^ j) y ∈ integerBox (blockBoxLow (L ^ j) y)
      (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) := by
    intro ν
    simp only [Pi.add_apply]
    rw [hlowc]
    constructor <;> omega
  have hK : ∀ ν, 2 * ((blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1 : ι → ℤ) ν -
      blockCentreLift (L ^ j) y ν) < (towerSize L N (m + j) : ℕ) ∧
      2 * (blockCentreLift (L ^ j) y ν - blockBoxLow (L ^ j) y ν) <
        (towerSize L N (m + j) : ℕ) := by
    intro ν
    simp only [Pi.add_apply]
    rw [hlowc]
    constructor <;> omega
  have hs : ∀ ν, (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1 : ι → ℤ) ν -
      blockBoxLow (L ^ j) y ν ≤ ((L ^ j : ℕ) : ℤ) := by
    intro ν
    simp only [Pi.add_apply]
    omega
  have hl' : l = ⟨ZMod.torusCast (towerSize L N (m + j)) p, l.dir⟩ := by
    rw [hcast]
  rw [hl']
  refine (norm_gaugeTransform_combGauge_sub_one_le_min hd (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hϖ hW hs hy hK hp hp').trans ?_
  have hmin : ((min (2 * L ^ j) (∑ μ, (p μ - blockCentreLift (L ^ j) y μ).natAbs) : ℕ) : ℝ) ≤
      2 * (L : ℝ) ^ j := by
    have h1 : min (2 * L ^ j) (∑ μ, (p μ - blockCentreLift (L ^ j) y μ).natAbs) ≤ 2 * L ^ j :=
      min_le_left _ _
    exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right hmin hϖ

omit [Nonempty n] in
/-- **The comb frame of a real base on a pillar** (Lemma I-10-51 on the box of `B^j(y)`;
`#n ≤ 3`, three directions, `N ≥ 3`): for a special unitary field `U₀` of level `m + j` whose
plaquettes in that box are within `α L^{-2j}` of `1`, `8 α ≤ 1`, there is a flat form `B` with
`‖B‖_∞ ≤ 8 α L^{-j}` such that the comb gauge `h` of `U₀` from the centre of `B^j(y)` gives
`U₀^h = e^{iB}` on every link with both end points in `B^j(y)` (`|U₀^h - 1| ≤ 2 α L^{-j}` there,
`norm_gaugeTransform_combGauge_sub_one_le_of_towerIndex_eq`, and the special logarithm of
`exists_form_expField_eq_of_det_eq_one`, the field set to `1` off the pillar); the flat field
`e^{iB}` is unitary at every link (the one-block case of `exists_form_combGauge_eq_expField`). -/
theorem exists_form_combGauge_eq_expField_of_pillar (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) {m j : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (towerSize L N m)} {α : ℝ} (hα : 0 ≤ α) (hα8 : 8 * α ≤ 1)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + j)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * j)) :
    ∃ B : Form ι n (ι → ZMod (towerSize L N (m + j))),
      ‖B‖ ≤ ((L : ℝ) ^ j)⁻¹ * (8 * α) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι,
        towerIndex L N (m + j) m l.site = y →
          towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y →
        Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (combGauge Finset.univ.toList
            (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) y))
            (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) l) =
        expField (fun l ↦ (B l : Matrix n n ℂ)) l) ∧
      ∀ l, ((expField (fun l ↦ (B l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ) := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hL1j : (1 : ℝ) ≤ (L : ℝ) ^ j :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = ((L : ℝ) ^ j)⁻¹ * (2 * α) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδd]; positivity
  have hδ14 : δ ≤ 1 / 4 := by
    rw [hδd, inv_mul_le_iff₀ hLj]
    nlinarith
  obtain ⟨W', hW'⟩ : ∃ W' : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι →
      unitary (Matrix n n ℂ), W' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (combGauge Finset.univ.toList
          (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) y))
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  have hϖ0 : 0 ≤ α / (L : ℝ) ^ (2 * j) := by positivity
  have hcomb (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι)
      (h₁ : towerIndex L N (m + j) m l.site = y)
      (h₂ : towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y) :
      ‖(W' l : Matrix n n ℂ) - 1‖ ≤ δ := by
    rw [hW']
    refine (norm_gaugeTransform_combGauge_sub_one_le_of_towerIndex_eq hN hd hϖ0 hU₀ h₁
      h₂).trans (le_of_eq ?_)
    rw [hδd, pow_mul']
    field_simp
  have hdetW (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      ((W' l : unitary (Matrix n n ℂ)) : Matrix n n ℂ).det = 1 := by
    have e : combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) y))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) =
          Matrix.specialUnitaryGroup.toUnitary ∘ combGauge Finset.univ.toList
            (ZMod.torusCast (towerSize L N (m + j)) (blockCentreLift (L ^ j) y)) U₀ :=
      funext fun x ↦ (map_pathHolonomy U₀ Matrix.specialUnitaryGroup.toUnitary _ _).symm
    rw [hW', e]
    simp only [gaugeTransform_apply, Function.comp_apply, ← map_inv, ← map_mul,
      Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (SetLike.coe_mem _)).2
  obtain ⟨Z, hZd⟩ : ∃ Z : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      Z = fun l ↦ if towerIndex L N (m + j) m l.site = y ∧
        towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y then Unitary.toUnits (W' l)
        else 1 := ⟨_, rfl⟩
  have hδe : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  have hZ (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      ‖(Z l : Matrix n n ℂ) - 1‖ ≤ Real.exp δ - 1 := by
    rw [hZd]
    by_cases hl : towerIndex L N (m + j) m l.site = y ∧
        towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y
    · simp only [hl, and_self, ↓reduceIte]
      exact (hcomb l hl.1 hl.2).trans hδe
    · simp only [hl, ↓reduceIte, Units.val_one, sub_self, norm_zero]
      linarith
  have hZdet (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      (Z l : Matrix n n ℂ).det = 1 := by
    rw [hZd]
    by_cases hl : towerIndex L N (m + j) m l.site = y ∧
        towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y
    · simp only [hl, and_self, ↓reduceIte]
      exact hdetW l
    · simp only [hl, ↓reduceIte, Units.val_one, Matrix.det_one]
  obtain ⟨B, -, hZB, hB⟩ := exists_form_expField_eq_of_det_eq_one hn hδ0 hδ14 hZ hZdet
  refine ⟨B, hB.trans (le_of_eq (by rw [hδd]; ring)), fun l h₁ h₂ ↦ ?_, fun l ↦ ?_⟩
  · have h := congrFun hZB l
    rw [hZd] at h
    simp only [h₁, h₂, and_self, ↓reduceIte] at h
    rw [hW'] at h
    exact h
  · rw [← congrFun hZB l, hZd]
    by_cases hl : towerIndex L N (m + j) m l.site = y ∧
        towerIndex L N (m + j) m (l.site + Pi.single l.dir 1) = y
    · simp only [hl, and_self, ↓reduceIte, Unitary.val_toUnits_apply]
      exact SetLike.coe_mem _
    · simp only [hl, ↓reduceIte, Units.val_one]
      exact one_mem _

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero N] in
/-- The lower corner of the box of a block, coordinatewise: `L z`. -/
theorem blockBoxLow_apply (B : ℕ) [NeZero B] {M : ℕ} [NeZero M] (z : ι → ZMod M) (ν : ι) :
    blockBoxLow B z ν = (B : ℤ) * (z ν).val := by
  simp only [blockBoxLow, blockCentreLift]
  push_cast
  ring

omit [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] [NeZero N] in
/-- The upper corner of the box of a block extended by `j` layers along `μ`, coordinatewise. -/
theorem blockBoxHigh_apply (B : ℕ) [NeZero B] {M : ℕ} [NeZero M] (z : ι → ZMod M) (μ : ι)
    (j : ℕ) (ν : ι) :
    blockBoxHigh B z μ j ν = (B : ℤ) * (z ν).val + ((B : ℤ) - 1) +
      (Pi.single μ (j : ℤ) : ι → ℤ) ν := by
  simp only [blockBoxHigh, blockCentreLift]
  push_cast
  ring

omit [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- **The double blocks of a pillar lie in the box of the pillar** (`N ≥ 3`): for a link `c` of
a level `i ≥ i₀` with both end points in the pillar of a site `y` of level `i₀`, the integer box
of the pair of blocks `B^{K-i}(c₋) ∪ B^{K-i}(c₊)` lies in the integer box of `B^{K-i₀}(y)`. -/
theorem mem_pillarBox_of_mem_blockBox (hN : 3 ≤ N) {i₀ i K : ℕ} (hi : i₀ ≤ i) (hiK : i ≤ K)
    {y : ι → ZMod (towerSize L N i₀)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (h₁ : towerIndex L N i i₀ c.site = y)
    (h₂ : towerIndex L N i i₀ (c.site + Pi.single c.dir 1) = y) {p : ι → ℤ}
    (hp : p ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
      (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i)))) :
    p ∈ integerBox (blockBoxLow (L ^ (K - i₀)) y)
      (blockBoxLow (L ^ (K - i₀)) y + fun _ ↦ ((L ^ (K - i₀) : ℕ) : ℤ) - 1) := by
  classical
  intro ν
  have hpν := hp ν
  rw [blockBoxLow_apply, blockBoxHigh_apply] at hpν
  simp only [Pi.add_apply]
  rw [blockBoxLow_apply]
  have hq0 : 0 < L ^ (i - i₀) := pow_pos (NeZero.pos L) _
  have hBq : L ^ (K - i₀) = L ^ (K - i) * L ^ (i - i₀) := by
    rw [← pow_add]
    congr 1
    omega
  have hw (x : ι → ZMod (towerSize L N i)) (hx : towerIndex L N i i₀ x = y) :
      (y ν).val = (x ν).val / L ^ (i - i₀) := by
    rw [← hx]
    exact val_towerIndex hi x ν
  have hT : 3 * L ^ (i - i₀) ≤ towerSize L N i := by
    rw [towerSize_eq]
    have h3 : 3 ≤ L ^ i₀ * N := hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
    calc 3 * L ^ (i - i₀) ≤ L ^ (i - i₀) * (L ^ i₀ * N) := by
          rw [mul_comm 3]
          exact Nat.mul_le_mul_left _ h3
      _ = L ^ i * N := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega
  have hlo : L ^ (i - i₀) * (y ν).val ≤ (c.site ν).val := by
    rw [hw _ h₁]
    exact Nat.mul_div_le _ _
  have hhi : (c.site ν).val + 1 ≤ L ^ (i - i₀) * (y ν).val + L ^ (i - i₀) := by
    rw [hw _ h₁]
    have := Nat.lt_mul_div_succ (c.site ν).val hq0
    rw [mul_add, mul_one] at this
    omega
  have hdir : (c.site c.dir).val + 2 ≤ L ^ (i - i₀) * (y c.dir).val + L ^ (i - i₀) := by
    have hv := ZMod.val_lt (c.site c.dir)
    have hval' : ((c.site + Pi.single c.dir 1 : ι → ZMod (towerSize L N i)) c.dir).val =
        ((c.site c.dir).val + 1) % towerSize L N i := by
      rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (show 1 < towerSize L N i by omega)]
    have hw₁ : (y c.dir).val = (c.site c.dir).val / L ^ (i - i₀) := by
      rw [← h₁]
      exact val_towerIndex hi c.site c.dir
    have hw₂ : (y c.dir).val =
        ((c.site + Pi.single c.dir 1 : ι → ZMod (towerSize L N i)) c.dir).val / L ^ (i - i₀) := by
      rw [← h₂]
      exact val_towerIndex hi _ c.dir
    rw [hval'] at hw₂
    rcases Nat.lt_or_ge ((c.site c.dir).val + 1) (towerSize L N i) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hw₂
      have := Nat.lt_mul_div_succ ((c.site c.dir).val + 1) hq0
      rw [← hw₂, mul_add, mul_one] at this
      omega
    · have he : (c.site c.dir).val + 1 = towerSize L N i := by omega
      rw [he, Nat.mod_self, Nat.zero_div] at hw₂
      have h0 : (c.site c.dir).val / L ^ (i - i₀) = 0 := by rw [← hw₁, hw₂]
      have := Nat.div_eq_zero_iff.1 h0
      omega
  have cast_le {a b : ℕ} (h : a ≤ b) : ((L ^ (K - i) * a : ℕ) : ℤ) ≤ ((L ^ (K - i) * b : ℕ) : ℤ) :=
    by exact_mod_cast Nat.mul_le_mul_left _ h
  have e1 := cast_le hlo
  have e2 := cast_le hhi
  push_cast [hBq] at e1 e2 ⊢
  by_cases hν : ν = c.dir
  · subst hν
    have e3 := cast_le hdir
    push_cast at e3
    rw [Pi.single_eq_same] at hpν
    push_cast at hpν
    constructor <;> nlinarith
  · rw [Pi.single_eq_of_ne hν] at hpν
    push_cast at hpν
    constructor <;> nlinarith

omit [Fintype ι] [Nonempty n] in
/-- **The pillar proviso implies the double-block provisos** (`N ≥ 3`): if the plaquettes of a
special unitary bare field in the box of the pillar `B^{K-i₀}(y)` are within `α L^{-2(K-i₀)}` of
`1`, `0 ≤ α ≤ a`, then for every level `i₀ < i ≤ K` and every link `c` of level `i` with both end
points in the pillar, the plaquettes in the box of the double block of `c` are within
`a L^{-2(K-i)}` of `1` (the hypothesis of I-27-78 on the tower of height `K - i` over that double
block, `mem_pillarBox_of_mem_blockBox`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_pillarBox (hN : 3 ≤ N) {K i₀ : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (towerSize L N i₀)} {α a : ℝ} (hα : 0 ≤ α) (hαa : α ≤ a)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i₀)) y)
        (blockBoxLow (L ^ (K - i₀)) y + fun _ ↦ ((L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i₀)) y)
          (blockBoxLow (L ^ (K - i₀)) y + fun _ ↦ ((L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - i₀))) :
    ∀ i, i₀ < i → i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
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
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ a / (L : ℝ) ^ (2 * (K - i)) := by
  intro i hi hiK c h₁ h₂ p hp hp'
  refine (hU₀ p (mem_pillarBox_of_mem_blockBox hN hi.le hiK h₁ h₂ hp)
    (mem_pillarBox_of_mem_blockBox hN hi.le hiK h₁ h₂ hp')).trans ?_
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hX : (0 : ℝ) < (L : ℝ) ^ (2 * (K - i)) := by positivity
  have hXY : (L : ℝ) ^ (2 * (K - i)) ≤ (L : ℝ) ^ (2 * (K - i₀)) :=
    pow_le_pow_right₀ hL1 (by omega)
  calc α / (L : ℝ) ^ (2 * (K - i₀)) ≤ α / (L : ℝ) ^ (2 * (K - i)) :=
        div_le_div_of_nonneg_left hα hX hXY
    _ ≤ a / (L : ℝ) ^ (2 * (K - i)) := div_le_div_of_nonneg_right hαa hX.le

end Comb

/-! ### The accumulated top factor at a non-flat real base -/

section TopFactor

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The accumulated top factor at a non-flat real base** (YM3 I-93-66, L39789–39790: "the
accumulated top factor satisfies the same geometric sum bound"; the proof of (II-8-18),
L44690–44697: "its factors have logarithms `Y_m` with `|Y_m| ≤ 2κ₆ L^{m-q} ξ_y sup|a|`,
`∑_{m<q} |Y_m| ≤ 2κ₆/(L-1) ξ_y sup|a|`"; `#n ≤ 3`, three directions, `N ≥ 3`, `L ≥ 2`): for a
special unitary base `U₀` of level `m + k` whose plaquettes in the box of the pillar `B^k(y)` are
within `α L^{-2k}` of `1`, `8 α < c_av`, and a form `a` with `L^k |a(l)| ≤ t`, `0 ≤ t < c_av`,
on the links of the pillar, the accumulated factor `v_k[U₀; a](y)` and its inverse are within
`exp (2 κ_st t/(L - 1)) - 1` of `1` (`κ_st = r_st⁻¹` the one-step vertex constant of
`straighteningVertex_bounds`, the source's `κ₆`). Proof: the comb frame of the pillar
(`exists_form_combGauge_eq_expField_of_pillar`) gives `U₀ = (e^{iB})^{h⋆}` and
`a = Ad(h⋆) ã` on the pillar, `ã = 1_{pillar} Ad(h) a`; the accumulated factor reads only the
pillar (`accumulatedFactor_congr_of_pillar`) and is covariant under the unitary `h⋆` on the
domain of the straightened iterates (`accumulatedFactor_gaugeTransform`; the domain by
prop:flat-complex-averaging (ii), `flatComplexAveraging_iterates`); at the flat base,
`norm_accumulatedFactor_expField_sub_one_le` and `∑_{j<k} L^j ≤ L^k/(L - 1)`. -/
theorem norm_accumulatedFactor_sub_one_le_of_pillar (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {m k : ℕ}
    {U₀ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    {y : ι → ZMod (towerSize L N m)} {α : ℝ} (hα : 0 ≤ α)
    (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) L)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ k) y)
        (blockBoxLow (L ^ k) y + fun _ ↦ ((L ^ k : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (L ^ k) y)
        (blockBoxLow (L ^ k) y + fun _ ↦ ((L ^ k : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N (m + k)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * k))
    {a : Form ι n (ι → ZMod (towerSize L N (m + k)))} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < flatAveragingRadius (Fintype.card ι) L)
    (ha : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      towerIndex L N (m + k) m l.site = y →
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y → (L : ℝ) ^ k * ‖a l‖ ≤ t) :
    ‖(accumulatedFactor L N m k U a y : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * t / ((L : ℝ) - 1)) - 1 ∧
      ‖(↑(accumulatedFactor L N m k U a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * t / ((L : ℝ) - 1)) - 1 := by
  classical
  have hr16 : straighteningRadius (Fintype.card ι) L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  obtain ⟨f1, -, f3⟩ := flatAveragingRadius_lt_facts (ι := ι) L
    (by positivity : (0 : ℝ) ≤ 8 * α) hαc
  have hα8 : 8 * α ≤ 1 := by nlinarith
  obtain ⟨B, hB, hUB, -⟩ := exists_form_combGauge_eq_expField_of_pillar hN hd hn hα hα8 hU₀
  obtain ⟨h, hh⟩ : ∃ h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ),
      h = combGauge Finset.univ.toList
        (ZMod.torusCast (towerSize L N (m + k)) (blockCentreLift (L ^ k) y))
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) := ⟨_, rfl⟩
  rw [← hh] at hUB
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa
    exact inv_nonneg.2 (straighteningRadius_pos _ L).le
  obtain ⟨ã, hãd⟩ : ∃ ã : Form ι n (ι → ZMod (towerSize L N (m + k))),
      ã = fun l ↦ if towerIndex L N (m + k) m l.site = y ∧
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y then
          tracelessConj n (h l.site : Matrix n n ℂ) (a l) else 0 := ⟨_, rfl⟩
  have hã : (L : ℝ) ^ k * ‖ã‖ ≤ t := by
    rw [← le_div_iff₀' hLk]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
    rw [hãd]
    by_cases hl : towerIndex L N (m + k) m l.site = y ∧
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = y
    · simp only [hl, and_self, ↓reduceIte, norm_tracelessConj_unitary]
      rw [le_div_iff₀' hLk]
      exact ha l hl.1 hl.2
    · simp only [hl, ↓reduceIte, norm_zero]
      positivity
  have hA' : ‖((L : ℝ) ^ k) • B‖ < flatAveragingRadius (Fintype.card ι) L := by
    rw [norm_smul, Real.norm_of_nonneg hLk.le]
    calc (L : ℝ) ^ k * ‖B‖ ≤ (L : ℝ) ^ k * (((L : ℝ) ^ k)⁻¹ * (8 * α)) :=
          mul_le_mul_of_nonneg_left hB hLk.le
      _ = 8 * α := by field_simp
      _ < _ := hαc
  have hAn : ‖((L : ℝ) ^ k) • ã‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg hLk.le]
    exact hã
  have hA : ‖((L : ℝ) ^ k) • ã‖ < flatAveragingRadius (Fintype.card ι) L := hAn.trans_lt ht
  have e1 : ((L : ℝ) ^ k)⁻¹ • (((L : ℝ) ^ k) • B) = B := inv_smul_smul₀ hLk.ne' B
  have e2 : ((L : ℝ) ^ k)⁻¹ • (((L : ℝ) ^ k) • ã) = ã := inv_smul_smul₀ hLk.ne' ã
  have hflat := norm_accumulatedFactor_expField_sub_one_le L N hn hL k k m le_rfl _ _ hA' hA y
  have hdef := (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' hA).1
  rw [e1, e2] at hflat hdef
  obtain ⟨μ⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hcov := accumulatedFactor_gaugeTransform L m k (fun x ↦ star (h x)) (hdef ⟨y, μ⟩)
  have hloc : accumulatedFactor L N m k U a y = accumulatedFactor L N m k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦ star (h x)) (expField fun l ↦ (B l : Matrix n n ℂ)))
      (fun l ↦ tracelessConj n ((star (h l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (ã l)) y := by
    refine accumulatedFactor_congr_of_pillar L m k (fun l h1 h2 ↦ ?_) (fun l h1 h2 ↦ ?_)
    · rw [gaugeTransform_apply, ← hUB l h1 h2, hU l]
      simp only [Function.comp_apply, gaugeTransform_apply, map_mul, map_inv,
        Unitary.star_eq_inv]
      group
    · rw [hãd]
      simp only [h1, h2, and_self, ↓reduceIte, Unitary.coe_star]
      exact (tracelessConj_star_tracelessConj (h l.site) (a l)).symm
  have hS : ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ 1 / ((L : ℝ) - 1) := by
    rw [geom_sum_eq (by linarith : (L : ℝ) ≠ 1), ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by linarith)]
    rw [inv_mul_le_iff₀ hLk]
    linarith
  have hE : 2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ k)⁻¹ *
      ‖((L : ℝ) ^ k) • ã‖) * ∑ j ∈ range k, (L : ℝ) ^ j) ≤
      2 * straighteningKappa (Fintype.card ι) L * t / ((L : ℝ) - 1) := by
    have hS0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j := by positivity
    calc 2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ k)⁻¹ *
          ‖((L : ℝ) ^ k) • ã‖) * ∑ j ∈ range k, (L : ℝ) ^ j)
        = 2 * straighteningKappa (Fintype.card ι) L * (‖((L : ℝ) ^ k) • ã‖ *
          (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j)) := by ring
      _ ≤ 2 * straighteningKappa (Fintype.card ι) L * (t * (1 / ((L : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hAn hS hS0 ht0) (by positivity)
      _ = 2 * straighteningKappa (Fintype.card ι) L * t / ((L : ℝ) - 1) := by ring
  have hmono : Real.exp (2 * straighteningKappa (Fintype.card ι) L * ((((L : ℝ) ^ k)⁻¹ *
      ‖((L : ℝ) ^ k) • ã‖) * ∑ j ∈ range k, (L : ℝ) ^ j)) - 1 ≤
      Real.exp (2 * straighteningKappa (Fintype.card ι) L * t / ((L : ℝ) - 1)) - 1 := by
    linarith [Real.exp_le_exp.2 hE]
  rw [hloc, hcov]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, norm_coe_toUnits_mul_mul_inv_sub_one]
    exact hflat.1.trans hmono
  · rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, Units.val_mul, Units.val_mul,
      norm_coe_toUnits_mul_mul_inv_sub_one]
    exact hflat.2.trans hmono

omit [Nonempty n] [NeZero N] in
/-- **Witness of the hypotheses of `norm_accumulatedFactor_sub_one_le_of_pillar`** at the flat
base `U₀ = 1` (`U = 1`), `α = 0`, the form `a = 0` and `t = 0` (one direction at least): the
curvature of `1` vanishes on every box, `8 · 0 < c_av` (`flatAveragingRadius_pos`) and
`L^k |0| ≤ 0`. -/
theorem accumulatedTopFactor_hypotheses_one (hd : 0 < Fintype.card ι) (m k : ℕ) :
    (∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) l =
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
          ((1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
            Matrix.specialUnitaryGroup n ℂ) l))) ∧
    8 * (0 : ℝ) < flatAveragingRadius (Fintype.card ι) L ∧
    (∀ p : LatticePlaquette (ι → ℤ) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
            ((1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
              Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N (m + k)) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 0 / (L : ℝ) ^ (2 * k)) ∧
    ∀ l, (L : ℝ) ^ k * ‖(0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) l‖ ≤ 0 := by
  refine ⟨fun _ ↦ by simp, by simpa using flatAveragingRadius_pos hd L, fun p ↦ ?_,
    fun _ ↦ by simp⟩
  have h1 : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦
      Matrix.specialUnitaryGroup.toUnitary
        ((1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
          Matrix.specialUnitaryGroup n ℂ) l)) = 1 :=
    funext fun _ ↦ map_one _
  rw [h1]
  simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
    OneMemClass.coe_one, sub_self, norm_zero, zero_div, le_refl]

end TopFactor

/-! ### The node factor of a top -/

section NodeFactor

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- The accumulated factors along an equality of the number of steps. -/
theorem accumulatedFactor_eq_of_heq {m k k' : ℕ} (hk : k = k')
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (towerSize L N (m + k'))) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    {a' : Form ι n (ι → ZMod (towerSize L N (m + k')))} (hU : HEq U U') (ha : HEq a a')
    (y : ι → ZMod (towerSize L N m)) :
    accumulatedFactor L N m k U a y = accumulatedFactor L N m k' U' a' y := by
  subst hk
  rw [eq_of_heq hU, eq_of_heq ha]

/-- **The node factor of a top at a non-flat real base** (YM3 I-93-66, L39789–39790; the proof
of (II-8-18), L44684–44697: "`u_B(y)⁻¹ = v_q[ℋ(B)](y)`. This factor depends only on the pillar
of `y`. On the ball `ξ_y sup|a| < c_𝒬`, its factors have logarithms `Y_m` with
`∑_{m<q} |Y_m| ≤ 2κ₆/(L-1) ξ_y sup|a|`"; `#n ≤ 3`, three directions, `N ≥ 3`, `L ≥ 2`): at a
top `y` of level `i₀` (YM3's `Λ_q`, `q = K - i₀`), for a special unitary bare base `U₀` whose
plaquettes in the box of the pillar `B^q(y)` are within `α L^{-2q}` of `1` (`8 α < c_av`; the
source's proviso "the base curvature there is in the averaging domain") and a bare form `A` with
`|A| ≤ s` on the links of the pillar, `ξ_y s < c_av` (`ξ_y = L^{-i₀}`), the node factor
`v_q[U₀; ηA](y)` (`nodeFactor`, `η = L^{-K}`) and its inverse are within
`exp (2 κ_st ξ_y s/(L - 1)) - 1` of `1` (`norm_accumulatedFactor_sub_one_le_of_pillar` at
`t = ξ_y s`). -/
theorem norm_nodeFactor_sub_one_le (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    {U₀ : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    {U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U₀ l)))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) {i₀ : ℕ}
    (hi : i₀ < K + 1) {y : ι → ZMod (towerSize L N i₀)} (hy : y ∈ levelSites L N K Ω i₀)
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatAveragingRadius (Fintype.card ι) L)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i₀)) y)
        (blockBoxLow (L ^ (K - i₀)) y + fun _ ↦ ((L ^ (K - i₀) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i₀)) y)
          (blockBoxLow (L ^ (K - i₀)) y + fun _ ↦ ((L ^ (K - i₀) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - i₀)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : levelSpacing L i₀ * s < flatAveragingRadius (Fintype.card ι) L)
    (hA : ∀ l : LatticeLink (BareSite ι L N K) ι, towerIndex L N K i₀ l.site = y →
      towerIndex L N K i₀ (l.site + Pi.single l.dir 1) = y →
        ‖innerExtend n (Pi.single · 1) (Ω 0) A l‖ ≤ s) :
    ‖(nodeFactor L N K Ω U A ⟨⟨i₀, hi⟩, ⟨y, hy⟩⟩ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * (levelSpacing L i₀ * s) /
          ((L : ℝ) - 1)) - 1 ∧
      ‖(↑(nodeFactor L N K Ω U A ⟨⟨i₀, hi⟩, ⟨y, hy⟩⟩)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * straighteningKappa (Fintype.card ι) L * (levelSpacing L i₀ * s) /
          ((L : ℝ) - 1)) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i₀ + k := ⟨K - i₀, by omega⟩
  have hk : i₀ + k - i₀ = k := Nat.add_sub_cancel_left _ _
  simp only [hk] at hU₀
  have e : nodeFactor L N (i₀ + k) Ω U A ⟨⟨i₀, hi⟩, ⟨y, hy⟩⟩ = accumulatedFactor L N i₀ k U
      (((levelSpacing L (i₀ + k) : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A) y := by
    unfold nodeFactor
    exact accumulatedFactor_eq_of_heq hk (cast_heq _ _) (cast_heq _ _) y
  have hξ : (L : ℝ) ^ k * levelSpacing L (i₀ + k) = levelSpacing L i₀ := by
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    unfold levelSpacing
    rw [pow_add]
    field_simp
  rw [e]
  refine norm_accumulatedFactor_sub_one_le_of_pillar hN hd hn hL hU hα hαc hU₀
    (mul_nonneg (levelSpacing_nonneg L i₀) hs0) hs fun l h1 h2 ↦ ?_
  rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (levelSpacing_nonneg _ _),
    ← mul_assoc, hξ]
  exact mul_le_mul_of_nonneg_left (hA l h1 h2) (levelSpacing_nonneg L i₀)

end NodeFactor

/-! ### The end point factor of the inverse datum twist in a local unitary gauge -/

section EndpointVertex

variable (L : ℕ) [NeZero L]

/-- **A vertex in a local unitary gauge of a flat field** (YM3 L28083–28093: "Its identification
with the actual averages puts `W_{n-1}`, in the same local gauge, in the form `e^{iB_{n-1}}` […]
Thus lem:one-step-straightening gives `θ_z = e^{iζ_z}` and `|ζ_z(β)| ≤ κ_st sup|β|` for
`sup|β| < r_st`; unitary conjugation preserves this bound"): if `W = (e^{ib})^g` on the links with
both end points in the block of `z`, for a unitary gauge `g` and `sup|b| < r_st`, then for
`sup|a| < r_st`, `𝗏(W, a)(z) = e^{iζ}` with `|ζ| ≤ κ_st sup|a|`; `ζ = g(x) ζ' g(x)⁻¹`, `ζ'` the
block average of the angles of `(e^{ib}, Ad(g)⁻¹ a)` (`straighteningVertex_congr_of_block`,
`straighteningVertex_gaugeTransform`, `oneStepStraightening_bounds`). -/
theorem exists_straighteningVertex_eq_expUnit_of_gaugeTransform {M : ℕ} [NeZero M]
    {W : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ} {a b : Form ι n (ι → ZMod (L * M))}
    {z : ι → ZMod M} (g : (ι → ZMod (L * M)) → unitary (Matrix n n ℂ))
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      W l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l) :
    ∃ ζ : Matrix n n ℂ, straighteningVertex L M W a z = expUnit (Complex.I • ζ) ∧
      ‖ζ‖ ≤ straighteningKappa (Fintype.card ι) L * ‖a‖ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨a', ha'⟩ : ∃ a' : Form ι n (ι → ZMod (L * M)),
      a' = fun l ↦ tracelessConj n ((star (g l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (a l) := ⟨_, rfl⟩
  have hna' : ‖a'‖ = ‖a‖ := by
    rw [ha']
    exact norm_tracelessConj_form (fun x ↦ star (g x)) a
  have hcov : a = fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l) := by
    funext l
    rw [ha']
    dsimp only
    rw [Unitary.coe_star]
    exact (tracelessConj_tracelessConj_star (g l.site) (a l)).symm
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have ha'r : ‖a'‖ < straighteningRadius (Fintype.card ι) L := by
    rw [hna']
    exact ha
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hqa := exp_pow_le_of_le_averageLogRadius (ha'r.le.trans hrr) hrr
  have hv := straighteningVertex_gaugeTransform L g (expField fun l ↦ (b l : Matrix n n ℂ)) a' z
    fun m hm ↦
      have hdom := straighteningAngle_domain L (a := a') hWb (fun l ↦ norm_le_pi_norm a' l) hδ0
        (norm_nonneg _) hqa z hm
      ⟨fun Γ hΓ Γ' hΓ' ↦ (hdom.1 Γ hΓ Γ' hΓ').le, fun Γ hΓ Γ' hΓ' ↦ (hdom.2.1 Γ hΓ Γ' hΓ').le⟩
  have hblock : straighteningVertex L M W a z = straighteningVertex L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g)
        (expField fun l ↦ (b l : Matrix n n ℂ)))
      (fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l)) z :=
    straighteningVertex_congr_of_block L hW fun l _ _ ↦ congrFun hcov l
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : Matrix n n ℂ, ζ' = ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        straighteningAngle L M (expField fun l ↦ (b l : Matrix n n ℂ)) a' z m := ⟨_, rfl⟩
  have hθ : (straighteningVertex L M (expField fun l ↦ (b l : Matrix n n ℂ)) a' z :
      Matrix n n ℂ) = exp (Complex.I • ζ') := by
    rw [hζ']
    unfold straighteningVertex
    rw [coe_expUnit]
  have e1 : ((Unitary.toUnits (g (torusBlockCenter L M z)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      (g (torusBlockCenter L M z) : Matrix n n ℂ) := rfl
  have e2 : (((Unitary.toUnits (g (torusBlockCenter L M z)))⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = ((star (g (torusBlockCenter L M z)) : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) := rfl
  refine ⟨(g (torusBlockCenter L M z) : Matrix n n ℂ) * ζ' *
    ((star (g (torusBlockCenter L M z)) : unitary (Matrix n n ℂ)) : Matrix n n ℂ), ?_, ?_⟩
  · rw [hblock, hv]
    ext1
    rw [coe_expUnit, ← smul_mul_assoc, ← mul_smul_comm, ← e1, ← e2, exp_units_conj, ← hθ,
      Units.val_mul, Units.val_mul]
  · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, ← hna', hζ']
    have h := (oneStepStraightening_bounds L hb ha'r).2.1 z
    exact norm_inv_pow_smul_sum_blockOffsets_le
      (mul_nonneg (inv_nonneg.2 hr0.le) (norm_nonneg _)) fun m hm ↦
        (h m hm).trans (min_le_right _ _)

/-- **`𝗏` is special in a local unitary gauge of a flat field** (lem:one-step-straightening,
"`𝗏` is `Gᶜ`-valued", YM3 L18886–18888, through eq:straightening-covariance; `#n ≤ 3`): under the
hypotheses of `exists_straighteningVertex_eq_expUnit_of_gaugeTransform`, `det 𝗏(W, a)(z) = 1`:
`𝗏(W, a)(z) = g(x) 𝗏(e^{ib}, Ad(g⋆) a)(z) g(x)⁻¹` (`straighteningVertex_congr_of_block`,
`straighteningVertex_gaugeTransform`) and `det_straighteningVertex_eq_one`. -/
theorem det_straighteningVertex_eq_one_of_gaugeTransform (hn : Fintype.card n < 4) {M : ℕ}
    [NeZero M] {W : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ}
    {a b : Form ι n (ι → ZMod (L * M))} {z : ι → ZMod M}
    (g : (ι → ZMod (L * M)) → unitary (Matrix n n ℂ))
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      W l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l) :
    (straighteningVertex L M W a z : Matrix n n ℂ).det = 1 := by
  obtain ⟨a', ha'⟩ : ∃ a' : Form ι n (ι → ZMod (L * M)),
      a' = fun l ↦ tracelessConj n ((star (g l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (a l) := ⟨_, rfl⟩
  have hna' : ‖a'‖ = ‖a‖ := by
    rw [ha']
    exact norm_tracelessConj_form (fun x ↦ star (g x)) a
  have hcov : a = fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l) := by
    funext l
    rw [ha']
    dsimp only
    rw [Unitary.coe_star]
    exact (tracelessConj_tracelessConj_star (g l.site) (a l)).symm
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have ha'r : ‖a'‖ < straighteningRadius (Fintype.card ι) L := by
    rw [hna']
    exact ha
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hqa := exp_pow_le_of_le_averageLogRadius (ha'r.le.trans hrr) hrr
  have hv := straighteningVertex_gaugeTransform L g (expField fun l ↦ (b l : Matrix n n ℂ)) a' z
    fun m hm ↦
      have hdom := straighteningAngle_domain L (a := a') hWb (fun l ↦ norm_le_pi_norm a' l) hδ0
        (norm_nonneg _) hqa z hm
      ⟨fun Γ hΓ Γ' hΓ' ↦ (hdom.1 Γ hΓ Γ' hΓ').le, fun Γ hΓ Γ' hΓ' ↦ (hdom.2.1 Γ hΓ Γ' hΓ').le⟩
  have hblock : straighteningVertex L M W a z = straighteningVertex L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g)
        (expField fun l ↦ (b l : Matrix n n ℂ)))
      (fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l)) z :=
    straighteningVertex_congr_of_block L hW fun l _ _ ↦ congrFun hcov l
  rw [hblock, hv, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    (det_straighteningVertex_eq_one L hn hb ha'r z).1, mul_one, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- The inverse of a unit with a unitary value is its adjoint. -/
theorem coe_inv_eq_star_of_mem_unitary {u : (Matrix n n ℂ)ˣ}
    (hu : (u : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) :
    ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (u : Matrix n n ℂ) :=
  calc ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          ((u : Matrix n n ℂ) * star (u : Matrix n n ℂ)) := by
        rw [Unitary.mul_star_self_of_mem hu, mul_one]
    _ = star (u : Matrix n n ℂ) := Units.inv_mul_cancel_left u _

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- A unit with a unitary value is fixed by `Θ u = (u⋆)⁻¹`. -/
theorem unitsConjHom_eq_self_of_mem_unitary {u : (Matrix n n ℂ)ˣ}
    (hu : (u : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) : unitsConjHom u = u := by
  ext1
  rw [unitsConjHom_apply, Units.coe_star_inv, coe_inv_eq_star_of_mem_unitary hu, star_star]

omit [Nonempty n] in
/-- **The averaged contour variable of a field unitary on a block is unitary** (YM3 I-3-28 at a
real field; `Θ`-equivariance `complexContourMean_unitsConjHom` and block locality): if `U` is
unitary on the links of the block of `z`, then `𝐌 = U(z, x)` is a unitary unit, `𝐌⁻¹ = 𝐌⋆`. -/
theorem exists_complexContourMean_eq_unitary_of_block {M : ℕ} [NeZero M]
    {U : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ} {z : ι → ZMod M}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
    (hU : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      (U l : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) :
    ∃ v : (Matrix n n ℂ)ˣ, complexContourMean (Pi.single · 1) U (torusBlockCenter L M z) m = v ∧
      (v : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
  obtain ⟨v, hv⟩ := isUnit_complexContourMean_of_units (Pi.single · 1) U (torusBlockCenter L M z) m
  have hΘ : complexContourMean (Pi.single · 1) (fun l ↦ unitsConjHom (U l))
      (torusBlockCenter L M z) m =
        complexContourMean (Pi.single · 1) U (torusBlockCenter L M z) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦ by
      obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_contourFamily L z hm hΓ hl
      exact unitsConjHom_eq_self_of_mem_unitary (hU l h1 h2)
  rw [complexContourMean_unitsConjHom, ← hv, Ring.inverse_unit] at hΘ
  have hs : ((v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (v : Matrix n n ℂ) := by
    rw [← hΘ, star_star]
  refine ⟨v, hv.symm, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩
  · rw [← hs, Units.inv_mul]
  · rw [← hs, Units.mul_inv]

/-- **The vertex at real data is unitary** (lem:one-step-straightening, "`𝗏` is `G`-valued" at
real data, YM3 L18897–18898): for `sup|b|, sup|a| < r_st`, if `e^{ib}` is unitary and `a`
self-adjoint on the links of the block of `z`, then `𝗏(e^{ib}, a)(z)` is unitary: the contour means
of `e^{ib}` and `e^{ia} e^{ib}` are unitary (`exists_complexContourMean_eq_unitary_of_block`), so
each angle `ζ = i⁻¹ log u`, `u` unitary within `1/1000` of `1` (`straighteningAngle_domain`), is
self-adjoint (`seriesLog_coe_unitsConjHom`), and `𝗏 = exp (i L^{-d} ∑ ζ)`. -/
theorem coe_straighteningVertex_expField_mem_unitary {M : ℕ} [NeZero M]
    {a b : Form ι n (ι → ZMod (L * M))} {z : ι → ZMod M}
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hbu : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      ((expField (fun l ↦ (b l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (has : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      star (a l : Matrix n n ℂ) = (a l : Matrix n n ℂ)) :
    (straighteningVertex L M (expField fun l ↦ (b l : Matrix n n ℂ)) a z : Matrix n n ℂ) ∈
      unitary (Matrix n n ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hqa := exp_pow_le_of_le_averageLogRadius (ha.le.trans hrr) hrr
  have hau : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      (((expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (b l : Matrix n n ℂ)) l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := fun l h1 h2 ↦ by
    have hsk : Complex.I • (a l : Matrix n n ℂ) ∈ skewAdjoint (Matrix n n ℂ) := by
      rw [skewAdjoint.mem_iff, star_smul, has l h1 h2, Complex.star_def, Complex.conj_I, neg_smul]
    rw [Pi.mul_apply, Units.val_mul, coe_expField (fun l ↦ (a l : Matrix n n ℂ))]
    exact mul_mem (exp_mem_unitary_of_mem_skewAdjoint hsk) (hbu l h1 h2)
  have hζ (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      star (straighteningAngle L M (expField fun l ↦ (b l : Matrix n n ℂ)) a z m) =
        straighteningAngle L M (expField fun l ↦ (b l : Matrix n n ℂ)) a z m := by
    obtain ⟨v, hv, hvu⟩ := exists_complexContourMean_eq_unitary_of_block L hm hbu
    obtain ⟨w, hw, hwu⟩ := exists_complexContourMean_eq_unitary_of_block L hm hau
    have hdom := straighteningAngle_domain L (a := a) hWb (fun l ↦ norm_le_pi_norm a l) hδ0
      (norm_nonneg _) hqa z hm
    have hu : complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
        expField fun l ↦ (b l : Matrix n n ℂ)) (torusBlockCenter L M z) m *
        Ring.inverse (complexContourMean (Pi.single · 1) (expField fun l ↦ (b l : Matrix n n ℂ))
          (torusBlockCenter L M z) m) = ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      rw [hv, hw, Ring.inverse_unit, Units.val_mul]
    have hwv : ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
      rw [Units.val_mul, coe_inv_eq_star_of_mem_unitary hvu]
      exact mul_mem hwu (Unitary.star_mem hvu)
    have hζe : straighteningAngle L M (expField fun l ↦ (b l : Matrix n n ℂ)) a z m =
        (-Complex.I) • seriesLog ℂ ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      unfold straighteningAngle
      rw [hu]
    have h1 : ‖((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 := by
      rw [← hu]
      exact hdom.2.2.1.trans_lt (by norm_num)
    have h2 : ‖seriesLog ℂ ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ < Real.log 2 := by
      have h := hdom.2.2.2
      rw [hζe, norm_smul, norm_neg, Complex.norm_I, one_mul] at h
      linarith [Real.log_two_gt_d9]
    have hsk := seriesLog_coe_unitsConjHom h1 h2
    rw [unitsConjHom_eq_self_of_mem_unitary hwv] at hsk
    have hstar : star (seriesLog ℂ ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        -seriesLog ℂ ((w * v⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      conv_rhs => rw [hsk]
      rw [neg_neg]
    rw [hζe, star_smul, hstar, Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_neg,
      ← neg_smul]
  unfold straighteningVertex
  rw [coe_expUnit]
  refine exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, star_sum, Finset.sum_congr rfl hζ,
    Complex.star_def, Complex.conj_I, star_trivial, neg_smul]

/-- **`𝗏` is unitary at real data in a local unitary gauge** (YM3 L28083–28093 with
L18897–18898): under the hypotheses of `exists_straighteningVertex_eq_expUnit_of_gaugeTransform`,
if moreover `W` is unitary and `a` self-adjoint on the links of the block of `z`, then
`𝗏(W, a)(z) = g(x) 𝗏(e^{ib}, Ad(g⋆) a)(z) g(x)⁻¹` is unitary: `e^{ib} = W^{g⋆}` is unitary on the
block and `Ad(g⋆) a` self-adjoint (`coe_straighteningVertex_expField_mem_unitary`). -/
theorem coe_straighteningVertex_mem_unitary_of_gaugeTransform {M : ℕ} [NeZero M]
    {W : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ} {a b : Form ι n (ι → ZMod (L * M))}
    {z : ι → ZMod M} (g : (ι → ZMod (L * M)) → unitary (Matrix n n ℂ))
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      W l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l)
    (hWu : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      (W l : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ))
    (has : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      star (a l : Matrix n n ℂ) = (a l : Matrix n n ℂ)) :
    (straighteningVertex L M W a z : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
  have hri (u : unitary (Matrix n n ℂ)) :
      Ring.inverse (u : Matrix n n ℂ) = star (u : Matrix n n ℂ) :=
    Ring.inverse_unit (Unitary.toUnits u)
  obtain ⟨a', ha'⟩ : ∃ a' : Form ι n (ι → ZMod (L * M)),
      a' = fun l ↦ tracelessConj n ((star (g l.site) : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (a l) := ⟨_, rfl⟩
  have hna' : ‖a'‖ = ‖a‖ := by
    rw [ha']
    exact norm_tracelessConj_form (fun x ↦ star (g x)) a
  have hcov : a = fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l) := by
    funext l
    rw [ha']
    dsimp only
    rw [Unitary.coe_star]
    exact (tracelessConj_tracelessConj_star (g l.site) (a l)).symm
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have ha'r : ‖a'‖ < straighteningRadius (Fintype.card ι) L := by
    rw [hna']
    exact ha
  have hWb := norm_coe_expField_sub_one_le (Z := fun l ↦ (b l : Matrix n n ℂ))
    (fun l ↦ (norm_le_pi_norm b l).trans hb.le)
  have hδ0 : 0 ≤ Real.exp (straighteningRadius (Fintype.card ι) L) - 1 := by
    linarith [Real.one_le_exp hr0.le]
  have hqa := exp_pow_le_of_le_averageLogRadius (ha'r.le.trans hrr) hrr
  have hv := straighteningVertex_gaugeTransform L g (expField fun l ↦ (b l : Matrix n n ℂ)) a' z
    fun m hm ↦
      have hdom := straighteningAngle_domain L (a := a') hWb (fun l ↦ norm_le_pi_norm a' l) hδ0
        (norm_nonneg _) hqa z hm
      ⟨fun Γ hΓ Γ' hΓ' ↦ (hdom.1 Γ hΓ Γ' hΓ').le, fun Γ hΓ Γ' hΓ' ↦ (hdom.2.1 Γ hΓ Γ' hΓ').le⟩
  have hblock : straighteningVertex L M W a z = straighteningVertex L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g)
        (expField fun l ↦ (b l : Matrix n n ℂ)))
      (fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a' l)) z :=
    straighteningVertex_congr_of_block L hW fun l _ _ ↦ congrFun hcov l
  have hbu : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      ((expField (fun l ↦ (b l : Matrix n n ℂ)) l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ) := fun l h1 h2 ↦ by
    have e : expField (fun l ↦ (b l : Matrix n n ℂ)) l =
        (Unitary.toUnits (g l.site))⁻¹ * W l *
          Unitary.toUnits (g (l.site + Pi.single l.dir 1)) := by
      rw [hW l h1 h2, gaugeTransform_apply]
      simp only [Function.comp_apply, LatticeLink.target]
      group
    rw [e, Units.val_mul, Units.val_mul]
    exact mul_mem (mul_mem (Unitary.star_mem (g l.site).2) (hWu l h1 h2)) (g _).2
  have has' : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z →
      star (a' l : Matrix n n ℂ) = (a' l : Matrix n n ℂ) := fun l h1 h2 ↦ by
    rw [ha']
    dsimp only
    rw [coe_tracelessConj_apply, hri, star_mul, star_mul, star_star, has l h1 h2, mul_assoc]
  have hv' := coe_straighteningVertex_expField_mem_unitary L hb ha'r hbu has'
  rw [hblock, hv, Units.val_mul, Units.val_mul]
  exact mul_mem (mul_mem (g _).2 hv') (Unitary.star_mem (g _).2)

variable {L} {N : ℕ} [NeZero N] (K : ℕ)

/-- **`θ_z(B)` is special at a reference in a local unitary gauge** (`#n ≤ 3`): under the
hypotheses of `exists_endpointTwist_eq_expUnit_of_gaugeTransform`, `det θ_z(B) = 1`
(`det_straighteningVertex_eq_one_of_gaugeTransform`). -/
theorem det_endpointTwist_eq_one_of_gaugeTransform (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) (g : (ι → ZMod (L * towerSize L N i)) → unitary (Matrix n n ℂ))
    (b : Form ι n (ι → ZMod (L * towerSize L N i)))
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι,
      torusBlockIndex L (towerSize L N i) l.site = z →
      torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z →
      referenceAverage L N K U₀ (Nat.succ_le_of_lt hi) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l) :
    (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1 :=
  det_straighteningVertex_eq_one_of_gaugeTransform L hn (M := towerSize L N i)
    (W := referenceAverage L N K U₀ (Nat.succ_le_of_lt hi)) (a := twistRows L N K Ω B hi z)
    (z := z) g hb ((norm_twistRows_le L N K Ω B hi z).trans_lt hB) hW

/-- **`θ_z(B) = e^{iζ_z(B)}` with `|ζ_z(B)| ≤ κ_st sup|B|` at a reference in a local unitary
gauge** (YM3 L30117–30118 with L28083–28093): if the reference average `W_{0,j-1}` of the next
finer level is `(e^{ib})^g` on the links of the block of the level-`i` site `z` (`g` unitary,
`sup|b| < r_st`), then for `sup|B| < r_st` the end point factor `θ_z(B)` of the inverse datum
twist is `e^{iζ}` with `|ζ| ≤ κ_st sup|B|`. -/
theorem exists_endpointTwist_eq_expUnit_of_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) (g : (ι → ZMod (L * towerSize L N i)) → unitary (Matrix n n ℂ))
    (b : Form ι n (ι → ZMod (L * towerSize L N i)))
    (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (hW : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι,
      torusBlockIndex L (towerSize L N i) l.site = z →
      torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z →
      referenceAverage L N K U₀ (Nat.succ_le_of_lt hi) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l) :
    ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
      ‖ζ‖ ≤ straighteningKappa (Fintype.card ι) L * ‖B‖ := by
  have hT := norm_twistRows_le L N K Ω B hi z
  obtain ⟨ζ, h1, h2⟩ := exists_straighteningVertex_eq_expUnit_of_gaugeTransform L
    (M := towerSize L N i) (W := referenceAverage L N K U₀ (Nat.succ_le_of_lt hi))
    (a := twistRows L N K Ω B hi z) (z := z) g hb (hT.trans_lt hB) hW
  exact ⟨ζ, h1, h2.trans (mul_le_mul_of_nonneg_left hT
    (inv_nonneg.2 (straighteningRadius_pos _ L).le))⟩

/-- **`sup |B♮| ≤ C_tw sup |B|` at a reference in local unitary gauges** (YM3 L30113–30128 with
L28083–28093), `C_tw = 4 (1 + κ_st)` on `8 (1 + κ_st) sup |B| ≤ 1`: reduction to the local
unitary gauge form of the reference averages at the outer end points (`hgauge`: `W_{0,j-1}` is
`(e^{ib})^g` on the block of the outer end point, `sup|b| < r_st`) and the unitarity of the
reference data `V₀(c)` (`hV`), the two facts the source reads from the identification of the
reference averages with the real background recursion (L28086–28090; at a special unitary
reference under curvature provisos: `exists_referenceAverage_eq_gaugeTransform_expField`,
`coe_referenceAverage_mem_unitary`, assembled in `norm_inverseDatumTwist_le_of_specialUnitary`);
witness `inverseDatumTwist_gauge_hypotheses_one`. -/
theorem norm_inverseDatumTwist_le_of_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hgauge : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ g : (ι → ZMod (L * towerSize L N c.1)) → unitary (Matrix n n ℂ),
      ∃ b : Form ι n (ι → ZMod (L * towerSize L N c.1)),
        ‖b‖ < straighteningRadius (Fintype.card ι) L ∧
        ∀ l : LatticeLink (ι → ZMod (L * towerSize L N c.1)) ι,
          torusBlockIndex L (towerSize L N c.1) l.site = z →
          torusBlockIndex L (towerSize L N c.1) (l.site + Pi.single l.dir 1) = z →
          referenceAverage L N K U₀ (Nat.succ_le_of_lt hi) l =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l)
    (hV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1) :
    ‖inverseDatumTwist L N K Ω U₀ B‖ ≤ 4 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ := by
  have hr := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr.le
  have hκr : straighteningKappa (Fintype.card ι) L * straighteningRadius (Fintype.card ι) L = 1 :=
    inv_mul_cancel₀ hr.ne'
  have hlt : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hκ
    nlinarith [norm_nonneg B]
  refine norm_inverseDatumTwist_le L N K Ω U₀ B hκ (fun c hi z hz hzn ↦ ?_) hV (by linarith)
  obtain ⟨g, b, hb, hW⟩ := hgauge c hi z hz hzn
  exact exists_endpointTwist_eq_expUnit_of_gaugeTransform K Ω U₀ B hlt hi z g b hb hW

omit [Nonempty n] in
/-- **Witness of the hypotheses of `norm_inverseDatumTwist_le_of_gaugeTransform`**: at the flat
reference every reference average is `(e^{i0})^1` and every reference datum is unitary. -/
theorem inverseDatumTwist_gauge_hypotheses_one (Ω : ℕ → Finset (BareSite ι L N K)) :
    (∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ g : (ι → ZMod (L * towerSize L N c.1)) → unitary (Matrix n n ℂ),
      ∃ b : Form ι n (ι → ZMod (L * towerSize L N c.1)),
        ‖b‖ < straighteningRadius (Fintype.card ι) L ∧
        ∀ l : LatticeLink (ι → ZMod (L * towerSize L N c.1)) ι,
          torusBlockIndex L (towerSize L N c.1) l.site = z →
          torusBlockIndex L (towerSize L N c.1) (l.site + Pi.single l.dir 1) = z →
          referenceAverage (n := n) L N K 1 (Nat.succ_le_of_lt hi) l =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
              (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l) ∧
    ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage (n := n) L N K 1 (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ) := by
  refine ⟨fun c hi z _ _ ↦ ⟨1, 0, ?_, fun l _ _ ↦ ?_⟩, fun c _ _ ↦ ?_⟩
  · rw [norm_zero]
    exact straighteningRadius_pos _ L
  · have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * towerSize L N c.1))) l :
        Matrix n n ℂ)) = 1 := by
      simpa using expField_zero_form_mul L (n := n) (N := towerSize L N c.1) 1
    rw [referenceAverage_one, gaugeTransform_apply, h1]
    simp
    rfl
  · rw [referenceAverage_one]
    exact one_mem _

end EndpointVertex

/-! ### The reference data at a real reference -/

section RealReference

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- A field carried along an equality of torus sizes stays the image of the carried special
unitary field. -/
theorem cast_field_apply_eq_toUnits {a b : ℕ} (e : a = b)
    {U : LatticeLink (ι → ZMod a) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (ι → ZMod a) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    (l : LatticeLink (ι → ZMod b) ι) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) e) U l =
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
        (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → Matrix.specialUnitaryGroup n ℂ)
          e) Us l)) := by
  subst e
  exact hU l

omit [Fintype ι] [Nonempty n] in
/-- The plaquettes of a special unitary field carried along an equality of torus sizes. -/
theorem plaquetteHolonomy_cast {a b : ℕ} (e : a = b)
    (Us : LatticeLink (ι → ZMod a) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ℤ) ι) :
    plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
        (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → Matrix.specialUnitaryGroup n ℂ)
          e) Us l))
        ⟨ZMod.torusCast b p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ =
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
        ⟨ZMod.torusCast a p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  subst e
  rfl

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The reference datum `V₀(c)` is unitary at a real reference** (YM3 L30093–30094: `U₀` real,
`V₀ = M_{𝐁^♭} U₀`; Proposition I-27-78, "real for real `a₀`", L38797, L38819–38820; three
directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): if the bare reference `U₀` is special unitary and its
plaquettes in the box of the pair of blocks `B^{K-i}(c₋) ∪ B^{K-i}(c₊)` of a link `c` of level
`i ≤ K` are within `a_plain L^{-2(K-i)}` of `1` (the hypothesis of I-27-78 at `j = K - i`), then
the reference average `𝓜^{K-i} U₀(c)` (`referenceAverage`) is unitary: the hypothesis `hV` of
`norm_inverseDatumTwist_le` and `norm_inverseDatumTwist_le_of_gaugeTransform` at such a reference
(`plainAverage_relative_bound` at `a₀ = 0`). -/
theorem coe_referenceAverage_mem_unitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (h : i ≤ K)
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) c.site)
        (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - i)) c.site)
          (blockBoxHigh (L ^ (K - i)) c.site c.dir (L ^ (K - i))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i))) :
    (referenceAverage L N K U₀ h c : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
  have e := towerSize_eq_add_sub L N K h
  have key := plainAverage_relative_bound hN hd hn hL i (K - i)
    (U₀ := cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι →
      Matrix.specialUnitaryGroup n ℂ) e) Us)
    (U := cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) e) U₀)
    (cast_field_apply_eq_toUnits e hU) (c := c)
    (fun p h1 h2 ↦ by
      rw [plaquetteHolonomy_cast e]
      exact hϖ p h1 h2)
    (a₀ := 0) (τ := 0) (fun l _ ↦ by simp) (plainAveragePerturbationRadius_pos _ L)
  exact key.2.2.2.2.1

omit [Nonempty n] [NeZero N] in
/-- **Witness of the hypotheses of `coe_referenceAverage_mem_unitary`**: the flat special unitary
reference (every plaquette is `1`). -/
theorem referenceAverage_unitary_hypotheses_one (K i : ℕ) :
    (∀ l : LatticeLink (BareSite ι L N K) ι, (1 : LatticeLink (BareSite ι L N K) ι →
      (Matrix n n ℂ)ˣ) l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
        ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))) ∧
    ∀ p : LatticePlaquette (ι → ℤ) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - i)) := by
  refine ⟨fun l ↦ by simp, fun p ↦ ?_⟩
  have h0 := (plainAverageCurvatureRadius_pos (Fintype.card ι) L).le
  simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, map_one, mul_one, inv_one,
    OneMemClass.coe_one, sub_self, norm_zero]
  positivity

end RealReference

/-! ### The reference averages in a local unitary gauge -/

section ReferenceGauge

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Nonempty n] in
/-- `exists_form_combGauge_eq_expField_of_pillar` for a field written at a level `q = m + j`:
the comb frame `U₀^h = e^{iB}` of the pillar `B^j(y)` of a level-`m` site, `h` unitary. -/
theorem exists_form_gaugeTransform_eq_expField_of_pillar (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) {m j q : ℕ} (hq : q = m + j)
    {U₀ : LatticeLink (ι → ZMod (towerSize L N q)) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (towerSize L N m)} {α : ℝ} (hα : 0 ≤ α) (hα8 : 8 * α ≤ 1)
    (hU₀ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox (blockBoxLow (L ^ j) y)
        (blockBoxLow (L ^ j) y + fun _ ↦ ((L ^ j : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l))
          ⟨ZMod.torusCast (towerSize L N q) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * j)) :
    ∃ B : Form ι n (ι → ZMod (towerSize L N q)), ‖B‖ ≤ ((L : ℝ) ^ j)⁻¹ * (8 * α) ∧
      ∃ h : (ι → ZMod (towerSize L N q)) → unitary (Matrix n n ℂ),
      ∀ l : LatticeLink (ι → ZMod (towerSize L N q)) ι,
        towerIndex L N q m l.site = y → towerIndex L N q m (l.site + Pi.single l.dir 1) = y →
        Unitary.toUnits (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U₀ l)) l) =
        expField (fun l ↦ (B l : Matrix n n ℂ)) l := by
  subst hq
  obtain ⟨B, hB, hUB, -⟩ := exists_form_combGauge_eq_expField_of_pillar hN hd hn hα hα8 hU₀
  exact ⟨B, hB, _, hUB⟩

/-- **The reference averages in a local unitary gauge on a block** (YM3 L28086–28090: "Its
identification with the actual averages puts `W_{n-1}`, in the same local gauge, in the form
`e^{iB_{n-1}}` with […] `‖B_{n-1}‖_∞ < r_st/16`"; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`):
if the bare reference `U₀` is special unitary and its plaquettes in the box of the pillar
`B^{K-i}(z)` of a level-`i` site `z`, `i < K`, are within `α L^{-2(K-i)}` of `1`, `8 α < c_♯`,
then on the links of level `i + 1` with both end points in the block of `z` the reference average
`W_{0,K-i-1} = 𝓜^{K-i-1} U₀` is `(e^{ib})^g`, `g` unitary, `‖b‖_∞ < r_st/16`. Proof: the comb
frame `U₀^h = e^{iB}` of the pillar, `‖B‖ ≤ 8 α L^{-(K-i)}`
(`exists_form_gaugeTransform_eq_expField_of_pillar`); the determining links of a link of the
block lie in the pillar (`complexLevelAverage_congr`); the covariance of `𝓜^{K-i-1}` under the
unitary `h⋆` (`complexLevelAverage_gaugeTransform_unitary`), `g` the level-`(i + 1)` restriction
of `h⋆`; prop:flat-complex-averaging (i) at the flat base, `𝓜^{K-i-1}(e^{iB}) = e^{ib}`,
`‖b‖ ≤ D ‖L^{K-i} B‖ ≤ 8 D α` (`flatComplexAveraging_bases`, `c_♯ ≤ r_st/(16 D)`). The source's
`B_{n-1}` is real; `b` here need not be (its reality is not read by the bounds). -/
theorem exists_referenceAverage_eq_gaugeTransform_expField (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (hi : i < K)
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    {z : ι → ZMod (towerSize L N i)} {α : ℝ} (hα : 0 ≤ α)
    (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) z)
        (blockBoxLow (L ^ (K - i)) z + fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - i)) z) (blockBoxLow (L ^ (K - i)) z +
          fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - i))) :
    ∃ g : (ι → ZMod (L * towerSize L N i)) → unitary (Matrix n n ℂ),
    ∃ b : Form ι n (ι → ZMod (L * towerSize L N i)),
      ‖b‖ < straighteningRadius (Fintype.card ι) L / 16 ∧
      ∀ l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι,
        torusBlockIndex L (towerSize L N i) l.site = z →
        torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z →
        referenceAverage L N K U₀ (Nat.succ_le_of_lt hi) l =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ g) (expField fun l ↦ (b l : Matrix n n ℂ)) l := by
  have e := towerSize_eq_add_sub L N K (Nat.succ_le_of_lt hi)
  have hr16 : straighteningRadius (Fintype.card ι) L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hD := flatBaseConstant_pos (Fintype.card ι) L
  have hsharp : flatSharpRadius (Fintype.card ι) L ≤
      straighteningRadius (Fintype.card ι) L / (16 * flatBaseConstant (Fintype.card ι) L) :=
    min_le_right _ _
  have hsharp' : flatSharpRadius (Fintype.card ι) L ≤
      straighteningRadius (Fintype.card ι) L / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hα8 : 8 * α ≤ 1 := by linarith
  have hLk : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  obtain ⟨B, hB, h, hUB⟩ := exists_form_gaugeTransform_eq_expField_of_pillar hN hd hn
    (m := i) (j := K - i) (q := i + 1 + (K - (i + 1))) (by omega)
    (U₀ := cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι →
      Matrix.specialUnitaryGroup n ℂ) e) Us) (y := z) hα hα8
    (fun p h1 h2 ↦ by
      rw [plaquetteHolonomy_cast e]
      exact hϖ p h1 h2)
  -- prop:flat-complex-averaging (i) at the flat base `e^{iB}`
  have hAn : ‖((L : ℝ) ^ (K - i)) • B‖ ≤ 8 * α := by
    rw [norm_smul, Real.norm_of_nonneg hLk.le]
    calc (L : ℝ) ^ (K - i) * ‖B‖ ≤ (L : ℝ) ^ (K - i) * (((L : ℝ) ^ (K - i))⁻¹ * (8 * α)) :=
          mul_le_mul_of_nonneg_left hB hLk.le
      _ = 8 * α := by field_simp
  obtain ⟨hdef, b, -, hbeq, hb⟩ := flatComplexAveraging_bases L hn hL N (i + 1) (K - (i + 1))
    (K - i) (by omega) (hAn.trans_lt hαc)
  have e1 : ((L : ℝ) ^ (K - i))⁻¹ • (((L : ℝ) ^ (K - i)) • B) = B := inv_smul_smul₀ hLk.ne' B
  rw [e1] at hdef hbeq
  have hLj : (L : ℝ) ^ (K - (i + 1)) * ((L : ℝ) ^ (K - i))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hLk, one_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      (by omega)
  refine ⟨levelGaugeN (Matrix n n ℂ) L N (i + 1 + (K - (i + 1))) (fun x ↦ star (h x)) (i + 1),
    b, ?_, fun l hl1 hl2 ↦ ?_⟩
  · have h1 : ‖b‖ ≤ flatBaseConstant (Fintype.card ι) L * (8 * α) := by
      refine hb.trans ?_
      calc flatBaseConstant (Fintype.card ι) L * (L : ℝ) ^ (K - (i + 1)) *
            ((L : ℝ) ^ (K - i))⁻¹ * ‖((L : ℝ) ^ (K - i)) • B‖
          = flatBaseConstant (Fintype.card ι) L * ‖((L : ℝ) ^ (K - i)) • B‖ *
            ((L : ℝ) ^ (K - (i + 1)) * ((L : ℝ) ^ (K - i))⁻¹) := by ring
        _ ≤ flatBaseConstant (Fintype.card ι) L * ‖((L : ℝ) ^ (K - i)) • B‖ * 1 :=
            mul_le_mul_of_nonneg_left hLj (by positivity)
        _ ≤ flatBaseConstant (Fintype.card ι) L * (8 * α) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hAn hD.le
    have h3 : flatBaseConstant (Fintype.card ι) L * (8 * α) <
        straighteningRadius (Fintype.card ι) L / 16 := by
      have h4 := mul_lt_mul_of_pos_left (hαc.trans_le hsharp) hD
      have h5 : flatBaseConstant (Fintype.card ι) L * (straighteningRadius (Fintype.card ι) L /
          (16 * flatBaseConstant (Fintype.card ι) L)) =
            straighteningRadius (Fintype.card ι) L / 16 := by
        field_simp
      linarith
    exact h1.trans_lt h3
  -- the determining links of `l` lie in the pillar of `z`
  have hpil : ∀ l' ∈ determiningLinks L N (i + 1) (K - (i + 1)) l,
      towerIndex L N (i + 1 + (K - (i + 1))) i l'.site = z ∧
        towerIndex L N (i + 1 + (K - (i + 1))) i (l'.site + Pi.single l'.dir 1) = z := by
    intro l' hl'
    have hz (x : ι → ZMod (towerSize L N (i + 1 + (K - (i + 1)))))
        (hx : towerIndex L N (i + 1 + (K - (i + 1))) (i + 1) x = l.site ∨
          towerIndex L N (i + 1 + (K - (i + 1))) (i + 1) x = l.site + Pi.single l.dir 1) :
        towerIndex L N (i + 1 + (K - (i + 1))) i x = z := by
      rw [← LargeField.towerIndex_towerIndex (j := i + 1) (Nat.le_succ i) (by omega),
        towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
      rcases hx with hx | hx <;> rw [hx]
      · exact hl1
      · exact hl2
    exact ⟨hz _ (mem_determiningLinks.1 hl').1, hz _ (mem_determiningLinks.1 hl').2⟩
  have hloc := complexLevelAverage_congr (A := Matrix n n ℂ) (i + 1) (K - (i + 1))
    (U := cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) e) U₀)
    (U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ fun x ↦ star (h x)) (expField fun l ↦ (B l : Matrix n n ℂ)))
    (c := l) fun l' hl' ↦ by
      rw [gaugeTransform_apply, ← hUB l' (hpil l' hl').1 (hpil l' hl').2,
        cast_field_apply_eq_toUnits e hU l']
      simp only [Function.comp_apply, gaugeTransform_apply, map_mul, map_inv,
        Unitary.star_eq_inv]
      group
  have hcov := complexLevelAverage_gaugeTransform_unitary (i + 1) (K - (i + 1))
    (fun x ↦ star (h x)) (hdef l)
  rw [hbeq] at hcov
  exact hloc.1.trans hcov.2

/-- **`sup |B♮| ≤ C_tw sup |B|` at a special unitary reference** (YM3 L30113–30128 with
L28083–28093 and Proposition I-27-78; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`),
`C_tw = 4 (1 + κ_st)` on `8 (1 + κ_st) sup |B| ≤ 1`, under two curvature provisos on the bare
reference `U₀` (special unitary): at each row `c` of level `i < K` whose final point is not a
top, its plaquettes in the box of `B^{K-i}(c₋) ∪ B^{K-i}(c₊)` are within `a_plain L^{-2(K-i)}`
of `1` (`hϖV`, the hypothesis of I-27-78), and at each end point `z` of a row of level `i < K`
which is not a top, its plaquettes in the box of the pillar `B^{K-i}(z)` are within
`α L^{-2(K-i)}` of `1`, `0 ≤ α`, `8 α < c_♯` (`hϖg`). Proof: `hgauge` of
`norm_inverseDatumTwist_le_of_gaugeTransform` is
`exists_referenceAverage_eq_gaugeTransform_expField` (`‖b‖ < r_st/16`), `hV` is
`coe_referenceAverage_mem_unitary`. Witness:
`inverseDatumTwist_specialUnitary_hypotheses_one`. -/
theorem norm_inverseDatumTwist_le_of_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    (hϖV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
        (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
          (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - c.1)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hϖg : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - c.1)))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1) :
    ‖inverseDatumTwist L N K Ω U₀ B‖ ≤ 4 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ := by
  have h16 : straighteningRadius (Fintype.card ι) L / 16 < straighteningRadius (Fintype.card ι) L :=
    div_lt_self (straighteningRadius_pos _ L) (by norm_num)
  refine norm_inverseDatumTwist_le_of_gaugeTransform K Ω U₀ B (fun c hi z hz hzn ↦ ?_)
    (fun c hi h1 ↦ coe_referenceAverage_mem_unitary hN hd hn hL _ hU (hϖV c hi h1)) hB
  obtain ⟨g, b, hb, hW⟩ := exists_referenceAverage_eq_gaugeTransform_expField hN hd hn hL hi hU
    hα hαc (hϖg c hi z hz hzn)
  exact ⟨g, b, hb.trans h16, hW⟩

omit [Nonempty n] in
/-- **Witness of the hypotheses of `norm_inverseDatumTwist_le_of_specialUnitary`**: the flat
special unitary reference at `α = 0` (every plaquette is `1`), for at least one direction. -/
theorem inverseDatumTwist_specialUnitary_hypotheses_one (hd : 0 < Fintype.card ι) {K : ℕ}
    (Ω : ℕ → Finset (BareSite ι L N K)) :
    (∀ l : LatticeLink (BareSite ι L N K) ι, (1 : LatticeLink (BareSite ι L N K) ι →
      (Matrix n n ℂ)ˣ) l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
        ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))) ∧
    (∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
        (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
          (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - c.1))) ∧
    (0 : ℝ) ≤ 0 ∧ 8 * (0 : ℝ) < flatSharpRadius (Fintype.card ι) L ∧
    (∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 0 / (L : ℝ) ^ (2 * (K - c.1))) := by
  have hc := flatAveragingRadius_pos hd L
  have hc4 : flatAveragingRadius (Fintype.card ι) L ≤ flatSharpRadius (Fintype.card ι) L / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h1 (p : LatticePlaquette (ι → ℤ) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          ((1 : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ) l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ = 0 := by
    simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, map_one, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
  refine ⟨(referenceAverage_unitary_hypotheses_one K 0).1, fun c _ _ p _ _ ↦ ?_, le_rfl,
    by linarith, fun c _ z _ _ p _ _ ↦ ?_⟩
  · rw [h1]
    have h0 := (plainAverageCurvatureRadius_pos (Fintype.card ι) L).le
    positivity
  · rw [h1, zero_div]

/-- **The end point factors at a special unitary reference** (YM3 L28083–28093 with
lem:one-step-straightening; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the pillar
proviso `hϖg` of `norm_inverseDatumTwist_le_of_specialUnitary` and `sup |B| < r_st`, at every end
point `z` of a row of level `< K` which is not a top, `θ_z(B) = e^{iζ}` with
`|ζ| ≤ κ_st sup |B|`, and `det θ_z(B) = 1`. -/
theorem endpointTwist_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hϖg : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - c.1)))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L) (c : RowIndex (reducedRows L N K Ω))
    (hi : (c.1 : ℕ) < K) (z : ι → ZMod (towerSize L N c.1))
    (hz : z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
      Set (ι → ZMod (towerSize L N c.1)))) (hzn : z ∉ levelSites L N K Ω c.1) :
    (∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
      ‖ζ‖ ≤ straighteningKappa (Fintype.card ι) L * ‖B‖) ∧
    (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1 := by
  obtain ⟨g, b, hb, hW⟩ := exists_referenceAverage_eq_gaugeTransform_expField hN hd hn hL hi hU
    hα hαc (hϖg c hi z hz hzn)
  have hb' := hb.trans (div_lt_self (straighteningRadius_pos _ L) (by norm_num))
  exact ⟨exists_endpointTwist_eq_expUnit_of_gaugeTransform K Ω U₀ B hB hi z g b hb' hW,
    det_endpointTwist_eq_one_of_gaugeTransform K hn Ω U₀ B hB hi z g b hb' hW⟩

/-- **`sup |B♮| ≤ C_tw sup |B|` with the printed `C_tw = 2 (1 + κ_st)` at a special unitary
reference** (YM3 L30113–30128 with L28083–28093 and Proposition I-27-78; three directions,
`#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the hypotheses of `norm_inverseDatumTwist_le_of_specialUnitary`,
on `8 (1 + κ_st) sup |B| ≤ 1`, `sup |B♮| ≤ 2 (1 + κ_st) sup |B|`: the end point factors are special
(`endpointTwist_specialUnitary`), so the displayed logarithms are traceless
(`norm_inverseDatumTwist_le_of_det`). Witness: `inverseDatumTwist_specialUnitary_hypotheses_one`. -/
theorem norm_inverseDatumTwist_le_two_of_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    (hϖV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
        (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
          (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - c.1)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hϖg : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - c.1)))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1) :
    ‖inverseDatumTwist L N K Ω U₀ B‖ ≤ 2 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ := by
  have hr := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr.le
  have hκr : straighteningKappa (Fintype.card ι) L * straighteningRadius (Fintype.card ι) L = 1 :=
    inv_mul_cancel₀ hr.ne'
  have hlt : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hκ
    nlinarith [norm_nonneg B]
  have hE := endpointTwist_specialUnitary hN hd hn hL Ω hU hα hαc hϖg B hlt
  exact norm_inverseDatumTwist_le_of_det L N K hn Ω U₀ B hκ
    (fun c hi z hz hzn ↦ (hE c hi z hz hzn).1) (fun c hi z hz hzn ↦ (hE c hi z hz hzn).2)
    (fun c hi h1 ↦ coe_referenceAverage_mem_unitary hN hd hn hL _ hU (hϖV c hi h1))
    (by linarith)

/-- **The involution `(B♮)^♮ = B` at a special unitary reference** (YM3 L30127–30131 with
L28074–28099; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the hypotheses of
`norm_inverseDatumTwist_le_of_specialUnitary`, on `8 (1 + κ_st) sup |B| ≤ 1` the seam twist
(`datumTwist`, eq:critical-seam-twist) of `B♮` is `B` (`endpointTwist_specialUnitary`,
`datumTwist_inverseDatumTwist_of_expUnit`). Witness:
`inverseDatumTwist_specialUnitary_hypotheses_one`. -/
theorem datumTwist_inverseDatumTwist_of_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    (hϖV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
        (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
          (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - c.1)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hϖg : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - c.1)))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1) :
    datumTwist L N K Ω U₀ (inverseDatumTwist L N K Ω U₀ B) = B := by
  have hr := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr.le
  have hκr : straighteningKappa (Fintype.card ι) L * straighteningRadius (Fintype.card ι) L = 1 :=
    inv_mul_cancel₀ hr.ne'
  have hlt : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hκ
    nlinarith [norm_nonneg B]
  have hE := endpointTwist_specialUnitary hN hd hn hL Ω hU hα hαc hϖg B hlt
  exact datumTwist_inverseDatumTwist_of_expUnit L N K hn Ω U₀ B hκ
    (fun c hi z hz hzn ↦ (hE c hi z hz hzn).1) (fun c hi z hz hzn ↦ (hE c hi z hz hzn).2)
    (fun c hi h1 ↦ coe_referenceAverage_mem_unitary hN hd hn hL _ hU (hϖV c hi h1))
    (by linarith)

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- `e^{iY}` is unitary for a self-adjoint `Y`. -/
theorem coe_expUnit_I_smul_mem_unitary {Y : Matrix n n ℂ} (hY : star Y = Y) :
    ((expUnit (Complex.I • Y) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  rw [coe_expUnit]
  refine exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, hY, Complex.star_def, Complex.conj_I, neg_smul]

omit [Fintype ι] [LinearOrder ι] in
/-- **The logarithm of a unitary near `1` is skew-adjoint**: for a unit `X` with a unitary value,
`‖X - 1‖ < 1` and `‖log X‖ < log 2`, `i⁻¹ log X` is self-adjoint (`seriesLog_coe_unitsConjHom`,
`Θ X = X`). -/
theorem star_neg_I_smul_seriesLog_of_mem_unitary {X : (Matrix n n ℂ)ˣ}
    (hXu : (X : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) (h1 : ‖(X : Matrix n n ℂ) - 1‖ < 1)
    (h2 : ‖seriesLog ℂ (X : Matrix n n ℂ)‖ < Real.log 2) :
    star ((-Complex.I) • seriesLog ℂ (X : Matrix n n ℂ)) =
      (-Complex.I) • seriesLog ℂ (X : Matrix n n ℂ) := by
  have hsk := seriesLog_coe_unitsConjHom h1 h2
  rw [unitsConjHom_eq_self_of_mem_unitary hXu] at hsk
  have hstar : star (seriesLog ℂ (X : Matrix n n ℂ)) = -seriesLog ℂ (X : Matrix n n ℂ) := by
    conv_rhs => rw [hsk]
    rw [neg_neg]
  rw [star_smul, hstar, Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_neg, ← neg_smul]

/-- **The reference averages are unitary on the block of an end point** (Proposition I-27-78 on
the double blocks of the pillar; three directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the pillar
proviso at `α ≤ a_plain`, `W_{0,K-i-1}(l)` is unitary for every level-`(i + 1)` link `l` with both
end points in the block of `z` (`norm_plaquetteHolonomy_sub_one_le_of_pillarBox`,
`coe_referenceAverage_mem_unitary`). -/
theorem coe_referenceAverage_mem_unitary_of_pillar (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K i : ℕ} (hi : i < K)
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    {z : ι → ZMod (towerSize L N i)} {α : ℝ} (hα : 0 ≤ α)
    (hαa : α ≤ plainAverageCurvatureRadius (Fintype.card ι) L)
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) z)
        (blockBoxLow (L ^ (K - i)) z + fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - i)) z) (blockBoxLow (L ^ (K - i)) z +
          fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - i)))
    (l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι)
    (h1 : torusBlockIndex L (towerSize L N i) l.site = z)
    (h2 : torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z) :
    (referenceAverage L N K U₀ (Nat.succ_le_of_lt hi) l : Matrix n n ℂ) ∈
      unitary (Matrix n n ℂ) := by
  have e (x : ι → ZMod (towerSize L N (i + 1))) :
      towerIndex L N (i + 1) i x = torusBlockIndex L (towerSize L N i) x := by
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
  exact coe_referenceAverage_mem_unitary hN hd hn hL (Nat.succ_le_of_lt hi) hU
    (norm_plaquetteHolonomy_sub_one_le_of_pillarBox hN hα hαa hϖ (i + 1) (Nat.lt_succ_self i)
      (Nat.succ_le_of_lt hi) l ((e _).trans h1) ((e _).trans h2))

/-- **The end point factors are unitary at real `B`** at a special unitary reference (YM3
L28083–28093: "The background recursion […] has real fields and unitary endpoint factors"; three
directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the pillar proviso at `0 ≤ α ≤ a_plain`,
`8 α < c_♯`, for `sup|B| < r_st` and `B(c)` self-adjoint at every row, `θ_z(B)` is unitary
(`coe_straighteningVertex_mem_unitary_of_gaugeTransform`, with the local gauge
`exists_referenceAverage_eq_gaugeTransform_expField` and the unitarity of the reference averages
on the block, `coe_referenceAverage_mem_unitary_of_pillar`). -/
theorem coe_endpointTwist_mem_unitary_of_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hαa : α ≤ plainAverageCurvatureRadius (Fintype.card ι) L)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L)
    (hBr : ∀ c, star (B c : Matrix n n ℂ) = (B c : Matrix n n ℂ)) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i))
    (hϖ : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - i)) z)
        (blockBoxLow (L ^ (K - i)) z + fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - i)) z) (blockBoxLow (L ^ (K - i)) z +
          fun _ ↦ ((L ^ (K - i) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - i))) :
    (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) := by
  obtain ⟨g, b, hb, hW⟩ := exists_referenceAverage_eq_gaugeTransform_expField hN hd hn hL hi hU
    hα hαc hϖ
  have hb' := hb.trans (div_lt_self (straighteningRadius_pos _ L) (by norm_num))
  unfold endpointTwist
  refine coe_straighteningVertex_mem_unitary_of_gaugeTransform L g hb'
    ((norm_twistRows_le L N K Ω B hi z).trans_lt hB) hW
    (fun l h1 h2 ↦ coe_referenceAverage_mem_unitary_of_pillar hN hd hn hL hi hU hα hαa hϖ l h1 h2)
    (fun l _ _ ↦ ?_)
  unfold twistRows
  split_ifs
  · exact hBr _
  · simp

/-- **`B♮` is real at real `B`** at a special unitary reference (YM3 L30113–30128: "On a ball
`sup|B| < r_tw` […] this is holomorphic, real at real `B`"; "This also proves reality"; three
directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): under the hypotheses of
`norm_inverseDatumTwist_le_two_of_specialUnitary` and `α ≤ a_plain`, if `B(c)` is self-adjoint at
every row, so is `B♮(c)`: at an outward row `B♮(c) = i⁻¹ log X` (`inverseDatumTwist_apply_of_final`,
`inverseDatumTwist_apply_of_initial`) with `X` unitary (`θ_z(B)`:
`coe_endpointTwist_mem_unitary_of_specialUnitary`; `V₀(c)`: `coe_referenceAverage_mem_unitary`),
within `1/7` of `1` and `‖log X‖ ≤ 1/4`, so `i⁻¹ log X` is self-adjoint
(`star_neg_I_smul_seriesLog_of_mem_unitary`). -/
theorem star_inverseDatumTwist_of_specialUnitary (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K))
    {U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ}
    {Us : LatticeLink (BareSite ι L N K) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : ∀ l, U₀ l = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (Us l)))
    (hϖV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
        (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow (L ^ (K - c.1)) c.2.1.site)
          (blockBoxHigh (L ^ (K - c.1)) c.2.1.site c.2.1.dir (L ^ (K - c.1))) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          plainAverageCurvatureRadius (Fintype.card ι) L / (L : ℝ) ^ (2 * (K - c.1)))
    {α : ℝ} (hα : 0 ≤ α) (hαc : 8 * α < flatSharpRadius (Fintype.card ι) L)
    (hαa : α ≤ plainAverageCurvatureRadius (Fintype.card ι) L)
    (hϖg : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow (L ^ (K - c.1)) z)
        (blockBoxLow (L ^ (K - c.1)) z + fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (blockBoxLow (L ^ (K - c.1)) z) (blockBoxLow (L ^ (K - c.1)) z +
          fun _ ↦ ((L ^ (K - c.1) : ℕ) : ℤ) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (Us l))
          ⟨ZMod.torusCast (towerSize L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ α / (L : ℝ) ^ (2 * (K - c.1)))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1)
    (hBr : ∀ c, star (B c : Matrix n n ℂ) = (B c : Matrix n n ℂ))
    (c : RowIndex (reducedRows L N K Ω)) :
    star (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ) =
      (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr.le
  have hκr : straighteningKappa (Fintype.card ι) L * straighteningRadius (Fintype.card ι) L = 1 :=
    inv_mul_cancel₀ hr.ne'
  have hlt : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hκ
    nlinarith [norm_nonneg B]
  have hE := endpointTwist_specialUnitary hN hd hn hL Ω hU hα hαc hϖg B hlt
  have hBc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
  have hκB := mul_nonneg hκ (norm_nonneg B)
  have hl2 := Real.log_two_gt_d9
  by_cases hi : (c.1 : ℕ) < K
  swap
  · unfold inverseDatumTwist
    rw [dite_eq_right hi]
    exact hBr c
  by_cases h1 : c.2.1.site + Pi.single c.2.1.dir 1 ∈ levelSites L N K Ω c.1
  · by_cases h2 : c.2.1.site ∈ levelSites L N K Ω c.1
    · rw [inverseDatumTwist_apply_of_isInteriorRow L N K Ω U₀ B c ⟨h2, h1⟩]
      exact hBr c
    obtain ⟨ζ, hθ, hζB⟩ := (hE c hi _ (Or.inl rfl) h2).1
    have hθu := coe_endpointTwist_mem_unitary_of_specialUnitary hN hd hn hL Ω hU hα hαc hαa B hlt
      hBr hi _ (hϖg c hi _ (Or.inl rfl) h2)
    have hs : ‖-(Complex.I • ζ)‖ + ‖Complex.I • (B c : Matrix n n ℂ)‖ ≤ 1 / 8 := by
      rw [norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      linarith
    have hk := norm_seriesLog_exp_mul_exp_le hs
    have e : (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
        expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          exp (-(Complex.I • ζ)) * exp (Complex.I • (B c : Matrix n n ℂ)) := by
      rw [hθ, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    have hX1 : ‖(((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
        expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 := by
      rw [e]
      exact hk.1.trans_lt (by norm_num)
    have hX2 : ‖seriesLog ℂ (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
        expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ <
          Real.log 2 := by
      rw [e]
      exact lt_of_le_of_lt hk.2.2 (by linarith)
    have h := inverseDatumTwist_apply_of_initial L N K hn Ω U₀ B c hi h1 h2
      (hE c hi _ (Or.inl rfl) h2).2 hX1
    rw [h.1]
    refine star_neg_I_smul_seriesLog_of_mem_unitary ?_ hX1 hX2
    rw [Units.val_mul, coe_inv_eq_star_of_mem_unitary hθu]
    exact mul_mem (Unitary.star_mem hθu) (coe_expUnit_I_smul_mem_unitary (hBr c))
  obtain ⟨ζ, hθ, hζB⟩ := (hE c hi _ (Or.inr rfl) h1).1
  have hθu := coe_endpointTwist_mem_unitary_of_specialUnitary hN hd hn hL Ω hU hα hαc hαa B hlt
    hBr hi _ (hϖg c hi _ (Or.inr rfl) h1)
  have hVu := coe_referenceAverage_mem_unitary hN hd hn hL (Nat.le_of_lt_succ c.1.2) hU
    (c := c.2.1) (hϖV c hi h1)
  have hk := norm_seriesLog_expUnit_mul_conj_le (Y := (B c : Matrix n n ℂ)) (ζ := ζ) hVu
    (by linarith)
  rw [← hθ] at hk
  have h := inverseDatumTwist_apply_of_final L N K hn Ω U₀ B c hi h1
    (hE c hi _ (Or.inr rfl) h1).2 hk.1
  rw [h.1]
  refine star_neg_I_smul_seriesLog_of_mem_unitary ?_ hk.1 (lt_of_le_of_lt hk.2 (by linarith))
  rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_inv_eq_star_of_mem_unitary hVu]
  exact mul_mem (mul_mem (mul_mem (coe_expUnit_I_smul_mem_unitary (hBr c)) hVu) hθu)
    (Unitary.star_mem hVu)

omit [DecidableEq n] [Nonempty n] in
/-- **Witness of the reality hypotheses** of `star_inverseDatumTwist_of_specialUnitary` beyond
those of `inverseDatumTwist_specialUnitary_hypotheses_one`: `α = 0 ≤ a_plain`, and the row field
`B = 0` is self-adjoint. -/
theorem inverseDatumTwist_reality_hypotheses_zero {K : ℕ} (Ω : ℕ → Finset (BareSite ι L N K)) :
    (0 : ℝ) ≤ plainAverageCurvatureRadius (Fintype.card ι) L ∧
    ∀ c : RowIndex (reducedRows L N K Ω),
      star (((0 : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) c : Matrix n n ℂ)) =
        ((0 : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) c : Matrix n n ℂ) :=
  ⟨(plainAverageCurvatureRadius_pos _ L).le, fun _ ↦ by simp⟩

end ReferenceGauge

end LatticeGauge.LargeField
