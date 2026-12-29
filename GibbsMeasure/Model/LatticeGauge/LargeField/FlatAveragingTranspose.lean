/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingShift

/-!
# The transposes of the averaging maps on the constant frame

YM3/YM3_main.tex @5d883a6, proof of Proposition I-87-84, eq:actual-average-transpose
(L26861–26872): "For transposes the pairing is essential:
`(Qᵀ X)(b) = ξ^{-3} ∑_{c : b ∈ 𝖯_c} ξ_c^{-1} K_0(c, b)ᵀ X(c)`. There are at most `18` terms, and the
transpose of a matrix kernel has norm at most twice its norm, by the pairing estimate used in
eq:small-system-pairing-bounds."

* `norm_single_eq_l2`, `norm_le_sum_norm_entries`, `norm_trace_mul_le_card`,
  `trace_toTraceless_single_mul`, `norm_toTraceless_single_le`: the half-trace pairing on
  `𝔰𝔩(n, ℂ)` with the `L²` operator norm; the traceless test matrices `(E_{ji})_0` read the entries;
* `norm_pairingTranspose_apply_le`: the transpose for the weighted half-trace pairings is bounded
  through the responses to `δ_a v`: if `‖(T δ_a v)(c)‖ ≤ κ(c) ‖v‖`, then
  `‖(Tᵀ g)(a)‖ ≤ 2n³ |w_α(a)|⁻¹ ∑_c |w_β(c)| κ(c) ‖g(c)‖` (the source's `|Tᵀ| ≤ 2|T|` is at
  `SU(2)` in Pauli coordinates; for `#n ≤ 3` the elementary constant `2n³` is used).
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Pairing

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A matrix unit has the `L²` operator norm of its entry**: `‖c E_{ij}‖ = ‖c‖`. -/
theorem norm_single_eq_l2 (i j : n) (c : ℂ) : ‖(Matrix.single i j c : Matrix n n ℂ)‖ = ‖c‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single i j c)
  rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, ← Matrix.diagonal_single,
    Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_mul, norm_star] at h
  exact ((mul_self_inj (norm_nonneg _) (norm_nonneg c)).1 h.symm)

/-- **The `L²` operator norm is at most the sum of the entries**. -/
theorem norm_le_sum_norm_entries (Z : Matrix n n ℂ) : ‖Z‖ ≤ ∑ i, ∑ j, ‖Z i j‖ := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_)
  exact Finset.sum_le_sum fun j _ ↦ (norm_single_eq_l2 i j (Z i j)).le

/-- `|tr (A B)| ≤ n ‖A‖ ‖B‖` for the `L²` operator norm. -/
theorem norm_trace_mul_le_card (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ Fintype.card n * (‖A‖ * ‖B‖) := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(A * B).diag i‖ ≤ ∑ _i : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun i _ ↦
        (Matrix.norm_apply_le_l2_opNorm (A * B) i i).trans (Matrix.l2_opNorm_mul A B)
    _ = Fintype.card n * (‖A‖ * ‖B‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The traceless test matrices read the entries**: for traceless `Z`,
`tr ((E_{ji})_0 Z) = Z i j`. -/
theorem trace_toTraceless_single_mul (i j : n) (Z : tracelessSubmodule n) :
    ((toTraceless n (Matrix.single j i 1) : Matrix n n ℂ) * Z).trace =
      (Z : Matrix n n ℂ) i j := by
  have hZ : (Z : Matrix n n ℂ).trace = 0 := by
    have h := Z.2
    simpa [tracelessSubmodule, LinearMap.mem_ker] using h
  rw [coe_toTraceless, Matrix.tracelessPartCLM_apply, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hZ, smul_zero, sub_zero,
    Matrix.trace_single_mul, one_smul]

/-- `‖(E_{ji})_0‖ ≤ 2`. -/
theorem norm_toTraceless_single_le (i j : n) :
    ‖toTraceless n (Matrix.single j i (1 : ℂ))‖ ≤ 2 := by
  change ‖((toTraceless n (Matrix.single j i (1 : ℂ)) : tracelessSubmodule n) :
    Matrix n n ℂ)‖ ≤ 2
  rw [coe_toTraceless, Matrix.tracelessPartCLM_apply]
  refine (norm_sub_le _ _).trans ?_
  have ht : ‖(Matrix.single j i (1 : ℂ)).trace‖ ≤ 1 := by
    by_cases h : j = i
    · subst h
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne j i (1 : ℂ) h]
  have hn : (1 : ℝ) ≤ ‖((Fintype.card n : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hd : ‖(Matrix.single j i (1 : ℂ)).trace / (Fintype.card n : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (ht.trans hn) (norm_nonneg _)
  rw [norm_single_eq_l2, norm_one, norm_smul]
  have h1 := Matrix.l2_opNorm_one_le (𝕜 := ℂ) (n := n)
  nlinarith [norm_nonneg ((Matrix.single j i (1 : ℂ)).trace / (Fintype.card n : ℂ)),
    norm_nonneg (1 : Matrix n n ℂ)]

/-- **The transpose for the weighted half-trace pairings, through the responses to `δ_a v`**
(YM3 eq:small-system-pairing-bounds and eq:actual-average-transpose, L19438–19451,
L26861–26870): if `‖(T δ_a v)(c)‖ ≤ κ(c) ‖v‖` for all `v`, then
`‖(Tᵀ g)(a)‖ ≤ 2n³ |w_α(a)|⁻¹ ∑_c |w_β(c)| κ(c) ‖g(c)‖`. -/
theorem norm_pairingTranspose_apply_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {wα : α → ℝ} (hα : ∀ a, wα a ≠ 0) (wβ : β → ℝ)
    (T : (α → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)
    (g : β → tracelessSubmodule n) (a : α) {κ : β → ℝ} (hκ0 : ∀ c, 0 ≤ κ c)
    (hκ : ∀ v c, ‖T (Pi.single a v) c‖ ≤ κ c * ‖v‖) :
    ‖pairingTranspose wα wβ T g a‖ ≤
      2 * (Fintype.card n : ℝ) ^ 3 / |wα a| * ∑ c, |wβ c| * κ c * ‖g c‖ := by
  set S := ∑ c, |wβ c| * κ c * ‖g c‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ ↦ by have := hκ0 c; positivity
  have hw : 0 < |wα a| := abs_pos.2 (hα a)
  have hn0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have htest : ∀ v : tracelessSubmodule n,
      (wα a : ℂ) * ((1 / 2 : ℂ) *
        ((v : Matrix n n ℂ) * (pairingTranspose wα wβ T g a : Matrix n n ℂ)).trace) =
      ∑ c, (wβ c : ℂ) * ((1 / 2 : ℂ) *
        ((T (Pi.single a v) c : Matrix n n ℂ) * (g c : Matrix n n ℂ)).trace) := by
    intro v
    have e := weightedPairing_pairingTranspose hα wβ T (Pi.single a v) g
    rw [weightedPairing_apply, weightedPairing_apply, Finset.sum_eq_single a] at e
    · simpa only [Pi.single_eq_same] using e
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have hentry : ∀ i j : n, ‖(pairingTranspose wα wβ T g a : Matrix n n ℂ) i j‖ ≤
      2 / |wα a| * (Fintype.card n * S) := by
    intro i j
    have hv := norm_toTraceless_single_le (n := n) i j
    rw [← trace_toTraceless_single_mul i j (pairingTranspose wα wβ T g a)]
    have hR : ‖∑ c, (wβ c : ℂ) * ((1 / 2 : ℂ) *
        ((T (Pi.single a (toTraceless n (Matrix.single j i 1))) c : Matrix n n ℂ) *
          (g c : Matrix n n ℂ)).trace)‖ ≤ Fintype.card n * S := by
      refine (norm_sum_le _ _).trans ?_
      rw [hS, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have t := norm_trace_mul_le_card
        (T (Pi.single a (toTraceless n (Matrix.single j i 1))) c : Matrix n n ℂ) (g c)
      have t2 : ‖(T (Pi.single a (toTraceless n (Matrix.single j i 1))) c : Matrix n n ℂ)‖ ≤
          κ c * 2 := (hκ _ c).trans (mul_le_mul_of_nonneg_left hv (hκ0 c))
      have hg := norm_nonneg (g c : Matrix n n ℂ)
      have hκc := hκ0 c
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12]
      have habs := abs_nonneg (wβ c)
      calc |wβ c| * (1 / 2 * ‖((T (Pi.single a (toTraceless n (Matrix.single j i 1))) c :
            Matrix n n ℂ) * (g c : Matrix n n ℂ)).trace‖)
          ≤ |wβ c| * (1 / 2 * (Fintype.card n * (κ c * 2 * ‖(g c : Matrix n n ℂ)‖))) := by
            gcongr
            exact t.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right t2 hg) hn0)
        _ = Fintype.card n * (|wβ c| * κ c * ‖g c‖) := by
            change _ = Fintype.card n * (|wβ c| * κ c * ‖(g c : Matrix n n ℂ)‖)
            ring
    have hL := congrArg norm (htest (toTraceless n (Matrix.single j i 1)))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hL
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12] at hL
    have key : |wα a| * (1 / 2 * ‖((toTraceless n (Matrix.single j i 1) : Matrix n n ℂ) *
        (pairingTranspose wα wβ T g a : Matrix n n ℂ)).trace‖) ≤ Fintype.card n * S :=
      hL.le.trans hR
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    nlinarith [norm_nonneg ((toTraceless n (Matrix.single j i 1) : Matrix n n ℂ) *
        (pairingTranspose wα wβ T g a : Matrix n n ℂ)).trace]
  change ‖(pairingTranspose wα wβ T g a : Matrix n n ℂ)‖ ≤ _
  refine (norm_le_sum_norm_entries _).trans ?_
  calc ∑ i, ∑ j, ‖(pairingTranspose wα wβ T g a : Matrix n n ℂ) i j‖
      ≤ ∑ _i : n, ∑ _j : n, 2 / |wα a| * (Fintype.card n * S) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = 2 * (Fintype.card n : ℝ) ^ 3 / |wα a| * S := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end Pairing

/-- **A kernel bound on the support of the input**: if `q` vanishes off `s` and `‖q z‖ ≤ B` on
`s`, then `‖(T q)(x)‖ ≤ (∑_{z ∈ s} ‖K(x, z)‖) B`. -/
theorem norm_apply_le_sum_support_measuredKernelOfCLM_mul {I J V : Type*} [Finite J]
    [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℝ V] (T : (J → V) →L[ℝ] (I → V))
    (q : J → V) (x : I) (s : Finset J) {B : ℝ} (hq0 : ∀ z ∉ s, q z = 0)
    (hq : ∀ z ∈ s, ‖q z‖ ≤ B) :
    ‖T q x‖ ≤ (∑ z ∈ s, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z‖) * B := by
  have := Fintype.ofFinite J
  rw [← Matrix.measuredApply_measuredKernelOfCLM (fun _ ↦ one_ne_zero) T q,
    Matrix.measuredApply_apply_eq_sum_apply, ← Finset.sum_subset (Finset.subset_univ s)
      fun z _ hz ↦ by rw [hq0 z hz, map_zero, smul_zero], Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz ↦ ?_)
  rw [one_smul]
  exact ((Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z).le_opNorm (q z)).trans
    (mul_le_mul_of_nonneg_left (hq z hz) (norm_nonneg _))

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Rows

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The block indices of the transported sites**: on the bare torus read at
`towerSize L N (m + (K - m))`, the block index of level `m` is that of the cast site. -/
theorem towerIndex_castSite_eq {m : ℕ} (hm : m ≤ K) (x : ι → ZMod (towerSize L N (m + (K - m)))) :
    towerIndex L N (m + (K - m)) m x = towerIndex L N K m (castSite ι _ (towerSize L N K) x) := by
  funext μ
  have hlt : (x μ).val < towerSize L N K :=
    (ZMod.val_lt (x μ)).trans_eq (towerSize_eq_add_sub L N K hm).symm
  simp only [towerIndex, castSite]
  rw [ZMod.val_cast_eq_val_of_lt hlt, Nat.add_sub_cancel_left]

variable (Ω : ℕ → Finset (BareSite ι L N K)) [Nonempty n]

/-- **The response of a gauged flat row to one bond** (reduction of YM3 I-87-84, the first line of
I-87-77, to eq:regular-piece-potential; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`):
`‖(Q δ_b v)(c)‖ ≤ 2 η^d ξ_c ‖v‖`, and `(Q δ_b v)(c) = 0` unless the block of `b₋` at the level of
`c` is an end point of `c` (`b` has an end point in the double block, `𝖯_c`). -/
theorem norm_fderiv_rowConstraint_single_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) (c : RowIndex (reducedRows L N K Ω))
    (u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ))
    {A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1))))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hloc : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u)
        (fun l ↦ U (castLink _ (towerSize L N K) l)) l =
      expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (v : tracelessSubmodule n) :
    ‖fderiv ℂ (fun A ↦ rowConstraint L N K Ω U A c) 0 (Pi.single b v)‖ ≤
      (if towerIndex L N K c.1 b.1.site = c.2.1.site ∨
          towerIndex L N K c.1 b.1.site = c.2.1.site + Pi.single c.2.1.dir 1 then
        2 * (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι * levelSpacing L c.1 else 0) * ‖v‖ := by
  classical
  have hξ := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (c.1 : ℕ)).le
  have hη : 0 ≤ (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι := by positivity
  have hKc : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  rw [(hasFDerivAt_rowConstraint_apply_flat Ω hn hL U c u hA' hloc).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.proj_apply]
  rw [norm_tracelessConj_unitary]
  set s := univ.filter fun z : LatticeLink (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) ι ↦
    castLink _ (towerSize L N K) z = b.1 with hs
  have hq0 : ∀ z ∉ s, rowFlatInput Ω c u (Pi.single b v) z = 0 := by
    intro z hz
    have hne : castLink _ (towerSize L N K) z ≠ b.1 := fun h ↦ hz (mem_filter.2 ⟨mem_univ _, h⟩)
    rw [rowFlatInput_apply]
    simp only [innerExtend, LinearMap.pi_apply]
    split_ifs with h
    · have hb : (⟨castLink _ (towerSize L N K) z, h⟩ : ↥(innerBonds (Pi.single · 1) (Ω 0))) ≠ b :=
        fun e ↦ hne (congrArg Subtype.val e)
      simp [Pi.single_eq_of_ne hb]
    · simp
  have hq : ∀ z ∈ s, ‖rowFlatInput Ω c u (Pi.single b v) z‖ ≤ levelSpacing L c.1 * ‖v‖ := by
    intro z _
    rw [rowFlatInput_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hξ,
      norm_tracelessConj_unitary]
    refine mul_le_mul_of_nonneg_left ((norm_innerExtend_apply_le Ω _ _).trans ?_) hξ
    rw [Pi.norm_single]
  have h1 := norm_apply_le_sum_support_measuredKernelOfCLM_mul
    ((((L : ℝ) ^ (K - c.1))⁻¹ • straightenedLinearization L N c.1 (K - c.1)
      (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ)
    (rowFlatInput Ω c u (Pi.single b v)) c.2.1 s hq0 hq
  refine h1.trans ?_
  have hs1 : s.card ≤ 1 := by
    refine Finset.card_le_one.2 fun z hz z' hz' ↦ ?_
    have e1 := castLink_castLink (ι := ι) (towerSize_eq_add_sub L N K hKc).symm z
    have e2 := castLink_castLink (ι := ι) (towerSize_eq_add_sub L N K hKc).symm z'
    rw [(mem_filter.1 hz).2] at e1
    rw [(mem_filter.1 hz').2] at e2
    exact e1.symm.trans e2
  have hk := (flatComplexAveraging_linearKernels L hn hd hL N c.1 (K - c.1) hA').2 c.2.1
  split_ifs with hP
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hξ (norm_nonneg v))
    calc ∑ z ∈ s, ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
          ((((L : ℝ) ^ (K - c.1))⁻¹ • straightenedLinearization L N c.1 (K - c.1)
            (expField fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ))).restrictScalars
              ℝ) c.2.1 z‖
        ≤ ∑ _z ∈ s, 2 * (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι :=
          Finset.sum_le_sum fun z _ ↦ (hk z).trans (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hη)
      _ ≤ 2 * (((L : ℝ) ^ (K - c.1))⁻¹) ^ Fintype.card ι := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (s.card : ℝ) ≤ 1 := by exact_mod_cast hs1
          nlinarith
  · rw [zero_mul]
    refine le_of_eq (mul_eq_zero_of_left (Finset.sum_eq_zero fun z hz ↦ ?_) _)
    rw [norm_eq_zero]
    refine flatComplexAveraging_linearKernel_eq_zero L hn hL N c.1 (K - c.1) hA' fun hz' ↦ hP ?_
    have hzb := (mem_filter.1 hz).2
    have h1' := (mem_determiningLinks.1 hz').1
    have he : towerIndex L N (c.1 + (K - c.1)) c.1 z.site = towerIndex L N K c.1 b.1.site := by
      rw [towerIndex_castSite_eq hKc, ← hzb]
      rfl
    rwa [he] at h1'

end Rows

section Frame

variable {L N k : ℕ} [NeZero L] [NeZero N]

open Classical in
/-- **At most `2d` rows of the constant frame meet a bare site's block** (YM3 L26787–26790: "At
each fixed level a bare bond belongs to at most six double blocks"): the rows `c` with an end
point at the level-`0` block `B` of a bare site number at most `2d`. -/
theorem card_rows_constantFrame_le (x : BareSite ι L N k) :
    (univ.filter fun c : RowIndex (reducedRows L N k (constantFrame ι L N k)) ↦
      towerIndex L N k c.1 x = c.2.1.site ∨
        towerIndex L N k c.1 x = c.2.1.site + Pi.single c.2.1.dir 1).card ≤
      2 * Fintype.card ι := by
  have hinj : Set.InjOn (fun c : RowIndex (reducedRows L N k (constantFrame ι L N k)) ↦
      (c.2.1.dir, decide (towerIndex L N k c.1 x = c.2.1.site)))
      ↑(univ.filter fun c : RowIndex (reducedRows L N k (constantFrame ι L N k)) ↦
        towerIndex L N k c.1 x = c.2.1.site ∨
          towerIndex L N k c.1 x = c.2.1.site + Pi.single c.2.1.dir 1) := by
    rintro ⟨i, l, hl⟩ hc ⟨i', l', hl'⟩ hc' he
    have hi : i = i' := Fin.ext ((reducedRows_constantFrame_level ⟨i, l, hl⟩).trans
      (reducedRows_constantFrame_level ⟨i', l', hl'⟩).symm)
    subst hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hc hc'
    simp only [Prod.mk.injEq] at he
    obtain ⟨hdir, hdec⟩ := he
    have hsite : l.site = l'.site := by
      by_cases h : towerIndex L N k i x = l.site
      · have := hdec
        simp only [h, decide_true] at this
        exact of_decide_eq_true this.symm
      · have h' : ¬ towerIndex L N k i x = l'.site := by
          have := hdec
          simp only [h, decide_false] at this
          exact of_decide_eq_false this.symm
        have e1 := hc.resolve_left h
        have e2 := hc'.resolve_left h'
        rw [hdir] at e1
        exact add_right_cancel (e1.symm.trans e2)
    have hll : l = l' := by
      cases l
      cases l'
      simp only at hdir hsite
      subst hdir hsite
      rfl
    subst hll
    rfl
  have h := Finset.card_le_card_of_injOn _ (fun c _ ↦ Finset.mem_univ
    (c.2.1.dir, decide (towerIndex L N k c.1 x = c.2.1.site))) hinj
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm] at h
  exact h

variable (𝔐 t w : ℕ) [NeZero (cubeCount (towerSize L N k) w L k)]
  (Yp : Set (ι → ZMod (cubeCount (towerSize L N k) w L k))) (P : Pair ι n (BareSite ι L N k))

variable [Nonempty n]

/-- **The transpose of the linear average on the constant frame** (reduction of YM3 I-87-84 (i),
`|Qᵀ X|_y^♯ ≤ c_♭ max |X|_z`, eq:actual-average-transpose, L26861–26872, to the gauge datum
eq:regular-piece-potential at every row over `Y²(𝖸)`; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`):
`sup|QᵀX|^♯ ≤ 8 d n³ ‖X‖` (at most `2d` rows over a bond, entries `≤ 2 ξ^d`, the pairing
constant `2n³`). -/
theorem constantFrame_mean_transpose_le (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hL : 2 ≤ L)
    (hgauge : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      IsRowOver (constantFrame ι L N k) (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c →
      ∃ u : (ι → ZMod (towerSize L N (c.1 + (k - c.1)))) → unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) L ∧
        ∀ l ∈ determiningLinks L N c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ P.1 (castLink _ (towerSize L N k) l)) l =
          expField (fun l ↦ ((((L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (X : RowIndex (reducedRows L N k (constantFrame ι L N k)) → tracelessSubmodule n) :
    (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).sharpNorm
        (pairingTranspose (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondWeight
          (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight
          (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).mean X) ≤
      8 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 * ‖X‖ := by
  classical
  choose u A' hA' hloc using hgauge
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set ξd := levelSpacing L k ^ Fintype.card ι with hξd
  have hξd0 : 0 < ξd := pow_pos (levelSpacing_pos (NeZero.pos L) k) _
  have hK0 : 0 ≤ 8 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 * ‖X‖ := by positivity
  have hrow : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      levelSpacing L c.1 = 1 ∧ (((L : ℝ) ^ (k - c.1))⁻¹) ^ Fintype.card ι = ξd := fun c ↦ by
    rw [reducedRows_constantFrame_level c, levelSpacing_zero, Nat.sub_zero]
    exact ⟨rfl, rfl⟩
  refine ResponseMaps.supNorm_le_of_forall _ hK0 fun b ↦ ?_
  have htop : (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).topSpacing
      ((localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondTop b) = 1 := by
    change levelSpacing L (bondPosition (constantFrame ι L N k) b).1 = 1
    rw [bondPosition_constantFrame_level, levelSpacing_zero]
  change (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).topSpacing
      ((localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).bondTop b) ^ 3 * _ ≤ _
  rw [htop, one_pow, one_mul]
  set Pb := fun c : RowIndex (reducedRows L N k (constantFrame ι L N k)) ↦
    towerIndex L N k c.1 b.1.site = c.2.1.site ∨
      towerIndex L N k c.1 b.1.site = c.2.1.site + Pi.single c.2.1.dir 1 with hPb
  have hκ : ∀ v c, ‖(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).mean
      (Pi.single b v) c‖ ≤ (if Pb c then 2 * ξd else 0) * ‖v‖ := by
    intro v c
    rw [localResponseMaps_mean_apply (constantFrame ι L N k) 𝔐 t w Yp P]
    by_cases hχ : IsRowOver (constantFrame ι L N k)
      (responseTops 𝔐 (constantFrame ι L N k) t w Yp 2) c
    · have h := norm_fderiv_rowConstraint_single_le (constantFrame ι L N k) hn hd hL P.1 c
        (u c hχ) (hA' c hχ) (hloc c hχ) b v
      rw [(hrow c).1, (hrow c).2, mul_one] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true hχ), one_smul]
      exact h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hχ), zero_smul, norm_zero]
      exact mul_nonneg (by split_ifs <;> positivity) (norm_nonneg v)
  have hT := norm_pairingTranspose_apply_le
    (fun b ↦ (pow_pos (levelSpacing_pos (NeZero.pos L) k) (Fintype.card ι)).ne')
    (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight
    (localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).mean X b
    (κ := fun c ↦ if Pb c then 2 * ξd else 0) (fun c ↦ by split_ifs <;> positivity) hκ
  refine hT.trans ?_
  have hw : ∀ c : RowIndex (reducedRows L N k (constantFrame ι L N k)),
      |(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight c| = 1 := fun c ↦ by
    change |(levelSpacing L c.1)⁻¹| = 1
    rw [(hrow c).1, inv_one, abs_one]
  have hsum : ∑ c, |(localResponseMaps 𝔐 (constantFrame ι L N k) t w Yp P).rowWeight c| *
      (if Pb c then 2 * ξd else 0) * ‖X c‖ ≤ 2 * ξd * (2 * Fintype.card ι) * ‖X‖ := by
    calc _ ≤ ∑ c, (if Pb c then 2 * ξd * ‖X‖ else 0) := Finset.sum_le_sum fun c _ ↦ by
          rw [hw, one_mul]
          split_ifs
          · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X c) (by positivity)
          · rw [zero_mul]
      _ = 2 * ξd * ‖X‖ * (univ.filter Pb).card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * ξd * ‖X‖ * (2 * Fintype.card ι) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast card_rows_constantFrame_le b.1.site
      _ = 2 * ξd * (2 * Fintype.card ι) * ‖X‖ := by ring
  have hbw : |levelSpacing L k ^ Fintype.card ι| = ξd := abs_of_pos hξd0
  rw [hbw]
  calc 2 * (Fintype.card n : ℝ) ^ 3 / ξd * ∑ c, |(localResponseMaps 𝔐 (constantFrame ι L N k) t w
        Yp P).rowWeight c| * (if Pb c then 2 * ξd else 0) * ‖X c‖
      ≤ 2 * (Fintype.card n : ℝ) ^ 3 / ξd * (2 * ξd * (2 * Fintype.card ι) * ‖X‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 8 * Fintype.card ι * (Fintype.card n : ℝ) ^ 3 * ‖X‖ := by
        field_simp
        ring

end Frame

section Shift

variable [Nonempty n] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
  [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]

/-- **The premise `hQT` of `actualShiftDefined_of_unweighted` at the shift maps** (reduction of
YM3 I-87-84 (i), the transpose bound of eq:actual-average-transpose, at the constant frame of the
shift, to the gauge datum eq:regular-piece-potential at every row over `Y²(𝖸)`; `#n ≤ 3`,
`d = #ι ≤ 3`, `L ≥ 3`, the source's `L ≥ 13` sufficing): `sup|QᵀX|^♯ ≤ c_♭ ‖X‖`,
`c_♭ = 36 C_Q L³`. -/
theorem shiftResponseMaps_mean_transpose_le (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 3 ≤ D.L) (Y : Region ι D.L N K D.M k)
    (P : Triple ι n (BareSite ι D.L N K))
    (hgauge : ∀ c : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)),
      IsRowOver (constantFrame ι D.L (towerSize D.L N (K - k)) k)
        (responseTops D.𝔐 (constantFrame ι D.L (towerSize D.L N (K - k)) k) k D.M
          (stepCubes D N K k Y) 2) c →
      ∃ u : (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))) →
          unitary (Matrix n n ℂ),
      ∃ A' : Form ι n (ι → ZMod (towerSize D.L (towerSize D.L N (K - k)) (c.1 + (k - c.1)))),
        ‖A'‖ < flatAveragingRadius (Fintype.card ι) D.L ∧
        ∀ l ∈ determiningLinks D.L (towerSize D.L N (K - k)) c.1 (k - c.1) c.2.1,
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) (fun l ↦ (shiftPair D N K k Y P).1
              (castLink _ (towerSize D.L (towerSize D.L N (K - k)) k) l)) l =
          expField (fun l ↦ ((((D.L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l)
    (X : RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
      (constantFrame ι D.L (towerSize D.L N (K - k)) k)) → tracelessSubmodule n) :
    (shiftResponseMaps D N K k Y P).sharpNorm
        (pairingTranspose (shiftResponseMaps D N K k Y P).bondWeight
          (shiftResponseMaps D N K k Y P).rowWeight (shiftResponseMaps D N K k Y P).mean X) ≤
      D.responseAverageBound * ‖X‖ := by
  have h := constantFrame_mean_transpose_le (L := D.L) (N := towerSize D.L N (K - k)) (k := k)
    D.𝔐 k D.M (stepCubes D N K k Y) (shiftPair D N K k Y P) hn hd (by omega) hgauge X
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
  have hQ1 := D.one_le_responseKernelBound
  have hL3 : (27 : ℝ) ≤ (D.L : ℝ) ^ 3 := by
    have h3 : (3 : ℝ) ≤ D.L := by exact_mod_cast hL
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h3 3
    norm_num at this
    exact this
  have hd3 : (Fintype.card ι : ℝ) ≤ 3 := by exact_mod_cast hd
  have hn3 : (Fintype.card n : ℝ) ^ 3 ≤ 27 := by
    have : (Fintype.card n : ℝ) ≤ 3 := by exact_mod_cast (by omega : Fintype.card n ≤ 3)
    have h0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    nlinarith [pow_le_pow_left₀ h0 this 3]
  have hn0 : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ 3 := by positivity
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold ConstructionData.responseAverageBound
  calc 8 * (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 3 ≤ 8 * 3 * 27 := by
        have := mul_le_mul hd3 hn3 hn0 (by norm_num)
        nlinarith
    _ ≤ 36 * D.responseKernelBound * (D.L : ℝ) ^ 3 := by nlinarith

end Shift

end LatticeGauge.LargeField
