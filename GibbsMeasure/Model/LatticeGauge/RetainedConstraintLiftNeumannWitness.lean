/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftNeumann
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistLayerWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceCoarseRowsWitness
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# A background whose rows are not the flat rows, and the Neumann lift there

Said first: a DATUM, not a statement of the print. The background is a PURE GAUGE of the trivial
field (every plaquette is `1`): the rows `Q̂(U)` of the block-sum averages differ from the flat
rows `Q̂(1)` (they read the link variables), but nothing here reads the curvature; that the
Neumann matrix `H₁ (Q̂(U) H₁)⁻¹` differs from the flat matrix `H₁` is not shown (it needs
`(Q̂(U) - Q̂(1)) H₁ ≠ 0`). On the finest torus of the tower (the print's operators are on `Ω₀` with
Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417).

The geometry: the complex `2 × 2` matrices (the `L²` operator norm), every dimension `d`, `L = 2`,
every `N` with `2 ((2 d + 3) L + 1) ≤ L N` (at `d = 2` the least is `N = 15`), depth `K = 1`, every
domain the whole torus (a domain sequence for every separation), every axial order, every real
basis `b` of the Hermitian matrices. Every link `c₀` of the coarse torus is a retained row
(`mem_retainedBonds_zero_of_univ`). The background: `U = 1^u`, `u = 1` at the embedded site of
`c₀` and `u = g` elsewhere, `g = diag (e^{i t}, e^{-i t})`, `0 < t < t₀`, `t₀` chosen before `N`.

* `exists_retainedRowMatrix_ne_and_mul_neumann_eq_one_gaugeTransform`: `c₀` is retained,
  `Q̂(U) ≠ Q̂(1)` (`coe_towerBlockSumAverage_gaugeTransform_one_ne` at the field `σ₁`, which `g`
  does not fix), `Q̂(1) H₁ = 1` and `Q̂(U) (H₁ (Q̂(U) H₁)⁻¹) = 1`
  (`exists_retainedRowMatrix_mul_neumann_eq_one` with `α₀ = 0`, `β = 8 t`).
-/

@[expose] public section

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

attribute [local instance] instDecidableEqRetainedRows

/-- The complex `2 × 2` matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

/-- Said first: a DATUM at a PURE GAUGE of the trivial field (every plaquette `1`): the rows read
the link variables, not the curvature; that the Neumann matrix differs from the flat one is not
shown. On the finest torus (the print's operators are on `Ω₀` with Dirichlet conditions).

**At a pure gauge the rows are not the flat rows, and the Neumann lift is a right inverse there**
(the first clause of T. Bałaban, CMP 102 (1985), 277, (45), p. 285, in the variable `Z = η A`, at
a background with `Q̂(U) ≠ Q̂(1)`): at the complex `2 × 2` matrices, for every finite linearly
ordered set of directions and every real basis `b` of the Hermitian matrices there is `t₀ > 0` such
that for `L = 2`, every `N` with `2 ((2 d + 3) L + 1) ≤ L N`, `K = 1`, every domain the whole
torus, every axial order `o`, every link `c₀` of the coarse torus, `0 < t < t₀`,
`g = diag (e^{i t}, e^{-i t})` and the gauge `u` equal to `1` at the embedded site of `c₀` and to
`g` elsewhere, at `U = 1^u`, with `Q = Q̂(U)` and `H₁` the matrix of the flat variational operator:
`c₀` is a retained row of level `0`, `Q ≠ Q̂(1)`, `Q̂(1) H₁ = 1` and `Q (H₁ (Q H₁)⁻¹) = 1`. -/
theorem exists_retainedRowMatrix_ne_and_mul_neumann_eq_one_gaugeTransform {ι : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) :
    ∃ t₀ > 0, ∀ (N : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * 2 + 1) ≤ 2 * N →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize 2 N 1)), (∀ j, Ω j = univ) →
    ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ c₀ : LatticeLink (ι → ZMod (towerSize 2 N ((0 : Fin (1 + 1)) : ℕ))) ι,
    ∀ t : ℝ, 0 < t → t < t₀ →
    ∀ g : unitary 𝕄, (g : 𝕄) = diagonal (fun k ↦ Complex.exp (I * ((![t, -t] k : ℝ) : ℂ))) →
    ∀ u : (ι → ZMod (towerSize 2 N 1)) → unitary 𝕄,
      (∀ x, u x = if x = levelEmbedN 2 N 1 ((0 : Fin (1 + 1)) : ℕ) c₀.site then 1 else g) →
    ∀ U : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄,
      U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 →
    ∀ (Q : Matrix ((Σ j : Fin (1 + 1), retainedBonds 2 N 1 Ω j) × κ)
        (levelCoordIndex ι κ 2 N 1) ℂ)
      (H₁ : Matrix (levelCoordIndex ι κ 2 N 1)
        ((Σ j : Fin (1 + 1), retainedBonds 2 N 1 Ω j) × κ) ℂ),
      Q = retainedRowMatrix b contourFamily U (retainedBonds 2 N 1 Ω) →
      H₁ = LinearMap.toMatrix (retainedRowBasis b (retainedBonds 2 N 1 Ω))
        (levelComplexBasis b 1)
        ((ScaledSup.equiv (layerCurlScaling 𝕄 2 1 N Ω)).toLinearEquiv.toLinearMap ∘ₗ
          (towerFlatVariationalH 𝕄 2 1 N Ω o).toLinearMap) →
    c₀ ∈ retainedBonds 2 N 1 Ω 0 ∧
      Q ≠ retainedRowMatrix b contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄)
        (retainedBonds 2 N 1 Ω) ∧
      retainedRowMatrix b contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄)
        (retainedBonds 2 N 1 Ω) * H₁ = 1 ∧
      Q * (H₁ * (Q * H₁)⁻¹) = 1 := by
  obtain ⟨η', ϱ₀, r, hη', hr, Hn⟩ :=
    exists_retainedRowMatrix_mul_neumann_eq_one (ι := ι) 𝕄 2 le_rfl b
  obtain ⟨ϱ₁, Hf⟩ :=
    exists_towerFlatVariationalH_eq_retainedLift_and_retainedRowMatrix_one_mul_eq_one
      (ι := ι) 𝕄 2 le_rfl b
  have hCB : 0 ≤ stepBlockSumConst ι 𝕄 2 := stepBlockSumConst_nonneg (ι := ι) (A := 𝕄) 2
  have hκ0 : 0 ≤ 16 * stepBlockSumConst ι 𝕄 2 * Real.exp (4 * stepBlockSumConst ι 𝕄 2) * η' := by
    positivity
  refine ⟨min 1 (1 / (16 * stepBlockSumConst ι 𝕄 2 *
      Real.exp (4 * stepBlockSumConst ι 𝕄 2) * η' + 1)), lt_min one_pos (by positivity),
    fun N _ hN Ω hΩu o ho ho' c₀ t ht0 ht g hg u hu U hU Q H₁ hQ hH₁ ↦ ?_⟩
  subst hQ hH₁ hU
  set CB := stepBlockSumConst ι 𝕄 2 with hCBdef
  set κ₀ := 16 * CB * Real.exp (4 * CB) * η' with hκ₀
  have ht1 : t < 1 := ht.trans_le (min_le_left _ _)
  have htk : t < 1 / (κ₀ + 1) := ht.trans_le (min_le_right _ _)
  -- the geometry
  have hΩ : ∀ (ϱ : ℝ) (Mc : ℕ), IsDomainSequence 2 N 1 Mc ϱ Ω := fun _ _ ↦
    { antitone := fun j _ ↦ by
        rw [hΩu j]
        exact subset_univ _
      cubes := fun j _ _ y _ _ ↦ by
        rw [hΩu j]
        exact mem_univ y
      separated := fun j _ x hx ↦ by
        rw [hΩu j] at hx
        exact absurd (mem_univ x) hx }
  have hc₀ : c₀ ∈ retainedBonds 2 N 1 Ω 0 := mem_retainedBonds_zero_of_univ (hΩu 0) (hΩu 1) c₀
  -- the gauge and its unitary
  have hu1 : u (levelEmbedN 2 N 1 ((0 : Fin (1 + 1)) : ℕ) c₀.site) = 1 := by
    rw [hu]
    exact ite_eq_left rfl
  have hug : ∀ x, x ≠ levelEmbedN 2 N 1 ((0 : Fin (1 + 1)) : ℕ) c₀.site → u x = g :=
    fun x hx ↦ by
      rw [hu]
      exact ite_eq_right hx
  set w : Fin 2 → ℝ := ![t, -t] with hw
  set D : 𝕄 := diagonal fun k ↦ (w k : ℂ) with hD
  have hDsa : D ∈ selfAdjoint 𝕄 := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, hD, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun k ↦ ?_)
    simp
  set X : selfAdjoint 𝕄 := ⟨D, hDsa⟩ with hX
  have hXn : ‖X‖ ≤ 2 * t := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self D
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖D i j‖ ^ 2 = 2 * t ^ 2 := by
      simp [hD, hw, Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    have h3 : ‖X‖ = ‖D‖ := rfl
    rw [h3]
    nlinarith [norm_nonneg D, sq_nonneg t]
  have hgX : g = selfAdjoint.expUnitary X := by
    apply Subtype.ext
    rw [hg, selfAdjoint.expUnitary_coe]
    exact (exp_I_smul_diagonal_ofReal w).symm
  have hg1 : ‖(g : 𝕄) - 1‖ ≤ 2 * t := by
    rw [hgX]
    exact (Unitary.norm_expUnitary_sub_one_le X).trans hXn
  have hu2 : ∀ x, ‖((u x : unitary 𝕄) : 𝕄) - 1‖ ≤ 2 * t := fun x ↦ by
    by_cases hx : x = levelEmbedN 2 N 1 ((0 : Fin (1 + 1)) : ℕ) c₀.site
    · rw [hx, hu1]
      simp only [OneMemClass.coe_one, sub_self, norm_zero]
      positivity
    · rw [hug x hx]
      exact hg1
  have hkey : ∀ a c : unitary 𝕄, ‖((a * c⁻¹ : unitary 𝕄) : 𝕄) - 1‖ = ‖(a : 𝕄) - c‖ :=
    fun a c ↦ by
      have e : (((a * c⁻¹ : unitary 𝕄) : 𝕄) - 1) * (c : 𝕄) = (a : 𝕄) - c := by
        rw [sub_mul, one_mul, ← Submonoid.coe_mul, inv_mul_cancel_right]
      rw [← e, CStarRing.norm_mul_coe_unitary]
  -- the hypotheses of the Neumann lift at `α₀ = 0`, `β = 8 t`
  have hlink : ∀ l : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι,
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :
        unitary 𝕄) : 𝕄) - 1‖ ≤ 8 * t * (((2 : ℕ) : ℝ) ^ 1)⁻¹ := fun l ↦ by
    have hUl : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l =
        u l.site * (u (l.target (Pi.single · 1)))⁻¹ := by
      simp only [gaugeTransform_apply, Pi.one_apply, mul_one]
    rw [hUl, hkey]
    calc ‖((u l.site : unitary 𝕄) : 𝕄) - u (l.target (Pi.single · 1))‖
        ≤ ‖((u l.site : unitary 𝕄) : 𝕄) - 1‖ +
            ‖(1 : 𝕄) - u (l.target (Pi.single · 1))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * t + 2 * t := add_le_add (hu2 _) (by rw [norm_sub_rev]; exact hu2 _)
      _ = 8 * t * (((2 : ℕ) : ℝ) ^ 1)⁻¹ := by push_cast; ring
  have hplaq : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) p :
        unitary 𝕄) : 𝕄) - 1‖ ≤ 0 * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 := fun p ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) p = 1 := by
      rw [plaquetteHolonomy_gaugeTransform]
      simp [plaquetteHolonomy, squareHolonomy]
    rw [h1]
    simp
  have hTL : TowerLoopsNear 𝕄 2 N 1 r
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) :=
    towerLoopsNear_gaugeTransform u (towerLoopsNear_one hr)
  have hρ : 2 * (0 : ℝ) < stepCompareRadius ι 𝕄 2 := by
    rw [mul_zero]
    exact stepCompareRadius_pos (ι := ι) (A := 𝕄) 2
  have hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      (0 : ℝ) ≤ 1 / 3 := by
    rw [mul_zero]
    norm_num
  have hΘ : blockSumCompareConst ι 𝕄 2 0 (8 * t) = 4 * CB * t := by
    rw [blockSumCompareConst, ← hCBdef]
    push_cast
    ring
  have hδ : 2 * ((2 : ℕ) : ℝ) ^ 1 * (blockSumCompareConst ι 𝕄 2 0 (8 * t) *
      Real.exp (blockSumCompareConst ι 𝕄 2 0 (8 * t))) * η' < 1 := by
    rw [hΘ]
    have he : Real.exp (4 * CB * t) ≤ Real.exp (4 * CB) := Real.exp_le_exp.2 (by nlinarith)
    have hκt : t * (κ₀ + 1) < 1 := (lt_div_iff₀ (by positivity)).1 htk
    calc 2 * ((2 : ℕ) : ℝ) ^ 1 * (4 * CB * t * Real.exp (4 * CB * t)) * η'
        = 16 * CB * t * η' * Real.exp (4 * CB * t) := by push_cast; ring
      _ ≤ 16 * CB * t * η' * Real.exp (4 * CB) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = κ₀ * t := by rw [hκ₀]; ring
      _ < 1 := by nlinarith
  obtain ⟨hQH, -, -⟩ := Hn (max ϱ₀ ϱ₁) (le_max_left _ _) N 1 1 hN Ω (hΩ _ 1) o ho ho'
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) hTL 0 (8 * t)
    le_rfl (by positivity) hρ hκ hplaq hlink hδ
  have hFl := (Hf (max ϱ₀ ϱ₁) (le_max_right _ _) N 1 1 Ω (hΩ _ 1) o ho ho').2
  refine ⟨hc₀, ?_, hFl, hQH⟩
  -- the rows read the background
  intro heq
  have h1ne : (1 : ZMod (towerSize 2 N 1)) ≠ 0 := by
    have hN0 := NeZero.pos N
    have : Fact (1 < towerSize 2 N 1) := ⟨by rw [towerSize_eq, pow_one]; omega⟩
    exact one_ne_zero
  have hs0 : star (Matrix.pauli 0) = Matrix.pauli 0 := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.isHermitian_pauli 0).eq
  obtain ⟨Xs, hXs⟩ : ∃ Xs : selfAdjoint 𝕄, (Xs : 𝕄) = Matrix.pauli 0 :=
    ⟨⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩, rfl⟩
  have hp : (Xs : 𝕄) 0 1 = 1 := by
    rw [hXs]
    simp [Matrix.pauli]
  have hXc : ((g⁻¹ : unitary 𝕄) : 𝕄) * (Xs : 𝕄) * star ((g⁻¹ : unitary 𝕄) : 𝕄) ≠ Xs := by
    intro h
    have hG : ((g⁻¹ : unitary 𝕄) : 𝕄) = star (g : 𝕄) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    rw [hG, star_star] at h
    have hc : (Xs : 𝕄) * g = g * Xs := by
      calc (Xs : 𝕄) * g = (g * star (g : 𝕄)) * Xs * g := by
            rw [Unitary.mul_star_self_of_mem g.2, one_mul]
        _ = g * (star (g : 𝕄) * Xs * g) := by simp only [mul_assoc]
        _ = g * Xs := by rw [h]
    have h01 := congrFun (congrFun hc 0) 1
    rw [hg, mul_diagonal, diagonal_mul, hp, one_mul, mul_one] at h01
    have e0 : (Complex.exp (I * ((w 0 : ℝ) : ℂ))).im = Real.sin t := by
      change (Complex.exp (I * ((t : ℝ) : ℂ))).im = Real.sin t
      rw [mul_comm]
      exact exp_ofReal_mul_I_im t
    have e1 : (Complex.exp (I * ((w 1 : ℝ) : ℂ))).im = Real.sin (-t) := by
      change (Complex.exp (I * ((-t : ℝ) : ℂ))).im = Real.sin (-t)
      rw [mul_comm]
      exact exp_ofReal_mul_I_im (-t)
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
    have him := congrArg Complex.im h01
    rw [e0, e1, Real.sin_neg] at him
    linarith
  refine coe_towerBlockSumAverage_gaugeTransform_one_ne (ι := ι) (A := 𝕄) (L := 2) le_rfl
    (K := 1) (i := ((0 : Fin (1 + 1)) : ℕ)) Nat.zero_lt_one h1ne c₀ u g hu1 hug Xs hXc ?_
  have hent : ∀ (a : κ) (col : levelCoordIndex ι κ 2 N 1),
      LinearMap.toMatrix (levelBasis b 1) (levelBasis b ((0 : Fin (1 + 1)) : ℕ))
        (towerBlockSumAverage contourFamily
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1)
          ((0 : Fin (1 + 1)) : ℕ)) (c₀, a) col =
      LinearMap.toMatrix (levelBasis b 1) (levelBasis b ((0 : Fin (1 + 1)) : ℕ))
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄)
          ((0 : Fin (1 + 1)) : ℕ)) (c₀, a) col := fun a col ↦
    Complex.ofReal_injective (congrFun (congrFun heq ⟨⟨0, ⟨c₀, hc₀⟩⟩, a⟩) col)
  have hY : ∀ (V : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄) (a : κ),
      b.repr (towerBlockSumAverage contourFamily V ((0 : Fin (1 + 1)) : ℕ)
        (fun _ ↦ Xs : FineField ι 𝕄 2 N 1) c₀) a =
        (LinearMap.toMatrix (levelBasis b 1) (levelBasis b ((0 : Fin (1 + 1)) : ℕ))
          (towerBlockSumAverage contourFamily V ((0 : Fin (1 + 1)) : ℕ)) *ᵥ
          ⇑((levelBasis b 1).repr (fun _ ↦ Xs : FineField ι 𝕄 2 N 1))) (c₀, a) :=
    fun V a ↦ by rw [LinearMap.toMatrix_mulVec_repr, levelBasis_repr_apply]
  have hrow : ∀ a, b.repr (towerBlockSumAverage contourFamily
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1)
      ((0 : Fin (1 + 1)) : ℕ) (fun _ ↦ Xs : FineField ι 𝕄 2 N 1) c₀) a =
      b.repr (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize 2 N 1)) ι → unitary 𝕄)
        ((0 : Fin (1 + 1)) : ℕ) (fun _ ↦ Xs : FineField ι 𝕄 2 N 1) c₀) a := fun a ↦ by
    rw [hY (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) a,
      hY 1 a]
    simp only [Matrix.mulVec, dotProduct, hent a]
  exact congrArg Subtype.val (b.repr.injective (Finsupp.ext hrow))

end LatticeGauge
