/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichletSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLiftDirichletRowsWitness

/-!
# A curved joint witness of the inverse line covariance of a domain at `E = H_P - ½ Cᴴ C`

The hypotheses of `IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le` hold together at
`E = H_P - ½ Cᴴ C` (`P` the plaquettes of the domain `S`, `Ξ = 0`), on a geometry of one layer, at a
curved background of `2 × 2` matrices.

* `sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn`: the operator of `S`
  plus `(H_P - ½ Cᴴ C)↾S` holds the mass of the bonds of layer `0` up to the curl defect of `P`;
* `exists_blockNorm_le_mul_exp_neg_layerDist`: in finite dimensions the blocks decay at every rate;
* `exists_curved_one_layer_domain_datum`: the curved datum on a geometry of one layer;
* `exists_blockNorm_inv_lineCovariance_on_add_hessian_curved_witness`: the joint witness.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **In finite dimensions the blocks of a matrix decay at every rate**: for every matrix `M` on
the `1`-forms of `S` and every `t ≥ 0` there is `K₀ > 0` with `‖M_{y z}‖ ≤ K₀ e^{-t D(y, z)}` for
the cell blocks of all sites `y`, `z`, `D` the layer distance. -/
theorem exists_blockNorm_le_mul_exp_neg_layerDist {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (S : Finset (ι → ZMod n))
    (M : Matrix (BondOn S κ) (BondOn S κ) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ y z : ι → ZMod n,
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z ≤
        K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
  have hb : ∀ y z : ι → ZMod n, 0 ≤ blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z := fun y z ↦
    blockNorm_nonneg (fun X ↦ norm_nonneg X) _ _ M y z
  have hd : ∀ y z : ι → ZMod n, 0 ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z := fun y z ↦
    layerDist_nonneg (Nat.cast_nonneg L) y z
  have hB : 0 ≤ ∑ y, ∑ z, blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z :=
    sum_nonneg fun y _ ↦ sum_nonneg fun z _ ↦ hb y z
  refine ⟨(∑ y, ∑ z, blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z + 1) *
    Real.exp (t * ∑ y, ∑ z, layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z), mul_pos (by linarith) (Real.exp_pos _),
    fun y z ↦ ?_⟩
  have h1 : blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z ≤
      ∑ y, ∑ z, blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z + 1 :=
    ((single_le_sum (fun z _ ↦ hb y z) (mem_univ z)).trans
      (single_le_sum (f := fun y ↦ ∑ z, blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z)
        (fun y _ ↦ sum_nonneg fun z _ ↦ hb y z) (mem_univ y))).trans (le_add_of_nonneg_right
          zero_le_one)
  have h2 : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z ≤
      ∑ y, ∑ z, layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z :=
    (single_le_sum (fun z _ ↦ hd y z) (mem_univ z)).trans
      (single_le_sum (f := fun y ↦ ∑ z, layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)
        (fun y _ ↦ sum_nonneg fun z _ ↦ hd y z) (mem_univ y))
  have h3 : 1 ≤ Real.exp (t * ∑ y, ∑ z, layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z) *
      Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left h2 ht])
  calc blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z
      ≤ (∑ y, ∑ z, blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1) M y z + 1) * 1 := by
        rw [mul_one]; exact h1
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (by linarith)

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **The operator of a domain plus `H_P - ½ Cᴴ C` holds the mass of the bonds of layer `0`**: for
the covariant line sums of `S` as the rows, `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` on the plaquettes of `P` and
`a ≥ 0`, `a ∑_{layer 0} ‖v‖² - 8 (d - 1) L² κ₁ ∑ ℓ⁻² ‖v‖² ≤ Re ⟨v, (G_S⁻¹ + (H_P - ½ Cᴴ C)↾S) v⟩`:
the two curl halves cancel, `H_P = Δ'_P + ½ C_Pᴴ C_P` and the rows of level `0` read their
bonds. -/
theorem sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n)) (o : List ι)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ a : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2) (ha : 0 ≤ a) (v : BondOn S κ → ℂ) :
    ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 -
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω (𝒰 W) Q'
          (levelLineSumMatrix S o L k Ω (𝒰 W)) a +
        (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val) *ᵥ
        v)) := by
  have hinj : Function.Injective (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  have hD := norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus S
    (hessianCurlDefectOn b τ htr hb W P) (layerScale L k Ω)
    (norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq b τ htr hb W L k Ω P hκ₁ hL
      hΩ hsep hϱ hW) v
  rw [Matrix.star_dotProduct_submatrix_mulVec hinj] at hD
  have hC : 0 ≤ RCLike.re (star (Function.extend Subtype.val v 0) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
        covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))) *ᵥ Function.extend Subtype.val v 0)) := by
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec,
      smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      re_star_dotProduct_self]
    positivity
  have e : torusHessianMatrixOn b τᵣ P W = hessianCurlDefectOn b τ htr hb W P +
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
        covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) := (sub_add_cancel _ _).symm
  have hH : -(8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ≤
      RCLike.re (star (Function.extend Subtype.val v 0) ⬝ᵥ
        (torusHessianMatrixOn b τᵣ P W *ᵥ Function.extend Subtype.val v 0)) := by
    rw [e, add_mulVec, dotProduct_add, map_add]
    have h1 := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans hD)
    linarith
  have hQ : ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 ≤
      ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(levelLineSumMatrix S o L k Ω (𝒰 W) *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 := by
    have h := sum_filter_layer_zero_mul_norm_sq_le_re_levelLineSum_submatrix (L := L) (k := k)
      (Ω := Ω) S o (𝒰 W) ha v
    rwa [Matrix.star_dotProduct_submatrix_mulVec hinj,
      re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec] at h
  have key : ∀ X Y Z : ℝ, 0 ≤ X → ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 ≤ Y →
      -(8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ≤ Z →
      ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 -
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤ X + Y + Z :=
    fun X Y Z hX hY hZ ↦ by linarith
  rw [re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec S L k Ω (𝒰 W) Q'
    (levelLineSumMatrix S o L k Ω (𝒰 W)) a (torusHessianMatrixOn b τᵣ P W) v]
  exact key _ _ _ (sum_nonneg fun _ _ ↦ sq_nonneg _) hQ hH

/-- **The form of `H_P - ½ Cᴴ C` on the `1`-forms of a domain is bounded above** by the curl defect
of the plaquettes of `P`: `re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le`
at `Ξ = 0`. -/
theorem re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_le {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2) (S : Finset (ι → ZMod n)) (v : BondOn S κ → ℂ) :
    RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val *ᵥ v)) ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
  have h := re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le b τ htr hb W P
    hκ₁ hL hΩ hsep hϱ hW (e := 0) 0 (fun w ↦ by simp) S v
  simpa only [sub_zero, add_zero] using h

/-- **The operator of a domain plus `H_P - ½ Cᴴ C` is coercive on a geometry of one layer**: if
every site has layer `0`, the plaquettes of `P` are within `κ₁` of `1` and
`8 (d - 1) L² κ₁ ≤ a / 2`, then `∑ ℓ⁻² ‖v‖² ≤ (2 / a) Re ⟨v, (G_S⁻¹ + (H_P - ½ Cᴴ C)↾S) v⟩` for
the covariant line sums of `S`
(`sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn`, every bond of layer
`0`). -/
theorem sum_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_of_layer
    {n : ℕ} [NeZero n] {L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (o : List ι) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ a : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hlayer : ∀ x, layer 1 Ω x = 0)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L 1 Ω p.site ^ 2) (ha : 0 < a)
    (hκa : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ ≤ a / 2) (v : BondOn S κ → ℂ) :
    ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      2 / a * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L 1 Ω (𝒰 W) Q'
          (levelLineSumMatrix S o L 1 Ω (𝒰 W)) a +
        (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val) *ᵥ
        v)) := by
  have h := sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn b τ htr hb
    (k := 1) (Ω := Ω) (ϱ := 4 * L) S o W Q' P hκ₁ hL
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1))
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) le_rfl hW ha.le v
  have hf : univ.filter (fun i : BondOn S κ ↦ layer 1 Ω i.1.1.1 = 0 ∧
      layer 1 Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0) = univ :=
    filter_true_of_mem fun i _ ↦ ⟨hlayer _, hlayer _⟩
  have hs : ∀ i : BondOn S κ, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ = 1 := fun i ↦ by
    rw [layerScale, hlayer, pow_zero, one_pow, inv_one]
  rw [hf] at h
  simp only [hs, one_mul] at h ⊢
  have hsum : ∑ i : BondOn S κ, a * ‖v i‖ ^ 2 = a * ∑ i, ‖v i‖ ^ 2 := (mul_sum _ _ _).symm
  have hS0 : 0 ≤ ∑ i : BondOn S κ, ‖v i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ * ∑ i, ‖v i‖ ^ 2 ≤
      a / 2 * ∑ i, ‖v i‖ ^ 2 := mul_le_mul_of_nonneg_right hκa hS0
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **The inverse line covariance of a domain at `E = H_P - ½ Cᴴ C` on a geometry of one layer**:
if every site has layer `0`, the covariant line sums of `S` with the cell sums are in the class,
the plaquettes of `W` are within `ε` of `1` with `8 (d - 1) L² ε ≤ a / 4`, and the colour field
has the hypotheses of `IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le` with `δ₁ < 1`,
then the blocks of `Ĉ⁻¹` decay: all the hypotheses of that theorem hold together at `C = 2 / a`,
`β = 8 (d - 1) L² ε`, `ν' = 1`, `t = 2`. -/
theorem exists_blockNorm_inv_lineCovariance_on_add_torusHessianMatrixOn_of_layer [Nonempty ι]
    {n : ℕ} [NeZero n] {L : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L 1 Ω) (hlayer : ∀ x, layer 1 Ω x = 0)
    (hn : 12 * L ^ (1 + 1) + 2 ≤ n) {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {ε κ₀ a : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ ε)
    (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (𝒰 W) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ κ₀ / layerScale L 1 Ω p.site ^ 2)
    (hδ : √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) < 1) (ha : 0 < a)
    (hβa : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε ≤ a / 4)
    (hQ : IsLevelBondRowsOn S L 1 Ω o (𝒰 W) (layerCellSumMatrix o L 1 Ω (𝒰 W)) a
      (Fintype.card ι + 1) 0 1 (levelLineSumMatrix S o L 1 Ω (𝒰 W))) :
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ c₁ c₂ : LevelBond S L 1 Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond S L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
          ((levelLineSumMatrix S o L 1 Ω (𝒰 W)).submatrix id (Subtype.val : BondOn S κ → _) *
            (multiscaleOneFormOperator S L 1 Ω (𝒰 W) (layerCellSumMatrix o L 1 Ω (𝒰 W))
                (levelLineSumMatrix S o L 1 Ω (𝒰 W)) a +
              (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
                ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
                  covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix
                Subtype.val Subtype.val)⁻¹ *
            ((levelLineSumMatrix S o L 1 Ω (𝒰 W)).submatrix id
              (Subtype.val : BondOn S κ → _))ᴴ) *
          diagonal (fun r : LevelBond S L 1 Ω × κ ↦
            ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
        2 * c * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 1 Ω
          (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
            else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) • (Pi.single c₁.1.2 1 : ι → ZMod n))
          (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
            else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) • (Pi.single c₂.1.2 1 : ι → ZMod n)))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr₁ : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
  have hr₂ : (0 : ℝ) ≤ 4 * Fintype.card ι * L := by positivity
  have hr₃ : (0 : ℝ) ≤ 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L := by positivity
  have hr₄ : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 2) * L := by positivity
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hLpos.le) hd0
  have hscale : ∀ x, layerScale L 1 Ω x = 1 := fun x ↦ by rw [layerScale, hlayer, pow_zero]
  have hW' : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      ε / layerScale L 1 Ω p.site ^ 2 := fun p _ ↦
    (hW p).trans_eq (by rw [hscale, one_pow, div_one])
  have hκa : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε ≤ a / 2 :=
    hβa.trans (by linarith)
  have hCβ : 2 * (2 / a * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε)) ≤ 1 := by
    have h4 : 2 / a * (a / 4) = 1 / 2 := by
      rw [div_mul_div_comm]
      exact (div_eq_div_iff (by positivity) (by norm_num)).2 (by ring)
    have h5 : 2 / a * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε) ≤ 2 / a * (a / 4) :=
      mul_le_mul_of_nonneg_left hβa (by positivity)
    linarith
  obtain ⟨K₀, hK₀, hdec⟩ := exists_blockNorm_le_mul_exp_neg_layerDist (κ := κ) L 1 Ω S
    (diagonal (fun i : BondOn S κ ↦ (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
      (multiscaleOneFormOperator S L 1 Ω (𝒰 W) (layerCellSumMatrix o L 1 Ω (𝒰 W))
          (levelLineSumMatrix S o L 1 Ω (𝒰 W)) a +
        (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val)⁻¹ *
      diagonal (fun i : BondOn S κ ↦ (((layerScale L 1 Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) (t := 2)
    zero_le_two
  have key := fun c₁ c₂ : LevelBond S L 1 Ω ↦ hQ.blockNorm_inv_lineCovariance_on_add_le ho ho'
    hgeom hS (ϱ := 2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L + 2 * ((Fintype.card ι : ℝ) + 2) * L +
      4 * Fintype.card ι * L)
    (by linarith) (by linarith) (by linarith) (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1))
    hκ₀ hU hn ha.le (by push_cast; linarith) (σ := 1) one_pos (by linarith) le_rfl rfl (δ₂ := 0)
    (zero_mul _).symm (by rw [add_zero]; exact hδ)
    (isHermitian_torusHessianMatrixOn_sub_curl b τ htr hb W P) (C := 2 / a) (by positivity)
    (fun v ↦ sum_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_of_layer b τ htr hb S o W
      _ P hε hL hlayer hW' ha hκa v)
    (β := 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε) (by positivity) hCβ
    (fun v ↦ re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_le b τ htr hb W P hε
      hL (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1))
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) (le_refl (4 * (L : ℝ))) hW' S v)
    hK₀.le (fun y z _ ↦ hdec y z) (ν' := 1) one_pos (by norm_num) (by linarith) rfl rfl rfl c₁ c₂
  have hδ' : 0 < 1 - (√(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) + 0) := by linarith
  refine ⟨_, _, ?_, ?_, key⟩
  · exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδ') 2))
  · refine lt_min (by norm_num) (div_pos (by positivity) (mul_pos (mul_pos four_pos ?_)
      (mul_pos (pow_pos ?_ 2) (mul_pos hK₀ (layerSumConst_pos _ _ hL one_pos)))))
    · exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδ') 2))
    · exact mul_pos (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.exp_pos _))
        (mul_pos (by positivity) (layerSumConst_pos _ _ hL one_pos))

end Domain

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **A curved datum on a domain of one layer**: for every `ε_* > 0` there are a domain `S ≠ univ`
of a torus of depth one and a background `W` of `2 × 2` matrices curved at every plaquette of the
`(μ₀, ν₀)` planes, with all plaquettes within `ε ≤ ε_*` of `1`, such that on the geometry of one
layer (`Ω₁ = ∅`, every site of layer `0`) the torus is large (`12 L² + 2 ≤ n`) and the adjoint
colour field has its plaquettes within `κ₀ > 0` of `1` with `δ₁ < 1` (the datum of
`exists_curved_domain_datum`). -/
theorem exists_curved_one_layer_domain_datum [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {εs : ℝ} (hεs : 0 < εs) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε κ₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then ∅ else univ
      IsMultiscaleGeometry L 1 Ω ∧ S ≠ univ ∧ (∀ x, layer 1 Ω x = 0) ∧
      (∀ x, layerCorner L 1 Ω x = x) ∧ 12 * L ^ (1 + 1) + 2 ≤ towerSize L (N + 1) 1 ∧
      0 < ε ∧ ε ≤ εs ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < κ₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          κ₀ / layerScale L 1 Ω p.site ^ 2) ∧
      √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) < 1 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := hL0
  have hτ : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (x * y) = τᵣ (y * x) :=
    fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τᵣ‖ *
      ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
      (14 * Fintype.card ι * (L : ℝ) ^ 3) *
      (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (Fintype.card ι + 1) * L * (1 + L) *
      (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * (14 * Fintype.card ι * (L : ℝ) ^ 3) :=
    ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (2 * (X + Y + 1)) := ⟨_, rfl⟩
  have hXY : 0 < 2 * (X + Y + 1) := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have hXt : X * t ≤ 1 / 2 := by
    rw [ht, ← mul_div_assoc, mul_one, div_le_div_iff₀ hXY (by norm_num)]
    linarith
  have hYt : Y * t ≤ 1 / 2 := by
    rw [ht, ← mul_div_assoc, mul_one, div_le_div_iff₀ hXY (by norm_num)]
    linarith
  have hCρ1 : (0 : ℝ) < Cρ + 1 := by linarith
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, -, hgeom, -, -, hSne, -, hU, hcurv, -, -⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj 0
      (lt_min (div_pos ht0 hCρ1) hεs)
      (12 * L + 16 * Fintype.card ι + 16)
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = (Cρ + 1) * ε := ⟨_, rfl⟩
  have hκ₀0 : 0 < κ₀ := by
    rw [hκ₀]
    positivity
  have hκ₀t : κ₀ ≤ t := by
    rw [hκ₀]
    calc (Cρ + 1) * ε ≤ (Cρ + 1) * (t / (Cρ + 1)) :=
          mul_le_mul_of_nonneg_left (hεε.trans (min_le_left _ _)) hCρ1.le
      _ = t := by field_simp
  have hδ : √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))) < 1 := by
    have hA : ((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀)) = (X * κ₀) * (Y * κ₀) := by
      rw [hX, hY]
      ring
    have h1 : X * κ₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hκ₀t hX0).trans hXt
    have h2 : Y * κ₀ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hκ₀t hY0).trans hYt
    rw [hA, Real.sqrt_lt' one_pos]
    calc X * κ₀ * (Y * κ₀) ≤ 1 / 2 * (1 / 2) :=
          mul_le_mul h1 h2 (mul_nonneg hY0 hκ₀0.le) (by norm_num)
      _ < 1 ^ 2 := by norm_num
  -- the geometry of one layer
  have hgeom' : IsMultiscaleGeometry L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) :=
    ⟨hgeom.one_le, hgeom.pow_dvd, fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1),
      fun j h1 h2 x y _ hx ↦ by
        obtain rfl : j = 1 := le_antisymm h2 h1
        simp at hx⟩
  have hlayer : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layer 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = 0 :=
    fun x ↦ by
      rw [layer, Nat.findGreatest_eq_zero_iff]
      intro j hj hj1
      obtain rfl : j = 1 := le_antisymm hj1 hj
      simp
  have hcorner : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = x :=
    fun x ↦ by
      rw [layerCorner, hlayer x]
      funext μ
      simp [blockCorner]
  have hscale : ∀ x : ι → ZMod (towerSize L (N + 1) 1), layerScale L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ) x = 1 :=
    fun x ↦ by rw [layerScale, hlayer x, pow_zero]
  have hUA : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L 1
          (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
          p.site ^ 2 := fun p ↦ by
    have h := map_plaquetteHolonomy (e := (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)))
      (selfAdjoint.adjointColour b τᵣ hτ hb) W p
    rw [show (fun l ↦ 𝒜 (W l)) = (selfAdjoint.adjointColour b τᵣ hτ hb) ∘ W from rfl, ← h,
      hscale, one_pow, div_one]
    refine (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans ?_
    rw [← hCρdef, hκ₀]
    exact mul_le_mul (by linarith) ((hU p).trans (div_le_self hε.le
      (one_le_pow₀ (one_le_layerScale hL1 _)))) (norm_nonneg _) hCρ1.le
  have hn := (le_towerSize_of_twelve_mul_add_le (L := L) (N := N + 1) (Fintype.card ι)
    (le_refl 1) hνN).2.2.2
  exact ⟨N, S, W, ε, κ₀, hgeom', hSne, hlayer, hcorner, hn, hε, hεε.trans (min_le_right _ _),
    fun p ↦ (hU p).trans (div_le_self hε.le (one_le_pow₀ (one_le_layerScale hL1 _))), hcurv,
    hκ₀0, hUA, hδ⟩

/-- **A curved joint witness of the inverse line covariance of a domain at `E = H_P - ½ Cᴴ C`**:
at the curved datum of `exists_curved_one_layer_domain_datum` (a domain `S ≠ univ`, `2 × 2`
matrices curved at every plaquette of the `(μ₀, ν₀)` planes, one layer), with `P` the plaquettes
all of whose links meet `S` and `Ξ = 0`, the hypotheses of
`IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le` hold together for every ordering: the
covariant line sums of `S` are in the class, `G_S⁻¹ + E↾S` is coercive at `C = 2 / a`, the form of
`E↾S` is at most `β ∑ ℓ⁻² ‖v‖²` with `β > 0` and `2 C β ≤ 1`, and the blocks of `Ĉ⁻¹` decay.

Exercises: (i) premise satisfiability, jointly, including the regime `2 C β ≤ 1` (met by the
smallness of `ε`); (iii) `S ≠ univ`, the curvature at every plaquette of the `(μ₀, ν₀)` planes and
`β > 0` are stated in the same example. Not (ii): the decay of the blocks of the inverse
(`hdec`) is the one of finite dimension. NOT shown: `E ≠ 0`. -/
theorem exists_blockNorm_inv_lineCovariance_on_add_hessian_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {a : ℝ} (ha : 0 < a) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (β : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then ∅ else univ
      let E : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        torusHessianMatrixOn b τᵣ
            (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι ↦
              ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))
      S ≠ univ ∧ (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < β ∧
      2 * (2 / a * β) ≤ 1 ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
        (∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 / a * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
              (layerCellSumMatrix o L 1 Ω (fun l ↦ 𝒜 (W l)))
              (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))) a +
            E.submatrix Subtype.val Subtype.val) *ᵥ v))) ∧
        (∀ v : BondOn S κ → ℂ, RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) ≤
          β * ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ∧
        ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ ∀ c₁ c₂ : LevelBond S L 1 Ω,
          blockNorm Prod.fst Prod.fst
            (diagonal (fun r : LevelBond S L 1 Ω × κ ↦
                ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
              ((levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
                  (Subtype.val : BondOn S κ → _) *
                (multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
                    (layerCellSumMatrix o L 1 Ω (fun l ↦ 𝒜 (W l)))
                    (levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))) a +
                  E.submatrix Subtype.val Subtype.val)⁻¹ *
                ((levelLineSumMatrix S o L 1 Ω (fun l ↦ 𝒜 (W l))).submatrix id
                  (Subtype.val : BondOn S κ → _))ᴴ) *
              diagonal (fun r : LevelBond S L 1 Ω × κ ↦
                ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
            2 * c * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω
              (if layer 1 Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
                else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) •
                  (Pi.single c₁.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))
              (if layer 1 Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
                else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) •
                  (Pi.single c₂.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hd2 : 1 < Fintype.card ι := Fintype.one_lt_card_iff_nontrivial.2 ⟨⟨μ₀, ν₀, hμν.ne⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 32 * (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 + 1 := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    positivity
  obtain ⟨N, S, W, ε, κ₀, hgeom', hSne, hlayer, hcorner, hn, hε, hεs, hW, hcurv, hκ₀0, hUA, hδ⟩ :=
    exists_curved_one_layer_domain_datum b τ htr hb hL hμν proj hproj (div_pos ha hG0)
  have hβ0 : 0 < 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε := by
    have : (0 : ℝ) < ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    positivity
  have hβa : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε ≤ a / 4 := by
    have h2 := (le_div_iff₀ hG0).1 hεs
    rw [hG] at h2
    have h3 : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε ≤
        8 * (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * ε := by
      have hc : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (Nat.sub_le _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)) hε.le
    linarith
  refine ⟨N, S, W, 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε, hSne, hcurv, hβ0, ?_,
    fun o ho ho' ↦ ?_⟩
  · have h4 : 2 / a * (a / 4) = 1 / 2 := by
      rw [div_mul_div_comm]
      exact (div_eq_div_iff (by positivity) (by norm_num)).2 (by ring)
    have h5 : 2 / a * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε) ≤ 2 / a * (a / 4) :=
      mul_le_mul_of_nonneg_left hβa (by positivity)
    linarith
  have hQ := (isLevelBondRowsOn_levelLineSumMatrix_iff hgeom' S o (fun l ↦ 𝒜 (W l))
    (layerCellSumMatrix o L 1
      (fun j ↦ if j = 1 then (∅ : Finset (ι → ZMod (towerSize L (N + 1) 1))) else univ)
      (fun l ↦ 𝒜 (W l))) a).2
    (mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq
      (fun x _ ↦ hcorner x) o (fun l ↦ 𝒜 (W l)) a _)
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · exact sum_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_of_layer b τ htr hb S o W _
      _ hε.le (by omega) hlayer
      (fun p _ ↦ (hW p).trans_eq (by rw [layerScale, hlayer, pow_zero, one_pow, div_one])) ha
      (hβa.trans (by linarith)) v
  · exact re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_le b τ htr hb W _
      hε.le (by omega) (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1))
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) (le_refl (4 * (L : ℝ)))
      (fun p _ ↦ (hW p).trans_eq (by rw [layerScale, hlayer, pow_zero, one_pow, div_one])) S v
  · exact exists_blockNorm_inv_lineCovariance_on_add_torusHessianMatrixOn_of_layer b τ htr hb
      (by omega) hgeom' hlayer hn (fun x hx ↦ absurd hx (by simp)) ho ho' W _ hε.le hW hκ₀0.le hUA
      hδ ha hβa hQ

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_filter_sub_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_le_mul_exp_neg_layerDist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_blockNorm_le_mul_exp_neg_layerDist

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_le

/-- info:
'LatticeGauge.Multiscale.sum_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_of_layer

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_add_torusHessianMatrixOn_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_add_torusHessianMatrixOn_of_layer

/-- info:
'LatticeGauge.Multiscale.exists_curved_one_layer_domain_datum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_curved_one_layer_domain_datum

/-- info:
'LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_add_hessian_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockNorm_inv_lineCovariance_on_add_hessian_curved_witness
