/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLiftDirichletRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichlet
public import GibbsMeasure.Mathlib.Analysis.Matrix.CoerciveAdd

/-!
# The inverse line covariance of a domain for rows in the class

On a set `S ⊇ Ω₁` of sites, for rows `Q` in `IsLevelBondRowsOn S` and a Hermitian part `E`, the
blocks of the inverse of the normalised line covariance `Ĉ = W^{1/2} Q (G_S⁻¹ + E)⁻¹ Q* W^{1/2}`
decay (T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, on `Ω₀ = S`), from the coercivity of
`G_S⁻¹ + E`, the decay of the blocks of its inverse and a one-sided bound of the form of `E`.

* `multiscaleOneFormOperator_add_submatrix_sub_half_curl_sub_eq`: at `E = H - ½ Cᴴ C - Ξ`,
  `G_S⁻¹ + E↾S = (H - Ξ + D R Dᴴ + Qᴴ W Q)↾S`;
* `blockSchurNorm_scale_mul_scale_le_of_rows_on`,
  `IsLevelBondRowsOn.blockSchurNorm_scale_submatrix_scale_le`: the normalised rows of `S`;
* `IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le`: the decay of `Ĉ⁻¹`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The operator of a domain plus `H - ½ Cᴴ C - Ξ` on its `1`-forms**: for every pair of
matrices `H`, `Ξ` on the links, `G_S⁻¹ + (H - ½ Cᴴ C - Ξ)↾S = (H - Ξ + D R Dᴴ + Qᴴ W Q)↾S`,
`G_S⁻¹ = multiscaleOneFormOperator S`: the two curl halves cancel. -/
theorem multiscaleOneFormOperator_add_submatrix_sub_half_curl_sub_eq {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (H Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    multiscaleOneFormOperator S L k Ω U Q' Q a +
        (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) - Ξ).submatrix Subtype.val Subtype.val =
      (H - Ξ + (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
          multiscaleLandauProjection S L k Ω U Q' a *
          ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) := by
  ext i j
  simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
  ring

/-- **The counting over the corners and the anchors of the bonds of a domain**: the bonds of the
levels meeting `S` are bonds of the torus, so `sum_exp_neg_layerDist_corner_add_anchor_le`
bounds their sum. -/
theorem sum_exp_neg_layerDist_corner_add_anchor_on_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) (x : ι → ZMod n) :
    ∑ z ∈ univ.filter (fun y : ι → ZMod n ↦ layerCorner L k Ω y = y),
        Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x z)) +
      ∑ c : LevelBond S L k Ω,
        Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
  refine le_trans (add_le_add le_rfl ?_)
    (sum_exp_neg_layerDist_corner_add_anchor_le hgeom hϱ hsep hσ hcond x)
  exact Finset.sum_le_sum_of_injOn (fun c : LevelBond S L k Ω ↦
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    (fun c _ c' _ h ↦ Subtype.ext
      (congrArg (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦ r.1) h))
    (subset_univ _) (fun c _ ↦ le_rfl) (fun c _ _ ↦ (Real.exp_pos _).le)

/-- **The normalised form of rows of a domain is uniformly local** (the form of
`blockSchurNorm_scale_mul_scale_le_of_rows` with the rows on the bonds of the levels meeting
`S`, compared with the covariant line sums of `S`): the block Schur norm at rate `ν` of
`Y = W^{1/2} Q S` is at most `√(2 a (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`,
`R_D = (R + 1) L + d`, the anchors of `S` counted by
`sum_exp_neg_layerDist_corner_add_anchor_on_le`. -/
theorem blockSchurNorm_scale_mul_scale_le_of_rows_on (o : List ι) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hB1 : ∀ (c : LevelBond S L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2a : ∀ c : LevelBond S L k Ω,
      ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
            (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :
    (blockSchurNorm (expWeight ν fun u v :
        (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond S L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) :
          (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) : ℝ) ≤
      √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set anc : LevelBond S L k Ω → ι → ZMod n := fun c ↦
    if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (Sum.elim id anc u) (Sum.elim id anc v) with hD
  set p := fun r : LevelBond S L k Ω × κ ↦
    (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω) with hp
  set qc := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl (layerCorner L k Ω b.1.1) :
      (ι → ZMod n) ⊕ LevelBond S L k Ω) with hqc
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  set yb := √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) with hyb
  set RD := ((R : ℝ) + 1) * L + Fintype.card ι with hRD
  set T : Finset ((ι → ZMod n) ⊕ LevelBond S L k Ω) :=
    (univ.filter fun y : ι → ZMod n ↦ layerCorner L k Ω y = y).disjSum univ with hT
  have hκ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hyb0 : 0 ≤ yb := Real.sqrt_nonneg _
  have hνσ : 0 ≤ ν + σ := by linarith
  -- the blocks
  have hA : ∀ y ∈ T, ∀ y' ∈ T, blockNorm p qc Y y y' ≤
      yb * Real.exp ((ν + σ) * RD) * Real.exp (-((ν + σ) * D y y')) := by
    intro y _ y' _
    have hpos : 0 ≤ yb * Real.exp ((ν + σ) * RD) * Real.exp (-((ν + σ) * D y y')) :=
      mul_nonneg (mul_nonneg hyb0 (Real.exp_pos _).le) (Real.exp_pos _).le
    rcases y with z₀ | c
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr _ ↦ absurd hr (by simp [p])]
      exact hpos
    rcases y' with z | c'
    swap
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b _ hb ↦ absurd hb (by simp [qc])]
      exact hpos
    obtain ⟨W, hW⟩ := hB2a c
    exact blockNorm_scale_mulVec_le_exp_of_row o hgeom hsep hR U ha Q c (hB1 c) W hW hνσ z
  -- the counting
  have hsum := sum_exp_neg_layerDist_corner_add_anchor_on_le hgeom hϱ hsep hσ hcond S
  have hrow : ∀ y ∈ T, ∑ y' ∈ T, Real.exp (-((ν + σ - ν) * D y y')) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
    intro y _
    rw [show ν + σ - ν = σ by ring, hT, sum_disjSum]
    exact hsum (Sum.elim id anc y)
  have hcol : ∀ y' ∈ T, ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y y')) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
    intro y' hy'
    have hc : ∀ y, D y y' = D y' y := fun y ↦ by
      rw [hD]
      exact layerDist_comm hL0 _ _
    calc ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y y'))
        = ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y' y)) :=
          sum_congr rfl fun y _ ↦ by rw [hc y]
      _ ≤ _ := hrow y' hy'
  exact l2_blockSchurNorm_expWeight_le_of_le (a := ν + σ) (b := ν)
    (mul_nonneg hyb0 (Real.exp_pos _).le) (mul_nonneg (by positivity) hκ)
    (fun r ↦ inr_mem_disjSum.2 (mem_univ _))
    (fun b ↦ inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _,
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _⟩)) hA hrow hcol

/-- **The normalised rows of a domain in the class, on its `1`-forms, at unit coupling**: for rows
in `IsLevelBondRowsOn S` (fields `read` and `near`), the block Schur norm at rate `ν` of
`W₁^{1/2} Q S` restricted to the columns `BondOn S κ` is at most
`√(2 (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`, `R_D = (R + 1) L + d`
(`blockSchurNorm_scale_mul_scale_le_of_rows_on` at `a = 1` and `l2_blockSchurNorm_submatrix_le`). -/
theorem IsLevelBondRowsOn.blockSchurNorm_scale_submatrix_scale_le {o : List ι} {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hQ : IsLevelBondRowsOn S L k Ω o U Q' a R q KQ Q) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν) :
    (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist 𝕋 (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun i : BondOn S κ ↦
        (Sum.inl (layerCorner L k Ω i.1.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn S κ → _) *
        diagonal (fun i : BondOn S κ ↦ ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ))) : ℝ) ≤
      √(2 * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) := by
  have hY := (l2_blockSchurNorm_submatrix_le (e := id)
    (e' := (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))
    Function.injective_id Subtype.val_injective _
    (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
    (diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))).trans
    (blockSchurNorm_scale_mul_scale_le_of_rows_on o S hgeom hϱ hsep hR hσ hcond hν U zero_le_one
      Q hQ.read hQ.near)
  have hsub : (diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))).submatrix
        id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) =
      diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn S κ → _) *
        diagonal (fun i : BondOn S κ ↦ ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)) := by
    ext r i
    simp only [submatrix_apply, id, mul_diagonal, diagonal_mul]
  have h21 : (2 : ℝ) * 1 = 2 := mul_one 2
  rw [hsub, h21] at hY
  exact hY

/-- **The inverse line covariance of a domain for rows in the class** (REDUCTION of the (3.132)
bound of T. Bałaban, CMP 99 (1985), 389, p. 422, on `Ω₀ = S`, to the coercivity `h3` of
`G_S⁻¹ + E↾S`, the one-sided bound `hEb` of the form of `E↾S`, and the decay `hdec` of the cell
blocks of `ℓ⁻¹ (G_S⁻¹ + E↾S)⁻¹ ℓ⁻¹`; the plaquettes of the colour field on the whole torus):
for rows `Q` in `IsLevelBondRowsOn S` under the hypotheses of
`IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le`, the blocks of `Ĉ⁻¹`,
`Ĉ = W^{1/2} Q (G_S⁻¹ + E)⁻¹ Q* W^{1/2}`, between the bonds `c₁`, `c₂` of `S` are at most
`2 c e^{-t' D(r(c₁), r(c₂))}`, `t' = min (ν' / 2) (e ν' / (4 c y₀² a₀))`, `c` twice the energy
constant of the right inverse, `y₀` the bound of the normalised rows and `a₀ = K₀ κ_{ν'}`. -/
theorem IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le [Nonempty ι] {o : List ι}
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q₂ KQ : ℝ}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hQ : IsLevelBondRowsOn S L k Ω o U Q' a R q₂ KQ Q) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ n) (ha : 0 ≤ a) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ}
    (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (hq₂ : 0 ≤ q₂)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))))
    (hδ₂ : δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))))
    (hδ : δ₁ + δ₂ < 1)
    {E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} (hEh : E.IsHermitian)
    {C : ℝ} (hC : 0 < C)
    (h3 : ∀ v : BondOn S κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    {β : ℝ} (hβ : 0 ≤ β) (hCβ : 2 * (C * β) ≤ 1)
    (hEb : ∀ v : BondOn S κ → ℂ,
      RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) ≤
        β * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2)
    {K₀ t : ℝ} (hK₀ : 0 ≤ K₀)
    (hdec : ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator S L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val)⁻¹ *
          diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        K₀ * Real.exp (-(t * layerDist 𝕋 (L : ℝ) k Ω y z)))
    {ν' : ℝ} (hν' : 0 < ν') (hν't : 2 * ν' ≤ t)
    (hcond' : 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1)) {c y₀ a₀ : ℝ}
    (hc : c = 2 * (((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2))
    (hy₀ : y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((ν' + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
      ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ))
    (ha₀ : a₀ = K₀ * layerSumConst (Fintype.card ι) L ν') (c₁ c₂ : LevelBond S L k Ω) :
    blockNorm Prod.fst Prod.fst
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)) *
        (Q.submatrix id (Subtype.val : BondOn S κ → _) *
          (multiscaleOneFormOperator S L k Ω U Q' Q a +
            E.submatrix Subtype.val Subtype.val)⁻¹ *
          (Q.submatrix id (Subtype.val : BondOn S κ → _))ᴴ) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) : ℝ) : ℂ)))⁻¹ c₁ c₂ ≤
      2 * c * Real.exp (-(min (ν' / 2) (Real.exp 1 * ν' / (4 * c * (y₀ ^ 2 * a₀))) *
        layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω c₁.1.1.2 = c₁.1.1.1 then c₁.1.1.2
            else c₁.1.1.2 + (L ^ (c₁.1.1.1 : ℕ)) • (Pi.single c₁.1.2 1 : ι → ZMod n))
          (if layer k Ω c₂.1.1.2 = c₂.1.1.1 then c₂.1.1.2
            else c₂.1.1.2 + (L ^ (c₂.1.1.1 : ℕ)) • (Pi.single c₂.1.2 1 : ι → ZMod n)))) := by
  have hL0 : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hδpos : 0 < 1 - (δ₁ + δ₂) := by linarith
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos two_pos (mul_pos (by positivity) (pow_pos (inv_pos.2 hδpos) 2))
  refine (hQ.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le ho ho' hgeom hS hϱ hϱ₂ hϱ₃
    hsep hκ₀ hU hn ha hR hσ hcond hq₂ hδ₁ hδ₂ hδ).elim fun T hT ↦ ?_
  have hEn : ∀ y : LevelBond S L k Ω × κ → ℂ,
      RCLike.re (star (T *ᵥ y) ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ (T *ᵥ y))) ≤
        c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 := fun y ↦ by
    have h1 := Matrix.re_star_dotProduct_add_mulVec_le_two_mul
      (fun i : BondOn S κ ↦ inv_nonneg.2 (sq_nonneg (layerScale L k Ω i.1.1.1))) hC hβ hCβ
      (T *ᵥ y) (h3 _) (hEb _)
    have hsum : ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 =
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2 :=
      sum_congr rfl fun r _ ↦ by rw [levelBondWeight, one_div]
    refine (h1.trans (mul_le_mul_of_nonneg_left (hT.2 y) zero_le_two)).trans_eq ?_
    rw [hsum, hc]
    exact (mul_assoc _ _ _).symm
  have hA : (blockSchurNorm (expWeight ν' (layerDist 𝕋 (L : ℝ) k Ω))
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn S κ ↦ ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator S L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn S κ ↦ ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤ a₀ := by
    rw [ha₀]
    simp only [← Complex.ofReal_inv]
    exact blockSchurNorm_expWeight_layerDist_le hgeom hϱ1 hsep hν' hν't hcond' hK₀
      (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _)
      (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _)
      (fun y y' _ hy' ↦ hdec y y' hy')
  have hY := (hQ.blockSchurNorm_scale_submatrix_scale_le hgeom hϱ1 hsep hR hσ hcond
    hν'.le).trans_eq hy₀.symm
  exact blockNorm_inv_lineCovariance_multiscaleOneFormOperator_on_add_le h3 hA hgeom hC ha
    hEh hT.1 hcpos hEn hν' hY c₁ c₂

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.multiscaleOneFormOperator_add_submatrix_sub_half_curl_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_add_submatrix_sub_half_curl_sub_eq

/-- info: 'LatticeGauge.Multiscale.sum_exp_neg_layerDist_corner_add_anchor_on_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_exp_neg_layerDist_corner_add_anchor_on_le

/-- info: 'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_rows_on' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_rows_on

/-- info: 'LatticeGauge.Multiscale.IsLevelBondRowsOn.blockSchurNorm_scale_submatrix_scale_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRowsOn.blockSchurNorm_scale_submatrix_scale_le

/-- info: 'LatticeGauge.Multiscale.IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRowsOn.blockNorm_inv_lineCovariance_on_add_le
