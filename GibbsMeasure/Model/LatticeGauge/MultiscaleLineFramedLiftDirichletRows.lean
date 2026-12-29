/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLiftDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# The right inverse of the rows of a domain

On a set `S ⊇ Ω₁` of sites, rows `Q` on the bonds of the levels meeting `S` that are close, row by
row, to unitary images of the covariant line sums of `S` (the field `near` of
`IsLevelBondRowsOn S`) have a right inverse on the links of `S` with the energy bound of the torus
for the operator of the `1`-forms of `S` (T. Bałaban, CMP 99 (1985), 389, p. 417: the operators of
`Ω₀` act on the links of `Ω₀`).

* `sum_inv_sq_filter_dist_corner_on_le`: the rows of `S` read at a site, with their inverse
  squared scales, are counted by the torus count;
* `sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows`: the weighted defect of rows of `S` close to
  unitary images of model rows;
* `IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le`: the
  right inverse of rows in the class on `S`, at a background with small plaquettes.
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

/-- **The rows of a domain read at a site, counted with their inverse squared scales**: the bonds
of the levels meeting `S` are bonds of the torus, so the count of
`sum_inv_sq_filter_dist_corner_le` bounds theirs. -/
theorem sum_inv_sq_filter_dist_corner_on_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (R : ℕ) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (S : Finset (ι → ZMod n))
    (x : ι → ZMod n) :
    ∑ c ∈ univ.filter (fun c : LevelBond S L k Ω ↦
        ((𝕋 : SimpleGraph (ι → ZMod n)).dist x c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * ((L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) := by
  refine le_trans ?_ (sum_inv_sq_filter_dist_corner_le hgeom hϱ1 hsep R hR hσ hcond x)
  refine Finset.sum_le_sum_of_injOn (fun c : LevelBond S L k Ω ↦
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩ :
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    (fun c _ c' _ h ↦ Subtype.ext
      (congrArg (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦ r.1) h))
    (fun c hc ↦ ?_)
    (fun c _ ↦ le_rfl) (fun c _ _ ↦ by positivity)
  obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc').2⟩

omit [DecidableEq κ] in
/-- **The weighted defect of rows of a domain close to unitary images of model rows** (the form of
`sum_mul_norm_sub_mul_mulVec_sq_le_of_rows` with the rows on the bonds of the levels meeting `S`):
the row comparison and a `W` acting on the block of every row `c` as `V_c` give
`∑_q m_q^{-(d+4)} ‖((Q - W Qm) v)_q‖² ≤ q² N_R L² ∑_p ℓ(p)⁻² ‖v_p‖²`, the read count of the rows
of `S` bounded by `sum_inv_sq_filter_dist_corner_on_le`. -/
theorem sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (S : Finset (ι → ZMod n))
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (R : ℕ) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (Q Qm : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (q₂ : ℝ) (V : LevelBond S L k Ω → unitary (𝔼 →L[ℂ] 𝔼))
    (hV : ∀ (c : LevelBond S L k Ω)
      (v : ((ι → ZMod n) × ι) × κ → ℂ),
      ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : 𝔼) -
          ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ (Qm *ᵥ v) (c, i))‖ ^ 2 ≤
        q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
            ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    (W : Matrix (LevelBond S L k Ω × κ)
      (LevelBond S L k Ω × κ) ℂ)
    (hW : ∀ (y : LevelBond S L k Ω × κ → ℂ) c,
      (WithLp.toLp 2 fun i ↦ (W *ᵥ y) (c, i) : 𝔼) =
        ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ y (c, i)))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2 ≤
      q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2) *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
      Real.exp (σ * (((R : ℝ) + 1) * L)) := ⟨_, rfl⟩
  have hn : ∀ f : κ → ℂ, ∑ i, ‖f i‖ ^ 2 = ‖(WithLp.toLp 2 f : 𝔼)‖ ^ 2 :=
    fun f ↦ (EuclideanSpace.norm_sq_eq _).symm
  -- the defect at a row is the comparison of the row
  have hrow : ∀ c : LevelBond S L k Ω,
      ∑ i, ‖((Q - W * Qm) *ᵥ v) (c, i)‖ ^ 2 =
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : 𝔼) -
          ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (WithLp.toLp 2 fun i ↦ (Qm *ᵥ v) (c, i))‖ ^ 2 := fun c ↦ by
    have he : (fun i ↦ ((Q - W * Qm) *ᵥ v) (c, i)) =
        (fun i ↦ (Q *ᵥ v) (c, i)) - fun i ↦ (W *ᵥ (Qm *ᵥ v)) (c, i) := by
      funext i
      rw [sub_mulVec, ← mulVec_mulVec]
      rfl
    rw [hn (fun i ↦ ((Q - W * Qm) *ᵥ v) (c, i)), he, WithLp.toLp_sub, hW (Qm *ᵥ v) c]
  -- the weight of a row
  have hw : ∀ m S : ℝ, m ≠ 0 → (m ^ (Fintype.card ι + 4))⁻¹ *
      (q₂ ^ 2 * m ^ (Fintype.card ι + 2) * S) = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) := fun m S hm ↦ by
    have h := mul_inv_cancel₀ (pow_ne_zero (Fintype.card ι + 2) hm)
    rw [show m ^ (Fintype.card ι + 4) = m ^ (Fintype.card ι + 2) * m ^ 2 by ring, mul_inv]
    calc (m ^ (Fintype.card ι + 2))⁻¹ * (m ^ 2)⁻¹ * (q₂ ^ 2 * m ^ (Fintype.card ι + 2) * S)
        = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) *
          (m ^ (Fintype.card ι + 2) * (m ^ (Fintype.card ι + 2))⁻¹) := by ring
      _ = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) := by rw [h, mul_one]
  -- the weighted `ℓ²` sum of the links
  have hsum : ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
      (N * ((L : ℝ) ^ 2 / layerScale L k Ω b.1 ^ 2)) =
      N * (L : ℝ) ^ 2 * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 := by
    rw [Fintype.sum_prod_type (f := fun p : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2), mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have he : ‖euclideanField v b‖ ^ 2 = ∑ i, ‖v (b, i)‖ ^ 2 := (hn fun i ↦ v (b, i)).symm
    rw [he, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [div_eq_mul_inv]
    ring
  calc ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2
      = ∑ c : LevelBond S L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
            ∑ i, ‖((Q - W * Qm) *ᵥ v) (c, i)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun c _ ↦ ?_
        dsimp only
        rw [mul_sum]
    _ ≤ ∑ c : LevelBond S L k Ω,
          q₂ ^ 2 * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :=
        sum_le_sum fun c _ ↦ by
          rw [hrow c]
          exact (mul_le_mul_of_nonneg_left (hV c v) (inv_nonneg.2 (by positivity))).trans_eq
            (hw _ _ (pow_ne_zero _ hL0.ne'))
    _ = q₂ ^ 2 * ∑ c : LevelBond S L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2 :=
        (mul_sum _ _ _).symm
    _ = q₂ ^ 2 * ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
          ∑ c ∈ univ.filter (fun c : LevelBond S L k Ω ↦
            ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ := by
        congr 1
        simp only [sum_filter, mul_sum]
        refine Finset.sum_comm.trans (sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_)
        split_ifs <;> ring
    _ ≤ q₂ ^ 2 * ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
          (N * ((L : ℝ) ^ 2 / layerScale L k Ω b.1 ^ 2)) := by
        gcongr with b
        rw [hN]
        exact sum_inv_sq_filter_dist_corner_on_le hgeom hϱ1 hsep R hR hσ hcond S b.1
    _ = _ := by
        rw [hsum, hN]
        ring

/-- **The right inverse of rows of a domain in the class, at a background with small plaquettes**:
on a geometry separated at `ϱ`, at a field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, for `S ⊇ Ω₁`, rows `Q` in
`IsLevelBondRowsOn S` with parameter `q ≥ 0` and radius `R` (`2 (R + 1) L ≤ ϱ`, the counting
condition at a rate `σ > 0`) have a right inverse `T` on the links of `S` with the energy bound of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette`, at
`δ₂ = q (N_R L² M_J)^{1/2}` as in `exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows`:
the comparison of the rows of `S` on the range of the restricted framed lift is
`sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows` on the lift of the extended data. -/
theorem IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le
    {o : List ι} {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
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
    (hδ : δ₁ + δ₂ < 1) :
    ∃ T : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn S κ → _) * T = 1 ∧
        ∀ y : LevelBond S L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ1 : 1 < ϱ := by
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
    linarith
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  have hκσ := (layerSumConst_pos (Fintype.card ι) L hL hσ).le
  have hRn : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n := fun c ↦ by
    have hck : (c.1.1.1 : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 c.1.1.1.2)
    have := Nat.pow_le_pow_right hL hck
    omega
  -- the bonds of `S` among the bonds of the torus
  obtain ⟨e, he⟩ : ∃ e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      e = fun q ↦ (⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2.1, Or.inl (mem_univ _)⟩,
        q.2) :=
    ⟨_, rfl⟩
  have he₁ : ∀ q, (e q).1.1 = q.1.1 := fun q ↦ by rw [he]
  have he₂ : ∀ q, (e q).2 = q.2 := fun q ↦ by rw [he]
  have hinj : Function.Injective e := fun q q' h ↦ Prod.ext (Subtype.ext
    ((he₁ q).symm.trans ((congrArg (fun r ↦ r.1.1) h).trans (he₁ q'))))
    ((he₂ q).symm.trans ((congrArg Prod.snd h).trans (he₂ q')))
  have hlev : ∀ q, (((L : ℝ) ^ ((e q).1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ =
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := fun q ↦ by rw [he₁ q]
  -- the scale-weighted `ℓ²` sum of a `1`-form through its colour vectors
  have hconv : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 =
        ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField v (x, ν)‖ ^ 2 / layerScale L k Ω x ^ 2 :=
    fun v ↦ by
      rw [Fintype.sum_prod_type (f := fun p : ((ι → ZMod n) × ι) × κ ↦
        (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2), Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ν _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, div_eq_inv_mul, mul_sum]
      rfl
  -- a matrix with the columns of the links of `S` acts as the matrix on the extension by `0`
  have hsub : ∀ (P : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (u : BondOn S κ → ℂ), P.submatrix id (Subtype.val : BondOn S κ → _) *ᵥ u =
        P *ᵥ Function.extend (Subtype.val : BondOn S κ → _) u 0 := fun P u ↦ by
    funext q
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact (sum_extend_zero Subtype.val_injective u (fun l w ↦ P q l * w) fun _ ↦ mul_zero _).symm
  choose V hV using hQ.near
  obtain ⟨W, hWW, hWV, hWn⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq V
  refine exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette ho ho' hgeom hS e
    he₁ he₂ hϱ hϱ₂ hϱ₃ hsep U hκ₀ hU hn Q' Q ha W hWW
    (fun y ↦ hWn (fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) y) hδ₁
    (hδ₂ ▸ mul_nonneg hq₂ (Real.sqrt_nonneg _)) hδ fun g z ↦ ?_
  -- the comparison on the range of the restricted framed lift
  have h1 : (W * levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) =
      W * (levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) := by
    rw [submatrix_mul W _ id id _ Function.bijective_id, submatrix_id_id]
  have hmat : Q.submatrix id (Subtype.val : BondOn S κ → _) -
      W * (levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) =
      (Q - W * levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) := by
    rw [← h1]
    rfl
  rw [hmat, ← mulVec_mulVec, hsub,
    extend_val_framedLiftMatrix_submatrix_mulVec hgeom hS g e hinj he₁ z]
  refine (sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows S hgeom hϱ1 hsep R hR hσ hcond Q
    (levelLineSumMatrix S o L k Ω U) q₂ V hV W hWV
    (framedLiftMatrix g *ᵥ Function.extend e z 0)).trans ?_
  rw [hconv (framedLiftMatrix g *ᵥ Function.extend e z 0)]
  refine (mul_le_mul_of_nonneg_left (sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le
    hgeom (fun c ν x h ↦ le_layer_add_one_of_liftExactProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c
      (hRn c) h) g (Function.extend e z 0)) (by positivity)).trans_eq ?_
  have hs : ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
      ‖Function.extend e z 0 q‖ ^ 2 =
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
    rw [sum_mul_norm_sq_extend hinj
      (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) z]
    exact sum_congr rfl fun q _ ↦ by rw [hlev q]
  rw [hs, hδ₂, mul_pow, Real.sq_sqrt (by positivity)]
  ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_inv_sq_filter_dist_corner_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_sq_filter_dist_corner_on_le

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_norm_sub_mul_mulVec_sq_on_le_of_rows

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.IsLevelBondRowsOn.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le
