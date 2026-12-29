/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorBackground

/-!
# The inverse of the `1`-form operator at a background: the instances

**Against the print's setting, first.** The print's operator (T. Bałaban, CMP 99 (1985), 389,
(3.122), p. 420, `G⁻¹ = Δ_π + D R D* + Q* a Q`) is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ` (p. 417); here the domain is the torus. The averages are the covariant model
(`layerCellSumMatrix`, `levelLineSumMatrix` at `U`), ANOTHER OBJECT than the print's (3.15),
(3.19). The part `E` (the print's `Δ'(U) - Δ'_π(U)` of (3.10), (3.120)) is a binder; at `E = 0`
it is absent.

* `abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm`: the form of a matrix `E` on the
  bonds of the torus is at most `𝒩_ν(S E S) ∑ ℓ⁻² ‖v‖²`.
* `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`
  (REDUCTION; the premise named first is the lower bound of the operator at the covariant model,
  uniformly at the backgrounds with small plaquettes, in the form of
  `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`): the operator with the
  part `E` is invertible with the block decay at those backgrounds, the constants chosen before
  the volume, the depth, the domains, the background and `E`.
* `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_one_le`: at the trivial
  field and `E = 0` the operator is invertible with the block decay at a rate `t > 0` chosen from
  `ν` and the constants only: the premises of
  `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` hold together
  there.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. D, pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

section Form

variable [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The form of a matrix on the bonds of the torus, by the block Schur norm of its scaled
matrix** (NO PRINTED COUNTERPART: the way the part `E` of the operator enters its lower bound;
the print bounds `Δ'_π` in (3.131), T. Bałaban, CMP 99 (1985), 389, p. 422): for every matrix
`E` on the bonds of the torus, every rate `ν ≥ 0` and every `v` on `BondOn univ κ`,
`|Re ⟨v, E v⟩| ≤ 𝒩_ν(S E S) ∑ ℓ⁻² ‖v‖²`, `S` the scale of the base site: the `ℓ²` operator norm
is at most the block Schur norm for weights at least one (`Matrix.l2_opNorm_le_blockSchurNorm`). -/
theorem abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm
    (hgeom : IsMultiscaleGeometry L k Ω) {ν : ℝ} (hν : 0 ≤ ν)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    |RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v))| ≤
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  set w : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩ with hw
  have hext : Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) v 0 =
      w := extend_val_bondOn_univ w
  have hbij : Function.Bijective (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  set u : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ w b / (layerScale L k Ω b.1.1 : ℂ) with hu
  have hwu : w = fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * u b := funext fun b ↦ by
    rw [hu, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hℓ _).ne')]
  have key := star_dotProduct_mulVec_ofReal_mul E (fun b ↦ layerScale L k Ω b.1.1) u
  simp only [RCLike.ofReal_eq_complex_ofReal] at key
  have hW : ∑ i : BondOn (univ : Finset (ι → ZMod n)) κ,
      (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 = ∑ b, ‖u b‖ ^ 2 :=
    Fintype.sum_bijective _ hbij _ _ fun i ↦ by
      rw [hu, hw, norm_div, Complex.norm_real, Real.norm_of_nonneg (hℓ _).le, div_pow,
        div_eq_inv_mul]
  rw [star_dotProduct_submatrix_mulVec Subtype.val_injective, hext, hwu, key, hW]
  exact (RCLike.abs_re_le_norm _).trans ((norm_star_dotProduct_mulVec_le_l2_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_le_blockSchurNorm (fun y y' ↦ one_le_expWeight hν
      (layerDist_nonneg (Nat.cast_nonneg L) y y')) _ _ _) (sum_nonneg fun _ _ ↦ sq_nonneg _)))

end Form

section Plaquette

variable [LinearOrder ι]

variable (ι κ) in
/-- **Statement 4 on the operator of record at the backgrounds with small plaquettes, from the
lower bound at the covariant model** (REDUCTION; the premise named first, `hP`, is the statement
of `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette` at `L` and `a`: there
are `K₃ > 0`, `ϱ₀` and `κ₀ > 0` such that `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, G⁻¹(U) v⟩` on every multiscale
geometry with `4 L^k ≤ n` separated by `ϱ ≥ ϱ₀`, at every `U` with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`.
AGAINST THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the averages are the covariant
model `layerCellSumMatrix`, `levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15),
(3.19); the part `E` is a binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a premise; NO
PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133), p. 422): for `L ≥ 2` and `a > 0` there
are `K₃ > 0` and `κ₀ > 0` and the constants `c_g, c_K, λ, λ_K, ϱ₀` of
`exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le`, chosen from
`d`, `κ`, `L`, `a` and the constants of the premise, before `ν, ϱ`, `e₀, t`, the volume, the
depth, the domains, the field and `E`; for every `e₀ ≤ K₃⁻¹` and `t` with the budget
`2 d e t² + 4 d L² κ₀ t + t c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, at every field whose plaquettes have
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and every `E` with `𝒩_ν(S E S) ≤ e₀`, the operator
`G⁻¹ + E` is invertible and the blocks of `S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the corners
`y`, `z` are at most `2 K₃ e^{2 d t} e^{-t D(y, z)}`. The lower bound of `G⁻¹ + E` is that of the
premise with `K₃` doubled, `|Re ⟨v, E v⟩| ≤ e₀ ∑ ℓ⁻² ‖v‖²`
(`abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm`). -/
theorem exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (hP : ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v))) :
    ∃ K₃ κ₀ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      IsUnit (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
              (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
  obtain ⟨K₃, ϱ₁, κ₁, hK₃, hκ₁, HP⟩ := hP
  obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) a := by
    have hm : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) a := lt_min (by positivity) ha
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt hm (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : ℝ, κ₀ = min κ₁ ε := ⟨_, rfl⟩
  have hκ₀ : 0 < κ₀ := by
    rw [hκ₀def]
    exact lt_min hκ₁ hε0
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * κ₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ₀.le
      (hκ₀def.le.trans (min_le_right _ _)) 2) (by positivity)) hεs
  obtain ⟨c_g, c_K, lam, lamK, ϱ₂, hcg, hcK, hlam, hlamK, hϱ₂, H⟩ :=
    exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le ι κ
      (by omega : 1 ≤ L) ha hκ₀.le hsmall
  refine ⟨2 * K₃, κ₀, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, by positivity, hκ₀, hcg, hcK, hlam,
    hlamK, hϱ₂.trans_le (le_max_right _ _), fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL e₀ t he₀ ht ht1
      htν hbud n _ k Ω U o hgeom h4 ho ho' hU hsep E hE ↦ ?_⟩
  refine H ν ϱ hν hνl hνK ((le_max_right _ _).trans hϱ) hθ hcount hϱL (2 * K₃) e₀ t
    (by positivity) ht ht1 htν hbud n k Ω U o hgeom ho ho' hU hsep E hE fun v ↦ ?_
  have h1 := HP n k Ω o hgeom h4 ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep U
    (fun p ↦ (hU p).trans (div_le_div_of_nonneg_right (hκ₀def.le.trans (min_le_left _ _))
      (sq_nonneg _))) v
  have h2 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₃ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₃)
    rwa [mul_inv_cancel₀ (show (2 * K₃ : ℝ) ≠ 0 by positivity)] at h
  have k1 := mul_le_mul_of_nonneg_left hB hK₃.le
  have k2 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

variable (ι κ) in
/-- **The proved instance at the trivial field** (AGAINST THE PRINT, FIRST: the print's operator
is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417,
here the torus; the field is `U = 1`, so no curvature is exercised; the averages are the axial
cell sums and the line sums at `U = 1`, ANOTHER OBJECT than the print's (3.15), (3.19); `E = 0`,
so the part `Δ'(U) - Δ'_π(U)` of (3.10), (3.120) is absent; NO PRINTED COUNTERPART): the premises
of `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` at `κ₀ = 0`
hold together at `U = 1`, `E = 0`, `e₀ = 0`: with `K₃ = 2 (K + 1)` from the coercivity of the
flat gauge-fixed form (`exists_sum_mul_norm_sq_le_gaugeFixed_one`,
`sum_mul_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator_one`) and the constants of that
statement chosen from `d`, `κ`, `L` and `a`, for every `ν, ϱ` as there there is a rate `t > 0`,
chosen from `ν` and the constants only, such that on every multiscale geometry separated by `ϱ`
the operator of the `1`-forms of the torus at `U = 1` is invertible and the blocks of its scaled
inverse between the cells of the corners `y`, `z` are at most `2 K₃ e^{2 d t} e^{-t D(y, z)}`. -/
theorem exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_one_le
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∃ t : ℝ, 0 < t ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      IsUnit (multiscaleOneFormOperator univ L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a) ∧
      ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
              (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) := by
  obtain ⟨K, ϱ₁, hK, Hcoer⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ hL ha
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
      min (2 / (Fintype.card ι : ℝ)) a := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) ha
  obtain ⟨c_g, c_K, lam, lamK, ϱ₂, hcg, hcK, hlam, hlamK, hϱ₂, H⟩ :=
    exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le ι κ hL
      (κ₀ := 0) ha le_rfl hsmall
  have hK1 : (0 : ℝ) < 2 * (K + 1) := by positivity
  refine ⟨2 * (K + 1), c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, hK1, hcg, hcK, hlam, hlamK,
    hϱ₂.trans_le (le_max_right _ _), fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL ↦ ?_⟩
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hcν : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by
    positivity
  have hm : 0 ≤ a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
      Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 * Fintype.card ι * Real.exp 1 +
      Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν)) + 1 := ⟨_, rfl⟩
  have hX : 0 < X := by
    rw [hXdef]
    exact add_pos_of_nonneg_of_pos (add_nonneg (by positivity) (mul_nonneg hcν hm)) one_pos
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min (1 / 2) (min (ν / 2) ((2 * (K + 1))⁻¹ / 4 / X)) :=
    ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t ≤ 1 / 2 := by
    rw [htdef]
    exact min_le_left _ _
  have htν : t ≤ ν / 2 := by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have htX : t * X ≤ (2 * (K + 1))⁻¹ / 4 := (le_div_iff₀ hX).1 (by
    rw [htdef]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have ht2 : t ^ 2 ≤ t := pow_le_of_le_one ht0.le (ht1.trans (by norm_num)) two_ne_zero
  have hB : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 ≤ 2 * Fintype.card ι * Real.exp 1 * t :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hXt : t * X = t * (2 * Fintype.card ι * Real.exp 1 +
      Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) *
        (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν)) + 1) := by rw [hXdef]
  refine ⟨t, ht0, fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  have h := H ν ϱ hν hνl hνK ((le_max_right _ _).trans hϱ) hθ hcount hϱL (2 * (K + 1)) 0 t hK1
    ht0.le ht1 htν (by linarith) n k Ω 1 o hgeom ho ho'
    (fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]) hsep 0
    (by
      rw [Matrix.mul_zero, Matrix.zero_mul]
      have hz : ∀ y y' : ι → ZMod n,
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (0 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) y y' = 0 :=
        fun y y' ↦ l2_blockNorm_eq_zero_of_apply_eq_zero fun _ _ _ _ ↦ rfl
      exact l2_blockSchurNorm_le_of_sum_mul_le le_rfl
        (fun y ↦ by simp only [hz, mul_zero, sum_const_zero, le_refl])
        (fun y' ↦ by simp only [hz, mul_zero, sum_const_zero, le_refl]))
    (fun v ↦ by
      simp only [Matrix.submatrix_zero, Pi.zero_apply, add_zero]
      have hγ := cellBound_one_pos (ι := ι) ha
      have hQ := isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
        (U := (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))
        (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
        (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
      have h := sum_mul_norm_sq_le_re_star_dotProduct_multiscaleOneFormOperator_one hgeom ho ho'
        ha hK (Hcoer n k Ω o hgeom ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep) hγ hQ
        (isUnit_cornerGreenSq_layerCellSumMatrix univ
          (isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ)) (fun _ ↦ Iff.rfl) v
      have e : ∑ i : BondOn (univ : Finset (ι → ZMod n)) κ,
          (2 * (K + 1) * layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 =
          (2 * (K + 1))⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by rw [mul_inv (a := (2 * (K + 1) : ℝ)), mul_assoc]
      rw [e, inv_mul_le_iff₀ hK1] at h
      exact h)
  simp only [Matrix.submatrix_zero, Pi.zero_apply, add_zero] at h
  exact h

end Plaquette

section HandOff

variable [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The hand-off to statement 5 at one geometry: the block Schur norm of the scaled inverse of
the operator of record** (REDUCTION; the premise named first is the lower bound
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (G⁻¹ + E) v⟩` on `BondOn univ κ` of the operator of record
`G⁻¹ + E = multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix val val`; AGAINST THE
PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the second premise is the block Schur
bound `𝒩_ν(S M S) ≤ m₀` of a matrix `M` with `(Δ₁(U) + M).submatrix val val = G⁻¹ + E`; NO
PRINTED COUNTERPART: the bound of the inverse used for (3.132), p. 422): under the hypotheses of
`isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le` at the rate `t`, a
separation `ϱ > 1` of the domains and a rate `ν'` with `2 ν' ≤ t` and the counting condition at
`ν'`, the operator `G⁻¹ + E` is invertible and the matrix
`diag((ℓ : ℂ)⁻¹) (G⁻¹ + E)⁻¹ diag((ℓ : ℂ)⁻¹)` (the bonds grouped by the cells of their base sites;
the casts of the premise `hA` of
`Matrix.l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le`) has block Schur
norm at the rate `ν'` at most `2 K₃ e^{2 d t} κ_{ν'}`, `κ_{ν'} = layerSumConst d L ν'`, the bound
of the sums over the corners, which does not depend on the volume, the depth or the domains
(`blockSchurNorm_expWeight_layerDist_le`). -/
theorem blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {Q : Matrix (LevelBond univ L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ} {a : ℝ}
    {E M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {K₃ : ℝ}
    (h3 : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hK₃ : 0 < K₃)
    (hId : Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
        torusDiffMatrix U * (torusDiffMatrix U)ᴴ + M)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) =
      multiscaleOneFormOperator univ L k Ω U Q' Q a + E.submatrix Subtype.val Subtype.val)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {ν m₀ : ℝ} (hν : 0 < ν)
    (hM : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * M *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ m₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (htν : t ≤ ν / 2)
    (hbud : 2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
        t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) * m₀ ≤
          K₃⁻¹ / 4)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    {ν' : ℝ} (hν' : 0 < ν') (htν' : 2 * ν' ≤ t)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1)) :
    IsUnit (multiscaleOneFormOperator univ L k Ω U Q' Q a +
      E.submatrix Subtype.val Subtype.val) ∧
    (blockSchurNorm (expWeight ν' (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
      (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
        (multiscaleOneFormOperator univ L k Ω U Q' Q a +
          E.submatrix Subtype.val Subtype.val)⁻¹ *
        diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤
      2 * K₃ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L ν' := by
  have h := isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le h3 hK₃ hId
    hgeom hadj hκ₀ hU hν hM ht ht1 htν hbud
  refine ⟨h.1, ?_⟩
  simp only [← Complex.ofReal_inv]
  exact blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν' htν' hcount (by positivity)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    fun y z _ hz ↦ h.2 y z hz

end HandOff

section HandOffClass

variable [LinearOrder ι]

variable (ι κ) in
/-- **The hand-off to statement 5 at the backgrounds with small plaquettes, uniformly**
(REDUCTION; the premise named first, `hP`, is the statement of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette` at `L` and `a`, as in
`exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`;
AGAINST THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the averages are the covariant
model `layerCellSumMatrix`, `levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15),
(3.19); the part `E` is a binder whose block Schur bound `𝒩_ν(S E S) ≤ e₀` is a premise; NO
PRINTED COUNTERPART: the bound of the inverse used for (3.132), p. 422): with the constants
`K₃, κ₀, c_g, c_K, λ, λ_K, ϱ₀` of that statement, chosen before `ν, ϱ`, `e₀, t, ν'`, the volume,
the depth, the domains, the field and `E`, for every rate `ν' > 0` with `2 ν' ≤ t` and the
counting condition at `ν'`, the operator `G⁻¹ + E` at every field with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and every `E` with `𝒩_ν(S E S) ≤ e₀` is invertible and the block Schur
norm at the rate `ν'` of `diag((ℓ : ℂ)⁻¹) (G⁻¹ + E)⁻¹ diag((ℓ : ℂ)⁻¹)` is at most
`a₀ = 2 K₃ e^{2 d t} κ_{ν'}`, a number of `K₃`, `d`, `t`, `L` and `ν'` only (the form of the
premise `hA` of `Matrix.l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le`
at `M = G⁻¹ + E`, the blocks of the corners and the layer distance). -/
theorem exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (hP : ∃ K₃ ϱ₀ κ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U
            (layerCellSumMatrix o L k Ω U) (levelLineSumMatrix univ o L k Ω U) a *ᵥ v))) :
    ∃ K₃ κ₀ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t ν' : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      IsUnit (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val) ∧
      (blockSchurNorm (expWeight ν' (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
            (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤
        2 * K₃ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L ν' := by
  obtain ⟨K₃, κ₀, c_g, c_K, lam, lamK, ϱ₀, hK₃, hκ₀, hcg, hcK, hlam, hlamK, hϱ₀, H⟩ :=
    exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette
      ι κ hL ha hP
  refine ⟨K₃, κ₀, c_g, c_K, lam, lamK, ϱ₀, hK₃, hκ₀, hcg, hcK, hlam, hlamK, hϱ₀,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL e₀ t ν' he₀ ht ht1 htν hbud hν' htν' hcount' n _ k Ω U o
      hgeom h4 ho ho' hU hsep E hE ↦ ?_⟩
  have h := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL e₀ t he₀ ht ht1 htν hbud n k Ω U o hgeom h4 ho ho'
    hU hsep E hE
  refine ⟨h.1, ?_⟩
  simp only [← Complex.ofReal_inv]
  exact blockSchurNorm_expWeight_layerDist_le hgeom (hϱ₀.trans_le hϱ) hsep hν' htν' hcount'
    (by positivity)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    (fun i ↦ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block i.1.1.1)
    fun y z _ hz ↦ h.2 y z hz

end HandOffClass

end LatticeGauge.Multiscale
