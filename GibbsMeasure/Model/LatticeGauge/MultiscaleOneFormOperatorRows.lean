/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowMass

/-!
# The lower bound of the operator of the `1`-forms for rows close to the covariant line sums

For a uniformly averaging frame family (`IsUniformAveragingFrame`) on the tower torus with the bonds
of the levels, let the rows `Q` be close, row by row, to unitary images of the covariant line sums
`Q(U)`: `‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²`, and let a part
`E` satisfy `|Re ⟨w, E w⟩| ≤ e ∑ ℓ⁻² ‖w‖²`.

* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add`:
  there is `K₀ > 0`, chosen from the frame data, `C_ρ`, `L` and `a` before the volume, the
  geometry, the field, the rows and `E`, such that `∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩` on
  `BondOn univ κ` whenever `a q² N_R L² + e ≤ (4 K₀)⁻¹`, `N_R = 2 d κ_σ e^{σ (R + 1) L}`: the
  model coercivity
  (`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`),
  the defect of the rows (`sum_mul_norm_sub_mul_mulVec_sq_le_of_rows` with the block-diagonal
  matrix of the row unitaries, `Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq`) and
  `sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add`.
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup`: the same with `E`
  Hermitian in the sup form `‖(E v)(b)‖ ≤ e ℓ(b)⁻² sup_{dist(b', b) ≤ R ℓ(b)} ‖v(b')‖` in place of
  the bound of its form, and `L √#κ e` in place of `e`
  (`Multiscale.norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup`).
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_contourFrame_const_univ`: the
  hypotheses hold jointly at the frame of the print's average, the constant domains, the trivial
  field, the rows `Q(1)` and `E = 0` (premise satisfiability), and
  `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup_const_univ` the same for
  the sup form.
* `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows`: for rows that also
  read only the ball of radius `R m_c` of their corners, the operator `T(Q) + E` is invertible and
  the blocks of `S⁻¹ (T(Q) + E)⁻¹ S⁻¹` decay as `2 (4 K₀) e^{2 d t} e^{-t D}` under the budget of
  `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass`, with the mass of
  the rows from `Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows`, the
  part `E` from `Multiscale.blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`
  and the lower bound above;
  `exists_isUnit_and_blockNorm_inv_add_le_of_rows_contourFrame_const_univ`: its hypotheses hold
  jointly at the print's frame, the constant domains, the trivial field and `Q(1)`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The lower bound of the operator of the `1`-forms with rows close to the covariant line sums
and a bounded part `E`, uniformly** (REDUCTION: the row comparison and the bound of `E` are
hypotheses on the rows and on `E`; everything else proved): for a uniformly averaging frame
family `Φ` with `ε₁ > 0`, `C₀ ≥ 0`, `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2` and `a > 0`, there are
`K₀ > 0`, `ϱ₀` and `ε₂ > 0`, chosen before the volume, the geometry, the contour family, the field,
the rows and `E`, such that on every multiscale geometry as in
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`, for `R` with
`2 (R + 1) L ≤ ϱ`, a rate `σ > 0` with the counting condition, rows `Q` with
`‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` for unitaries `W_c`
(`Q(U)` the covariant line sums of the colour field) and `E` with
`|Re ⟨w, E w⟩| ≤ e ∑ ℓ⁻² ‖w‖²`, if `a q² N_R L² + e ≤ (4 K₀)⁻¹`, `N_R = 2 d κ_σ e^{σ (R + 1) L}`,
then `∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩` for every `v` on `BondOn univ κ`, `T(Q)` the
operator of the `1`-forms with the kernel of the frame and the rows `Q`. -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ ϱ₀ ε₂ : ℝ, 0 < K₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ),
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ),
      (∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        |RCLike.re (star w ⬝ᵥ (E *ᵥ w))| ≤
          e * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) + e ≤ (4 * K₀)⁻¹ →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω
            (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
            Q a + E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε
    hε hεε hU R hR σ hσ hcond Q q₂ hrows E e hE hβe v ↦ ?_⟩
  have hϱ1 : 1 < ϱ := by
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  choose V hV using hrows
  obtain ⟨W, -, hWV, hWn⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq V
  exact sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add _ _ Q
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) ha.le W
    (fun y ↦ hWn (fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) y) hK₀ hβe
    (H N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε hU)
    (fun w ↦ (mul_le_mul_of_nonneg_left (sum_mul_norm_sub_mul_mulVec_sq_le_of_rows hgeom hϱ1
      hsep R hR hσ hcond Q _ q₂ V hV W hWV w) ha.le).trans_eq (by ring)) E hE v

/-- **The lower bound of the operator of the `1`-forms with rows close to the covariant line sums
and a Hermitian part `E` in the sup form, uniformly** (REDUCTION: the row comparison, `E`
Hermitian and the sup form of `E` are hypotheses on the rows and on `E`; everything else proved):
for a uniformly averaging frame family `Φ` as in
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add`, with the
same constants `K₀ > 0`, `ϱ₀`, `ε₂ > 0`, on every geometry, field and rows as there, for every
Hermitian `E` with `‖(E v)(b)‖ ≤ e ℓ(b)⁻² sup_{dist(b', b) ≤ R ℓ(b)} ‖v(b')‖` (`e ≥ 0`, the radius
`R` of the rows), if `a q² N_R L² + L √#κ e ≤ (4 K₀)⁻¹`, `N_R = 2 d κ_σ e^{σ (R + 1) L}`, then
`∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩` for every `v` on `BondOn univ κ`: the bound
`|Re ⟨w, E w⟩| ≤ L √#κ e ∑ ℓ⁻² ‖w‖²`
(`Multiscale.norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup`, at
`ϱ ≥ 2 (R + 1) L ≥ 2 R L`) is the bound of `E` of that theorem. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ ϱ₀ ε₂ : ℝ, 0 < K₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ),
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω
            (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
            Q a + E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε
    hε hεε hU R hR σ hσ hcond Q q₂ hrows E e he hH hE1 hβe v ↦ ?_⟩
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hEf : ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      |RCLike.re (star w ⬝ᵥ (E *ᵥ w))| ≤
        L * √(Fintype.card κ) * e * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
    fun w ↦ (RCLike.abs_re_le_norm _).trans
      (norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup hgeom.one_le
        hgeom.nested hsep (Nat.cast_nonneg R) hϱR he E hH hE1 w)
  exact H N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε hU R hR σ hσ hcond Q q₂
    hrows E (L * √(Fintype.card κ) * e) hEf hβe v

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add`, jointly**:
for the frame family of the print's average in a representation `ρ`
(`exists_isUniformAveragingFrame_contourFrame`, the group `unitary B` itself), on the tower torus
of side `4 L^k` with the constant domains `Ω j = univ` (separated at every `ϱ`), at the trivial
gauge field with `ε = 0`, the rows `Q = Q(1)` (the covariant line sums themselves) with the row
unitaries `W_c = 1`, `q = 0`, `R = 0`, the rate `σ = 1`, `E = 0` and `e = 0`, all the hypotheses
hold together, for every depth `k`, every ordering `o` and every contour family `F`; the constant
`K₀ > 0` is the theorem's, chosen before `k`.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion beyond the
lower bound with some constant. The row comparison and the bound of `E` hold here with both sides
zero; at a curved background they are hypotheses on the rows and on `E`, and the separation, the
counting condition, the plaquette bound and `a q² N_R L² + e ≤ (4 K₀)⁻¹` are regime-dependent
(large `ϱ`, small `ε`, small `q` and `e`). -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L 4 k))) κ → ℂ,
        ∑ i, (layerScale L k (fun _ ↦ univ) i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L 4 k F
              (1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) x ρ))
            (levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) a +
            (0 : Matrix (((ι → ZMod (towerSize L 4 k)) × ι) × κ)
              (((ι → ZMod (towerSize L 4 k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) *ᵥ
            v)) := by
  obtain ⟨γ, ε₀, ϱ₁, -, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add hε₀ hC hCρ hρ hL ha
  refine ⟨K₀, hK₀, fun k o ho ho' F hF v ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L 4 k := ⟨4, towerSize_eq k⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hL0) hd0
  have hm := le_max_right ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L)
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (max ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L))
  have h4L : 4 * L ^ k ≤ towerSize L 4 k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm _ _).le
  refine H 4 k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L ho ho'
    (max ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L)) (le_max_left _ _) hsep F hF 1 0 le_rfl
    hε₂.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) 0 (by push_cast; linarith) 1
    one_pos (by linarith)
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) 0
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 (fun w ↦ by simp) ?_ v
  have h4 : (0 : ℝ) ≤ (4 * K₀)⁻¹ := inv_nonneg.2 (by linarith)
  simpa using h4

/-- **Witness of the hypotheses of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup`, jointly**: at the data of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_contourFrame_const_univ` (the frame of
the print's average, the tower torus of side `4 L^k`, the constant domains, the trivial field, the
rows `Q(1)` with `W_c = 1`, `q = 0`, `R = 0`, `σ = 1`) and the Hermitian part `E = 0` in the sup
form with `e = 0`, all the hypotheses hold together; the constant `K₀ > 0` is the theorem's,
chosen before `k`.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion beyond the
lower bound with some constant. `E` Hermitian and its sup form hold here with both sides zero; at a
curved background they are hypotheses on `E`, and the separation, the counting condition, the
plaquette bound and `a q² N_R L² + L √#κ e ≤ (4 K₀)⁻¹` are regime-dependent (large `ϱ`, small `ε`,
small `q` and `e`). -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L 4 k))) κ → ℂ,
        ∑ i, (layerScale L k (fun _ ↦ univ) i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))
            (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L 4 k F
              (1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B)
              (layer k (fun _ ↦ univ) c) x ρ))
            (levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) a +
            (0 : Matrix (((ι → ZMod (towerSize L 4 k)) × ι) × κ)
              (((ι → ZMod (towerSize L 4 k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) *ᵥ
            v)) := by
  obtain ⟨γ, ε₀, ϱ₁, -, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₀ hC hCρ hρ hL ha
  refine ⟨K₀, hK₀, fun k o ho ho' F hF v ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L 4 k := ⟨4, towerSize_eq k⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hL0) hd0
  have hm := le_max_right ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L)
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (max ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L))
  have h4L : 4 * L ^ k ≤ towerSize L 4 k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm _ _).le
  have h0 : ∀ b : (ι → ZMod (towerSize L 4 k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L 4 k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  refine H 4 k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L ho ho'
    (max ϱ₀ (2 * (L : ℝ) + 1 + 4 * Fintype.card ι * L)) (le_max_left _ _) hsep F hF 1 0 le_rfl
    hε₂.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) 0 (by push_cast; linarith) 1
    one_pos (by linarith)
    (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) 0
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)) ?_ v
  have h4 : (0 : ℝ) ≤ (4 * K₀)⁻¹ := inv_nonneg.2 (by linarith)
  simpa using h4

open scoped Matrix.Norms.L2Operator in
/-- **Statement 4 for a class of rows and a Hermitian part in the sup form, uniformly**
(REDUCTION: the locality of the rows, their comparison with the covariant line sums, `E` Hermitian
and the sup form of `E` are hypotheses on the rows and on `E`; everything else proved; AGAINST THE
PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985),
389, p. 417; the plaquettes only; NO PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133),
p. 422): for a uniformly averaging
frame family `Φ` with `γ, ε₁ > 0`, `C₀ ≥ 0`, `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, `L ≥ 2` and coupling
`a > 0` (the coupling of the operator, as in
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass`), there
are constants `K₀ > 0`, `c_g, c_K ≥ 0`, rates `λ, λ_K > 0`, a separation `ϱ_K > 1` and a smallness
`ε_K > 0`, chosen before the volume, the geometry, the contour family, the field, the rows and
`E`, such that for every rows `Q` reading the ball of radius `R m_c` of their corners and close to
unitary images of the covariant line sums (`q₂`), every Hermitian `E` with the sup form of radius
`R` and constant `e`, if `a q₂² N_R L² + L √#κ e ≤ (4 K₀)⁻¹` (`N_R = 2 d κ_σ e^{σ (R + 1) L}`) and
the budget of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass` holds
at `K₃ = 4 K₀`, `m_Q = y²` (`blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows`) and
`e₀ = L √#κ e e^{2 ν (R L + 2 d)} κ_ν`
(`blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup`), then
`T = G⁻¹(Q) + E` is invertible and the blocks of `S⁻¹ T⁻¹ S⁻¹` between the cells of the corners
`y`, `z` are at most `2 (4 K₀) e^{2 d t} e^{-t D(y, z)}`; the lower bound at `K₃ = 4 K₀` is
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ),
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      IsUnit (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
        E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
              E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, hcg, hcK, hlam, hlamK, hϱK, hεK, H6⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_g, c_K, lam, lamK, max ϱK ϱ₀, min εK ε₂, hK₀, hcg, hcK, hlam, hlamK,
    lt_max_of_lt_left hϱK, lt_min hεK hε₂, fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep
      F hF U ε hε hεε hU R hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ hB1 hB2a E e he hH hE1
      hβe t ht ht1 htν hbud ↦ ?_⟩
  have hϱK' : ϱK ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱK'
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep hR
    hσ hcond hν.le (fun l ↦ ρ (φ (U l))) ha.le Q hB1 hB2a
  have hE := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep (Nat.cast_nonneg R) hϱR he hν hcondν E hH hE1
  have h3 := H8 N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a E e he hH hE1 hβe
  exact H6 N K k Ω hgeom hkK hM₀ ϱ hϱK' hsep o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcondν (4 * K₀) _ _ t (by positivity) ht
    ht1 htν hbud E hE Q hQd h3

/-- **Witness of the hypotheses of
`IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows`, jointly**: for the frame
family of the print's average in a representation `ρ`
(`exists_isUniformAveragingFrame_contourFrame`, the group `unitary B` itself), on the tower torus
of side `4 L^k` with the constant domains `Ω j = univ`
(`isMultiscaleGeometry_const_univ_and_separated`), at the trivial gauge field with
`ε = 0`, the rows `Q = Q(1)` (`levelLineSumMatrix_block_eq_zero_of_lt_dist` at `R = d + 1`,
`W_c = 1`, `q₂ = 0`), `E = 0`, `e = 0`, the separation
`ϱ = max ϱ_K (max (1 + 16 d log L / min λ λ_K) (2 (d + 2) L))`, the rate
`σ = ν = min λ λ_K / 4` (`Multiscale.exists_rate_of_one_add_le`) and `t = 0`, all the hypotheses
hold together, for every depth `k`, ordering `o` and contour family `F`; `K₀ > 0` is the theorem's,
chosen before `k`; the conclusion's first conjunct is stated.
Exercises: (i) premise satisfiability only. At `t = 0` the decay conjunct is the bound `2 (4 K₀)`
of the blocks; the smallness of `q₂`, `e`, `ε`, `t` and the size of `ϱ` are regime-dependent. -/
theorem exists_isUnit_and_blockNorm_inv_add_le_of_rows_contourFrame_const_univ
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (k : ℕ) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      IsUnit (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
          (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))
          (cellKernelMatrix L k (fun _ ↦ univ) (fun c x ↦ contourFrame _ L 4 k F
            (1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B)
            (layer k (fun _ ↦ univ) c) x ρ))
          (levelLineSumMatrix univ o L k (fun _ ↦ univ)
            (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) a +
        (0 : Matrix (((ι → ZMod (towerSize L 4 k)) × ι) × κ)
          (((ι → ZMod (towerSize L 4 k)) × ι) × κ) ℂ).submatrix Subtype.val Subtype.val) := by
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha
  have hC : 0 ≤ Cρ * gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, -, -, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_rows hγ hε₀ hC hCρ hρ hL ha
  refine ⟨K₀, hK₀, fun k o ho ho' F hF ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ towerSize L 4 k := ⟨4, towerSize_eq k⟩
  have h4L : 4 * L ^ k ≤ towerSize L 4 k := by
    rw [towerSize_eq]
    exact (Nat.mul_comm _ _).le
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (max ϱK (max (1 + 16 * Fintype.card ι * Real.log L / min lam lamK)
      (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L)))
  obtain ⟨ν, hν, hνl, hνK, hθ, hcondν⟩ := Multiscale.exists_rate_of_one_add_le hd hL1' hlam hlamK
    ((le_max_left _ _).trans (le_max_right _ _))
  have h0 : ∀ b : (ι → ZMod (towerSize L 4 k)) × ι,
      euclideanField (0 : ((ι → ZMod (towerSize L 4 k)) × ι) × κ → ℂ) b = 0 := fun b ↦ by
    rw [euclideanField]
    exact WithLp.toLp_zero 2
  have hK4 : (0 : ℝ) ≤ (4 * K₀)⁻¹ := inv_nonneg.2 (mul_nonneg (by norm_num) hK₀.le)
  refine (H 4 k k (fun _ ↦ univ) o hgeom le_rfl (Nat.zero_le _) h4L ho ho' _ (le_max_left _ _)
    hsep F hF 1 0 le_rfl hεK.le (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy])
    (Fintype.card ι + 1) ((le_max_right _ _).trans (le_max_right _ _)) ν hν hcondν ν hν hνl hνK
    hθ hcondν (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (fun l ↦ ρ ((1 : LatticeLink (ι → ZMod (towerSize L 4 k)) ι → unitary B) l))) 0
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom _ c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun w ↦ by simp⟩) 0 0 le_rfl isHermitian_zero
    (fun w b ↦ by
      rw [zero_mulVec, h0 b, norm_zero]
      exact mul_nonneg (div_nonneg le_rfl (sq_nonneg _))
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)) (by simpa using hK4) 0 le_rfl
    (by norm_num) (half_pos hν).le (by simpa using div_nonneg hK4 (by norm_num : (0 : ℝ) ≤ 4))).1

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add

/-- info:
'LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_contourFrame_const_univ

/-- info:
'LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup

/-- info:
'LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup_const_univ

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows

/-- info:
'LatticeGauge.exists_isUnit_and_blockNorm_inv_add_le_of_rows_contourFrame_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isUnit_and_blockNorm_inv_add_le_of_rows_contourFrame_const_univ
