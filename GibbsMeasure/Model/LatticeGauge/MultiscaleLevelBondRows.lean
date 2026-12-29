/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourInstance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowMass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauWardKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefect

/-!
# Rows on the bonds of the levels

The class `IsLevelBondRowsOn S` of the averages `Q` of the `1`-forms on the bonds of the levels
meeting a domain `S`, read by the estimates of the constrained Green operator with Dirichlet
conditions outside `S` (T. Bałaban, CMP 99 (1985), 389, (3.15)-(3.16), (3.115), `Ω₀ = S`):
locality (`read`), one unitary per row against the covariant line sums (`near`), an entry bound
(`entry`) and `Q D G' R = 0` on `S` (`ward`). `IsLevelBondRows` is the class at `S = univ`.

* `IsLevelBondRowsOn.mulVec_torusDiffMatrix_eq_zero`: the kernel form of `ward`;
  `IsLevelBondRowsOn.mono`: the class is monotone in `|q|`.
* `mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq`: on a domain of cell
  corners `ward` holds for all rows; `isLevelBondRowsOn_levelLineSumMatrix_curved_witness`: there
  the covariant line sums are in the class on `{0}` at a curved field.
* `exists_isLevelBondRows_towerLevelLineSum_of_plaquette`: the tower block-sum averages over the
  block average (0.4) of CMP 109 (1987) are in the class at small plaquettes.
* `isLevelBondRows_levelLineSumMatrix_iff`, `isLevelBondRows_levelLineSumMatrix_one`,
  `not_isLevelBondRows_levelLineSumMatrix_curved_witness`: the covariant line sums have `read`,
  `near`, `entry` at every field, are in the class at `U = 1` and not at a curved field.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

section Class

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

open scoped Matrix.Norms.L2Operator in
/-- **Rows on the bonds of the levels on a domain `S`** at a geometry `(k, Ω)`, an axial order `o`,
a colour field `U`, a scalar averaging `Q'` with weight `a`, a radius `R`, a parameter `q` and a
constant `K_Q`: the row of each bond `c` meeting `S` reads the ball of radius `R L^{j(c)}`, is
within `q` of one unitary image of the covariant line sums, has blocks at most `K_Q L^{j(c)}`, and
`Q D G' R = 0` with Dirichlet conditions outside `S` (the matrix form of (3.115) of T. Bałaban,
CMP 99 (1985), 389, on `Ω₀ = S`). -/
structure IsLevelBondRowsOn (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (R : ℕ) (q KQ : ℝ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) : Prop where
  /-- The row of a bond reads only the ball of radius `R L^{j(c)}` of its corner. -/
  read : ∀ (c : LevelBond S L k Ω) (x : (ι → ZMod n) × ι),
    (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) →
    (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0
  /-- One unitary per row against the covariant line sums. -/
  near : ∀ c : LevelBond S L k Ω,
    ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i)))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist x.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
              ‖euclideanField v x‖ ^ 2
  /-- The colour blocks of a row are at most `K_Q L^{j(c)}`. -/
  entry : ∀ (c : LevelBond S L k Ω) (x : (ι → ZMod n) × ι),
    ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)
  /-- `Q D G' R = 0` on `S`: the matrix form of (3.115). -/
  ward : Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
      (multiscaleOperatorOn S L k Ω U Q' a)⁻¹ * multiscaleLandauProjection S L k Ω U Q' a = 0

/-- **Rows on the bonds of the levels on the torus**: `IsLevelBondRowsOn` at `S = univ`. -/
abbrev IsLevelBondRows (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (R : ℕ) (q KQ : ℝ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ) : Prop :=
  IsLevelBondRowsOn univ L k Ω o U Q' a R q KQ Q

omit [LinearOrder ι] [DecidableEq κ] in
/-- On the torus the `1`-forms of `univ` are all links: `Q↾ M↾ = Q M`. -/
theorem submatrix_bondOn_univ_mul_submatrix [DecidableEq ι] {ρ σ σ' : Type*}
    (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ) (M : Matrix (((ι → ZMod n) × ι) × κ) σ' ℂ)
    (e : σ → σ') :
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) e =
      Q * M.submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
    (p := fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n))) fun b ↦ Or.inl (mem_univ _))
    _ _ fun b ↦ rfl

omit [LinearOrder ι] in
/-- The Landau projection fixes every `y` with `Q' (G' y) = 0`. -/
theorem multiscaleLandauProjection_mulVec_eq_self_of_averageOn_mulVec_eq_zero [DecidableEq ι]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ)
    (hy : averageOn S L k Ω Q' *ᵥ ((multiscaleOperatorOn S L k Ω U Q' a)⁻¹ *ᵥ y) = 0) :
    multiscaleLandauProjection S L k Ω U Q' a *ᵥ y = y := by
  simp only [multiscaleLandauProjection, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero, sub_zero]

/-- **`ward` in the kernel form on `S`**: with `G'` invertible on `S`, `Q (D λ) = 0` for every `λ`
on the sites of `S` with `Q' λ = 0`. -/
theorem IsLevelBondRowsOn.mulVec_torusDiffMatrix_eq_zero {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (h : IsLevelBondRowsOn S L k Ω o U Q' a R q KQ Q)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q' a))
    (v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (hv : averageOn S L k Ω Q' *ᵥ v = 0) :
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *ᵥ
      ((torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ v) = 0 :=
  Matrix.forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero
    (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB))
    (multiscaleLandauProjection_mulVec_eq_self_of_averageOn_mulVec_eq_zero S U Q' a)
    (by simpa only [Matrix.mul_assoc] using h.ward) hv

/-- **`ward` in the kernel form**: with `G'` invertible, `Q (D λ) = 0` whenever `Q' λ = 0`. -/
theorem IsLevelBondRows.mulVec_torusDiffMatrix_eq_zero {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ}
    (h : IsLevelBondRows L k Ω o U Q' a R q KQ Q)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hv : averageOn univ L k Ω Q' *ᵥ v = 0) :
    Q *ᵥ ((torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) *ᵥ v) = 0 := by
  have hw := h.ward
  rw [submatrix_bondOn_univ_mul_submatrix, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((torusDiffMatrix U).submatrix id _)] at hw
  exact Matrix.forall_mulVec_eq_zero_of_mul_mul_mul_eq_zero
    (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hB))
    (multiscaleLandauProjection_mulVec_eq_self_of_averageOn_mulVec_eq_zero univ U Q' a) hw hv

/-- **The class on `S` is monotone in `|q|`**. -/
theorem IsLevelBondRowsOn.mono {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (h : IsLevelBondRowsOn S L k Ω o U Q' a R q KQ Q) {q' : ℝ} (hq : |q| ≤ |q'|) :
    IsLevelBondRowsOn S L k Ω o U Q' a R q' KQ Q :=
  ⟨h.read, fun c ↦ (h.near c).imp fun _ hW v ↦ (hW v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sq_le_sq.2 hq) (by positivity))
    (sum_nonneg fun _ _ ↦ sq_nonneg _)), h.entry, h.ward⟩

/-- **The class is monotone in `|q|`**: rows in the class at `q` are in it at every `q'` with
`|q| ≤ |q'|`. -/
theorem IsLevelBondRows.mono {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ}
    (h : IsLevelBondRows L k Ω o U Q' a R q KQ Q) {q' : ℝ} (hq : |q| ≤ |q'|) :
    IsLevelBondRows L k Ω o U Q' a R q' KQ Q :=
  IsLevelBondRowsOn.mono h hq

open scoped Matrix.Norms.L2Operator in
/-- **The covariant line sums on `S` are in the class exactly when `ward` holds on `S`**: at every
colour field they have `read` at `R = d + 1`, `near` at `q = 0` and `entry` at `K_Q = 1`. -/
theorem isLevelBondRowsOn_levelLineSumMatrix_iff {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n)) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    IsLevelBondRowsOn S L k Ω o U Q' a (Fintype.card ι + 1) 0 1
        (levelLineSumMatrix S o L k Ω U) ↔
      (levelLineSumMatrix S o L k Ω U).submatrix id
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
        (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
        (multiscaleOperatorOn S L k Ω U Q' a)⁻¹ * multiscaleLandauProjection S L k Ω U Q' a =
          0 := by
  refine ⟨fun h ↦ h.ward, fun hw ↦ ⟨fun c x hx ↦ ?_, fun c ↦ ⟨1, fun v ↦ ?_⟩, fun c x ↦ ?_, hw⟩⟩
  · refine levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom U c x ?_
    have e : ((Fintype.card ι + 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) + 1 := Nat.cast_succ _
    rw [← e]
    exact hx
  · simp [OneMemClass.coe_one, one_apply_eq_self]
  · exact norm_levelLineSumMatrix_block_le o U c x

open scoped Matrix.Norms.L2Operator in
/-- **The covariant line sums are in the class exactly when `ward` holds**: at every colour field
they have `read` at `R = d + 1`, `near` at `q = 0` and `entry` at `K_Q = 1`. -/
theorem isLevelBondRows_levelLineSumMatrix_iff {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    IsLevelBondRows L k Ω o U Q' a (Fintype.card ι + 1) 0 1
        (levelLineSumMatrix univ o L k Ω U) ↔
      (levelLineSumMatrix univ o L k Ω U).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (torusDiffMatrix U).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ *
          multiscaleLandauProjection univ L k Ω U Q' a = 0 :=
  isLevelBondRowsOn_levelLineSumMatrix_iff hgeom univ o U Q' a

/-- **The covariant line sums with the axial cell sums are in the class at `U = 1`**.
Exercises: (i) premise satisfiability only (the flat field). -/
theorem isLevelBondRows_levelLineSumMatrix_one [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι) :
    IsLevelBondRows L k Ω o
      (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (Fintype.card ι + 1) 0 1
      (levelLineSumMatrix univ o L k Ω 1) := by
  refine (isLevelBondRows_levelLineSumMatrix_iff hgeom o 1 _ 1).2 ?_
  rw [submatrix_bondOn_univ_mul_submatrix]
  exact levelLineSumMatrix_one_mul_torusDiff_mul_inv_mul_landau (κ := κ) hgeom o

/-- **On a domain of cell corners the axial cell sum is the identity**: `(Q' λ)(c, i) = λ(c, i)`
for every corner `c` of `S`. -/
theorem averageOn_layerCellSumMatrix_mulVec_of_forall_layerCorner_eq {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x = x) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (c : CornerIndex L k Ω S κ) :
    (averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l) c = l ⟨c.1, c.2.2⟩ := by
  have hc : layerCorner L k Ω c.1.1 = c.1.1 := c.2.1
  simp only [averageOn, mulVec, dotProduct, submatrix_apply]
  rw [Fintype.sum_eq_single ⟨c.1, c.2.2⟩]
  · simp [layerCellSumMatrix, hc, layerTransport_of_layerCorner_eq U hc]
  · intro y hy
    by_cases hxy : y.1.1 = c.1.1
    · have hiy : c.1.2 ≠ y.1.2 := fun hi ↦ hy (Subtype.ext (Prod.ext hxy hi.symm))
      simp [layerCellSumMatrix, hxy, hc, layerTransport_of_layerCorner_eq U hc, hiy]
    · have hne : layerCorner L k Ω y.1.1 ≠ c.1.1 := by
        rw [hS y.1.1 y.2]
        exact hxy
      simp [layerCellSumMatrix, hne]

/-- **`Q D G' R = 0` on a domain of cell corners**, for all rows `Q` and every field: there the
axial cell sum is the identity, so `G' R = 0` (and `G'⁻¹ = 0` where `G'` is singular). -/
theorem mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq {ρ : Type*}
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∈ S, layerCorner L k Ω x = x) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ) :
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
      (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
        multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a = 0 := by
  by_cases hB : IsUnit (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ fun h ↦ hB ((isUnit_iff_isUnit_det _).2 h),
      Matrix.mul_zero, Matrix.zero_mul]
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection S U
    (layerCellSumMatrix o L k Ω U) a (isUnit_cornerGreenSq_layerCellSumMatrix S hB)
  have hG : (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
      multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
    have hy0 : averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ
        ((multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ
          (multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ w)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    generalize (multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ
      (multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ w) = l at hy0 ⊢
    funext y
    exact (averageOn_layerCellSumMatrix_mulVec_of_forall_layerCorner_eq hS o U l
      ⟨y.1, hS y.1.1 y.2, y.2⟩).symm.trans (congrFun hy0 _)
  rw [Matrix.mul_assoc, hG, Matrix.mul_zero]

end Class

section Instance

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The carrier's averages are in the class at small plaquettes**: the tower block-sum averages of
the contour family over the block average (0.4) of CMP 109 (1987) (a reading of (3.15) of CMP 99
(1985), 389, on all links of the torus, `L ≥ 3`), with the cell kernel of `gaugeAverageKernel`, at
`R = 2 (d + 1) L` and every `q > 0`, the constants first: conclusions (1)-(4) of
`exists_towerLevelLineSum_rows_of_plaquette`. -/
theorem exists_isLevelBondRows_towerLevelLineSum_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q := by
  obtain ⟨KQ, _CΞ, hKQ, -, H⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  refine ⟨KQ, hKQ, fun q hq ↦ ?_⟩
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H'⟩ := H q hq
  refine ⟨α₁, ϱ₂, ν₁, hα₁, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW Q hQ ↦ ?_⟩
  have h := H' N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW Q hQ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Instance

section Witness

/-- `z = (262143 + 1024 i) / 262145` is unitary, `z ≠ 1` and `‖z - 1‖ ≤ 1 / 128`. -/
theorem exists_unitary_ne_one_norm_sub_one_le :
    ∃ z : unitary ℂ, (z : ℂ) ≠ 1 ∧ ‖(z : ℂ) - 1‖ ≤ 1 / 128 := by
  have hz : (⟨262143 / 262145, 1024 / 262145⟩ : ℂ) ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    constructor <;> apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, Complex.star_def]
  refine ⟨⟨_, hz⟩, fun h ↦ ?_, ?_⟩
  · have h2 := congrArg Complex.im h
    norm_num at h2
  · have e : (⟨262143 / 262145, 1024 / 262145⟩ : ℂ) - 1 = ⟨-2 / 262145, 1024 / 262145⟩ :=
      Complex.ext (by norm_num) (by norm_num)
    change ‖(⟨262143 / 262145, 1024 / 262145⟩ : ℂ) - 1‖ ≤ 1 / 128
    rw [e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_neg (by norm_num : (-2 / 262145 : ℝ) < 0),
      abs_of_pos (by norm_num : (0 : ℝ) < 1024 / 262145)]
    norm_num

/-- **`ward` is independent of `read`, `near` and `entry`**. Exercises: (iii) non-degeneracy (the
plaquette at the origin is not `1`, stated here). On `(ℤ/4)²`, `L = 2`, depth one, colour space
`ℂ`, at the field equal to a phase `z ≠ 1` on one link and to `1` elsewhere, the covariant line
sums with the axial cell sums are not in the class: the line sum of `D λ`, `λ = δ_{(0,2)} -
δ_{(1,2)}` (its cell sums vanish), on the bond of level one from `0` along `e₁` is `1 - z`. -/
theorem not_isLevelBondRows_levelLineSumMatrix_curved_witness :
    ∃ U : LatticeLink (Fin 2 → ZMod 4) (Fin 2) →
        unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      (∀ p : LatticePlaquette (Fin 2 → ZMod 4) (Fin 2),
        ‖((plaquetteHolonomy (Pi.single · 1) U p :
            unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
          EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - 1‖ ≤ 1 / 32) ∧
      ¬ IsLevelBondRows 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) [0, 1] U
        (layerCellSumMatrix [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) 1
        (Fintype.card (Fin 2) + 1) 0 1
        (levelLineSumMatrix univ [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) := by
  obtain ⟨z, hz1, hz⟩ := exists_unitary_ne_one_norm_sub_one_le
  obtain ⟨u, hu⟩ : ∃ u : unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      u = z • 1 := ⟨_, rfl⟩
  have hu1 : ((u : unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
      EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) = (z : ℂ) • 1 := by
    rw [hu, Unitary.coe_smul, OneMemClass.coe_one]
    rfl
  obtain ⟨U, hU⟩ : ∃ U : LatticeLink (Fin 2 → ZMod 4) (Fin 2) →
      unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      U = fun l ↦ if l = ⟨0, 0⟩ then u else 1 := ⟨_, rfl⟩
  have hgeom : IsMultiscaleGeometry 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) :=
    isMultiscaleGeometry_const_univ (by norm_num) (by norm_num)
  -- every link is within `1/128` of `1`, every plaquette within `1/32`
  have hlink : ∀ l, ‖((U l : unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
      EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - 1‖ ≤ 1 / 128 := by
    intro l
    rw [hU]
    dsimp only
    split_ifs
    · rw [hu1]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      have hx : ((z : ℂ) • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - 1) x =
          ((z : ℂ) - 1) • x := by
        simp [sub_smul]
      rw [hx, _root_.norm_smul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg x)
    · rw [OneMemClass.coe_one, sub_self, _root_.norm_zero]
      norm_num
  have hplaq : ∀ p : LatticePlaquette (Fin 2 → ZMod 4) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
        EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - 1‖ ≤ 1 / 32 := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_four_mul (Pi.single · 1) U hlink p).trans
      (by norm_num)
  -- the sites
  have hlink1 : ∀ y : Fin 2 → ZMod 4, U ⟨y, 1⟩ = 1 := fun y ↦ by
    rw [hU]
    exact ite_eq_right fun h ↦ absurd (congrArg LatticeLink.dir h) (by decide : ¬ ((1 : Fin 2) = 0))
  have hlink0 : U ⟨0, 0⟩ = u := by
    rw [hU]
    exact ite_eq_left rfl
  have hlinkS : U ⟨![0, 2], 0⟩ = 1 := by
    rw [hU]
    exact ite_eq_right (by decide)
  have hline : ∀ (x : Fin 2 → ZMod 4) (t : ℕ), lineTransport U x 1 t = 1 := by
    intro x t
    induction t with
    | zero => rfl
    | succ t ih => rw [lineTransport_succ, ih, one_mul, hlink1]
  obtain ⟨lam, hlam⟩ : ∃ lam : {x : (Fin 2 → ZMod 4) × Fin 1 //
      x.1 ∈ (univ : Finset (Fin 2 → ZMod 4))} → ℂ,
      lam = fun x ↦ if x.1.1 = ![0, 2] then 1 else if x.1.1 = ![1, 2] then -1 else 0 :=
    ⟨_, rfl⟩
  have hs12 : (![1, 2] : Fin 2 → ZMod 4) ≠ ![0, 2] := by decide
  have hw0 : ∀ x : Fin 2 → ZMod 4, x ≠ ![0, 2] → x ≠ ![1, 2] →
      euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) x = 0 := fun x h1 h2 ↦ by
    ext i
    simp +decide [euclideanField, hlam, h1, h2]
  have hw2 : euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![1, 2] =
      -euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![0, 2] := by
    ext i
    simp +decide [euclideanField, hlam, hs12]
  have he0 : (euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![0, 2]) 0 = 1 := by
    simp +decide [euclideanField, hlam]
  -- the cell sums of `λ` vanish
  have hT02 : blockTransport [0, 1] 2 1 U ![1, 2] = 1 := by
    rw [blockTransport, show blockCorner 2 1 (![1, 2] : Fin 2 → ZMod 4) = ![0, 2] by decide,
      show (axialWord [0, 1] fun μ ↦ ((((![1, 2] : Fin 2 → ZMod 4) μ -
        (![0, 2] : Fin 2 → ZMod 4) μ).val : ℕ) : ℤ)) = [(0, true)] by decide,
      pathHolonomy_singleton]
    change U ⟨![0, 2], 0⟩ = 1
    exact hlinkS
  have hT0 : ∀ x : Fin 2 → ZMod 4, blockCorner 2 1 x = x → blockTransport [0, 1] 2 1 U x = 1 := by
    intro x hx
    rw [blockTransport, hx]
    simp [axialWord]
  have hlamQ : averageOn univ 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4)))
      (layerCellSumMatrix [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) *ᵥ lam = 0 := by
    refine (averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff [0, 1] U lam).2 fun c _ ↦ ?_
    simp only [layerCorner_const_univ]
    by_cases hcs : c = ![0, 2]
    · subst hcs
      rw [Finset.sum_eq_add (![0, 2]) (![1, 2]) hs12.symm
        (fun x _ hx ↦ by rw [hw0 x hx.1 hx.2, map_zero])
        (fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, by decide⟩) h)
        (fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, by decide⟩) h), hw2, map_neg]
      simp only [layerTransport_eq_blockTransport, layer_const_univ]
      rw [hT0 ![0, 2] (by decide), hT02, OneMemClass.coe_one, one_apply_eq_self, add_neg_cancel]
    · refine sum_eq_zero fun x hx ↦ ?_
      have hx' := (mem_filter.1 hx).2
      have h1 : x ≠ ![0, 2] := fun h ↦ hcs (by rw [← hx', h]; decide)
      have h2 : x ≠ ![1, 2] := fun h ↦ hcs (by rw [← hx', h]; decide)
      rw [hw0 x h1 h2, map_zero]
  -- `G'` is invertible
  have hγ : 0 < cellBound (Fintype.card (Fin 2)) (1 / 2) 1 (1 / 8) := by
    unfold cellBound
    norm_num
  have hscale : ∀ c : Fin 2 → ZMod 4,
      layerScale 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) c = 2 := fun c ↦ by
    rw [layerScale, layer_const_univ]
    norm_num
  have hB : IsUnit (multiscaleOperatorOn univ 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U
      (layerCellSumMatrix [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) 1) :=
    isUnit_multiscaleOperatorOn hgeom zero_le_one hγ
      (isCellAverage_layerCellSumMatrix hgeom (by decide) (by decide)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (fun c _ p _ ↦ by rw [hscale c]; exact (hplaq p).trans (by norm_num))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) zero_le_one) univ
  -- the line sum of `D λ` on the bond of level one from the origin along `e₁`
  have hval : levelLineSum [0, 1] 2 1 U
      (torusDiffMatrix U *ᵥ fun y ↦ lam ⟨y, mem_univ y.1⟩) 0 1 =
        (1 - (z : ℂ)) • euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![0, 2] := by
    rw [levelLineSum_torusDiffMatrix_mulVec]
    have hblock : levelBlockSum [0, 1] 2 1 U (fun y ↦ lam ⟨y, mem_univ y.1⟩) 0 = 0 := by
      unfold levelBlockSum
      refine sum_eq_zero fun x hx ↦ ?_
      have hx' := (mem_filter.1 hx).2
      have h1 : x ≠ ![0, 2] := fun h ↦ absurd hx' (by rw [h]; decide)
      have h2 : x ≠ ![1, 2] := fun h ↦ absurd hx' (by rw [h]; decide)
      rw [hw0 x h1 h2, map_zero]
    have hshift : ∀ x : Fin 2 → ZMod 4, x ≠ ![0, 0] → x ≠ ![1, 0] →
        euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩)
          (x + (2 ^ 1 : ℕ) • (Pi.single 1 1 : Fin 2 → ZMod 4)) = 0 := by
      intro x h1 h2
      refine hw0 _ (fun h ↦ h1 ?_) (fun h ↦ h2 ?_)
      · rw [← add_sub_cancel_right x ((2 ^ 1 : ℕ) • (Pi.single 1 1 : Fin 2 → ZMod 4)), h]
        decide
      · rw [← add_sub_cancel_right x ((2 ^ 1 : ℕ) • (Pi.single 1 1 : Fin 2 → ZMod 4)), h]
        decide
    rw [hblock, sub_zero, Finset.sum_eq_add (![0, 0]) (![1, 0]) (by decide)
      (fun x _ hx ↦ by rw [hshift x hx.1 hx.2, map_zero])
      (fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, by decide⟩) h)
      (fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, by decide⟩) h)]
    rw [show (![0, 0] : Fin 2 → ZMod 4) + (2 ^ 1 : ℕ) • (Pi.single 1 1 : Fin 2 → ZMod 4) =
        ![0, 2] by decide,
      show (![1, 0] : Fin 2 → ZMod 4) + (2 ^ 1 : ℕ) • (Pi.single 1 1 : Fin 2 → ZMod 4) =
        ![1, 2] by decide, hline, hline, mul_one, mul_one, hT0 ![0, 0] (by decide), hw2]
    have hT10 : blockTransport [0, 1] 2 1 U ![1, 0] = u := by
      rw [blockTransport, show blockCorner 2 1 (![1, 0] : Fin 2 → ZMod 4) = 0 by decide,
        show (axialWord [0, 1] fun μ ↦ ((((![1, 0] : Fin 2 → ZMod 4) μ -
          (0 : Fin 2 → ZMod 4) μ).val : ℕ) : ℤ)) = [(0, true)] by decide,
        pathHolonomy_singleton]
      change U ⟨0, 0⟩ = u
      exact hlink0
    have hs : ((z : ℂ) • (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))
        (euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![0, 2]) =
        (z : ℂ) • euclideanField (fun y ↦ lam ⟨y, mem_univ y.1⟩) ![0, 2] := by
      simp
    rw [hT10, hu1, OneMemClass.coe_one, one_apply_eq_self, map_neg, sub_smul, one_smul, hs,
      sub_eq_add_neg]
  have hnot : ¬ IsLevelBondRows 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) [0, 1] U
      (layerCellSumMatrix [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) 1
      (Fintype.card (Fin 2) + 1) 0 1
      (levelLineSumMatrix univ [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) := by
    intro hrows
    have hc0 : IsLevelBond (univ : Finset (Fin 2 → ZMod 4)) 2 1
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) ((⟨1, by decide⟩ : Fin (1 + 1)) : ℕ) 0 1 := by
      unfold IsLevelBond
      exact ⟨by decide, fun x _ ↦ (layer_const_univ 1 x).le,
        fun x _ ↦ (layer_const_univ 1 x).le, Or.inl (layer_const_univ 1 0), Or.inl (mem_univ _)⟩
    have hQD : levelLineSumMatrix univ [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U *ᵥ
        ((torusDiffMatrix U).submatrix id (Subtype.val : {x : (Fin 2 → ZMod 4) × Fin 1 //
          x.1 ∈ (univ : Finset (Fin 2 → ZMod 4))} → (Fin 2 → ZMod 4) × Fin 1) *ᵥ lam) = 0 :=
      hrows.mulVec_torusDiffMatrix_eq_zero hB lam hlamQ
    have key := congrFun hQD
      ((⟨((⟨1, by decide⟩, 0), 1), hc0⟩ : LevelBond (univ : Finset (Fin 2 → ZMod 4)) 2 1
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4)))), 0)
    rw [submatrix_mulVec_univ, levelLineSumMatrix_mulVec, Pi.zero_apply] at key
    dsimp only at key
    rw [hval, PiLp.smul_apply, he0, smul_eq_mul, mul_one, sub_eq_zero] at key
    exact hz1 key.symm
  refine ⟨U, ?_, hplaq, hnot⟩
  rw [hU, plaquetteHolonomy_single_link_eq (m := 4) (by decide) u]
  intro hu0
  apply hnot
  have hU1 : U = 1 := by
    rw [hU, hu0]
    funext l
    simp
  rw [hU1]
  exact isLevelBondRows_levelLineSumMatrix_one hgeom [0, 1]

/-- **The covariant line sums are in the class on a proper domain at a curved field**: on
`(ℤ/4)²`, `L = 2`, depth one, colour space `ℂ`, at the field of
`not_isLevelBondRows_levelLineSumMatrix_curved_witness` (whose line sums are not in the class on
the torus), the line sums of the bonds meeting `S = {0}` with the axial cell sums are in the
class on `S`. Exercises: (iii) non-degeneracy: the plaquette at `0 ∈ S` is not `1` and `S` has
bonds (stated); (i) premise satisfiability for `ward`: `S` is a domain of cell corners, where
`G' R = 0` at every field. -/
theorem isLevelBondRowsOn_levelLineSumMatrix_curved_witness :
    ∃ U : LatticeLink (Fin 2 → ZMod 4) (Fin 2) →
        unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
      ({0} : Finset (Fin 2 → ZMod 4)) ≠ univ ∧
      Nonempty (LevelBond ({0} : Finset (Fin 2 → ZMod 4)) 2 1
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4)))) ∧
      IsLevelBondRowsOn {0} 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) [0, 1] U
        (layerCellSumMatrix [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) 1
        (Fintype.card (Fin 2) + 1) 0 1
        (levelLineSumMatrix {0} [0, 1] 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) U) := by
  obtain ⟨U, hU, -, -⟩ := not_isLevelBondRows_levelLineSumMatrix_curved_witness
  have hgeom : IsMultiscaleGeometry 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) :=
    isMultiscaleGeometry_const_univ (by norm_num) (by norm_num)
  have hS : ∀ x ∈ ({0} : Finset (Fin 2 → ZMod 4)),
      layerCorner 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) x = x := fun x hx ↦ by
    rw [mem_singleton.1 hx, layerCorner_const_univ]
    decide
  have hc0 : IsLevelBond ({0} : Finset (Fin 2 → ZMod 4)) 2 1
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod 4))) ((⟨1, by decide⟩ : Fin (1 + 1)) : ℕ) 0 1 := by
    unfold IsLevelBond
    exact ⟨by decide, fun x _ ↦ (layer_const_univ 1 x).le,
      fun x _ ↦ (layer_const_univ 1 x).le, Or.inl (layer_const_univ 1 0),
      Or.inl (mem_singleton_self _)⟩
  refine ⟨U, hU, fun h ↦ ?_, ⟨⟨((⟨1, by decide⟩, 0), 1), hc0⟩⟩,
    (isLevelBondRowsOn_levelLineSumMatrix_iff hgeom _ [0, 1] U _ 1).2
      (mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq hS [0, 1] U 1 _)⟩
  exact absurd (mem_singleton.1 (Finset.eq_univ_iff_forall.1 h ![1, 0])) (by decide)

end Witness

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.submatrix_bondOn_univ_mul_submatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.submatrix_bondOn_univ_mul_submatrix

/-- info:
'LatticeGauge.Multiscale.multiscaleLandauProjection_mulVec_eq_self_of_averageOn_mulVec_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleLandauProjection_mulVec_eq_self_of_averageOn_mulVec_eq_zero

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRows.mulVec_torusDiffMatrix_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRows.mulVec_torusDiffMatrix_eq_zero

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRows.mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRows.mono

/-- info:
'LatticeGauge.Multiscale.isLevelBondRows_levelLineSumMatrix_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isLevelBondRows_levelLineSumMatrix_iff

/-- info:
'LatticeGauge.Multiscale.isLevelBondRows_levelLineSumMatrix_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isLevelBondRows_levelLineSumMatrix_one

/-- info:
'LatticeGauge.Multiscale.exists_isLevelBondRows_towerLevelLineSum_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_isLevelBondRows_towerLevelLineSum_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_unitary_ne_one_norm_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_unitary_ne_one_norm_sub_one_le

/-- info:
'LatticeGauge.Multiscale.not_isLevelBondRows_levelLineSumMatrix_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.not_isLevelBondRows_levelLineSumMatrix_curved_witness

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRowsOn.mulVec_torusDiffMatrix_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRowsOn.mulVec_torusDiffMatrix_eq_zero

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRowsOn.mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRowsOn.mono

/-- info:
'LatticeGauge.Multiscale.isLevelBondRowsOn_levelLineSumMatrix_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isLevelBondRowsOn_levelLineSumMatrix_iff

/-- info:
'LatticeGauge.Multiscale.averageOn_layerCellSumMatrix_mulVec_of_forall_layerCorner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.averageOn_layerCellSumMatrix_mulVec_of_forall_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_forall_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.isLevelBondRowsOn_levelLineSumMatrix_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isLevelBondRowsOn_levelLineSumMatrix_curved_witness
