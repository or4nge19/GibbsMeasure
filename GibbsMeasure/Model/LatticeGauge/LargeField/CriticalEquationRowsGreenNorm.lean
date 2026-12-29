/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenGradientWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSecondJet

/-!
# The constrained Green operator of the pulled form in the norms (115) and (97) of CMP 102

T. Bałaban, CMP 102 (1985), 277, (117): the operator `𝔊` of (111) maps the norm `|·|_(-3)` of
(97) to the norm `max {|·|_(-1), |∇ ·|_(-2)}` of (115) (from CMP 99, Theorem 3.13). For the
constrained Green operator `𝔊₀ = (1 - H_π Qb) G - P Pᴴ` of the pulled form at `Δ_π^{(2)} = 0`,
lifted to the link fields by `Matrix.toLin` in the bases `levelComplexBasis b K`:

* `toLin_levelComplexBasis_apply`, `unitaryConj_toLin_levelComplexBasis_sub_eq`: the values and
  the covariant differences of such a lift;
* `norm_ofFun_toLin_submatrix_covariantGradScaling_le`: the operator bound of the lift of a matrix
  on the bond coordinates from its value and covariant-difference bounds on `|·|_(-3)`;
* `exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le`: `‖𝔊₀ w‖ ≤ (C₀ + C₁ ε_J) |w|_(-3)`.
* `norm_ofFun_toLin_pullbackGauge_constrainedGreen_le_curved_witness`: its hypotheses and
  conclusion at a curved background.

Readings as in `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Lift

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The lift of a matrix on the link coordinates**: `Matrix.toLin` in the bases
`levelComplexBasis b K` is `Y(l) = ∑_a (M c(w))(l, a) b_a`, `c(w)` the coordinates of `w`. -/
theorem toLin_levelComplexBasis_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    [NeZero N] (M : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℂ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M w l =
      ∑ a, (M *ᵥ fun q : levelCoordIndex ι κ L N K ↦ b.ofSelfAdjoint.repr (w q.1) q.2) (l, a) •
        (b a : A) := by
  have h := LinearMap.toMatrix_mulVec_repr (levelComplexBasis b K) (levelComplexBasis b K)
    (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M) w
  rw [LinearMap.toMatrix_toLin] at h
  have hw : ⇑((levelComplexBasis b K).repr w) =
      fun q : levelCoordIndex ι κ L N K ↦ b.ofSelfAdjoint.repr (w q.1) q.2 :=
    funext fun q ↦ levelComplexBasis_repr_apply b K w q
  rw [hw] at h
  rw [← b.ofSelfAdjoint.sum_repr
    (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M w l)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h, levelComplexBasis_repr_apply, Module.Basis.ofSelfAdjoint_apply]

/-- **The covariant difference of a lift is a lift of the covariant difference**: the forward
covariant difference `W(x, ν) Y(x + e_ν, μ) W(x, ν)⋆ - Y(x, μ)` of `Y = toLin M w` is
`∑_a (D (M c(w))(·, μ))((x, ν), a) b_a`, `D = torusDiffMatrix (Ad ∘ W)`. -/
theorem unitaryConj_toLin_levelComplexBasis_sub_eq (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) {N K : ℕ} [NeZero N]
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (M : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℂ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (x : ι → ZMod (towerSize L N K))
    (μ ν : ι) :
    unitaryConj (W ⟨x, ν⟩) (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M w
        ⟨x + Pi.single ν 1, μ⟩) -
        Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M w ⟨x, μ⟩ =
      ∑ a, (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ
        fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (M *ᵥ fun q : levelCoordIndex ι κ L N K ↦
          b.ofSelfAdjoint.repr (w q.1) q.2) (⟨s.1, μ⟩, s.2)) ((x, ν), a) • (b a : A) := by
  have h := sum_smul_covariantDiffMatrix b τ hτ hb
    (fun μ' ↦ (Pi.single μ' 1 : ι → ZMod (towerSize L N K))) W
    (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (M *ᵥ fun q : levelCoordIndex ι κ L N K ↦
      b.ofSelfAdjoint.repr (w q.1) q.2) (⟨s.1, μ⟩, s.2)) x ν
  rw [CubicalCochain.covariantFwdDiff_apply] at h
  rw [toLin_levelComplexBasis_apply, toLin_levelComplexBasis_apply]
  exact h.symm

omit [DecidableEq κ] in
/-- `‖∑_a v(x, a) b_a‖ ≤ (∑_a ‖b_a‖) ‖v(x, ·)‖`. -/
theorem norm_sum_smul_le_mul_norm_euclideanField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (b : κ → E) {X : Type*}
    (v : X × κ → ℂ) (x : X) :
    ‖∑ a, v (x, a) • b a‖ ≤ (∑ a, ‖b a‖) * ‖euclideanField v x‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [norm_smul, mul_comm ‖v (x, a)‖]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (euclideanField v x) a) (norm_nonneg _)

omit [DecidableEq κ] in
/-- Synthesis in a real basis of the self-adjoint part. -/
theorem norm_sum_smul_ofSelfAdjoint_le (b : Module.Basis κ ℝ (selfAdjoint A)) {X : Type*}
    (v : X × κ → ℂ) (x : X) :
    ‖∑ a, v (x, a) • (b a : A)‖ ≤ (∑ a, ‖(b a : A)‖) * ‖euclideanField v x‖ :=
  norm_sum_smul_le_mul_norm_euclideanField (fun i ↦ (b i : A)) v x

omit [DecidableEq κ] in
/-- `‖(c_a(w(x)))_a‖ ≤ #κ C_b ‖w(x)‖` for the coordinates `c_a` in `b.ofSelfAdjoint`. -/
theorem norm_euclideanField_ofSelfAdjoint_repr_le [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {X : Type*} (w : X → A) (x : X) :
    ‖euclideanField (fun r : X × κ ↦ b.ofSelfAdjoint.repr (w r.1) r.2) x‖ ≤
      Fintype.card κ * (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) *
        ‖w x‖ := by
  refine (norm_euclideanField_le_sum _ x).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ norm_ofSelfAdjoint_repr_le b (w x) i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

omit [LinearOrder ι] [DecidableEq κ] in
/-- **Bond coordinates read on the link coordinates**: for a matrix `G` on the bond coordinates
and `f c = ((c.1.site, c.1.dir), c.2)`, `(G.submatrix f f) v` at `c` is `G (v ∘ f⁻¹)` at `f c`. -/
theorem submatrix_linkCoord_mulVec_apply {X : Type*} [Fintype X]
    (G : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ) (v : LatticeLink X ι × κ → ℂ)
    (c : LatticeLink X ι × κ) :
    (G.submatrix (fun c : LatticeLink X ι × κ ↦ ((c.1.site, c.1.dir), c.2))
        (fun c : LatticeLink X ι × κ ↦ ((c.1.site, c.1.dir), c.2)) *ᵥ v) c =
      (G *ᵥ fun r ↦ v (⟨r.1.1, r.1.2⟩, r.2)) ((c.1.site, c.1.dir), c.2) :=
  congrFun (submatrix_mulVec_equiv G v (fun c : LatticeLink X ι × κ ↦ ((c.1.site, c.1.dir), c.2))
    (LatticeLink.equivProd.prodCongr (Equiv.refl κ))) c

section Subspace

variable {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤)
  (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)

local notation "𝒱" W:arg h:arg => fun l ↦
  LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (h l)) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τ) hτ hb (h l))

/-- **The norm (115) of a field from the bounds of its coordinates**: the field
`Y(l) = ∑_a u(l, a) b_a` with `|u(x, ν)| ≤ B ℓ(x)⁻¹` and `|D_{μ'} u(·, ν)(x)| ≤ B' ℓ(x)⁻²` has
`‖Y‖ ≤ (∑_a ‖b_a‖) (L B + L² B')` in the norm of `covariantGradScaling` at the weights
`L^{j(l)}`, `L^{2 j(l)}` (`pow_linkLayer_le_mul_layerScale`). -/
theorem norm_ofFun_covariantGradScaling_sum_smul_le_of_conjRep
    {N K k : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hv : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField u (x, ν)‖ ≤ B * (layerScale L k Ω x)⁻¹)
    (hg : ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
      ‖euclideanField (torusDiffMatrix (𝒱 W hW) *ᵥ
        fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u ((s.1, ν₁), s.2)) (x, μ')‖ ≤
        B' * (layerScale L k Ω x ^ 2)⁻¹) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _))
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ a, u ((l.site, l.dir), a) • (b a : A))‖ ≤
      (∑ a, ‖(b a : A)‖) * (L * B + L ^ 2 * B') := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hSb0 : 0 ≤ ∑ a, ‖(b a : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBp : 0 ≤ (∑ a, ‖(b a : A)‖) * (L * B + L ^ 2 * B') := by positivity
  refine (ScaledSup.norm_le_iff hBp).2 ⟨fun l ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨x, ν⟩ := l
    have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
    have hlink := pow_linkLayer_le_mul_layerScale hgeom hsep hϱ ⟨x, ν⟩
    have hY : ‖∑ a, u ((x, ν), a) • (b a : A)‖ ≤
        (∑ a, ‖(b a : A)‖) * (B * (layerScale L k Ω x)⁻¹) :=
      (norm_sum_smul_le_mul_norm_euclideanField (fun i ↦ (b i : A)) u (x, ν)).trans
        (mul_le_mul_of_nonneg_left (hv x ν) hSb0)
    refine (mul_le_mul hlink hY (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg L) hx.le)).trans ?_
    have e1 : (L : ℝ) * layerScale L k Ω x * ((∑ a, ‖(b a : A)‖) *
        (B * (layerScale L k Ω x)⁻¹)) = (∑ a, ‖(b a : A)‖) * (L * B) := by
      calc _ = (∑ a, ‖(b a : A)‖) * (L * B) *
            (layerScale L k Ω x * (layerScale L k Ω x)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hx.ne', mul_one]
    rw [e1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hSb0
  · obtain ⟨⟨x, μ⟩, ν⟩ := d
    have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
    have hlink := pow_linkLayer_le_mul_layerScale hgeom hsep hϱ ⟨x, μ⟩
    let v := fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u ((s.1, μ), s.2)
    have h := euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1) (𝒱 W hW) v x ν
    have hu := Unitary.sum_smul_toEuclideanUnitary_of_apply
      ((Unitary.conjRep ℝ A (W ⟨x, ν⟩)).restrict (hW ⟨x, ν⟩)) (W ⟨x, ν⟩) (fun _ ↦ rfl) b
      (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τ) hτ hb (hW ⟨x, ν⟩))
      (euclideanField v (x + Pi.single ν 1))
    have hY : ‖unitaryConj (W ⟨x, ν⟩) (∑ a, u ((x + Pi.single ν 1, μ), a) • (b a : A)) -
        ∑ a, u ((x, μ), a) • (b a : A)‖ ≤
          (∑ a, ‖(b a : A)‖) * (B' * (layerScale L k Ω x ^ 2)⁻¹) := by
      have h' : unitaryConj (W ⟨x, ν⟩) (∑ a, u ((x + Pi.single ν 1, μ), a) • (b a : A)) -
          ∑ a, u ((x, μ), a) • (b a : A) =
            ∑ a, (torusDiffMatrix (𝒱 W hW) *ᵥ
              fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u ((s.1, μ), s.2)) ((x, ν), a) •
                (b a : A) := by
        have hh := congrArg (fun z : EuclideanSpace ℂ κ ↦ ∑ i, z i • (b i : A)) h
        simp only [PiLp.sub_apply, sub_smul, sum_sub_distrib] at hh
        exact (hh.trans (congrArg (fun t ↦ t - ∑ i, euclideanField v x i • (b i : A)) hu)).symm
      rw [h']
      exact (norm_sum_smul_le_mul_norm_euclideanField (fun i ↦ (b i : A)) _ (x, ν)).trans
        (mul_le_mul_of_nonneg_left (hg x μ ν) hSb0)
    have hl2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg L) _) hlink 2
    refine (mul_le_mul hl2 hY (norm_nonneg _) (by positivity)).trans ?_
    have e1 : ((L : ℝ) * layerScale L k Ω x) ^ 2 * ((∑ a, ‖(b a : A)‖) *
        (B' * (layerScale L k Ω x ^ 2)⁻¹)) = (∑ a, ‖(b a : A)‖) * (L ^ 2 * B') := by
      calc _ = (∑ a, ‖(b a : A)‖) * (L ^ 2 * B') *
            (layerScale L k Ω x ^ 2 * (layerScale L k Ω x ^ 2)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_pos hx 2).ne', mul_one]
    rw [e1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hSb0

/-- The order-three source norm controls the scaled value and covariant gradient of a
matrix lift. The source coordinates may be taken by trace on a proper invariant subspace.
The representation cost is fixed independently of the size and depth of the lattice. -/
theorem norm_ofFun_covariantGradScaling_mulVec_le_of_conjRep
    {N K k : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (G : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ)
      ℂ) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hv : ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (G *ᵥ f) (x, ν)‖ ≤ B * F * (layerScale L k Ω x)⁻¹)
    (hg : ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (𝒱 W hW) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (G *ᵥ f) ((s.1, ν₁), s.2)) (x, μ')‖ ≤
          B' * F * (layerScale L k Ω x ^ 2)⁻¹)
    (c : A → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ z, ‖(WithLp.toLp 2 (c z) : EuclideanSpace ℂ κ)‖ ≤ C * ‖z‖)
    (w : ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _))
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ i, (G *ᵥ fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          c (ScaledSup.toFun w ⟨q.1.1, q.1.2⟩) q.2) ((l.site, l.dir), i) • (b i : A))‖ ≤
      (∑ i, ‖(b i : A)‖) * C * (L * B + L ^ 2 * B') * ‖w‖ := by
  let f := fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    c (ScaledSup.toFun w ⟨q.1.1, q.1.2⟩) q.2
  have hf (x : ι → ZMod (towerSize L N K)) (ν : ι) :
      ‖euclideanField f (x, ν)‖ ≤ C * ‖w‖ * (layerScale L k Ω x ^ 3)⁻¹ := by
    have hx := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) x
    refine (hc (ScaledSup.toFun w ⟨x, ν⟩)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [le_mul_inv_iff₀ (pow_pos hx 3), mul_comm]
    exact ScaledSup.weight_mul_norm_le w ⟨x, ν⟩
  refine (norm_ofFun_covariantGradScaling_sum_smul_le_of_conjRep b τ hτ hb hgeom hsep hϱ W hW
    (G *ᵥ f) (B := B * (C * ‖w‖)) (B' := B' * (C * ‖w‖)) (by positivity) (by positivity)
    (hv f _ hf) (hg f _ hf)).trans_eq ?_
  ring

end Subspace

/-- **The lift of a matrix on the bond coordinates from `|·|_(-3)` to the covariant jet norm**:
if `G` maps the bond fields of size `F ℓ⁻³` to values of size `B F ℓ⁻¹` and covariant differences
of size `B' F ℓ⁻²`, the lift `toLin (G.submatrix f f)` maps `|·|_(-3)` to the norm of
`covariantGradScaling` at the weights `L^{j(l)}`, `L^{2 j(l)}`, with the bound
`(∑_a ‖b_a‖) #κ C_b (L B + L² B')` (`pow_linkLayer_le_mul_layerScale`). -/
theorem norm_ofFun_toLin_submatrix_covariantGradScaling_le [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) {N K k : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (G : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ)
      ℂ) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hv : ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (G *ᵥ f) (x, ν)‖ ≤ B * F * (layerScale L k Ω x)⁻¹)
    (hg : ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (G *ᵥ f) ((s.1, ν₁), s.2)) (x, μ')‖ ≤
          B' * F * (layerScale L k Ω x ^ 2)⁻¹)
    (w : ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) k Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _))
      (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K)
        (G.submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)))
        (ScaledSup.toFun w))‖ ≤
      (∑ a, ‖(b a : A)‖) * (Fintype.card κ *
        (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖)) *
          (L * B + L ^ 2 * B') * ‖w‖ := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = Fintype.card κ *
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb :=
    hCb ▸ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  obtain ⟨M, hM⟩ : ∃ M : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℂ,
      M = G.submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) := ⟨_, rfl⟩
  let c := fun z : A ↦ fun i ↦ b.ofSelfAdjoint.repr z i
  have hc (z : A) : ‖(WithLp.toLp 2 (c z) : EuclideanSpace ℂ κ)‖ ≤ Cb * ‖z‖ := by
    rw [hCb]
    exact norm_euclideanField_ofSelfAdjoint_repr_le b (fun _ : Unit ↦ z) ()
  have he : Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M (ScaledSup.toFun w) =
      fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ i, (G *ᵥ fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          c (ScaledSup.toFun w ⟨q.1.1, q.1.2⟩) q.2) ((l.site, l.dir), i) • (b i : A) := by
    funext l
    rw [toLin_levelComplexBasis_apply, hM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun z : ℂ ↦ z • (b i : A)) (submatrix_linkCoord_mulVec_apply G
      (fun q ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun w q.1) q.2) (l, i))
  rw [← hCb, ← hM, he]
  exact norm_ofFun_covariantGradScaling_mulVec_le_of_conjRep
    (𝔤 := selfAdjoint.submodule ℝ A) b τ hτ hb hgeom hsep hϱ W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) G hB hB' hv hg c hCb0 hc w

end Lift

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

open scoped Matrix.Norms.L2Operator in
/-- **The constrained Green operator of the pulled form from `|·|_(-3)` to the norm (115) at the
print's objects** (of the shape of (117) of T. Bałaban, CMP 102 (1985), 277, `‖𝔊‖ ≤ B₀` from
CMP 99, Theorem 3.13, here for `𝔊₀ = (1 - H_π Qb) G - P Pᴴ` at `Δ_π^{(2)} = 0`, lifted to the
link fields, under the hypotheses and readings of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le`): `‖𝔊₀ w‖ ≤ (C₀ + C₁ ε_J) ‖w‖`
in the norm of `covariantGradScaling` at the weights `L^{j(l)}`, `L^{2 j(l)}`. Proof:
`norm_ofFun_toLin_submatrix_covariantGradScaling_le` with the value bound
`exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le` and the covariant-difference bound
`exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le`. -/
theorem exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ w : ScaledSup (ScaledSupData.ofScale
          (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ layerScale L k Ω l.site)
          (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
          (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
            ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A),
        ‖ScaledSup.ofFun (covariantGradScaling
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
            (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
              k Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
            (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
              k Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _))
          (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K)
            (((1 - Matrix.constrainedMinimizer
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
                Qb) *
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
                P * Pᴴ).submatrix
              (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
              (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)))
            (ScaledSup.toFun w))‖ ≤
          (C₀ + C₁ * εJ) * ‖w‖ := by
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs HV ↦ ?_
  refine (exists_norm_grad_pullbackGauge_constrainedGreen_mulVec_weighted_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun B₀' h ↦ h.elim fun B₁' h ↦ h.elim fun εs' h ↦
      h.elim fun εJs' h ↦ h.elim fun ϱs' h ↦ h.elim fun νs' HG ↦ ?_
  have hB₀ := HV.1
  have hB₁ := HV.2.1
  have hB₀' := HG.1
  have hB₁' := HG.2.1
  obtain ⟨Sb, hSb⟩ : ∃ Sb : ℝ, Sb = (∑ a, ‖(b a : A)‖) * (Fintype.card κ *
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖)) := ⟨_, rfl⟩
  have hSb0 : 0 ≤ Sb := by rw [hSb]; positivity
  refine ⟨Sb * (L * B₀ + L ^ 2 * B₀'), Sb * (L * B₁ + L ^ 2 * B₁'), min εs εs', min εJs εJs',
    max (max ϱs ϱs') 1, max νs νs', by positivity, by positivity, lt_min HV.2.2.1 HG.2.2.1,
    lt_min HV.2.2.2.1 HG.2.2.2.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs
      hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ Pm hPm w ↦ ?_⟩
  have hϱ₁ : ϱs ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱs' ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ1 : 1 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hN₁ : νs ≤ N := (le_max_left _ _).trans hN
  have hN₂ : νs' ≤ N := (le_max_right _ _).trans hN
  have hε₁ : ε ≤ εs := hεs.trans (min_le_left _ _)
  have hε₂ : ε ≤ εs' := hεs.trans (min_le_right _ _)
  have hJ₁ : εJ ≤ εJs := hεJs.trans (min_le_left _ _)
  have hJ₂ : εJ ≤ εJs' := hεJs.trans (min_le_right _ _)
  refine (norm_ofFun_toLin_submatrix_covariantGradScaling_le b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb hgeom hsep hϱ1 W _
    (add_nonneg hB₀ (mul_nonneg hB₁ hεJ)) (add_nonneg hB₀' (mul_nonneg hB₁' hεJ))
    (HV.2.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hJ₁ hJ Qb hQb Wb hWb Q' hQ'
      Dm hDm Rℓ hRℓ Pm hPm)
    (HG.2.2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hJ₂ hJ Qb hQb Wb hWb Q' hQ'
      Dm hDm Rℓ hRℓ Pm hPm) w).trans_eq ?_
  rw [hSb]
  ring

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **WITNESS: the hypotheses of `exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le` on the
background hold together at the curved background of `exists_curved_plaquette_current_depth_one`**
(`2 × 2` matrices, `K = k = 1`), with its conclusion there for every field `w`.
Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε > 0` and a bond of the
levels in the same example. Not (ii); not shown: `ε_J > 0`, a nonzero `𝔊₀ w`, a lower bound. -/
theorem norm_ofFun_toLin_pullbackGauge_constrainedGreen_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ w : ScaledSup (ScaledSupData.ofScale
          (fun l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι ↦ layerScale L 1 Ω l.site)
          (fun l ↦ layerScale_pos (k := 1) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
          (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
            ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι) Empty 𝕄),
        ‖ScaledSup.ofFun (covariantGradScaling
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
            (fun l ↦ (L : ℝ) ^ linkLayer
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω l)
              (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
            (fun d ↦ ((L : ℝ) ^ linkLayer
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1)
              ^ 2) (fun _ ↦ sq_nonneg _))
          (Matrix.toLin (levelComplexBasis b 1) (levelComplexBasis b 1)
            (((1 - Matrix.constrainedMinimizer
              (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
                Qb) *
              (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
                P * Pᴴ).submatrix
              (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
              (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2)))
            (ScaledSup.toFun w))‖ ≤
          (C₀ + C₁ * εJ) * ‖w‖ := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨C₀, C₁, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.toLin_levelComplexBasis_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.toLin_levelComplexBasis_apply

/-- info:
'LatticeGauge.Multiscale.unitaryConj_toLin_levelComplexBasis_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.unitaryConj_toLin_levelComplexBasis_sub_eq

/-- info:
'LatticeGauge.Multiscale.norm_sum_smul_ofSelfAdjoint_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_sum_smul_ofSelfAdjoint_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_ofSelfAdjoint_repr_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_ofSelfAdjoint_repr_le

/-- info:
'LatticeGauge.Multiscale.submatrix_linkCoord_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.submatrix_linkCoord_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.norm_ofFun_toLin_submatrix_covariantGradScaling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_ofFun_toLin_submatrix_covariantGradScaling_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_ofFun_toLin_pullbackGauge_constrainedGreen_le

/-- info:
'LatticeGauge.Multiscale.norm_ofFun_toLin_pullbackGauge_constrainedGreen_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_ofFun_toLin_pullbackGauge_constrainedGreen_le_curved_witness
