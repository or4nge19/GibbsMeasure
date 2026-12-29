/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.TowerCentralSplit
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis

/-!
# The premises of the closed form of `G` at one curved field

* `exists_basis_pauli_div_sqrt_two`: the colour data at `SU(2)`, a basis `σ / √2` of `𝔰𝔲(2)` and
  the basis `(σ, 1) / √2` of the Hermitian matrices, orthonormal for `Re tr`;
* `exists_curved_field_blockOfOrigin`: a curved `SU(2)` field in the layered plaquette class of a
  two-layer geometry, on every torus `(ℤ/L^K N)⁴`;
* `exists_premises_tracelessHessian_of_leafTorus_witness`,
  `exists_premises_tracelessHessian_meanContourFrame_witness`: the premises of
  `eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus` (the leaf's torus) and
  of `eventuallyChosenAt_premises_tracelessHessian_meanContourFrame` (every torus) hold together at
  that field, for every value of their constants.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LatticeGauge

/-- **A basis of the Hermitian `2 × 2` matrices adapted to `𝔰𝔲(2) ⊕ ℝ 1`**: `β = σ / √2` is a
basis of the traceless Hermitian matrices with `tr (β a β a') = δ_{a a'}`, and `b = (σ, 1) / √2`
is orthonormal for `Re tr`, with `b (inl a) = β a` and `b (inr ()) = 1 / √2`. -/
theorem exists_basis_pauli_div_sqrt_two :
    ∃ (β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
      (b : Module.Basis (Fin 3 ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 1 else 0) ∧
      (∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') =
        if c = c' then 1 else 0) ∧
      (∀ a, (b (Sum.inl a) : Matrix (Fin 2) (Fin 2) ℂ) = β a) ∧
      (b (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2)⁻¹ • 1 := by
  obtain ⟨b₀, hb₀1, hb₀σ, -, hb₀⟩ := exists_basis_one_pauli
  have hs : IsUnit (Real.sqrt 2)⁻¹ := (inv_pos.2 (Real.sqrt_pos.2 two_pos)).ne'.isUnit
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  refine ⟨Matrix.pauliTracelessBasis.isUnitSMul (w := fun _ ↦ (Real.sqrt 2)⁻¹) fun _ ↦ hs,
    (b₀.reindex (Equiv.optionEquivSumPUnit (Fin 3))).isUnitSMul
      (w := fun _ ↦ (Real.sqrt 2)⁻¹) fun _ ↦ hs, fun a a' ↦ ?_, fun c c' ↦ ?_, fun a ↦ ?_, ?_⟩
  · rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply]
    rw [Submodule.coe_smul, Submodule.coe_smul, Matrix.coe_pauliTracelessBasis,
      Matrix.coe_pauliTracelessBasis, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_pauli_mul_pauli, smul_smul, h2]
    split_ifs
    · rw [Complex.real_smul]
      push_cast
      norm_num
    · rw [smul_zero]
  · rw [show ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Complex.reCLM.comp
        (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) M = (Matrix.trace M).re from fun _ ↦ rfl]
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply]
    rw [selfAdjoint.val_smul, selfAdjoint.val_smul, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_smul, h2, Complex.smul_re, smul_eq_mul]
    have key := hb₀ ((Equiv.optionEquivSumPUnit (Fin 3)).symm c)
      ((Equiv.optionEquivSumPUnit (Fin 3)).symm c')
    rw [one_div] at key
    refine key.trans ?_
    by_cases hcc : c = c'
    · subst hcc
      simp
    · simp [hcc, (Equiv.optionEquivSumPUnit (Fin 3)).symm.injective.ne hcc]
  · rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply]
    rw [selfAdjoint.val_smul, Submodule.coe_smul, Module.Basis.reindex_apply,
      Equiv.optionEquivSumPUnit_symm_inl, Matrix.coe_pauliTracelessBasis, hb₀σ a]
  · rw [Module.Basis.isUnitSMul_apply]
    rw [selfAdjoint.val_smul, Module.Basis.reindex_apply, Equiv.optionEquivSumPUnit_symm_inr,
      hb₀1]

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
/-- **A curved `SU(2)` field in the layered plaquette class of a two-layer geometry**: on every
torus `(ℤ/L^K N)⁴`, `L, N ≥ 2`, `K ≥ 1`, for `ε₀ > 0`, the depth-one geometry of the block of the
origin (two layers), `α = min ε₀ 1 L^{-2}` and the field `diag(e^{iθ}, e^{-iθ})`, `θ = α L^{-2}`, on
the link `⟨0, 0⟩` and `1` elsewhere: `L² α ≤ ε₀`, every plaquette is within `α ℓ(p)⁻²` of `1`, and
`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`. -/
theorem exists_curved_field_blockOfOrigin {L : ℕ} [NeZero L] (hL : 2 ≤ L) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (N K : ℕ) [NeZero N] (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (U : LevelField (Fin 4) (Fin 2) L N K)
      (α : ℝ), IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧ 0 ≤ α ∧
      (L : ℝ) ^ 2 * α ≤ ε₀ ∧
      (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLK : L ≤ L ^ K :=
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ K := pow_le_pow_right₀ hL0 hK
  have hLn : L < towerSize L N K := by
    rw [towerSize_eq]
    nlinarith
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have h2n : 2 ≤ towerSize L N K := by omega
  have hm0 : 0 < min ε₀ 1 := lt_min hε₀ one_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min ε₀ 1 / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos hm0 (by positivity)
  have hαε : (L : ℝ) ^ 2 * α ≤ ε₀ := by
    rw [hα, mul_div_cancel₀ _ (by positivity)]
    exact min_le_left _ _
  have hα1 : α ≤ 1 := by
    rw [hα]
    exact (div_le_self hm0.le (one_le_pow₀ hLR)).trans (min_le_right _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos hα0 (by positivity)
  have hθα : θ ≤ α := by
    rw [hθ]
    exact div_le_self hα0.le (one_le_pow₀ hLR)
  have hθπ : θ < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨g, hg⟩ : ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, g = expI (diagonalSub 0 1 θ) :=
    ⟨_, rfl⟩
  have hgθ : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ := by
    rw [hg]
    exact (norm_expI_diagonalSub_sub_one_le 0 1 _).trans (abs_of_pos hθ0).le
  have hinv (P : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
        ‖(P : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLd
  obtain ⟨hl0, -, hy⟩ := layer_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLn
  have hU : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g) q :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          q.site ^ 2 := by
    intro q
    have hθp : θ ≤ α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
        q.site ^ 2 := by
      rw [hθ]
      refine div_le_div_of_nonneg_left hα0.le (pow_pos (layerScale_pos hL0 _) 2) ?_
      refine pow_le_pow_left₀ (layerScale_pos hL0 _).le ?_ 2
      rw [layerScale]
      exact (pow_le_pow_right₀ hLR (layer_le _ _ _)).trans_eq (pow_one _)
    refine le_trans ?_ hθp
    rcases plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (Pi.single · 1)
      (pi_single_ne_zero h2n)
      (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g q with e | e | e
    · rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact hθ0.le
    · rw [e]
      exact hgθ
    · rw [e, hinv]
      exact hgθ
  have hcurv : plaquetteHolonomy (Pi.single · 1)
      (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g)
      ⟨0, 0, 1, by decide⟩ ≠ 1 := by
    rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) (show (0 : Fin 4) < 1 by decide)
      (pi_single_ne_zero h2n 1), hg]
    exact expI_diagonalSub_ne_one (by decide) (by rwa [abs_of_pos hθ0])
      (by rwa [abs_of_pos hθ0])
  exact ⟨fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ,
    Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g, α, hgeom,
    hl0, ⟨_, hy⟩, hα0.le, hαε, hU, hcurv⟩

open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
/-- **The premises of `eventuallyChosenAt_premises_tracelessHessian_and_extended_eq_of_leafTorus`
hold together at a curved field** (`SU(2)`, `d = 4`, the leaf's torus `(ℤ/2L^p)⁴` at depth one):
the colour data of `exists_basis_pauli_div_sqrt_two` (`c_β = 1`, `τ = tr`, `c₁ = 1/√2`) and, for
`L ≥ 2`, every value of the constants `ϱ₀`, `ε₀ > 0`, `ν₀` and every `p ≥ ν₀ + 1`: `ν₀ L ≤ 2 L^p`,
the depth-one geometry of the block of the origin (two layers), `ϱ = ϱ₀`, the axial order
`0, 1, 2, 3`, `α = min ε₀ 1 L^{-2}` and the field `diag(e^{iθ}, e^{-iθ})`, `θ = α L^{-2}`, on the
link `⟨0, 0⟩` and `1` elsewhere.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`, stated); (i)
premise satisfiability for the rest, at every value of the theorem's constants (the separation
premise is vacuous at depth one). -/
theorem exists_premises_tracelessHessian_of_leafTorus_witness :
    ∃ (β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
      (b : Module.Basis (Fin 3 ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 1 else 0) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (x * y) =
        Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (y * x)) ∧
      (∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') =
        if c = c' then 1 else 0) ∧
      (∀ a, (b (Sum.inl a) : Matrix (Fin 2) (Fin 2) ℂ) = β a) ∧
      (b (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2)⁻¹ • 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (ϱ₀ ε₀ : ℝ) (ν₀ : ℕ), 0 < ε₀ → ∀ p, ν₀ + 1 ≤ p →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L 2 p) (α : ℝ),
        1 ≤ p ∧ ν₀ * L ^ 1 ≤ towerSize L 2 p ∧
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧ ϱ₀ ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L 2 p)))).dist x y : ℝ)) ∧
        (List.finRange 4).Nodup ∧ (∀ μ, μ ∈ List.finRange 4) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨β, b, hβ, hb, hbβ, hbc⟩ := exists_basis_pauli_div_sqrt_two
  refine ⟨β, b, hβ, Matrix.tracePositiveLinearMap_mul_comm, hb, hbβ, hbc,
    fun L _ hL ϱ₀ ε₀ ν₀ hε₀ p hp ↦ ?_⟩
  have hp1 : 1 ≤ p := by omega
  have hν : ν₀ * L ^ 1 ≤ towerSize L 2 p := by
    have h1 : ν₀ ≤ L ^ (p - 1) :=
      (by omega : ν₀ ≤ p - 1).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL _))
    have h3 : L ^ (p - 1) * L = L ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [towerSize_eq, pow_one]
    calc ν₀ * L ≤ L ^ (p - 1) * L := Nat.mul_le_mul_right L h1
      _ = L ^ p := h3
      _ ≤ L ^ p * 2 := Nat.le_mul_of_pos_right _ two_pos
  obtain ⟨Ω, U, α, hgeom, hl0, hy, hα, hαε, hU, hcurv⟩ :=
    exists_curved_field_blockOfOrigin hL hε₀ 2 p le_rfl hp1
  exact ⟨Ω, ϱ₀, U, α, hp1, hν, hgeom, hl0, hy, le_rfl, fun j h1 h2 ↦ absurd h2 (by omega),
    List.nodup_finRange 4, List.mem_finRange, hα, hαε, hU, hcurv⟩

open Multiscale in
/-- **The premises of `eventuallyChosenAt_premises_tracelessHessian_meanContourFrame` hold together
at a curved field** (`SU(2)`, `d = 4`, depth one): the colour data of
`exists_basis_pauli_div_sqrt_two` (`c_β = 1`, `τ = tr`, `c₁ = 1/√2`) and, for `L ≥ 2`, every value
of the constants `ϱ₀`, `ε₀ > 0`, `ν₀` and every torus `(ℤ/L^K N)⁴` with `N ≥ ν₀`, `N ≥ 2`, `K ≥ 1`:
the geometry and the field of `exists_curved_field_blockOfOrigin`, `ϱ = ϱ₀` and the axial order
`0, 1, 2, 3`.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩`, stated); (i)
premise satisfiability for the rest, at every value of the theorem's constants (the separation
premise is vacuous at depth one). -/
theorem exists_premises_tracelessHessian_meanContourFrame_witness :
    ∃ (β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
      (b : Module.Basis (Fin 3 ⊕ Unit) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))),
      (∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 1 else 0) ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (x * y) =
        Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ (y * x)) ∧
      (∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass (Matrix.tracePositiveLinearMap (Fin 2) ℂ ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)) ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') =
        if c = c' then 1 else 0) ∧
      (∀ a, (b (Sum.inl a) : Matrix (Fin 2) (Fin 2) ℂ) = β a) ∧
      (b (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℂ) = (Real.sqrt 2)⁻¹ • 1 ∧
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (ϱ₀ ε₀ : ℝ) (ν₀ : ℕ), 0 < ε₀ →
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → 2 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧ ϱ₀ ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        (List.finRange 4).Nodup ∧ (∀ μ, μ ∈ List.finRange 4) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ ε₀ ∧
        (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω q.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨β, b, hβ, hb, hbβ, hbc⟩ := exists_basis_pauli_div_sqrt_two
  refine ⟨β, b, hβ, Matrix.tracePositiveLinearMap_mul_comm, hb, hbβ, hbc,
    fun L _ hL ϱ₀ ε₀ ν₀ hε₀ N K _ _ hN hK ↦ ?_⟩
  obtain ⟨Ω, U, α, hgeom, hl0, hy, hα, hαε, hU, hcurv⟩ :=
    exists_curved_field_blockOfOrigin hL hε₀ N K hN hK
  exact ⟨Ω, ϱ₀, U, α, hgeom, hl0, hy, le_rfl, fun j h1 h2 ↦ absurd h2 (by omega),
    List.nodup_finRange 4, List.mem_finRange, hα, hαε, hU, hcurv⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_basis_pauli_div_sqrt_two' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_basis_pauli_div_sqrt_two

/-- info:
'LatticeGauge.exists_curved_field_blockOfOrigin' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_curved_field_blockOfOrigin

/-- info:
'LatticeGauge.exists_premises_tracelessHessian_of_leafTorus_witness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_premises_tracelessHessian_of_leafTorus_witness

/-- info:
'LatticeGauge.exists_premises_tracelessHessian_meanContourFrame_witness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_premises_tracelessHessian_meanContourFrame_witness
