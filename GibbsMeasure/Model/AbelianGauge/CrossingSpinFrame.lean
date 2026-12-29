/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.LatticeInsertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# Spin coordinates of crossing-kernel insertions

The existing field generators, crossing modes and kernel insertions commute with a spin
substitution. The spectral matrix changes from `V` to `Uᴴ * V`; the occupation labels,
kernel, weights, gauge phases and real potentials are unchanged. For a unitary eigenframe
`V = U`, this is the insertion with spectral matrix `1` in the new spin coordinates.
The source-frame mixed trace corollary is `integral_mixedTrace_pauli` in
`SliceMixedTracePauli`, which also transports the action and half-slab coefficients.
-/

@[expose] public section

open Matrix ExteriorAlgebra AffineSignedPerm
open scoped Kronecker

noncomputable section
namespace ExteriorAlgebra

variable {N N' I : Type*} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] [Fintype I] [LinearOrder I]

/-- A kernel insertion commutes with every linear map of its field generators. -/
theorem map_crossingInsKernel (f : N →ₗ[ℂ] N') (lo up : I → N) {S P : Type*} [Fintype S]
    [AddCommGroup P] (ω : I → ℝ) (φ : P → I → ℂ) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ)
    (A' A : S → ℝ) (a : P) :
    map f (crossingInsKernel lo up ω φ d k A' A a) =
      crossingInsKernel (fun i ↦ f (lo i)) (fun i ↦ f (up i)) ω φ d k A' A a := by
  have h : f.comp (modeEmb lo up) =
      modeEmb (fun i ↦ f (lo i)) (fun i ↦ f (up i)) := by
    apply (Pi.basisFun ℂ (I ⊕ₗ I)).ext
    intro i
    simp only [LinearMap.comp_apply, modeEmb_basisFun]
    rcases ofLex i with i | i <;> rfl
  rw [crossingInsKernel, ← AlgHom.comp_apply, map_comp_map, h]
  rfl

end ExteriorAlgebra
namespace AffineSignedPerm

variable {n : ℕ} {X s : Type*} [Fintype X] [DecidableEq X]
  [Fintype s] [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- A spin substitution on the unbarred field generators. -/
theorem pairMap_spin_fieldPsi (U W : Matrix s s ℂ) (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ W) (fieldPsi (x, α)) =
      ∑ β, U β α • fieldPsi (x, β) := by
  rcases x with ⟨y, σ⟩
  convert pairMap_single_zero
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ W) ((y, σ), α) using 1
  · congr 1
    ext z
    by_cases hz : z = toLex (((y, σ), α), 0) <;> simp [fieldPsi, hz]
  · ext z
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, ite_smul, zero_smul, fieldPsi, Finset.sum_apply,
      Pi.smul_apply, ite_apply, Pi.zero_apply,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro β _
    congr 1
    by_cases hz : z = toLex (((y, σ), β), 0) <;> simp [hz]

/-- A spin substitution on the barred field generators. -/
theorem pairMap_spin_fieldPsiBar (U W : Matrix s s ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ W) (fieldPsiBar (x, α)) =
      ∑ β, W β α • fieldPsiBar (x, β) := by
  rcases x with ⟨y, σ⟩
  convert pairMap_single_one
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ W) ((y, σ), α) using 1
  · congr 1
    ext z
    by_cases hz : z = toLex (((y, σ), α), 1) <;> simp [fieldPsiBar, hz]
  · ext z
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, ite_smul, zero_smul, fieldPsiBar, Finset.sum_apply,
      Pi.smul_apply, ite_apply, Pi.zero_apply,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro β _
    congr 1
    by_cases hz : z = toLex (((y, σ), β), 1) <;> simp [hz]

/-- A spin substitution sends the upper modes of `V` to those of `Uᴴ * V`. -/
theorem pairMap_spin_upMode {J : Type*} (U V : Matrix s s ℂ)
    (ψ ψb : J → X × SignedPerm (Fin (n + 1))) (i : J × Fin 2 × s) :
    pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)ᵀ)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Uᴴ)
      (upMode V (fun j α ↦ fieldPsi (ψ j, α)) (fun j α ↦ fieldPsiBar (ψb j, α)) i) =
      upMode (Uᴴ * V) (fun j α ↦ fieldPsi (ψ j, α))
        (fun j α ↦ fieldPsiBar (ψb j, α)) i := by
  rw [← kroneckerMap_transpose, transpose_one]
  unfold upMode
  split_ifs
  · simp only [map_sum, map_smul, pairMap_spin_fieldPsi, transpose_apply,
      Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, star_star,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  · simp only [map_sum, map_smul, pairMap_spin_fieldPsiBar, Matrix.mul_apply,
      conjTranspose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

/-- The reflected modes undergo the same change of spectral matrix. -/
theorem pairMap_spin_loMode {J : Type*} (U V : Matrix s s ℂ) (ε : s → ℤˣ)
    (ψ ψb : J → X × SignedPerm (Fin (n + 1))) (i : J × Fin 2 × s) :
    pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)ᵀ)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Uᴴ)
      (loMode V ε (fun j α ↦ fieldPsi (ψ j, α)) (fun j α ↦ fieldPsiBar (ψb j, α)) i) =
      loMode (Uᴴ * V) ε (fun j α ↦ fieldPsi (ψ j, α))
        (fun j α ↦ fieldPsiBar (ψb j, α)) i := by
  rw [← kroneckerMap_transpose, transpose_one]
  unfold loMode
  rw [map_smul]
  congr 1
  split_ifs
  · simp only [map_sum, map_smul, pairMap_spin_fieldPsiBar, Matrix.mul_apply,
      conjTranspose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · simp only [map_sum, map_smul, pairMap_spin_fieldPsi, transpose_apply,
      Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, star_star,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]

variable [AddCommGroup X]

/-- The entire chamber insertion changes its spectral matrix from `V` to `Uᴴ * V`.
The local Fock kernel, crossing weights and gauge phases retain their occupation labels. -/
theorem map_chamberInsKernel_spin {J S P : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] [AddCommGroup P]
    (p : (Fin (n + 1) → ℤ) →+ X) (x : J → X × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (U V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ) (A' A : S → ℝ) (a : P) :
    map (pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)ᵀ)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Uᴴ))
      (chamberInsKernel p x b V ε w ρ q t d k A' A a) =
        chamberInsKernel p x b (Uᴴ * V) ε w ρ q t d k A' A a := by
  simp only [chamberInsKernel, map_crossingInsKernel, pairMap_spin_loMode,
    pairMap_spin_upMode]

/-- In a unitary eigenframe, the original insertion is the insertion with spectral matrix `1`.
This identity holds for every kernel, including both regularization heat times. -/
theorem map_chamberInsKernel_eigenframe {J S P : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] [AddCommGroup P]
    (p : (Fin (n + 1) → ℤ) →+ X) (x : J → X × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (U : unitaryGroup s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ) (A' A : S → ℝ) (a : P) :
    map (pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
        (U : Matrix s s ℂ))ᵀ)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (U : Matrix s s ℂ)))
      (chamberInsKernel p x b (U : Matrix s s ℂ) ε w ρ q t d k A' A a) =
        chamberInsKernel p x b 1 ε w ρ q t d k A' A a := by
  have hU : (U : Matrix s s ℂ)ᴴ * (U : Matrix s s ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  simpa only [star_eq_conjTranspose, hU] using
    map_chamberInsKernel_spin p x b (U : Matrix s s ℂ) (U : Matrix s s ℂ)
      ε w ρ q t d k A' A a

end AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {X s : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype s] [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- Spin transport of the insertion on the infinite lattice, at the same real potentials. -/
theorem map_latticeInsKernel_spin {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S]
    (p : (Fin (n + 1) → ℤ) →+ X) (x : J → X × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (U V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    map (pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ U)ᵀ)
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Uᴴ))
      (latticeInsKernel p x b V ε w ρ q t₀ L yJ k Â) =
        latticeInsKernel p x b (Uᴴ * V) ε w ρ q t₀ L yJ k Â := by
  exact map_chamberInsKernel_spin p x b U V ε w ρ q _ _ k _ _ _

/-- Reading an insertion commutes with a unitary change of its spectral coordinates.
The representative chosen by `liftRead`, potentials, kernel and occupation labels are unchanged. -/
theorem map_liftRead_latticeInsKernel_eigenframe {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S]
    (p : (Fin (n + 1) → ℤ) →+ X) (x : J → X × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : unitaryGroup s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    {e : Fin (n + 1) → X} {r : ℝ} (c : Configuration e r 1) :
    ExteriorAlgebra.map (pairMap
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ)))
      (liftRead p (latticeInsKernel p x b (V : Matrix s s ℂ) ε w ρ q t₀ L yJ k) c) =
        liftRead p (latticeInsKernel p x b 1 ε w ρ q t₀ L yJ k) c := by
  have hV : (V : Matrix s s ℂ)ᴴ * (V : Matrix s s ℂ) = 1 :=
    Unitary.coe_star_mul_self V
  simpa only [liftRead, star_eq_conjTranspose, hV] using
    map_latticeInsKernel_spin p x b (V : Matrix s s ℂ) (V : Matrix s s ℂ)
      ε w ρ q t₀ L yJ k (Classical.epsilon (IsLiftOn p c Set.univ Set.univ))


end AbelianGauge
