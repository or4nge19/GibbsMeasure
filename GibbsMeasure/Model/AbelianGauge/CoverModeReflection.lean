/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverReflection
public import GibbsMeasure.Model.AbelianGauge.PlaneChainFold

/-!
# Covering crossing modes under spin reflections

The constructed sparse field reflection acts on the existing crossing modes.
It exchanges their charge groups and multiplies their spin frame by the reflection
matrix. The Pauli specializations use the original doubled family and its Hadamard
frame, at every coordinate mirror offset. These are mode identities toward the
Fock transport at `QED3/QED3.tex` (31a47c5):3067–3081. The constructed mode matrix
is unitary on the existing crossing labels, preserves weights and reverses charges.
-/

@[expose] public section

noncomputable section

open Matrix ExteriorAlgebra
open scoped Kronecker

namespace ExteriorAlgebra
variable {J s N : Type*} [Fintype s] [AddCommGroup N] [Module ℂ N]

/-- A change of crossing spin frame expanded in the original modes. -/
theorem upMode_mul (V M : Matrix s s ℂ) (ψ ψb : J → s → N) (i : J × Fin 2 × s) :
    upMode (V * M) ψ ψb i =
      ∑ k, (if i.2.1 = 0 then star (M k i.2.2) else M k i.2.2) •
        upMode V ψ ψb (i.1, i.2.1, k) := by
  by_cases h : i.2.1 = 0
  · simp only [upMode, h, ↓reduceIte, Matrix.mul_apply, star_sum, star_mul,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  · simp only [upMode, h, ↓reduceIte, Matrix.mul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦
      congrArg (fun c : ℂ ↦ c • ψb i.1 α) (mul_comm _ _)

/-- A lower mode is the opposite charge group scaled by its time eigenvalue. -/
theorem loMode_eq_smul_upMode (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (ψ ψb : J → s → N) (i : J × Fin 2 × s) :
    loMode V ε ψ ψb i = -((ε i.2.2 : ℤ) : ℂ) •
      upMode V ψ ψb (i.1, 1 - i.2.1, i.2.2) := by
  obtain ⟨j, g, k⟩ := i
  fin_cases g <;> simp [loMode, upMode]

/-- A spin matrix exchanging time eigenspaces gives the extra lower-mode minus sign. -/
theorem loMode_mul_of_eigenvalue_mul (V M : Matrix s s ℂ) (ε : s → ℤˣ)
    (hM : ∀ a b, ((ε a : ℤ) : ℂ) * M a b = -(((ε b : ℤ) : ℂ) * M a b))
    (ψ ψb : J → s → N) (i : J × Fin 2 × s) :
    loMode (V * M) ε ψ ψb i =
      -∑ k, (if i.2.1 = 0 then M k i.2.2 else star (M k i.2.2)) •
        loMode V ε ψ ψb (i.1, i.2.1, k) := by
  obtain ⟨j, g, b⟩ := i
  fin_cases g
  · change (-((ε b : ℤ) : ℂ)) • upMode (V * M) ψ ψb (j, 1, b) =
      -∑ k, M k b • ((-((ε k : ℤ) : ℂ)) • upMode V ψ ψb (j, 1, k))
    rw [upMode_mul]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Finset.smul_sum,
      smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have he := hM a b
    linear_combination -he
  · change (-((ε b : ℤ) : ℂ)) • upMode (V * M) ψ ψb (j, 0, b) =
      -∑ k, star (M k b) • ((-((ε k : ℤ) : ℂ)) • upMode V ψ ψb (j, 0, k))
    rw [upMode_mul]
    simp only [Fin.isValue, ↓reduceIte, Finset.smul_sum,
      smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have he := congrArg star (hM a b)
    simp only [star_mul, star_neg, star_intCast] at he
    linear_combination -he
end ExteriorAlgebra

namespace Finsupp

variable {X J s : Type*} [Fintype s]

/-- Spin reflection exchanges the upper mode groups and reflects their spin frame. -/
theorem pairReflection_upMode (θ : X → X) {A : Matrix s s ℂ} (hA : Aᴴ = A)
    (V : Matrix s s ℂ) (x : J → X) (i : J × Fin 2 × s) :
    pairReflection θ A
        (upMode V (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      -upMode (A * V)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
        (i.1, 1 - i.2.1, i.2.2) := by
  have hc (α β : s) : star (A α β) = A β α := by
    have h := congrFun (congrFun hA β) α
    simpa only [conjTranspose_apply] using h
  obtain ⟨j, g, k⟩ := i
  fin_cases g
  · change pairReflection θ A
        (upMode V (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) (j, 0, k)) =
      -upMode (A * V)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) (j, 1, k)
    simp only [upMode, Fin.isValue, one_ne_zero, ↓reduceIte,
      map_sum, map_smulₛₗ, pairReflection_single_zero, starRingEnd_apply, star_star,
      smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul,
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
      congrArg (fun c : ℂ ↦ c • Finsupp.single (toLex ((θ (x j), β), 1)) 1)
        (mul_comm (V α k) (A β α))
  · change pairReflection θ A
        (upMode V (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) (j, 1, k)) =
      -upMode (A * V)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) (j, 0, k)
    simp only [upMode, Fin.isValue, one_ne_zero, ↓reduceIte,
      map_sum, map_smulₛₗ, pairReflection_single_one, starRingEnd_apply,
      smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul,
      Matrix.mul_apply, star_sum, star_mul, hc, Finset.sum_smul]
    rw [Finset.sum_comm]

/-- The lower modes exchange groups with the same reflected spectral frame. -/
theorem pairReflection_loMode (θ : X → X) {A : Matrix s s ℂ} (hA : Aᴴ = A)
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (x : J → X) (i : J × Fin 2 × s) :
    pairReflection θ A
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      -loMode (A * V) ε
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
        (i.1, 1 - i.2.1, i.2.2) := by
  obtain ⟨j, g, k⟩ := i
  fin_cases g
  · change pairReflection θ A
        ((-((ε k : ℤ) : ℂ)) • upMode V
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) (j, 1, k)) =
      -((-((ε k : ℤ) : ℂ)) • upMode (A * V)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) (j, 0, k))
    rw [map_smulₛₗ, pairReflection_upMode θ hA]
    simp only [starRingEnd_apply, star_neg, star_intCast, smul_neg, sub_self]
  · change pairReflection θ A
        ((-((ε k : ℤ) : ℂ)) • upMode V
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) (j, 0, k)) =
      -((-((ε k : ℤ) : ℂ)) • upMode (A * V)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) (j, 1, k))
    rw [map_smulₛₗ, pairReflection_upMode θ hA]
    simp only [starRingEnd_apply, star_neg, star_intCast, smul_neg, sub_zero]

end Finsupp

namespace AbelianGauge

open AffineSignedPerm

/-- Upper modes in the source Hadamard frame at every doubled-Pauli coordinate mirror. -/
theorem pairReflection_pauli_mirror_upMode {J : Type*} (μ : Fin 3) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    Finsupp.pairReflection θ (fromBlocks (pauli μ) 0 0 (-pauli μ))
        (upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      -upMode (fromBlocks (pauli μ) 0 0 (-pauli μ) *
          (hadamardUnitaryDouble : Matrix _ _ ℂ))
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
        (i.1, 1 - i.2.1, i.2.2) :=
  Finsupp.pairReflection_upMode _ (isHermitian_fromBlocks_pauli μ).eq _ x i

/-- Lower modes in the source Hadamard frame at every doubled-Pauli coordinate mirror. -/
theorem pairReflection_pauli_mirror_loMode {J : Type*} (μ : Fin 3) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    Finsupp.pairReflection θ (fromBlocks (pauli μ) 0 0 (-pauli μ))
        (loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      -loMode (fromBlocks (pauli μ) 0 0 (-pauli μ) *
          (hadamardUnitaryDouble : Matrix _ _ ℂ)) ε
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
        (i.1, 1 - i.2.1, i.2.2) := by
  dsimp only
  exact Finsupp.pairReflection_loMode _ (isHermitian_fromBlocks_pauli μ).eq _ _ x i

/-- The original doubled-Pauli reflection in the fixed Hadamard eigenframe. -/
theorem fromBlocks_pauli_mul_hadamardUnitaryDouble (μ : Fin 3) :
    fromBlocks (pauli μ) 0 0 (-pauli μ) * (hadamardUnitaryDouble : Matrix _ _ ℂ) =
      (hadamardUnitaryDouble : Matrix _ _ ℂ) *
        fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ) := by
  rw [fromBlocks_pauliFrame_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]


/-- Upper covering modes at every coordinate mirror, expanded in the ORIGINAL spin frame. -/
theorem pairReflection_pauli_mirror_upMode_sum {J : Type*} (μ : Fin 3) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let M := fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    Finsupp.pairReflection θ (fromBlocks (pauli μ) 0 0 (-pauli μ))
        (upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      ∑ k, (-(if i.2.1 = 0 then M k i.2.2 else star (M k i.2.2))) •
        upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
          (i.1, 1 - i.2.1, k) := by
  dsimp only
  rw [pairReflection_pauli_mirror_upMode, fromBlocks_pauli_mul_hadamardUnitaryDouble,
    upMode_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_smul]
  congr 2
  obtain ⟨j, h, a⟩ := i
  fin_cases h <;> simp

/-- Both spatial spin matrices exchange the two time eigenspaces. -/
theorem pauliFrame_mode_eigenvalue_mul (ν : Fin 2) (a b : Fin 2 ⊕ Fin 2) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let M := fromBlocks (pauliFrame ν.succ) 0 0 (-pauliFrame ν.succ)
    ((ε a : ℤ) : ℂ) * M a b = -(((ε b : ℤ) : ℂ) * M a b) := by
  intro ε M
  have hdiag : fromBlocks (pauliFrame 0) 0 0 (-pauliFrame 0) =
      diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) := by
    rw [pauliFrame_zero]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      fin_cases a <;> fin_cases b <;> simp [pauli, ε]
  have h := fromBlocks_neg_anticomm pauliFrame_mul_add_pauliFrame_mul 0 ν.succ
  rw [ite_eq_right_iff.2 fun h ↦ (Fin.succ_ne_zero ν h.symm).elim, hdiag] at h
  have hab := congrFun (congrFun h a) b
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at hab
  exact (eq_neg_of_add_eq_zero_left hab).trans (by rw [mul_comm])

/-- The source crossing weight is preserved at every nonzero spatial mode coefficient. -/
theorem pauliFrame_modeWeight {J : Type*} (ν : Fin 2) (w : J → ℝ) (ρ : ℝ)
    (j : J) (g : Fin 2) (a b : Fin 2 ⊕ Fin 2) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let M := fromBlocks (pauliFrame ν.succ) 0 0 (-pauliFrame ν.succ)
    M a b ≠ 0 → modeWeight w ρ ε (j, 1 - g, a) = modeWeight w ρ ε (j, g, b) := by
  intro ε M hM
  have he : (ε a : ℤ) = -(ε b : ℤ) := by
    have h := pauliFrame_mode_eigenvalue_mul ν a b
    change ((ε a : ℤ) : ℂ) * M a b = -(((ε b : ℤ) : ℂ) * M a b) at h
    rw [← neg_mul] at h
    have hc := mul_right_cancel₀ hM h
    exact_mod_cast hc
  fin_cases g <;> simp [modeWeight, modeCharge, he]

/-- Lower covering modes have the negative conjugates of the upper reflection coefficients. -/
theorem pairReflection_pauli_mirror_loMode_sum {J : Type*} (ν : Fin 2) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let M := fromBlocks (pauliFrame ν.succ) 0 0 (-pauliFrame ν.succ)
    Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ))
        (loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      ∑ k, (if i.2.1 = 0 then star (M k i.2.2) else M k i.2.2) •
        loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1)
          (i.1, 1 - i.2.1, k) := by
  intro ε g θ M
  rw [pairReflection_pauli_mirror_loMode, fromBlocks_pauli_mul_hadamardUnitaryDouble]
  rw [loMode_mul_of_eigenvalue_mul _ _ _ (pauliFrame_mode_eigenvalue_mul ν), neg_neg]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  obtain ⟨j, h, b⟩ := i
  fin_cases h <;> simp [M]


/-- The source spin reflection on the existing crossing-mode labels, in the fixed eigenframe. -/
def pauliCrossingReflection {J : Type*} [DecidableEq J] (μ : Fin 3) :
    Matrix (J × Fin 2 × (Fin 2 ⊕ Fin 2)) (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ℂ :=
  let M := fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
  let e := (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin 2 ⊕ Fin 2))).trans
    (Equiv.boolProdEquivSum (Fin 2 ⊕ Fin 2))
  (1 : Matrix J J ℂ) ⊗ₖ (fromBlocks 0 (-(M.map star)) (-M) 0).submatrix e e

/-- Each doubled-Pauli matrix remains unitary in the Hadamard frame. -/
theorem pauliFrame_mem_unitary (μ : Fin 3) :
    fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ) ∈
      Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
  let Γ := fromBlocks (pauli μ) 0 0 (-pauli μ)
  have hΓ : Γ ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
    dsimp only [Γ]
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose,
      (isHermitian_fromBlocks_pauli μ).eq, fromBlocks_multiply]
    simp [pauli_mul_self, fromBlocks_one]
  have hV : (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ∈
      Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := hadamardUnitaryDouble.prop
  rw [fromBlocks_pauliFrame_eq]
  exact mul_mem (mul_mem (Unitary.star_mem hV) hΓ) hV

/-- The constructed crossing-mode matrix is unitary on the full source mode space. -/
theorem pauliCrossingReflection_mem_unitary {J : Type*} [Fintype J] [DecidableEq J]
    (μ : Fin 3) : pauliCrossingReflection (J := J) μ ∈
      Matrix.unitaryGroup (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ℂ := by
  have hM := pauliFrame_mem_unitary μ
  have hN := Matrix.map_star_mem_unitaryGroup_iff.mpr hM
  have hneg {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
      (hA : A ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ) :
      -A ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff] at hA ⊢
    simpa only [star_neg, neg_mul_neg] using hA
  let M := fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
  have hB : fromBlocks 0 (-(M.map star)) (-M) 0 ∈
      Matrix.unitaryGroup ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, fromBlocks_multiply]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose,
      (hneg hM).2, (hneg hN).2, fromBlocks_one]
  dsimp only [pauliCrossingReflection]
  apply Matrix.kronecker_mem_unitary (one_mem _)
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, ← star_eq_conjTranspose, hB.2, submatrix_one_equiv]


/-- The source mode matrix has only the two off-diagonal charge blocks. -/
theorem pauliCrossingReflection_apply {J : Type*} [DecidableEq J] (μ : Fin 3)
    (a b : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let M := fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    pauliCrossingReflection μ a b =
      if a.1 = b.1 then
        if a.2.1 = b.2.1 then 0 else
          -(if b.2.1 = 0 then M a.2.2 b.2.2 else star (M a.2.2 b.2.2))
      else 0 := by
  obtain ⟨j, g, k⟩ := a
  obtain ⟨l, h, m⟩ := b
  by_cases hj : j = l <;> fin_cases g <;> fin_cases h <;>
    simp [pauliCrossingReflection, kroneckerMap_apply,
      finTwoEquiv, Equiv.boolProdEquivSum, hj]

/-- Upper covering modes transform by the constructed unitary at every coordinate mirror. -/
theorem pairReflection_pauli_mirror_upMode_matrix {J : Type*} [Fintype J] [DecidableEq J]
    (μ : Fin 3) (c : ℤ) (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    Finsupp.pairReflection θ (fromBlocks (pauli μ) 0 0 (-pauli μ))
        (ExteriorAlgebra.upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      ∑ a, pauliCrossingReflection μ a i •
        ExteriorAlgebra.upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) a := by
  dsimp only
  rw [pairReflection_pauli_mirror_upMode_sum]
  obtain ⟨j, h, b⟩ := i
  fin_cases h <;>
    simp [pauliCrossingReflection_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_ite_irrel, ite_smul]

/-- Both spatial reflections act on lower modes by the negative conjugate of the same unitary. -/
theorem pairReflection_pauli_mirror_loMode_matrix {J : Type*} [Fintype J] [DecidableEq J]
    (ν : Fin 2) (c : ℤ) (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (i : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ))
        (ExteriorAlgebra.loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      ∑ a, (-star (pauliCrossingReflection ν.succ a i)) •
        ExteriorAlgebra.loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((θ (x j), α), 1)) 1) a := by
  dsimp only
  rw [pairReflection_pauli_mirror_loMode_sum]
  obtain ⟨j, h, b⟩ := i
  fin_cases h <;>
    simp [pauliCrossingReflection_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_ite_irrel, apply_ite, ite_smul]

/-- Every nonzero entry of the spatial mode unitary reverses charge and preserves weight. -/
theorem pauliCrossingReflection_charge_weight {J : Type*} [DecidableEq J]
    (ν : Fin 2) (w : J → ℝ) (ρ : ℝ) (i k : J × Fin 2 × (Fin 2 ⊕ Fin 2)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun a ↦ if a = 0 then 1 else -1) (fun a ↦ if a = 0 then -1 else 1)
    pauliCrossingReflection ν.succ i k ≠ 0 →
      ExteriorAlgebra.modeCharge i = -ExteriorAlgebra.modeCharge k ∧
      ExteriorAlgebra.modeWeight w ρ ε i = ExteriorAlgebra.modeWeight w ρ ε k := by
  intro ε hv
  obtain ⟨j, g, a⟩ := i
  obtain ⟨l, h, b⟩ := k
  rw [pauliCrossingReflection_apply] at hv
  by_cases hj : j = l
  · subst l
    fin_cases g <;> fin_cases h
    · simp at hv
    · have hm : fromBlocks (pauliFrame ν.succ) 0 0 (-pauliFrame ν.succ) a b ≠ 0 := by
        intro he
        simp [he] at hv
      refine ⟨by simp [ExteriorAlgebra.modeCharge], ?_⟩
      simpa [ε] using pauliFrame_modeWeight ν w ρ j 1 a b hm
    · have hm : fromBlocks (pauliFrame ν.succ) 0 0 (-pauliFrame ν.succ) a b ≠ 0 := by
        intro he
        simp [he] at hv
      refine ⟨by simp [ExteriorAlgebra.modeCharge], ?_⟩
      simpa [ε] using pauliFrame_modeWeight ν w ρ j 0 a b hm
    · simp at hv
  · simp [hj] at hv


end AbelianGauge
