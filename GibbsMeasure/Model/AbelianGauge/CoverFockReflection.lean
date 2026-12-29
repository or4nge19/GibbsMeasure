/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Matrix
public import GibbsMeasure.Model.AbelianGauge.CoverModeReflection

/-!
# The exterior unitary of the covering spin reflection

The crossing-mode reflection induces a unitary on the existing exterior basis,
followed by native reversal. This constructs `U = (∧v)r` of `QED3/QED3.tex`
(31a47c5):3056–3061, for the original doubled Pauli family and its Hadamard frame.
The insertion transformation :3067–3069 and operator transport :3071–3082
are separate statements; unitarity alone does not prove those identities.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra Matrix

namespace AbelianGauge

variable {J : Type*} [Fintype J] [DecidableEq J]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- The source Fock reflection, on the existing crossing labels with no extra modes. -/
def pauliFockReflection (μ : Fin 3) :
    Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
    ((ExteriorAlgebra.map (pauliCrossingReflection (J := J) μ).toLin').toLinearMap.comp
      CliffordAlgebra.reverse)

/-- `QED3.tex` (31a47c5):3060–3061: the full exterior-mode matrix and reversal sign. -/
theorem pauliFockReflection_eq_mul_diagonal (μ : Fin 3) :
    pauliFockReflection (J := J) μ =
      LinearMap.toMatrix (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
        (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
        (ExteriorAlgebra.map (pauliCrossingReflection (J := J) μ).toLin').toLinearMap *
      Matrix.diagonal (fun s : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ↦
        (-1 : ℂ) ^ s.card.choose 2) := by
  unfold pauliFockReflection
  rw [LinearMap.toMatrix_comp
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))).ExteriorAlgebra, toMatrix_reverse]

/-- The constructed source Fock matrix is unitary in every coordinate direction. -/
theorem pauliFockReflection_mem_unitary (μ : Fin 3) :
    pauliFockReflection (J := J) μ ∈
      Matrix.unitaryGroup (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ := by
  unfold pauliFockReflection
  have h : LinearMap.toMatrix (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (pauliCrossingReflection (J := J) μ).toLin' ∈
      Matrix.unitaryGroup (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ℂ := by
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    exact pauliCrossingReflection_mem_unitary μ
  exact toMatrix_map_comp_reverse_mem_unitaryGroup (R := ℂ)
    (M := J × Fin 2 × (Fin 2 ⊕ Fin 2) → ℂ) (I := J × Fin 2 × (Fin 2 ⊕ Fin 2))
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
    (pauliCrossingReflection (J := J) μ).toLin' h

/-- Every scalar weight intertwined by the source mode matrix is intertwined by its
full Fock reflection, including the diagonal reversal. -/
theorem pauliFockReflection_mul_fockWeight (μ : Fin 3)
    (u v : (J × Fin 2 × (Fin 2 ⊕ Fin 2)) → ℂ)
    (h : ∀ i k, pauliCrossingReflection μ i k ≠ 0 → u k = v i) :
    pauliFockReflection μ * fockWeight u = fockWeight v * pauliFockReflection μ := by
  have hA : pauliCrossingReflection μ * diagonal u =
      diagonal v * pauliCrossingReflection μ := by
    ext i k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hzero : pauliCrossingReflection μ i k = 0
    · simp [hzero]
    · rw [h i k hzero, mul_comm]
  have key := toMatrix_map_mul_fockWeight
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
    (Pi.basisFun ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
    (pauliCrossingReflection μ) u v hA
  rw [pauliFockReflection_eq_mul_diagonal]
  have hD : diagonal (fun s : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ↦
      (-1 : ℂ) ^ s.card.choose 2) * fockWeight u =
      fockWeight u * diagonal (fun s ↦ (-1 : ℂ) ^ s.card.choose 2) := by
    simp only [fockWeight, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    exact mul_comm _ _
  simp only [Matrix.toLin_eq_toLin'] at key
  rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, key, Matrix.mul_assoc]

/-- Spatial reflection preserves every function of the original crossing weights. -/
theorem pauliFockReflection_mul_weight (ν : Fin 2) (w : J → ℝ) (ρ : ℝ) (f : ℝ → ℂ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    pauliFockReflection ν.succ * fockWeight (fun i ↦ f (modeWeight w ρ ε i)) =
      fockWeight (fun i ↦ f (modeWeight w ρ ε i)) *
        pauliFockReflection ν.succ := by
  intro ε
  apply pauliFockReflection_mul_fockWeight
  intro i k h
  rw [(pauliCrossingReflection_charge_weight ν w ρ i k h).2]

/-- Charge reversal intertwines the conjugated phase with the original gauge phase. -/
theorem pauliFockReflection_mul_modePhase {P : Type*} [AddCommGroup P]
    (ν : Fin 2) (q : ℝ) (t : P →+ (J → ℝ)) (a : P) :
    pauliFockReflection ν.succ * fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) =
      fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) *
        pauliFockReflection ν.succ := by
  apply pauliFockReflection_mul_fockWeight
  intro i k h
  have hc := (pauliCrossingReflection_charge_weight ν (fun _ ↦ 0) 0 i k h).1
  have hj : i.1 = k.1 := by
    by_contra hn
    exact h (by simp [pauliCrossingReflection_apply, hn])
  simp only [Pi.star_apply, modePhase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  rw [hj, hc]
  congr 1
  push_cast
  ring
/-- The constructed source Fock reflection transports both square-root weights and the
gauge phase of a cut matrix. No positivity or non-vanishing condition on weights is needed. -/
theorem pauliFockReflection_weighted {P : Type*} [AddCommGroup P]
    (ν : Fin 2) (w : J → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (a : P)
    (T : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let D := fockWeight (fun i ↦ (Real.sqrt (modeWeight w ρ ε i) : ℂ))
    let U := pauliFockReflection (J := J) ν.succ
    U * (D * T * fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) * D).map star * Uᴴ =
      D * (U * T.map star * Uᴴ) * fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) * D := by
  intro ε D U
  have hD := pauliFockReflection_mul_weight ν w ρ (fun z ↦ (Real.sqrt z : ℂ))
  change U * D = D * U at hD
  have hP := pauliFockReflection_mul_modePhase ν q t a
  have hDH : Dᴴ = D := by
    simp only [D, conjTranspose_fockWeight]
    congr 1
    funext i
    simp
  have hstar (M : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) :
      M.map (starRingEnd ℂ) = M.map star := by
    ext s t
    simp only [Matrix.map_apply, starRingEnd_apply]
  have hDs : D.map (starRingEnd ℂ) = D := by
    rw [hstar]
    simpa only [Matrix.conjTranspose, D, transpose_fockWeight] using hDH
  have hDP : D * Uᴴ = Uᴴ * D := by
    simpa only [Matrix.conjTranspose_mul, hDH] using congrArg Matrix.conjTranspose hD
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem (pauliFockReflection_mem_unitary _)
  have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem (pauliFockReflection_mem_unitary _)
  have hPP : (fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a)).map (starRingEnd ℂ) =
      fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) := by
    rw [hstar]
    simpa only [Matrix.conjTranspose, transpose_fockWeight] using
      conjTranspose_fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a)
  have hPU : fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) * Uᴴ =
      Uᴴ * fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) := by
    calc
      _ = Uᴴ * (U * fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a))) * Uᴴ := by
        rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = Uᴴ * (fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) * U) * Uᴴ := by rw [hP]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU', Matrix.mul_one]
  change U * (D * T * fockWeight (modePhase (s := Fin 2 ⊕ Fin 2) q t a) * D).map
    (starRingEnd ℂ) * Uᴴ = _
  simp only [Matrix.map_mul (f := starRingEnd ℂ), hDs, hPP]
  rw [hstar T]
  calc
    U * (D * T.map star * fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) * D) * Uᴴ =
        (U * D) * T.map star *
          fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) * (D * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = (D * U) * T.map star *
        (fockWeight (star (modePhase (s := Fin 2 ⊕ Fin 2) q t a)) * Uᴴ) * D := by
      rw [hD, hDP]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hPU]; simp only [Matrix.mul_assoc]

/-- Spatial reflection conjugates a crossing weight times its gauge phase.
The scalar function of the weight may be complex valued. -/
theorem pauliFockReflection_fockWeight_phase {P : Type*} [AddCommGroup P]
    (ν : Fin 2) (w : J → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (a : P) (f : ℝ → ℂ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let U := pauliFockReflection (J := J) ν.succ
    U * (fockWeight (fun i ↦ f (modeWeight w ρ ε i) * modePhase q t a i)).map star * Uᴴ =
      fockWeight (fun i ↦ star (f (modeWeight w ρ ε i)) * modePhase q t a i) := by
  intro ε U
  have hs (i k : J × Fin 2 × (Fin 2 ⊕ Fin 2))
      (h : pauliCrossingReflection ν.succ i k ≠ 0) :
      star (modePhase q t a k) = modePhase q t a i := by
    have hc := (pauliCrossingReflection_charge_weight ν w ρ i k h).1
    have hj : i.1 = k.1 := by
      by_contra hn
      exact h (by simp [pauliCrossingReflection_apply, hn])
    simp only [modePhase, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    rw [hj, hc]
    congr 1
    push_cast
    ring
  have hm : (fockWeight (fun i ↦ f (modeWeight w ρ ε i) * modePhase q t a i)).map star =
      fockWeight (fun i ↦ star (f (modeWeight w ρ ε i)) * star (modePhase q t a i)) := by
    simpa only [Matrix.conjTranspose, transpose_fockWeight, Pi.star_def, star_mul',
      mul_comm] using
      conjTranspose_fockWeight (fun i ↦ f (modeWeight w ρ ε i) * modePhase q t a i)
  have hi := pauliFockReflection_mul_fockWeight ν.succ
    (fun i ↦ star (f (modeWeight w ρ ε i)) * star (modePhase q t a i))
    (fun i ↦ star (f (modeWeight w ρ ε i)) * modePhase q t a i) (by
      intro i k h
      rw [hs i k h, (pauliCrossingReflection_charge_weight ν w ρ i k h).2])
  have hUU : pauliFockReflection (J := J) ν.succ * Uᴴ = 1 :=
    Unitary.mul_star_self_of_mem (pauliFockReflection_mem_unitary _)
  rw [hm, hi, Matrix.mul_assoc, hUU, Matrix.mul_one]

end AbelianGauge
