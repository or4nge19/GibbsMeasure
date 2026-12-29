/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutReflection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernelSign
public import GibbsMeasure.Model.AbelianGauge.CoverFockReflection
public import GibbsMeasure.Model.AbelianGauge.CoverPotentialReflection
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel

/-!
# Spatial reflection of covering mode insertions

The original doubled-Pauli reflection conjugates a parity-preserving inserted
matrix by the constructed exterior unitary, at arbitrary lower and upper chamber
placements and every spatial mirror offset. The crossing-kernel identity includes
both square-root weights, phase, crossing exponential and Gaussian divisor.
The covering identity also transports both real potentials, oriented links, temporal
gradients and neighbor placements. Gauge grading supplies parity for the finite
regularized kernel sums. The local antiunitary and operator transport of
`QED3/QED3.tex` (31a47c5):3071–3082 are separate statements.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra Matrix AffineSignedPerm MeasureTheory CubicalCell

namespace AbelianGauge

variable {J : Type*} [Fintype J] [DecidableEq J]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- The spatial Pauli reflection formula for the cut factor of an insertion.
The two chamber placements are arbitrary; the full weighted kernel identity is separate. -/
theorem reflection_pauli_modeInsertion (ν : Fin 2) (c : ℤ)
    (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (T : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
    (hT : ∀ s t, T s t ≠ 0 → Even (s.card + t.card)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (map (modeEmb (lo x) (up y))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap T)) =
      map (modeEmb (lo (θ ∘ x)) (up (θ ∘ y)))
        (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
          (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap
          (pauliFockReflection ν.succ * T.map star * (pauliFockReflection ν.succ)ᴴ)) := by
  let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
    (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
  let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
  let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
  let lo : (J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) →
      (J × Fin 2 × (Fin 2 ⊕ Fin 2)) → CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ := fun z ↦
    loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
      (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
      (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
  let up : (J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) →
      (J × Fin 2 × (Fin 2 ⊕ Fin 2)) → CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ := fun z ↦
    upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
      (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
      (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
  have key := reflection_cutElement_sum_smul (R := ℂ)
    (I := J × Fin 2 × (Fin 2 ⊕ Fin 2)) (J := J × Fin 2 × (Fin 2 ⊕ Fin 2))
    (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
    (lo x) (up y) (lo (θ ∘ x)) (up (θ ∘ y)) (pauliCrossingReflection ν.succ)
    (fun i ↦ pairReflection_pauli_mirror_loMode_matrix ν c x i)
    (fun i ↦ pairReflection_pauli_mirror_upMode_matrix ν.succ c y i) T hT
  dsimp only
  simp only [ins_eq_sum_reverse_mul modeSwap_basisFun_inr, map_cutElement,
    modeEmb_basisFun, ofLex_toLex, Sum.elim_inl, Sum.elim_inr,
    pauliFockReflection_eq_mul_diagonal]
  exact key

/-- Gauge grading supplies parity for every term of the regularized normal form.
This specializes the cut reflection to the constructed kernels without a parity premise. -/
theorem reflection_pauli_regularizedModeInsertion {S κ : Type*}
    [Fintype S] [DecidableEq S] [Fintype κ] {q : ℝ} (hq : 0 < q)
    (ν : Fin 2) (c : ℤ) (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom
      (δ j))
    (t : ℝ) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ)
    (A B : EuclideanSpace ℝ S) :
    -- Use the order's equality instance, as in `sum_regularizedKernel_even`.
    let T := ∑ j, (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (MeasureTheory.Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j) A B)
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (map (modeEmb (lo x) (up y))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap T)) =
      map (modeEmb (lo (θ ∘ x)) (up (θ ∘ y)))
        (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
          (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap
          (pauliFockReflection ν.succ * T.map star * (pauliFockReflection ν.succ)ᴴ)) := by
  exact reflection_pauli_modeInsertion ν c x y _
    (sum_regularizedKernel_even hq.ne' hΥ t Q lam cc A B)

/-- The cut reflection transports all square-root weights and gauge phases.
Parity is required only of the original matrix entries. -/
theorem reflection_pauli_weightedModeInsertion {P : Type*} [AddCommGroup P] (ν : Fin 2) (c : ℤ)
    (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (w : J → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (a : P)
    (T : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
    (hT : ∀ s t, T s t ≠ 0 → Even (s.card + t.card)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let D : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ :=
      fockWeight (fun i ↦ (Real.sqrt (modeWeight w ρ ε i) : ℂ))
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (map (modeEmb (lo x) (up y))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap (D * T * fockWeight (modePhase q t a) * D))) =
      map (modeEmb (lo (θ ∘ x)) (up (θ ∘ y)))
        (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
          (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap
          (D * (pauliFockReflection ν.succ * T.map star *
            (pauliFockReflection ν.succ)ᴴ) * fockWeight (modePhase q t a) * D)) := by
  intro ε g θ lo up D
  have hp : ∀ s r : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)),
      (D * T * fockWeight (modePhase q t a) * D :
        Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) s r ≠ 0 →
      Even (s.card + r.card) := by
    intro s r h
    apply hT s r
    intro hz
    exact h (by simp [D, fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, hz])
  have h := reflection_pauli_modeInsertion ν c x y
    (D * T * fockWeight (modePhase q t a) * D) hp
  rw [pauliFockReflection_weighted ν w ρ q t a] at h
  exact h

omit [DecidableEq J] in
/-- The crossing exponential is fixed by spatial reflection, with its two placements
reflected and the original crossing weights and gauge phases preserved. -/
theorem reflection_pauli_crossingExp {P : Type*} [AddCommGroup P]
    (ν : Fin 2) (c : ℤ) (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (w : J → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (a : P) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (map (modeEmb (lo x) (up y))
        (IsNilpotent.exp (-crossingSum
          (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
          (fun i ↦ (modeWeight w ρ ε i : ℂ) * modePhase q t a i)))) =
      map (modeEmb (lo (θ ∘ x)) (up (θ ∘ y)))
        (IsNilpotent.exp (-crossingSum
          (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
          (fun i ↦ (modeWeight w ρ ε i : ℂ) * modePhase q t a i))) := by
  classical
  intro ε g θ lo up
  let U := pauliFockReflection (J := J) ν.succ
  let φ := modePhase (s := Fin 2 ⊕ Fin 2) q t a
  let C := fun (z z' : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
      (T : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) ↦
    map (modeEmb (lo z) (up z'))
      (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
        (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) modeSwap T)
  have hx := reflection_pauli_modeInsertion ν c x y
    (fockWeight (fun i ↦ -(modeWeight w ρ ε i : ℂ) * φ i)) (by
      intro s r h
      by_cases hsr : s = r
      · subst r; exact ⟨s.card, rfl⟩
      · exact (h (by simp [fockWeight, hsr])).elim)
  have hdiag : U * (fockWeight (fun i ↦ -(modeWeight w ρ ε i : ℂ) * φ i)).map star * Uᴴ =
      fockWeight (fun i ↦ -(modeWeight w ρ ε i : ℂ) * φ i) := by
    simpa only [star_neg, Complex.star_def, Complex.conj_ofReal] using
      pauliFockReflection_fockWeight_phase ν w ρ q t a (fun z ↦ -(z : ℂ))
  change reflection _ (C x y _) = C (θ ∘ x) (θ ∘ y) _ at hx
  rw [hdiag] at hx
  have hc : (fun i ↦ -(modeWeight w ρ ε i : ℂ) * φ i) =
      -(fun i ↦ (modeWeight w ρ ε i : ℂ) * φ i) := by
    funext i; exact neg_mul _ _
  have hfw (z z' : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
      (cc : (J × Fin 2 × (Fin 2 ⊕ Fin 2)) → ℂ) :
      C z z' (fockWeight cc) = map (modeEmb (lo z) (up z'))
        (IsNilpotent.exp (crossingSum
          (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) cc)) := by
    dsimp only [C]
    apply congrArg (map (modeEmb (lo z) (up z')))
    let T := @fockWeight ℂ (J × Fin 2 × (Fin 2 ⊕ Fin 2))
      (@LinearOrder.toDecidableEq _ inferInstance) inferInstance cc
    have he : fockWeight cc = T := by
      ext s r
      by_cases h : s = r
      · subst r; simp [T, fockWeight]
      · simp [T, fockWeight, h]
    rw [he]
    exact ins_fockWeight_eq_exp_crossingSum modeSwap_basisFun_inr cc
  simpa only [hfw, hc, crossingSum_neg] using hx

/-- Spatial reflection of the complete crossing kernel at fixed real arguments.
The Gaussian divisor, both weight factors, phase and crossing exponential are included.
The covering-lattice identity additionally transports the real potentials and links. -/
theorem reflection_pauli_crossingInsKernel {S P : Type*} [Fintype S] [AddCommGroup P]
    (ν : Fin 2) (c : ℤ) (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (w : J → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
    (hk : ∀ A B s r, k A B s r ≠ 0 → Even (s.card + r.card))
    (A B : S → ℝ) (a : P) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (crossingInsKernel (lo x) (up y) (modeWeight w ρ ε) (modePhase q t) d k A B a) =
      crossingInsKernel (lo (θ ∘ x)) (up (θ ∘ y)) (modeWeight w ρ ε) (modePhase q t) d
        (fun A B ↦ pauliFockReflection ν.succ * (k A B).map star *
          (pauliFockReflection ν.succ)ᴴ) A B a := by
  intro ε g θ lo up
  let F := Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ))
  let φ := modePhase (s := Fin 2 ⊕ Fin 2) q t a
  have hcut := reflection_pauli_weightedModeInsertion ν c x y w ρ q t a
    (k A (B + d a)) (hk A (B + d a))
  have hcross : reflection F
      (map (modeEmb (lo x) (up y))
        (IsNilpotent.exp (-crossingSum
          (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
          (fun i ↦ (modeWeight w ρ ε i : ℂ) * φ i)))) =
      map (modeEmb (lo (θ ∘ x)) (up (θ ∘ y)))
        (IsNilpotent.exp (-crossingSum
          (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
            (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
          (fun i ↦ (modeWeight w ρ ε i : ℂ) * φ i))) :=
    reflection_pauli_crossingExp ν c x y w ρ q t a
  let E := fun (z z' : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) ↦
    map (modeEmb (lo z) (up z'))
      (IsNilpotent.exp (-crossingSum
        (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ
          (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
        (fun i ↦ (modeWeight w ρ ε i : ℂ) * φ i)))
  have hcomm (z : ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) :
      Commute (E (θ ∘ x) (θ ∘ y)) z := by
    dsimp only [E, crossingSum, quadratic]
    rw [map_exp_neg_sum_smul_ι_mul_ι]
    exact commute_exp_neg_quadratic _ _ _ _ z
  simp only [crossingInsKernel, insKernel, map_smul, map_mul,
    reflection_smul, reflection_mul]
  dsimp only [F, φ] at hcross
  dsimp only at hcut
  -- The kernel definition inherits its scalar structure through `RCLike`.
  have hR : (inferInstance : RCLike ℂ).toDenselyNormedField.toNormedField.toField.toCommRing =
      Complex.commRing := rfl
  simp (config := { instances := true }) only [hR, RCLike.ofReal_eq_complex_ofReal] at *
  let D := fockWeight (fun i ↦ (Real.sqrt (modeWeight w ρ ε i) : ℂ))
  -- Normalize the two decidable-equality paths on the finite mode subsets.
  have hW (T : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) :
      (letI : DecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) :=
          LinearOrder.toDecidableEq
       fockWeight (fun i ↦ (Real.sqrt (modeWeight w ρ ε i) : ℂ)) * T *
         fockWeight φ * fockWeight (fun i ↦ (Real.sqrt (modeWeight w ρ ε i) : ℂ))) =
        D * T * fockWeight φ * D := by
    ext s r
    simp [D, fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal]
  dsimp only [φ] at hW
  simp only [hW]
  rw [hcross, hcut]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (hcomm _).eq

/-- Gauge grading discharges the parity condition for the full crossing kernel
of a finite regularized normal form, at every pair of real arguments. -/
theorem reflection_pauli_regularizedCrossingInsKernel {S κ P : Type*}
    [Fintype S] [DecidableEq S] [Fintype κ] [AddCommGroup P] {q : ℝ} (hq : 0 < q)
    (ν : Fin 2) (c : ℤ) (x y : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom
      (δ j))
    (t : ℝ) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ)
    (w : J → ℝ) (ρ : ℝ) (tP : P →+ (J → ℝ)) (d : P →+ (S → ℝ))
    (A B : S → ℝ) (a : P) :
    let k := fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (MeasureTheory.Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
        (WithLp.toLp 2 A) (WithLp.toLp 2 B))
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let lo := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      loMode (hadamardUnitaryDouble : Matrix _ _ ℂ) ε
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    let up := fun z : J → (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦
      upMode (hadamardUnitaryDouble : Matrix _ _ ℂ)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((z j, α), 1)) 1)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (crossingInsKernel (lo x) (up y) (modeWeight w ρ ε) (modePhase q tP) d k A B a) =
      crossingInsKernel (lo (θ ∘ x)) (up (θ ∘ y)) (modeWeight w ρ ε) (modePhase q tP) d
        (fun A B ↦ pauliFockReflection ν.succ * (k A B).map star *
          (pauliFockReflection ν.succ)ᴴ) A B a := by
  intro k
  exact reflection_pauli_crossingInsKernel ν c x y w ρ q tP d k
    (fun A B ↦ sum_regularizedKernel_even hq.ne' hΥ t Q lam cc
      (WithLp.toLp 2 A) (WithLp.toLp 2 B)) A B a

/-- Spatial reflection of a covering insertion transports both real potentials,
temporal phases, gradients and chamber neighbors on their original finite label sets. -/
theorem reflection_pauli_coverLatticeInsKernel {S : Type*} [Fintype S]
    (ν : Fin 2) (c : ℤ) (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin 2 → ℤ) × Fin 2) (yJ : J → Fin 2 → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
    (hk : ∀ A B s r, k A B s r ≠ 0 → Even (s.card + r.card))
    (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let η : S → ℤˣ := fun σ ↦ if (L σ).2 = ν then -1 else 1
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k
          (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
            (fun i ↦ if i = ν.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)) =
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L'
        (fun j ↦ h • yJ j)
        (fun A B ↦ pauliFockReflection ν.succ * (k (η • A) (η • B)).map star *
          (pauliFockReflection ν.succ)ᴴ) Â := by
  intro ε g h θ η L'
  rw [coverLatticeInsKernel_pullback_mirrorReflection]
  have hn (j : J) : chamberNeighbor (AddMonoidHom.id _) (θ (x j)) (b j) =
      θ (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) := by
    apply chamberNeighbor_chamberMap
    intro z v
    simp only [AddMonoidHom.id_apply, g, smul_def, smul_add, add_assoc]
  let A₁ : S → ℝ := fun σ ↦
    Â (linkEquiv (Fin.cons (t₀ + 1) (L' σ).1, (L' σ).2.succ))
  let A₀ : S → ℝ := fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L' σ).1, (L' σ).2.succ))
  let a : (Fin 2 → ℤ) → ℝ := fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))
  have key := reflection_pauli_crossingInsKernel ν c x
    (fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))
    (fun j ↦ w (b j)) ρ q (siteEval (fun j ↦ h • yJ j)) (linkGradient L')
    (fun A B ↦ k (η • A) (η • B)) (fun A B ↦ hk (η • A) (η • B)) A₁ A₀ a
  have hψ (tag : Fin 2) :
      (fun (j : J) (α : Fin 2 ⊕ Fin 2) ↦
        (Finsupp.single
          (toLex ((θ (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)), α), tag)) 1 :
            CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) =
      (fun (j : J) (α : Fin 2 ⊕ Fin 2) ↦
        (Finsupp.single
          (toLex ((chamberNeighbor (AddMonoidHom.id _) (θ (x j)) (b j), α), tag)) 1 :
            CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) := by
    funext j α
    exact congrArg (fun z ↦ Finsupp.single (toLex ((z, α), tag)) (1 : ℂ)) (hn j).symm
  dsimp only at key
  simp only [Function.comp_apply] at key
  rw [hψ 0, hψ 1] at key
  exact key

/-- Gauge grading supplies parity for spatial reflection of the actual finite
regularized covering insertion, with no separate parity hypothesis. -/
theorem reflection_pauli_regularizedCoverLatticeInsKernel {S κ : Type*}
    [Fintype S] [DecidableEq S] [Fintype κ] {q : ℝ} (hq : 0 < q)
    (ν : Fin 2) (c : ℤ) (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3))
    (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ) (t₀ : ℤ)
    (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom
      (δ j))
    (t : ℝ) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ)
    (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    let k := fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (MeasureTheory.Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
        (WithLp.toLp 2 A) (WithLp.toLp 2 B))
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let η : S → ℤˣ := fun σ ↦ if (L σ).2 = ν then -1 else 1
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    reflection (Finsupp.pairReflection θ (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k
          (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
            (fun i ↦ if i = ν.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)) =
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L'
        (fun j ↦ h • yJ j)
        (fun A B ↦ pauliFockReflection ν.succ * (k (η • A) (η • B)).map star *
          (pauliFockReflection ν.succ)ᴴ) Â := by
  intro k
  exact reflection_pauli_coverLatticeInsKernel ν c x b w ρ q t₀ L yJ k
    (fun A B ↦ sum_regularizedKernel_even hq.ne' hΥ t Q lam cc
      (WithLp.toLp 2 A) (WithLp.toLp 2 B)) Â

end AbelianGauge
