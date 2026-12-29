/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurIter

/-!
# The penalty Schur complement of real matrices is real

* `Matrix.map_nonsing_inv`: a ring homomorphism of fields commutes with the nonsingular inverse,
  `A⁻¹.map f = (A.map f)⁻¹`, with no invertibility hypothesis (both sides are `0` at a singular
  matrix); the companion of `RingHom.map_adjugate` and `RingHom.map_det`.
* `Matrix.map_ofRealHom_map_re_of_map_starRingEnd`: a complex matrix fixed by the entrywise
  conjugation is the complexification of its real part.
* `Matrix.penaltySchur_map_ofRealHom`, `Matrix.penaltySchurIter_map_ofRealHom`: the penalty Schur
  complement `b - b² Q (A + b QᴴQ)⁻¹ Qᴴ` and its iterates commute with the complexification;
  `Matrix.penaltySchurIter_eq_map_ofRealHom_of_map_starRingEnd`: the iterated complement of a
  complex matrix fixed by the entrywise conjugation along real steps is the complexification of
  the iterated complement of its real part.
-/

@[expose] public section

namespace Matrix

/-- **A ring homomorphism of fields commutes with the nonsingular inverse**:
`A⁻¹.map f = (A.map f)⁻¹` for every square matrix `A`; at a singular `A` both sides are `0`. -/
theorem map_nonsing_inv {n K K' : Type*} [Fintype n] [DecidableEq n] [Field K] [Field K']
    (f : K →+* K') (A : Matrix n n K) : A⁻¹.map f = (A.map f)⁻¹ := by
  have h : f.mapMatrix A⁻¹ = (f.mapMatrix A)⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def, ← f.map_det, ← f.map_adjugate, Ring.inverse_eq_inv,
      Ring.inverse_eq_inv, ← map_inv₀ f]
    ext i j
    simp
  simpa only [RingHom.mapMatrix_apply] using h

/-- **A complex matrix fixed by the entrywise conjugation is the complexification of its real
part**: if `M.map conj = M`, then `(M.map re).map ofReal = M`. -/
theorem map_ofRealHom_map_re_of_map_starRingEnd {m n : Type*} {M : Matrix m n ℂ}
    (hM : M.map (starRingEnd ℂ) = M) : (M.map Complex.re).map Complex.ofRealHom = M := by
  ext i j
  have h := congrFun (congrFun hM i) j
  rw [Matrix.map_apply] at h
  rw [Matrix.map_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  exact Complex.conj_eq_iff_re.1 h

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The penalty Schur complement commutes with the complexification**: for real `A`, `Q` and
`b`, `penaltySchur (A.map ofReal) (Q.map ofReal) b = (penaltySchur A Q b).map ofReal`. -/
theorem penaltySchur_map_ofRealHom (A : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (b : ℝ) :
    penaltySchur (A.map Complex.ofRealHom) (Q.map Complex.ofRealHom) b =
      (penaltySchur A Q b).map Complex.ofRealHom := by
  have hQ : (Q.map Complex.ofRealHom)ᴴ = Qᴴ.map Complex.ofRealHom :=
    (conjTranspose_map _ fun _ ↦ by simp).symm
  have hc : Complex.ofRealHom (RCLike.ofReal b : ℝ) = (RCLike.ofReal b : ℂ) := rfl
  have hb : ∀ M : Matrix ι ι ℝ, ((RCLike.ofReal b : ℝ) • M).map Complex.ofRealHom =
      (RCLike.ofReal b : ℂ) • M.map Complex.ofRealHom := fun M ↦ by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hc]
  have hF : A.map Complex.ofRealHom + (RCLike.ofReal b : ℂ) •
        ((Q.map Complex.ofRealHom)ᴴ * Q.map Complex.ofRealHom) =
      (A + (RCLike.ofReal b : ℝ) • (Qᴴ * Q)).map Complex.ofRealHom := by
    rw [hQ, Matrix.map_add _ (map_add Complex.ofRealHom), hb, Matrix.map_mul]
  have hinv : ((A + (RCLike.ofReal b : ℝ) • (Qᴴ * Q)).map Complex.ofRealHom)⁻¹ =
      (A + (RCLike.ofReal b : ℝ) • (Qᴴ * Q))⁻¹.map Complex.ofRealHom :=
    (map_nonsing_inv Complex.ofRealHom _).symm
  change (RCLike.ofReal b : ℂ) • (1 : Matrix κ κ ℂ) - (RCLike.ofReal b : ℂ) ^ 2 •
      (Q.map Complex.ofRealHom * (A.map Complex.ofRealHom + (RCLike.ofReal b : ℂ) •
        ((Q.map Complex.ofRealHom)ᴴ * Q.map Complex.ofRealHom))⁻¹ *
          (Q.map Complex.ofRealHom)ᴴ) =
    ((RCLike.ofReal b : ℝ) • (1 : Matrix κ κ ℝ) - (RCLike.ofReal b : ℝ) ^ 2 •
      (Q * (A + (RCLike.ofReal b : ℝ) • (Qᴴ * Q))⁻¹ * Qᴴ)).map Complex.ofRealHom
  rw [hF, hinv, hQ, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      one_apply_eq, map_sub, map_mul, map_pow, hc, map_one]
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      one_apply_ne h, map_sub, map_mul, map_pow, hc, map_zero]

variable {X : ℕ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- **The iterated penalty Schur complement commutes with the complexification**: for a real
operator `A`, real steps `Q k` and real penalties, the chain of the complexified data is the
complexification of the real chain. -/
theorem penaltySchurIter_map_ofRealHom (A : Matrix (X 0) (X 0) ℝ)
    (Q : ∀ k, Matrix (X (k + 1)) (X k) ℝ) (b : ℕ → ℝ) (s : ℕ) :
    penaltySchurIter (A.map Complex.ofRealHom) (fun k ↦ (Q k).map Complex.ofRealHom) b s =
      (penaltySchurIter A Q b s).map Complex.ofRealHom := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [penaltySchurIter_succ, ih, penaltySchur_map_ofRealHom]

/-- **The chain of a real complex operator is real**: if `A.map conj = A`, then along real
steps `Q k` the iterated penalty Schur complement of `A` is the complexification of that of the
real part `A.map re`. -/
theorem penaltySchurIter_eq_map_ofRealHom_of_map_starRingEnd {A : Matrix (X 0) (X 0) ℂ}
    (hA : A.map (starRingEnd ℂ) = A) (Q : ∀ k, Matrix (X (k + 1)) (X k) ℝ) (b : ℕ → ℝ)
    (s : ℕ) :
    penaltySchurIter A (fun k ↦ (Q k).map Complex.ofRealHom) b s =
      (penaltySchurIter (A.map Complex.re) Q b s).map Complex.ofRealHom := by
  have h := penaltySchurIter_map_ofRealHom (A.map Complex.re) Q b s
  rwa [map_ofRealHom_map_re_of_map_starRingEnd hA] at h

end Matrix

/-- info:
'Matrix.map_nonsing_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_nonsing_inv

/-- info:
'Matrix.map_ofRealHom_map_re_of_map_starRingEnd' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_ofRealHom_map_re_of_map_starRingEnd

/-- info:
'Matrix.penaltySchur_map_ofRealHom' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_map_ofRealHom

/-- info:
'Matrix.penaltySchurIter_map_ofRealHom' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_map_ofRealHom

/-- info:
'Matrix.penaltySchurIter_eq_map_ofRealHom_of_map_starRingEnd' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_eq_map_ofRealHom_of_map_starRingEnd
