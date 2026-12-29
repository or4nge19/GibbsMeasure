/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReading
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# The component of degree `(1, 1)` under a substitution of the generators

The number `𝗓_k` of QED3_supplement.tex 4c4750b Proposition 6.3 (b) is read off the density
after the fields `ψ = H_k(Ω_k) Ψ`, `χ = δ_{α,Ω_k} ψ`, `ψ̄ = H̄_k(Ω_k) Ψ̄`, `χ̄ = δ_{α,-Ω_k} ψ̄`
are inserted (proof, Step 2, l.4985–5017). This file owns the linear algebra of that insertion:

* `AbelianGauge.Extraction.bilinearCoeff_gen_mul_gen`: the component of `ψ̄_i ψ_j` at `(v', v)`
  is `v'_i v_j`;
* `AbelianGauge.Extraction.bilinearCoeff_eq_dotProduct_mulVec`: the component at `(v', v)` is
  `v'ᵀ C v`, `C` the matrix of the coefficients of `ψ̄_i ψ_j`;
* `AbelianGauge.Extraction.bilinearCoeff_map_pairMap`: under the substitution
  `ψ_j ↦ ∑_k P_{kj} ψ_k`, `ψ̄_i ↦ ∑_l Q_{li} ψ̄_l` (`ExteriorAlgebra.pairMap P Q`), the component
  at `(v', v)` is the component of the element at `(v' Q, v P)`;
* `AbelianGauge.Extraction.bilinearCoeff_diagBilin`: the component of the mass pairing
  `ν ∑_x ψ̄(x)ᵀ A ψ(x)` at `(v', v)` is `ν ∑_x v'(x)ᵀ A v(x)`.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 (b), proof, Step 2 (l.4985–5017).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge.Extraction

section Substitution

variable {κ κ' : Type*} [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- **The component of `ψ̄_i ψ_j`**: the component of degree `(1, 1)` of `ψ̄_i ψ_j` at `(v', v)`
is `v'_i v_j`. -/
theorem bilinearCoeff_gen_mul_gen (v' v : κ → ℂ) (i j : κ) :
    bilinearCoeff v' v (gen (toLex (i, (1 : Fin 2))) * gen (toLex (j, (0 : Fin 2)))) =
      v' i * v j := by
  have hne : ∀ a b : κ, (toLex (a, (1 : Fin 2)) : κ ×ₗ Fin 2) ≠ toLex (b, (0 : Fin 2)) :=
    fun a b h ↦ by simp at h
  have hc : ∀ a b : κ, pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2)))
      (gen (toLex (i, (1 : Fin 2))) * gen (toLex (j, (0 : Fin 2))) :
        ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) = if a = i ∧ b = j then 1 else 0 := by
    intro a b
    rw [pairCoeff_gen_mul_gen (hne a b)]
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hne]
    · have h1 : ¬ ((toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) = toLex (a, (1 : Fin 2)) ∧
          (toLex (j, (0 : Fin 2)) : κ ×ₗ Fin 2) = toLex (b, (0 : Fin 2))) := by
        rintro ⟨h1, h2⟩
        exact h ⟨(congrArg Prod.fst (toLex.injective h1)).symm,
          (congrArg Prod.fst (toLex.injective h2)).symm⟩
      have h2 : ¬ ((toLex (i, (1 : Fin 2)) : κ ×ₗ Fin 2) = toLex (b, (0 : Fin 2)) ∧
          (toLex (j, (0 : Fin 2)) : κ ×ₗ Fin 2) = toLex (a, (1 : Fin 2))) :=
        fun h' ↦ hne _ _ h'.1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h, sub_zero]
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hc, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ ha h.1)
    (by simp), Finset.sum_eq_single j (fun b _ hb ↦ ite_eq_right fun h ↦ hb h.2) (by simp),
    ite_eq_left ⟨rfl, rfl⟩]

/-- **The component of degree `(1, 1)` as a bilinear form**: the component of `x` at `(v', v)`
is `v'ᵀ C v` for the matrix `C_{ij}` of the coefficients of `ψ̄_i ψ_j` in `x`. -/
theorem bilinearCoeff_eq_dotProduct_mulVec (v' v : κ → ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    bilinearCoeff v' v x = v' ⬝ᵥ ((Matrix.of fun i j ↦
      pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x) *ᵥ v) := by
  simp only [bilinearCoeff, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct,
    mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The component of degree `(1, 1)` under a pair substitution** (QED3_supplement.tex 4c4750b
l.4985–5017: the fields inserted into the density): for the substitution `pairMap P Q`,
`ψ_j ↦ ∑_k P_{kj} ψ_k`, `ψ̄_i ↦ ∑_l Q_{li} ψ̄_l`, the component of degree `(1, 1)` of the image of
`x` at `(v', v)` is the component of `x` at `(v' Q, v P)`. -/
theorem bilinearCoeff_map_pairMap (P Q : Matrix κ' κ ℂ) (v' v : κ' → ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    bilinearCoeff v' v (ExteriorAlgebra.map (pairMap P Q) x) =
      bilinearCoeff (v' ᵥ* Q) (v ᵥ* P) x := by
  have hsum : ∀ F : κ ×ₗ Fin 2 → ℂ, ∑ a, F a = ∑ i, (F (toLex (i, 0)) + F (toLex (i, 1))) := by
    intro F
    rw [← Equiv.sum_comp toLex F, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  have hne : ∀ a b : κ, ¬ ((toLex (a, (1 : Fin 2)) : κ ×ₗ Fin 2) = toLex (b, (0 : Fin 2))) :=
    fun a b h ↦ by simp at h
  have h11 : ∀ (i : κ) (l : κ'),
      pairMap P Q (Pi.single (toLex (i, (1 : Fin 2))) 1) (toLex (l, (1 : Fin 2))) = Q l i := by
    intro i l
    rw [pairMap_single_one]
    simp [Finset.sum_apply, Pi.single_apply]
  have h10 : ∀ (i : κ) (k : κ'),
      pairMap P Q (Pi.single (toLex (i, (1 : Fin 2))) 1) (toLex (k, (0 : Fin 2))) = 0 := by
    intro i k
    rw [pairMap_single_one]
    simp [Finset.sum_apply]
  have h01 : ∀ (j : κ) (l : κ'),
      pairMap P Q (Pi.single (toLex (j, (0 : Fin 2))) 1) (toLex (l, (1 : Fin 2))) = 0 := by
    intro j l
    rw [pairMap_single_zero]
    simp [Finset.sum_apply]
  have h00 : ∀ (j : κ) (k : κ'),
      pairMap P Q (Pi.single (toLex (j, (0 : Fin 2))) 1) (toLex (k, (0 : Fin 2))) = P k j := by
    intro j k
    rw [pairMap_single_zero]
    simp [Finset.sum_apply, Pi.single_apply]
  have hp : ∀ (l k : κ'), pairCoeff (toLex (l, (1 : Fin 2))) (toLex (k, (0 : Fin 2)))
      (ExteriorAlgebra.map (pairMap P Q) x) = ∑ i, ∑ j, Q l i * P k j *
        pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x := by
    intro l k
    rw [pairCoeff_map (pairMap P Q) (p := toLex (l, (1 : Fin 2))) (q := toLex (k, (0 : Fin 2)))
      (by simp) x, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum, hsum]
    simp only [h11, h10, h01, h00, hne, zero_mul, mul_zero, ite_self, Finset.sum_const_zero,
      zero_add, add_zero, ↓reduceIte]
  have hCm : (Matrix.of fun l k ↦ pairCoeff (toLex (l, (1 : Fin 2))) (toLex (k, (0 : Fin 2)))
      (ExteriorAlgebra.map (pairMap P Q) x)) =
      Q * (Matrix.of fun i j ↦ pairCoeff (toLex (i, (1 : Fin 2))) (toLex (j, (0 : Fin 2))) x) *
        Pᵀ := by
    ext l k
    rw [Matrix.of_apply, hp]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [bilinearCoeff_eq_dotProduct_mulVec, bilinearCoeff_eq_dotProduct_mulVec, hCm,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  exact Matrix.dotProduct_mulVec v' Q _

end Substitution

section Mass

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {C V s : Type*} [DecidableEq C] [Fintype V]
  [Fintype s]

/-- **The component of the mass pairing** (QED3_supplement.tex 4c4750b l.5014–5017, the term
`Z_k m_k` of `𝗓_k`): for a placement `φ` of the chamber legs among the generators, the component
of degree `(1, 1)` of `ν ∑_{x over X} ∑_{β β'} A_{ββ'} ψ̄_β(x) ψ_{β'}(x)` at `(v', v)` is
`ν ∑_{x over X} ∑_{β β'} A_{ββ'} v'(φ(x, β)) v(φ(x, β'))`. -/
theorem bilinearCoeff_diagBilin (cube : V → C) (φ : V × s → κ) (ν : ℝ) (A : Matrix s s ℂ)
    (X : Finset C) (v' v : κ → ℂ) :
    bilinearCoeff v' v (diagBilin cube (fun a ↦ toLex (φ a, (0 : Fin 2)))
        (fun a ↦ toLex (φ a, (1 : Fin 2))) ν A X) =
      ∑ x ∈ sitesOver cube X, ∑ β, ∑ β', (ν : ℂ) * A β β' * (v' (φ (x, β)) * v (φ (x, β'))) := by
  simp only [diagBilin, _root_.map_sum, _root_.map_smul, bilinearCoeff_gen_mul_gen, smul_eq_mul]

end Mass

end AbelianGauge.Extraction

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.bilinearCoeff_gen_mul_gen'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.bilinearCoeff_gen_mul_gen

/-- info:
'AbelianGauge.Extraction.bilinearCoeff_eq_dotProduct_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.bilinearCoeff_eq_dotProduct_mulVec

/-- info:
'AbelianGauge.Extraction.bilinearCoeff_map_pairMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.bilinearCoeff_map_pairMap

/-- info:
'AbelianGauge.Extraction.bilinearCoeff_diagBilin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.bilinearCoeff_diagBilin
