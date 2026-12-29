/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GramHadamard
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Wick
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PfaffianBlock

/-!
# Wick's theorem in determinant form and the Gram–Hadamard bound

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` with generators `ψₜ = e (t, 0)`, `ψ̄ₜ = e (t, 1)`,
the substitution `pairMap Cᵀ 1` (`ψₛ ↦ (C ψ)ₛ = ∑ₜ C s t ψₜ`, `ψ̄ ↦ ψ̄`) carries the identity
Gaussian to the Gaussian of covariance `C`: for invertible `C`,
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)` (`det_mul_gaussianMoment_inv`).
The moments of `ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}` are determinants of `C`.

## Main results

* `gaussianMoment_one_map_pairMap_ofFn_append` (**Wick's theorem in determinant form**, for every
  `C`, no invertibility):
  `∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
    (-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`.
* `det_mul_gaussianMoment_inv_ofFn_append`: for invertible `C`,
  `det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
    (-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`.
* `gaussianMoment_map_pairMap` (substitution of both families, `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄`) and
  `gaussianMoment_ofFn_comp_perm` (a permutation of the generators multiplies a moment by its
  sign); `gaussianMoment_one_map_pairMap_ofFn_append_eq_zero`,
  `gaussianMoment_one_ofFn_comp_perm_eq_zero` (**charge conservation**: `k ≠ l` substituted
  `ψ`'s and `ψ̄`'s have zero moment in every order; the substitution `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2`
  preserves the identity Gaussian and scales the monomial by `2^{k-l}`);
* `norm_gaussianMoment_one_map_pairMap_ofFn_append_le`,
  `norm_det_mul_gaussianMoment_inv_ofFn_append_le` (**the Gram–Hadamard bound**): over `RCLike 𝕜`,
  if `C s t = ⟪f s, g t⟫`, these moments have norm at most `∏ₐ ‖f (x a)‖ * ‖g (y a)‖`, in every
  order of the generators (`norm_gaussianMoment_one_ofFn_comp_perm_le`).

Proof: Wick's theorem `gaussianMoment_one_ofFn` gives the Pfaffian of the two-point functions
`gaussianMoment_one_pair`: `⟨C ψₛ, C ψₛ'⟩ = 0`, `⟨ψ̄ₜ, ψ̄ₜ'⟩ = 0`, `⟨C ψₛ, ψ̄ₜ⟩ = C s t` and
`⟨ψ̄ₜ, C ψₛ⟩ = -C s t`. This is the block matrix `[[0, N], [-Nᵀ, 0]]` with `N a b = C (x a) (y b)`,
whose Pfaffian is `(-1) ^ k.choose 2 * det N`
(`Matrix.pfaffian_reindex_fromBlocks_zero_neg_transpose_zero`). The bound is `norm_det_inner_le`.

## Searches

Pin `d13f23b7`: `rg -i "wick|pfaffian" .lake/packages/mathlib/Mathlib` finds no fermionic Wick
theorem and no Pfaffian; `rg Hadamard` finds no Gram–Hadamard inequality.
`gh search prs --repo leanprover-community/mathlib4 Wick --state open` finds only #42035 (planar
Gaussian moment conjecture, unrelated). In the carrier, `ExteriorAlgebra/Wick.lean` has the
Pfaffian form (`gaussianMoment_one_ofFn`, `det_mul_gaussianMoment_inv_ofFn`) and the two-point
function `det_mul_gaussianMoment_inv_single_zero_single_one`, no determinant form;
`Matrix/Pfaffian.lean` does not prove `pf A ^ 2 = det A`, so the determinant enters through the
block Pfaffian of `Matrix/PfaffianBlock.lean`; `Analysis/InnerProductSpace/GramHadamard.lean`
proves `norm_det_inner_le` and names this application without proving it.
-/

@[expose] public section

open Matrix

namespace ExteriorAlgebra

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Algebra ℚ R]

/-- **Wick's theorem in determinant form**, for every covariance `C`:
`∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
(-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`, where `pairMap Cᵀ 1` substitutes `ψ ↦ C ψ`. -/
theorem gaussianMoment_one_map_pairMap_ofFn_append (C : Matrix κ κ R) {k : ℕ}
    (x y : Fin k → κ) :
    gaussianMoment 1 (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
        List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1)) =
      (-1) ^ k.choose 2 * (of fun a b ↦ C (x a) (y b)).det := by
  have hbar (t : κ) : pairMap Cᵀ 1 (Pi.single (toLex (t, 1)) 1) =
      (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R) := by
    simp [pairMap_single_one, Matrix.one_apply, ite_smul]
  rw [← List.ofFn_fin_append, List.map_ofFn, gaussianMoment_one_ofFn,
    ← pfaffian_reindex_fromBlocks_zero_neg_transpose_zero]
  congr 1
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) i <;>
    refine Fin.addCases (fun a' ↦ ?_) (fun c' ↦ ?_) j <;>
    simp [-Fin.natAdd_eq_addNat, hbar, gaussianMoment_one_pair, pairForm_apply,
      pairMap_single_zero, Pi.single_apply, Finset.sum_apply]

/-- **Wick's theorem in determinant form for an invertible covariance**:
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k} =
(-1) ^ k.choose 2 * det [C (x a) (y b)]_{a, b}`. -/
theorem det_mul_gaussianMoment_inv_ofFn_append (C : Matrix κ κ R) (hC : IsUnit C.det) {k : ℕ}
    (x y : Fin k → κ) :
    C.det * gaussianMoment C⁻¹
        ((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1) =
      (-1) ^ k.choose 2 * (of fun a b ↦ C (x a) (y b)).det := by
  rw [det_mul_gaussianMoment_inv C hC, gaussianMoment_one_map_pairMap_ofFn_append]

/-- **Substitution in a moment**, both families: `ψ ↦ P ψ`, `ψ̄ ↦ Q ψ̄` carries the moments of `A`
to those of `Q A Pᵀ`, up to `det P det Q`. -/
theorem gaussianMoment_map_pairMap (A P Q : Matrix κ κ R) (l : List (κ ×ₗ Fin 2 → R)) :
    gaussianMoment (Q * A * Pᵀ) (l.map (pairMap P Q)) = P.det * Q.det * gaussianMoment A l := by
  have hnil : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  have h := berezin_map_pairMap P Q
    (IsNilpotent.exp (gaussianForm A) * (l.map (ι R)).prod)
  rw [map_mul, IsNilpotent.map_exp hnil, map_pairMap_gaussianForm, map_list_prod,
    List.map_map] at h
  rw [gaussianMoment, gaussianMoment, ← h, List.map_map]
  congr 4
  funext v
  simp [map_apply_ι]

/-- **A permutation of the generators changes a moment by its sign.** -/
theorem gaussianMoment_ofFn_comp_perm (A : Matrix κ κ R) {m : ℕ} (v : Fin m → κ ×ₗ Fin 2 → R)
    (σ : Equiv.Perm (Fin m)) :
    gaussianMoment A (List.ofFn (v ∘ σ)) =
      (Equiv.Perm.sign σ : ℤ) * gaussianMoment A (List.ofFn v) := by
  rw [gaussianMoment_ofFn, gaussianMoment_ofFn, ← ιMulti_apply, ← ιMulti_apply,
    (ιMulti R m).map_perm v σ, Units.smul_def, mul_smul_comm, map_zsmul, zsmul_eq_mul]

omit [Fintype κ] [LinearOrder κ] [Algebra ℚ R] in
theorem list_prod_map_ι_smul (c : R) (l : List (κ ×ₗ Fin 2 → R)) :
    ((l.map (c • ·)).map (ι R)).prod = c ^ l.length • (l.map (ι R)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, map_smul, List.map_cons,
      List.prod_cons, List.length_cons, pow_succ, smul_mul_smul_comm, mul_comm]

/-- Scaling the two blocks of a moment by `c` and `c'`. -/
theorem gaussianMoment_map_smul_append_map_smul (A : Matrix κ κ R) (c c' : R)
    (l₁ l₂ : List (κ ×ₗ Fin 2 → R)) :
    gaussianMoment A (l₁.map (c • ·) ++ l₂.map (c' • ·)) =
      c ^ l₁.length * c' ^ l₂.length * gaussianMoment A (l₁ ++ l₂) := by
  rw [gaussianMoment, gaussianMoment, List.map_append, List.prod_append, list_prod_map_ι_smul,
    list_prod_map_ι_smul, List.map_append, List.prod_append, smul_mul_smul_comm, mul_smul_comm,
    map_smul, smul_eq_mul]

omit [Algebra ℚ R] in
theorem pairMap_smul_one_smul_one_single_zero (c c' : R) (t : κ) :
    pairMap (c • (1 : Matrix κ κ R)) (c' • 1) (Pi.single (toLex (t, 0)) 1) =
      c • (Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) := by
  rw [pairMap_single_zero]
  simp [Matrix.one_apply, ite_smul, Finset.sum_ite_eq']

omit [Algebra ℚ R] in
theorem pairMap_smul_one_smul_one_single_one (c c' : R) (t : κ) :
    pairMap (c • (1 : Matrix κ κ R)) (c' • 1) (Pi.single (toLex (t, 1)) 1) =
      c' • (Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R) := by
  rw [pairMap_single_one]
  simp [Matrix.one_apply, ite_smul, Finset.sum_ite_eq']

/-- **Charge conservation** (Wick's theorem for unequal numbers): a moment of `k` substituted
`ψ`'s and `l` `ψ̄`'s vanishes when `k ≠ l`; the substitution `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` preserves the
identity Gaussian and scales the monomial by `2^{k-l}`. -/
theorem gaussianMoment_one_map_pairMap_ofFn_append_eq_zero (C : Matrix κ κ R) {k l : ℕ}
    (x : Fin k → κ) (y : Fin l → κ) (hkl : k ≠ l) :
    gaussianMoment 1 (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
        List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1)) = 0 := by
  set c : R := algebraMap ℚ R 2
  set c' : R := algebraMap ℚ R (1 / 2)
  have hcc : c' * c = 1 := by
    simp only [c, c', ← map_mul]; norm_num
  set l₁ := (List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)).map (pairMap Cᵀ 1)
  set l₂ := (List.ofFn fun b ↦ (Pi.single (toLex (y b, 1)) 1 : κ ×ₗ Fin 2 → R)).map
    (pairMap Cᵀ 1)
  have h1 : l₁.map (pairMap (c • 1) (c' • 1)) = l₁.map (c • ·) := by
    simp only [l₁, List.map_map]
    refine List.map_congr_left fun w hw ↦ ?_
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hw
    simp only [Function.comp_apply]
    rw [pairMap_single_zero, map_sum]
    simp only [map_smul, pairMap_smul_one_smul_one_single_zero, Finset.smul_sum, smul_comm c]
  have h2 : l₂.map (pairMap (c • 1) (c' • 1)) = l₂.map (c' • ·) := by
    simp only [l₂, List.map_map]
    refine List.map_congr_left fun w hw ↦ ?_
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hw
    simp only [Function.comp_apply]
    rw [pairMap_single_one, map_sum]
    simp only [map_smul, pairMap_smul_one_smul_one_single_one, Finset.smul_sum, smul_comm c']
  have hsub := gaussianMoment_map_pairMap 1 (c • 1) (c' • 1) (l₁ ++ l₂)
  have hQAP : c' • (1 : Matrix κ κ R) * 1 * (c • (1 : Matrix κ κ R))ᵀ = 1 := by
    rw [mul_one, transpose_smul, transpose_one, smul_mul_smul_comm, mul_one, hcc, one_smul]
  have hdet : (c • (1 : Matrix κ κ R)).det * (c' • (1 : Matrix κ κ R)).det = 1 := by
    rw [det_smul, det_smul, det_one, mul_one, mul_one, ← mul_pow, mul_comm c, hcc, one_pow]
  rw [hQAP, hdet, one_mul, List.map_append, h1, h2,
    gaussianMoment_map_smul_append_map_smul] at hsub
  rw [List.map_append]
  have hlen₁ : l₁.length = k := by simp [l₁]
  have hlen₂ : l₂.length = l := by simp [l₂]
  rw [hlen₁, hlen₂] at hsub
  have hq : c ^ k * c' ^ l = algebraMap ℚ R (2 ^ k * (1 / 2) ^ l) := by
    rw [map_mul, map_pow, map_pow]
  rw [hq] at hsub
  have hne : (2 : ℚ) ^ k * (1 / 2) ^ l - 1 ≠ 0 := by
    intro h
    have h1 : (2 : ℚ) ^ k * (1 / 2) ^ l = 1 := by linarith
    have h' : (2 : ℚ) ^ k = 2 ^ l := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_one_iff_eq (by positivity)] at h1
      exact h1
    have h'' : 2 ^ k = 2 ^ l := by exact_mod_cast h'
    exact hkl (Nat.pow_right_injective (le_refl 2) h'')
  have hz : algebraMap ℚ R ((2 : ℚ) ^ k * (1 / 2) ^ l - 1) *
      gaussianMoment 1 (l₁ ++ l₂) = 0 := by
    rw [map_sub, map_one, sub_mul, hsub, one_mul, sub_self]
  have hu : IsUnit (algebraMap ℚ R ((2 : ℚ) ^ k * (1 / 2) ^ l - 1)) := (Ne.isUnit hne).map _
  exact hu.mul_right_eq_zero.1 hz

omit [Algebra ℚ R] in
/-- The separated family `(C ψ)_{x 1}, …, (C ψ)_{x k}, ψ̄_{y 1}, …, ψ̄_{y l}`. -/
theorem ofFn_append_map_pairMap (C : Matrix κ κ R) {k l : ℕ} (x : Fin k → κ) (y : Fin l → κ) :
    List.ofFn (pairMap Cᵀ 1 ∘ Fin.append (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R))
      fun b ↦ Pi.single (toLex (y b, 1)) 1) =
    ((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R)) ++
        List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1) := by
  rw [← List.map_ofFn, List.ofFn_fin_append]

/-- **Charge conservation in any order**: a moment of `k` substituted `ψ`'s and `l` `ψ̄`'s,
`k ≠ l`, vanishes in every order of the generators. -/
theorem gaussianMoment_one_ofFn_comp_perm_eq_zero (C : Matrix κ κ R) {k l : ℕ} (x : Fin k → κ)
    (y : Fin l → κ) (hkl : k ≠ l) (σ : Equiv.Perm (Fin (k + l))) :
    gaussianMoment 1 (List.ofFn ((pairMap Cᵀ 1 ∘ Fin.append
      (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → R))
        fun b ↦ Pi.single (toLex (y b, 1)) 1) ∘ σ)) = 0 := by
  rw [gaussianMoment_ofFn_comp_perm, ofFn_append_map_pairMap,
    gaussianMoment_one_map_pairMap_ofFn_append_eq_zero C x y hkl, mul_zero]

section GramHadamard

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Gram–Hadamard bound for fermionic moments**: if `C s t = ⟪f s, g t⟫`, then
`‖∫ e^{-⟨ψ̄, ψ⟩} (C ψ)_{x 1} ⋯ (C ψ)_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}‖ ≤ ∏ₐ ‖f (x a)‖ * ‖g (y a)‖`. -/
theorem norm_gaussianMoment_one_map_pairMap_ofFn_append_le (C : Matrix κ κ 𝕜) (f g : κ → E)
    (hC : ∀ s t, C s t = inner 𝕜 (f s) (g t)) {k : ℕ} (x y : Fin k → κ) :
    ‖gaussianMoment 1
        (((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → 𝕜)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1).map (pairMap Cᵀ 1))‖ ≤
      ∏ a, ‖f (x a)‖ * ‖g (y a)‖ := by
  rw [gaussianMoment_one_map_pairMap_ofFn_append, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  simp only [hC]
  exact norm_det_inner_le (fun a ↦ f (x a)) fun b ↦ g (y b)

/-- **The Gram–Hadamard bound for an invertible covariance** `C s t = ⟪f s, g t⟫`:
`‖det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} ψ_{x 1} ⋯ ψ_{x k} ψ̄_{y 1} ⋯ ψ̄_{y k}‖ ≤ ∏ₐ ‖f (x a)‖ * ‖g (y a)‖`. -/
theorem norm_det_mul_gaussianMoment_inv_ofFn_append_le (C : Matrix κ κ 𝕜) (hC : IsUnit C.det)
    (f g : κ → E) (hfg : ∀ s t, C s t = inner 𝕜 (f s) (g t)) {k : ℕ} (x y : Fin k → κ) :
    ‖C.det * gaussianMoment C⁻¹
        ((List.ofFn fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → 𝕜)) ++
          List.ofFn fun b ↦ Pi.single (toLex (y b, 1)) 1)‖ ≤
      ∏ a, ‖f (x a)‖ * ‖g (y a)‖ := by
  rw [det_mul_gaussianMoment_inv C hC]
  exact norm_gaussianMoment_one_map_pairMap_ofFn_append_le C f g hfg x y

/-- **The Gram–Hadamard bound in any order**: if `C s t = ⟪f s, g t⟫`, every ordering of
`(C ψ)_{x 1}, …, (C ψ)_{x k}, ψ̄_{y 1}, …, ψ̄_{y k}` has moment of norm at most
`∏ₐ ‖f (x a)‖ * ‖g (y a)‖`. -/
theorem norm_gaussianMoment_one_ofFn_comp_perm_le (C : Matrix κ κ 𝕜) (f g : κ → E)
    (hC : ∀ s t, C s t = inner 𝕜 (f s) (g t)) {k : ℕ} (x y : Fin k → κ)
    (σ : Equiv.Perm (Fin (k + k))) :
    ‖gaussianMoment 1 (List.ofFn ((pairMap Cᵀ 1 ∘ Fin.append
      (fun a ↦ (Pi.single (toLex (x a, 0)) 1 : κ ×ₗ Fin 2 → 𝕜))
        fun b ↦ Pi.single (toLex (y b, 1)) 1) ∘ σ))‖ ≤ ∏ a, ‖f (x a)‖ * ‖g (y a)‖ := by
  rw [gaussianMoment_ofFn_comp_perm, ofFn_append_map_pairMap, norm_mul]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : 𝕜)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  exact norm_gaussianMoment_one_map_pairMap_ofFn_append_le C f g hC x y

end GramHadamard

end ExteriorAlgebra
