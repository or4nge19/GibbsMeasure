/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution

/-!
# Covariance and reality of the extracted coefficients

The lattice symmetries of [RN1, §2.2] act on the fermion generators by monomial substitutions
(`ExteriorAlgebra.monomialSubst`: sites permuted, spin components permuted and multiplied by
units; the spin matrices `γ₁, γ₂, γ₃, γ₅` are monomial in the Dirac basis), and the reality map is
the complex conjugation of the coefficients after such a substitution. This file derives the
symmetries of the extracted coefficients of `Renormalization/Extraction.lean` from those of the
activity ([RN1, eq:rg-extraction-matrix-symmetries]), instead of assuming them:

* `constCoeff_map_monomialSubst`, `pairCoeff_map_monomialSubst`
  (`(f x)_{σp, σq} = λ_p λ_q x_{pq}`), `constCoeff_mapRingHom`, `pairCoeff_mapRingHom`;
* `massCoeff_eq_mul_massCoeff_map_mul`: a covariant zero-connection activity,
  `f (E₀ (g X)) = E₀ X`, has `a₂(X) = A a₂(g X) B` with the monomial matrices of the substitution,
  for lift signs transforming by the cancelling antiperiodic factor `ε(g x) ε(g x')`;
* `commute_massCounterterm_of_covariant`: hence `M(q)` commutes with `B` for a symmetry fixing
  the cube `q` (the hypothesis of `commute_massCounterterm`, now derived); with the four Clifford
  generators, `exists_massCounterterm_eq_smul_one` makes it scalar;
* `im_vacuumCoeff_eq_zero`, `im_vacuumCounterterm_eq_zero`, `massCoeff_eq_conj`,
  `im_eq_zero_of_massCounterterm_eq_smul_one`: on a real family `a₀`, `ε_v` and the scalar mass
  `m` are real.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 and Proposition 3.1 (`prop:rg-scalar-counterterms`).
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

section Coefficients

variable {G : Type*} [Finite G] [LinearOrder G]

/-- A monomial substitution preserves the constant coefficient. -/
theorem constCoeff_map_monomialSubst (σ : G ≃ G) (lam : G → ℂ) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    constCoeff (map (monomialSubst σ lam) x) = constCoeff x := by
  obtain ⟨c, hc⟩ := exists_repr_map_monomialSubst σ lam
  have h1 := hc 1 ∅
  simp only [map_one, Finset.map_empty, repr_one, ↓reduceIte, mul_one] at h1
  have h := hc x ∅
  rw [Finset.map_empty, ← h1, one_mul] at h
  exact h

/-- **The pair coefficients of a monomial substitution**: for `e_p ↦ λ_p e_{σ p}`,
`(f x)_{σ p, σ q} = λ_p λ_q x_{p q}`. -/
theorem pairCoeff_map_monomialSubst (σ : G ≃ G) (lam : G → ℂ) {p q : G} (hpq : p ≠ q)
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff (σ p) (σ q) (map (monomialSubst σ lam) x) = lam p * lam q * pairCoeff p q x := by
  classical
  obtain ⟨c, hc⟩ := exists_repr_map_monomialSubst σ lam
  have hpq' : σ p ≠ σ q := σ.injective.ne hpq
  have hmap : ({p, q} : Finset G).map σ.toEmbedding = {σ p, σ q} := by simp [Finset.map_insert]
  set sg : ℂ := if p < q then 1 else -1
  set sg' : ℂ := if σ p < σ q then 1 else -1
  have hsg : sg * sg = 1 := by simp only [sg]; split_ifs <;> norm_num
  -- the value of `c {p, q}`
  have hval : sg' * c {p, q} * sg = lam p * lam q := by
    have h := hc (gen p * gen q) {p, q}
    rw [hmap, repr_gen_mul_gen hpq] at h
    simp only [↓reduceIte] at h
    have h2 : pairCoeff (σ p) (σ q) (map (monomialSubst σ lam) (gen p * gen q)) =
        lam p * lam q := by
      rw [map_mul, gen, gen, ← Pi.basisFun_apply, ← Pi.basisFun_apply, map_apply_ι, map_apply_ι,
        monomialSubst_basisFun, monomialSubst_basisFun, map_smul, map_smul, smul_mul_smul_comm,
        map_smul, Pi.basisFun_apply, Pi.basisFun_apply]
      change (lam p * lam q) • pairCoeff (σ p) (σ q) (gen (σ p) * gen (σ q)) = _
      rw [pairCoeff_gen_mul_gen_self hpq', smul_eq_mul, mul_one]
    rw [pairCoeff_apply, h] at h2
    rw [← h2]
    ring
  rw [pairCoeff_apply, ← hmap, hc x, pairCoeff_apply]
  calc sg' * (c {p, q} * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q})
      = (sg' * c {p, q} * sg) * (sg * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q}) := by
        linear_combination (sg' * c {p, q} * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q}) *
          hsg.symm
    _ = _ := by rw [hval]

theorem constCoeff_mapRingHom (τ : ℂ →+* ℂ) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    constCoeff (mapRingHom τ x) = τ (constCoeff x) := by
  rw [constCoeff_apply, constCoeff_apply, repr_mapRingHom]

theorem pairCoeff_mapRingHom (τ : ℂ →+* ℂ) (p q : G) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff p q (mapRingHom τ x) = τ (pairCoeff p q x) := by
  rw [pairCoeff_apply, pairCoeff_apply, repr_mapRingHom, map_mul]
  split_ifs <;> simp

end Coefficients

section Activity

variable {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype V]
  [Fintype s] [DecidableEq s] {cube : V → C} {ψ ψb : V × s → G}

omit [Finite G] [LinearOrder G] [Fintype s] [DecidableEq s] in
theorem sitesOver_map {gV : V ≃ V} {gC : C ≃ C} (hcube : ∀ x, cube (gV x) = gC (cube x))
    (X : Finset C) :
    sitesOver cube (X.map gC.toEmbedding) = (sitesOver cube X).map gV.toEmbedding := by
  ext v
  have h : gC.symm (cube v) = cube (gV.symm v) := by
    rw [gC.symm_apply_eq, ← hcube, gV.apply_symm_apply]
  simp only [sitesOver, mem_filter, mem_univ, true_and, mem_map_equiv, h]

omit [Finite G] [LinearOrder G] [Fintype s] [DecidableEq s] in
theorem polymerVolume_map {gV : V ≃ V} {gC : C ≃ C} (hcube : ∀ x, cube (gV x) = gC (cube x))
    (ν : ℝ) (X : Finset C) :
    polymerVolume cube ν (X.map gC.toEmbedding) = polymerVolume cube ν X := by
  rw [polymerVolume, polymerVolume, sitesOver_map hcube, card_map]

/-- **The covariance of the local mass matrix** ([RN1, eq:rg-extraction-matrix-symmetries], first
line, derived from the activity symmetry): let a lattice symmetry act on the sites by `gV` and on
the cubes by `gC`, and on the generators by the monomial substitution
`ψ̄(g x, β) ↦ ε(g x) c̄_β ψ̄(x, π̄ β)`, `ψ(g x, β) ↦ ε(g x) c_β ψ(x, π β)` (`σ`, `λ`; `ε` the
antiperiodic signs of the symmetry). If the zero-connection activity is covariant,
`f (E₀ (g X)) = E₀ X`, and the lift signs transform by the cancelling factor `ε`,
`σ_X(x) σ_X(x') ε(g x) ε(g x') = σ_{gX}(g x) σ_{gX}(g x')` for the sites over `X` ([RN1,
eq:rg-local-extractions]: "simultaneous translation by a period multiplies its two arguments by
the same antiperiodic sign, whose product is one"), then `a₂(X) = A a₂(g X) B` with the monomial
matrices `A_{γβ} = c̄_β [π̄ β = γ]`, `B_{β'γ'} = c_{β'} [π β' = γ']`. Invariant lift signs are
`ε = 1`. -/
theorem massCoeff_eq_mul_massCoeff_map_mul (hdisj : ∀ a b, ψb a ≠ ψ b) {gV : V ≃ V}
    {gC : C ≃ C} (hcube : ∀ x, cube (gV x) = gC (cube x)) (σ : G ≃ G) (lam : G → ℂ)
    (πb π : s ≃ s) (cb c : s → ℂ) (ε : V → ℂ) (hσb : ∀ x β, σ (ψb (gV x, β)) = ψb (x, πb β))
    (hσ : ∀ x β, σ (ψ (gV x, β)) = ψ (x, π β)) (hlb : ∀ x β, lam (ψb (x, β)) = ε x * cb β)
    (hl : ∀ x β, lam (ψ (x, β)) = ε x * c β) (ν : ℝ) (σs : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C)
    (hcov : map (monomialSubst σ lam) (E₀ (X.map gC.toEmbedding)) = E₀ X)
    (hsign : ∀ x ∈ sitesOver cube X, ∀ x' ∈ sitesOver cube X,
      σs X x * σs X x' * (ε (gV x) * ε (gV x')) =
        σs (X.map gC.toEmbedding) (gV x) * σs (X.map gC.toEmbedding) (gV x')) :
    massCoeff cube ψ ψb ν σs E₀ X =
      Matrix.of (fun γ β ↦ if πb β = γ then cb β else 0) *
        massCoeff cube ψ ψb ν σs E₀ (X.map gC.toEmbedding) *
          Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0) := by
  ext γ γ'
  -- the kernel of `X` from the kernel of `g X`
  have hK (u u' : V) : pairCoeff (ψb (u, γ)) (ψ (u', γ')) (E₀ X) =
      ε (gV u) * cb (πb.symm γ) * (ε (gV u') * c (π.symm γ')) *
        pairCoeff (ψb (gV u, πb.symm γ)) (ψ (gV u', π.symm γ')) (E₀ (X.map gC.toEmbedding)) := by
    have h1 : ψb (u, γ) = σ (ψb (gV u, πb.symm γ)) := by rw [hσb, πb.apply_symm_apply]
    have h2 : ψ (u', γ') = σ (ψ (gV u', π.symm γ')) := by rw [hσ, π.apply_symm_apply]
    rw [← hcov, h1, h2, pairCoeff_map_monomialSubst σ lam (hdisj _ _), hlb, hl]
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm γ') (fun β' _ hβ' ↦ by
    simp [Matrix.of_apply, show π β' ≠ γ' from fun h ↦ hβ' (by rw [← h, π.symm_apply_apply])])
    (by simp), Matrix.mul_apply, Finset.sum_eq_single (πb.symm γ) (fun β _ hβ ↦ by
    simp [Matrix.of_apply, show πb β ≠ γ from fun h ↦ hβ (by rw [← h, πb.symm_apply_apply])])
    (by simp)]
  simp only [Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte]
  rw [massCoeff, massCoeff, Matrix.of_apply, Matrix.of_apply, polymerVolume_map hcube,
    sitesOver_map hcube, sum_map]
  simp only [sum_map, Equiv.coe_toEmbedding, hK, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun u' hu' ↦ ?_
  rw [← hsign u hu u' hu']
  ring

/-- **The mass counterterm commutes with the spin symmetry** ([RN1, proof of
prop:rg-scalar-counterterms]), from the activity symmetry: if a lattice symmetry fixing the cube
`q` preserves the small polymers, acts on the generators by a monomial substitution with monomial
matrices `A`, `B` (`A B = B A = 1`) and antiperiodic signs `ε`, the zero-connection activity is
covariant and the lift signs transform by the cancelling factor `ε`
(`massCoeff_eq_mul_massCoeff_map_mul`) on the small polymers containing `q`, then `M(q)` commutes
with `B`. -/
theorem commute_massCounterterm_of_covariant (hdisj : ∀ a b, ψb a ≠ ψ b) {gV : V ≃ V}
    {gC : C ≃ C} (hcube : ∀ x, cube (gV x) = gC (cube x)) (σ : G ≃ G) (lam : G → ℂ)
    (πb π : s ≃ s) (cb c : s → ℂ) (ε : V → ℂ) (hσb : ∀ x β, σ (ψb (gV x, β)) = ψb (x, πb β))
    (hσ : ∀ x β, σ (ψ (gV x, β)) = ψ (x, π β)) (hlb : ∀ x β, lam (ψb (x, β)) = ε x * cb β)
    (hl : ∀ x β, lam (ψ (x, β)) = ε x * c β)
    (hAB : Matrix.of (fun γ β ↦ if πb β = γ then cb β else 0) *
      Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0) = 1)
    (hBA : Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0) *
      Matrix.of (fun γ β ↦ if πb β = γ then cb β else 0) = 1)
    {𝒮 : Finset (Finset C)} {ν : ℝ} (σs : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {q : C} (hq : gC q = q)
    (h𝒮 : ∀ X, X ∈ 𝒮 ↔ X.map gC.toEmbedding ∈ 𝒮)
    (hcov : ∀ X ∈ 𝒮, q ∈ X → map (monomialSubst σ lam) (E₀ (X.map gC.toEmbedding)) = E₀ X)
    (hsign : ∀ X ∈ 𝒮, q ∈ X → ∀ x ∈ sitesOver cube X, ∀ x' ∈ sitesOver cube X,
      σs X x * σs X x' * (ε (gV x) * ε (gV x')) =
        σs (X.map gC.toEmbedding) (gV x) * σs (X.map gC.toEmbedding) (gV x')) :
    Commute (massCounterterm cube ψ ψb 𝒮 ν σs E₀ q)
      (Matrix.of fun β' γ' ↦ if π β' = γ' then c β' else 0) := by
  set A : Matrix s s ℂ := Matrix.of fun γ β ↦ if πb β = γ then cb β else 0
  set B : Matrix s s ℂ := Matrix.of fun β' γ' ↦ if π β' = γ' then c β' else 0
  refine commute_massCounterterm (S := B) (S' := A) hAB (Equiv.finsetCongr gC)
    (fun X ↦ ?_) fun X hX hqX ↦ ?_
  · rw [Equiv.finsetCongr_apply, ← h𝒮]
    constructor
    · rintro ⟨hX, hqX⟩
      exact ⟨hX, by rw [mem_map_equiv, ← hq, gC.symm_apply_apply]; exact hqX⟩
    · rintro ⟨hX, hqX⟩
      refine ⟨hX, ?_⟩
      rw [mem_map_equiv] at hqX
      rwa [← gC.symm_apply_eq.2 hq.symm]
  · have h := massCoeff_eq_mul_massCoeff_map_mul hdisj hcube σ lam πb π cb c ε hσb hσ hlb hl ν σs
      E₀ X (hcov X hX hqX) (hsign X hX hqX)
    rw [Equiv.finsetCongr_apply, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBA,
      Matrix.one_mul, Matrix.mul_assoc, hBA, Matrix.mul_one]

/-! #### Reality -/

/-- **The vacuum coefficient of a real family is real** ([RN1, prop:rg-scalar-counterterms]): if
the antilinear reality map (complex conjugation of the coefficients after a monomial substitution
of the generators) fixes `E₀(X)`, then `a₀(X)` is real. -/
theorem im_vacuumCoeff_eq_zero (σ : G ≃ G) (lam : G → ℂ) (ν : ℝ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C)
    (hreal : mapRingHom (starRingEnd ℂ) (map (monomialSubst σ lam) (E₀ X)) = E₀ X) :
    (vacuumCoeff cube ν E₀ X).im = 0 := by
  have h := congrArg constCoeff hreal
  rw [constCoeff_mapRingHom, constCoeff_map_monomialSubst] at h
  have him : (constCoeff (E₀ X)).im = 0 := by
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    linarith
  rw [vacuumCoeff, ← Complex.ofReal_inv, Complex.im_ofReal_mul, him, mul_zero]

/-- **The vacuum counterterm of a real family is real.** -/
theorem im_vacuumCounterterm_eq_zero (σ : G ≃ G) (lam : G → ℂ) {𝒮 : Finset (Finset C)} (ν : ℝ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (hreal : ∀ X ∈ 𝒮, mapRingHom (starRingEnd ℂ) (map (monomialSubst σ lam) (E₀ X)) = E₀ X)
    (q : C) : (vacuumCounterterm cube 𝒮 ν E₀ q).im = 0 := by
  rw [vacuumCounterterm, Complex.neg_im, Complex.im_sum, neg_eq_zero]
  exact Finset.sum_eq_zero fun X hX ↦ im_vacuumCoeff_eq_zero σ lam ν E₀ X
    (hreal X (mem_filter.1 hX).1)

/-- **The reality relation of the local mass matrix** ([RN1, eq:rg-extraction-matrix-symmetries],
third line): if the reality map, the conjugation of the coefficients after the monomial
substitution `ψ̄(x, β) ↦ c̄_β ψ̄(x, π̄ β)`, `ψ(x, β) ↦ c_β ψ(x, π β)` on each site, fixes `E₀(X)`
and the lift signs are real, then `a₂(X) = conj (A a₂(X) B)` entrywise. -/
theorem massCoeff_eq_conj (hdisj : ∀ a b, ψb a ≠ ψ b) (σ : G ≃ G) (lam : G → ℂ)
    (πb π : s ≃ s) (cb c : s → ℂ) (hσb : ∀ x β, σ (ψb (x, β)) = ψb (x, πb β))
    (hσ : ∀ x β, σ (ψ (x, β)) = ψ (x, π β)) (hlb : ∀ x β, lam (ψb (x, β)) = cb β)
    (hl : ∀ x β, lam (ψ (x, β)) = c β) (ν : ℝ) (σs : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C)
    (hreal : mapRingHom (starRingEnd ℂ) (map (monomialSubst σ lam) (E₀ X)) = E₀ X)
    (hσs : ∀ x, starRingEnd ℂ (σs X x) = σs X x) (γ γ' : s) :
    massCoeff cube ψ ψb ν σs E₀ X γ γ' = starRingEnd ℂ ((Matrix.of
      (fun γ β ↦ if πb β = γ then cb β else 0) * massCoeff cube ψ ψb ν σs E₀ X *
        Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0)) γ γ') := by
  have hK (u u' : V) : pairCoeff (ψb (u, γ)) (ψ (u', γ')) (E₀ X) =
      starRingEnd ℂ (cb (πb.symm γ) * c (π.symm γ') *
        pairCoeff (ψb (u, πb.symm γ)) (ψ (u', π.symm γ')) (E₀ X)) := by
    have h1 : ψb (u, γ) = σ (ψb (u, πb.symm γ)) := by rw [hσb, πb.apply_symm_apply]
    have h2 : ψ (u', γ') = σ (ψ (u', π.symm γ')) := by rw [hσ, π.apply_symm_apply]
    conv_lhs => rw [← hreal]
    rw [pairCoeff_mapRingHom, h1, h2, pairCoeff_map_monomialSubst σ lam (hdisj _ _), hlb, hl]
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm γ') (fun β' _ hβ' ↦ by
    simp [Matrix.of_apply, show π β' ≠ γ' from fun h ↦ hβ' (by rw [← h, π.symm_apply_apply])])
    (by simp), Matrix.mul_apply, Finset.sum_eq_single (πb.symm γ) (fun β _ hβ ↦ by
    simp [Matrix.of_apply, show πb β ≠ γ from fun h ↦ hβ (by rw [← h, πb.symm_apply_apply])])
    (by simp)]
  simp only [Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, massCoeff]
  simp only [hK, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, hσs, Complex.conj_ofReal,
    map_inv₀]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun u' _ ↦ ?_
  ring

/-- **The mass of a real family is real** ([RN1, prop:rg-scalar-counterterms]): if each small
polymer's activity is real for a monomial reality map with `A B = 1`, the lift signs are real,
and the mass counterterm is scalar, `M(q) = m 1`, then `m` is real. -/
theorem im_eq_zero_of_massCounterterm_eq_smul_one (hdisj : ∀ a b, ψb a ≠ ψ b) (σ : G ≃ G)
    (lam : G → ℂ) (πb π : s ≃ s) (cb c : s → ℂ) (hσb : ∀ x β, σ (ψb (x, β)) = ψb (x, πb β))
    (hσ : ∀ x β, σ (ψ (x, β)) = ψ (x, π β)) (hlb : ∀ x β, lam (ψb (x, β)) = cb β)
    (hl : ∀ x β, lam (ψ (x, β)) = c β)
    (hAB : Matrix.of (fun γ β ↦ if πb β = γ then cb β else 0) *
      Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0) = 1)
    {𝒮 : Finset (Finset C)} (ν : ℝ) (σs : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (hreal : ∀ X ∈ 𝒮, mapRingHom (starRingEnd ℂ) (map (monomialSubst σ lam) (E₀ X)) = E₀ X)
    (hσs : ∀ X x, starRingEnd ℂ (σs X x) = σs X x) {q : C} {m : ℂ} [Nonempty s]
    (hm : massCounterterm cube ψ ψb 𝒮 ν σs E₀ q = m • 1) : m.im = 0 := by
  set A : Matrix s s ℂ := Matrix.of fun γ β ↦ if πb β = γ then cb β else 0
  set B : Matrix s s ℂ := Matrix.of fun β' γ' ↦ if π β' = γ' then c β' else 0
  -- `M = conj (A M B)` entrywise
  have hM : ∀ γ γ', massCounterterm cube ψ ψb 𝒮 ν σs E₀ q γ γ' =
      starRingEnd ℂ ((A * massCounterterm cube ψ ψb 𝒮 ν σs E₀ q * B) γ γ') := by
    intro γ γ'
    have hsum : A * massCounterterm cube ψ ψb 𝒮 ν σs E₀ q * B =
        -∑ X ∈ 𝒮 with q ∈ X, A * massCoeff cube ψ ψb ν σs E₀ X * B := by
      rw [massCounterterm, Matrix.mul_neg, Matrix.neg_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hsum, massCounterterm, Matrix.neg_apply, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.sum_apply, map_neg, map_sum]
    congr 1
    exact sum_congr rfl fun X hX ↦ massCoeff_eq_conj hdisj σ lam πb π cb c hσb hσ hlb hl ν σs
      E₀ X (hreal X (mem_filter.1 hX).1) (hσs X) γ γ'
  obtain ⟨γ⟩ := ‹Nonempty s›
  have h := hM γ γ
  rw [hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAB] at h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

end Activity

end AbelianGauge.Extraction
