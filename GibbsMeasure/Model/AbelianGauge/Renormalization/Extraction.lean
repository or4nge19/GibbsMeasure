/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.CliffordCommutant
public import Mathlib.Analysis.Complex.Basic

/-!
# Vacuum and mass extraction of local activities

A local activity assigns to each polymer `X` (a finite set of cubes) an element `E(X)` of the
Grassmann algebra of generators `G`, among them the ordinary chamber generators `ψ(x, β)`,
`ψ̄(x, β)` (`ψ`, `ψb : V × s → G`, injective with disjoint ranges), and depends on a connection.
[RN1, §3.1] extracts from the zero-connection activity `E₀` the vacuum and mass coefficients of
each small polymer, `a₀(X) = Vol(X)⁻¹ E₀₀(X)` and `a₂(X) = Vol(X)⁻¹ ∫∫ K_X` (`vacuumCoeff`,
`massCoeff`; `K_X` the `ψ̄ψ` kernel, read by `pairCoeff`, summed over a lift with signs `σ`), sums
them over the small polymers containing a cube into the counterterms `ε_v(□)`, `M(□)`
(`vacuumCounterterm`, `massCounterterm`), and subtracts them locally (`remainder`). This file owns
the finite-algebra part of [RN1, Theorem A (i)], for the weighted coefficient norm
`ExteriorAlgebra.weightedCoeffNorm` with weight `h` on the ordinary generators.

## Main results

* `norm_constCoeff_add_sum_le`: `|x_∅| + ∑ₜ |x_{pₜqₜ}| w(pₜ) w(qₜ) ≤ ‖x‖_w` for distinct pairs.
* `constCoeff_remainder`, `sum_pairCoeff_remainder` ([RN1, eq:rg-remainder-properties]): on
  small polymers the remainder has zero vacuum term and zero quadratic-kernel integral at the zero
  connection.
* `weightedCoeffNorm_remainder_le`: `‖R F(X)‖ ≤ ‖F(X)‖ + ‖E₀(X)‖`, hence `‖R𝓔‖ ≤ 2‖𝓔‖`;
  `remainder_sub_remainder`: `R` subtracts a connection-independent element.
* `norm_vacuumCounterterm_le`, `sum_norm_massCounterterm_le` ([RN1, eq:rg-counterterm-bounds]):
  `|ε_v| ≤ K B / V₀` and `∑ |M_{ββ'}| ≤ K B / (V₀ h²)` for `‖E₀(X)‖ ≤ B e^{-κ d(X)}`,
  `Vol(X) ≥ V₀` and `∑_{X ⊇ □} e^{-κ d(X)} ≤ K` (`V₀ = M³`, `K = K₀`, `h⁻² = e_k^{1/2}`).
* `sum_eq_sub_add_sum_remainder` ([RN1, eq:rg-exact-extraction-identity]):
  `∑_X F(X) = -ε_v ℓ³ - m ⟨ψ̄, ψ⟩ + ∑_X R F(X)`.
* `vacuumCounterterm_eq_of_equiv`, `massCounterterm_eq_of_equiv` (cube independence),
  `commute_massCounterterm` and `exists_massCounterterm_eq_smul_one` (`M = m 1`, by
  `Matrix.mem_range_scalar_of_commute_clifford`), `vacuumCounterterm_add`, `_smul`,
  `massCounterterm_add`, `_smul` (linearity): [RN1, prop:rg-scalar-counterterms].

The covariance hypotheses are stated here on the extracted coefficients (`a₂(g̃X) = S a₂(X) S⁻¹`,
the first line of [RN1, eq:rg-extraction-matrix-symmetries]); their derivation from the activity
symmetries through the generator automorphisms and the reality of `m` and `ε_v` on real families
are in `Renormalization/Covariance.lean`, the shortest-chain adjustment of [RN1, §3.2] in
`Renormalization/ChainAdjustment.lean`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §§2–3: eq:rg-activity-coefficient-norm, eq:rg-local-extractions,
  eq:rg-counterterm-maps, prop:rg-scalar-counterterms, eq:rg-normalized-remainder,
  eq:rg-exact-extraction-identity, eq:rg-remainder-properties.
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

/-! ### Constant and pair coefficients -/

section Coefficients

variable {G : Type*} [Finite G] [LinearOrder G]

/-- The generator `e_p` of the Grassmann algebra of `G → ℂ`. -/
noncomputable abbrev gen (p : G) : ExteriorAlgebra ℂ (G → ℂ) := ι ℂ (Pi.single p 1)

/-- **The constant coefficient** of a Grassmann element. -/
noncomputable def constCoeff : ExteriorAlgebra ℂ (G → ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.lapply ∅).comp (Pi.basisFun ℂ G).ExteriorAlgebra.repr.toLinearMap

/-- **The pair coefficient** of `e_p e_q` (`p ≠ q`): the coefficient `c` of the term `c e_p e_q`,
the sign of the ordered monomial `e_{{p, q}}` included. -/
noncomputable def pairCoeff (p q : G) : ExteriorAlgebra ℂ (G → ℂ) →ₗ[ℂ] ℂ :=
  (if p < q then (1 : ℂ) else -1) •
    (Finsupp.lapply {p, q}).comp (Pi.basisFun ℂ G).ExteriorAlgebra.repr.toLinearMap

theorem constCoeff_apply (x : ExteriorAlgebra ℂ (G → ℂ)) :
    constCoeff x = (Pi.basisFun ℂ G).ExteriorAlgebra.repr x ∅ := rfl

theorem pairCoeff_apply (p q : G) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff p q x =
      (if p < q then (1 : ℂ) else -1) * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q} := rfl

theorem gen_eq_basis (p : G) : gen p = (Pi.basisFun ℂ G).ExteriorAlgebra {p} := by
  rw [gen, ← Pi.basisFun_apply, ι_eq_basis_singleton]

/-- `e_p e_q = ± e_{{p, q}}`. -/
theorem gen_mul_gen {p q : G} (hpq : p ≠ q) :
    gen p * gen q = (if p < q then (1 : ℂ) else -1) • (Pi.basisFun ℂ G).ExteriorAlgebra {p, q} := by
  rcases lt_or_gt_of_ne hpq with h | h
  · simp only [h, ↓reduceIte, one_smul]
    rw [gen_eq_basis q, gen, ← Pi.basisFun_apply, ι_mul_basis_of_forall_lt _ (by simpa using h)]
  · have h1 : gen p * gen q = -(gen q * gen p) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    simp only [not_lt.2 h.le, ↓reduceIte, neg_one_smul]
    rw [h1, gen_eq_basis p, gen, ← Pi.basisFun_apply, ι_mul_basis_of_forall_lt _ (by simpa using h),
      Finset.pair_comm]

theorem repr_one (S : Finset G) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr 1 S = if S = ∅ then 1 else 0 := by
  rw [← basis_empty (Pi.basisFun ℂ G), Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

@[simp]
theorem constCoeff_one : constCoeff (1 : ExteriorAlgebra ℂ (G → ℂ)) = 1 := by
  simp [constCoeff_apply, repr_one]

theorem pairCoeff_one (p q : G) : pairCoeff p q (1 : ExteriorAlgebra ℂ (G → ℂ)) = 0 := by
  simp [pairCoeff_apply, repr_one]

theorem repr_gen_mul_gen {p q : G} (hpq : p ≠ q) (S : Finset G) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (gen p * gen q) S =
      if S = {p, q} then (if p < q then (1 : ℂ) else -1) else 0 := by
  rw [gen_mul_gen hpq, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem constCoeff_gen_mul_gen {p q : G} (hpq : p ≠ q) : constCoeff (gen p * gen q) = 0 := by
  rw [constCoeff_apply, repr_gen_mul_gen hpq]
  simp [(Finset.insert_nonempty p {q}).ne_empty.symm]

theorem pairCoeff_gen_mul_gen_self {p q : G} (hpq : p ≠ q) : pairCoeff p q (gen p * gen q) = 1 := by
  rw [pairCoeff_apply, repr_gen_mul_gen hpq]
  simp only [↓reduceIte]
  split_ifs <;> norm_num

theorem pairCoeff_gen_mul_gen_of_ne {p q p' q' : G} (hpq : p ≠ q)
    (h : ({p', q'} : Finset G) ≠ {p, q}) : pairCoeff p' q' (gen p * gen q) = 0 := by
  rw [pairCoeff_apply, repr_gen_mul_gen hpq]
  simp [h]

theorem norm_pairCoeff (p q : G) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    ‖pairCoeff p q x‖ = ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q}‖ := by
  rw [pairCoeff_apply, norm_mul]
  split_ifs <;> simp

/-- **The coefficient norm bounds the constant and pair coefficients** jointly: for distinct
pairs `{p t, q t}`, `|x_∅| + ∑ₜ |x_{p t q t}| w (p t) w (q t) ≤ ‖x‖_w`. -/
theorem norm_constCoeff_add_sum_le [Fintype G] {w : G → ℝ} (hw : 0 ≤ w) {T : Type*} [Fintype T]
    (p q : T → G) (hpq : ∀ t, p t ≠ q t)
    (hinj : Function.Injective fun t ↦ ({p t, q t} : Finset G)) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    ‖constCoeff x‖ + ∑ t, ‖pairCoeff (p t) (q t) x‖ * (w (p t) * w (q t)) ≤
      weightedCoeffNorm (Pi.basisFun ℂ G) w x := by
  classical
  have hne : (∅ : Finset G) ∉ univ.image fun t ↦ ({p t, q t} : Finset G) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun t h ↦ (Finset.insert_nonempty (p t) {q t}).ne_empty h
  have hsub := Finset.sum_le_univ_sum_of_nonneg (s := insert ∅ (univ.image fun t ↦
      ({p t, q t} : Finset G)))
    (f := fun S ↦ ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr x S‖ * ∏ i ∈ S, w i)
    fun S ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)
  rw [sum_insert hne, sum_image fun t _ t' _ h ↦ hinj h] at hsub
  refine le_of_eq_of_le ?_ hsub
  simp only [prod_empty, mul_one, constCoeff_apply, norm_pairCoeff]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  rw [prod_pair (hpq t)]

end Coefficients

/-! ### Local extraction over polymers -/

section Extraction

variable {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C] [Fintype V]
  [DecidableEq V] [Fintype s] [DecidableEq s] (cube : V → C) (ψ ψb : V × s → G)

/-- The chamber sites over a polymer `X` of cubes. -/
def sitesOver (X : Finset C) : Finset V := univ.filter fun v ↦ cube v ∈ X

/-- **The diagonal bilinear** `∫_X ψ̄ᵀ A ψ = ν ∑_{x over X} ∑_{β β'} A_{ββ'} ψ̄_β(x) ψ_{β'}(x)`,
`ν` the site measure. -/
noncomputable def diagBilin (ν : ℝ) (A : Matrix s s ℂ) (X : Finset C) :
    ExteriorAlgebra ℂ (G → ℂ) :=
  ∑ x ∈ sitesOver cube X, ∑ β, ∑ β', ((ν : ℂ) * A β β') • (gen (ψb (x, β)) * gen (ψ (x, β')))

/-- The volume `Vol(X) = ν · #{sites over X}`. -/
noncomputable def polymerVolume (ν : ℝ) (X : Finset C) : ℝ := ν * (sitesOver cube X).card

/-- **The local vacuum coefficient** `a₀(X) = Vol(X)⁻¹ E₀₀(X)` ([RN1, eq:rg-local-extractions]). -/
noncomputable def vacuumCoeff (ν : ℝ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (X : Finset C) : ℂ :=
  (polymerVolume cube ν X : ℂ)⁻¹ * constCoeff (E₀ X)

/-- **The local mass matrix** `a₂(X) = Vol(X)⁻¹ ∫_{X̃} ∫_{X̃} K_X` ([RN1, eq:rg-local-extractions]):
the sum of the `ψ̄ψ` coefficients over the sites of `X`, with the signs `σ X` of a lift (the
antiperiodic signs on the torus; `σ = 1` without them). -/
noncomputable def massCoeff (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) : Matrix s s ℂ :=
  Matrix.of fun β β' ↦ (polymerVolume cube ν X : ℂ)⁻¹ * ∑ x ∈ sitesOver cube X,
    ∑ x' ∈ sitesOver cube X, σ X x * σ X x' * pairCoeff (ψb (x, β)) (ψ (x', β')) (E₀ X)

/-- **The vacuum counterterm** of a cube, `ε_v(□) = -∑_{X ⊇ □ small} a₀(X)`
([RN1, eq:rg-counterterm-maps]). -/
noncomputable def vacuumCounterterm (𝒮 : Finset (Finset C)) (ν : ℝ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) : ℂ :=
  -∑ X ∈ 𝒮 with q ∈ X, vacuumCoeff cube ν E₀ X

/-- **The mass counterterm** of a cube, `M(□) = -∑_{X ⊇ □ small} a₂(X)`. -/
noncomputable def massCounterterm (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) : Matrix s s ℂ :=
  -∑ X ∈ 𝒮 with q ∈ X, massCoeff cube ψ ψb ν σ E₀ X

/-- **The normalized remainder** ([RN1, eq:rg-normalized-remainder]): on small polymers
`R F(X) = F(X) - a₀(X) Vol(X) - ∫_X ψ̄ᵀ a₂(X) ψ`, the extracted coefficients read at the zero
connection `E₀`; on large polymers `R F = F`. -/
noncomputable def remainder (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) (F : ExteriorAlgebra ℂ (G → ℂ)) :
    ExteriorAlgebra ℂ (G → ℂ) :=
  if X ∈ 𝒮 then F - (vacuumCoeff cube ν E₀ X * polymerVolume cube ν X) • 1 -
    diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) X else F

omit [DecidableEq V] [DecidableEq s] in
/-- **The remainder subtracts a connection-independent element**: analyticity and locality in the
connection pass from `F` to `R F`. -/
theorem remainder_sub_remainder (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) (F F' : ExteriorAlgebra ℂ (G → ℂ)) :
    remainder cube ψ ψb 𝒮 ν σ E₀ X F - remainder cube ψ ψb 𝒮 ν σ E₀ X F' = F - F' := by
  unfold remainder
  split_ifs <;> abel

variable {cube ψ ψb}

omit [DecidableEq V] [DecidableEq s] in
theorem constCoeff_diagBilin (hψ : ∀ a b, ψb a ≠ ψ b) (ν : ℝ) (A : Matrix s s ℂ)
    (X : Finset C) : constCoeff (diagBilin cube ψ ψb ν A X) = 0 := by
  simp only [diagBilin, map_sum, map_smul, constCoeff_gen_mul_gen (hψ _ _), smul_zero,
    sum_const_zero]

omit [DecidableEq s] in
theorem pairCoeff_diagBilin (hψ : Function.Injective ψ) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) (ν : ℝ) (A : Matrix s s ℂ) (X : Finset C) (y y' : V)
    (β β' : s) :
    pairCoeff (ψb (y, β)) (ψ (y', β')) (diagBilin cube ψ ψb ν A X) =
      if y = y' ∧ y ∈ sitesOver cube X then (ν : ℂ) * A β β' else 0 := by
  classical
  have key (x : V) (β₁ β₂ : s) : pairCoeff (ψb (y, β)) (ψ (y', β'))
      (gen (ψb (x, β₁)) * gen (ψ (x, β₂))) =
        if x = y ∧ β₁ = β ∧ x = y' ∧ β₂ = β' then 1 else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact pairCoeff_gen_mul_gen_self (hdisj _ _)
    · refine pairCoeff_gen_mul_gen_of_ne (hdisj _ _) fun hpair ↦ h ?_
      have h1 : ψb (y, β) ∈ ({ψb (x, β₁), ψ (x, β₂)} : Finset G) :=
        hpair ▸ mem_insert_self _ _
      have h2 : ψ (y', β') ∈ ({ψb (x, β₁), ψ (x, β₂)} : Finset G) :=
        hpair ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd h2.symm (hdisj _ _)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hψb h1)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hψ h2)
          exact ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd h1 (hdisj _ _)
  simp only [diagBilin, map_sum, map_smul, key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    mem_univ, ↓reduceIte]
  by_cases h1 : y = y'
  · subst h1
    by_cases h2 : y ∈ sitesOver cube X <;> simp [h2]
  · simp [h1]

omit [DecidableEq V] in
theorem polymerVolume_ne_zero {ν : ℝ} (hν : ν ≠ 0) {X : Finset C}
    (hX : (sitesOver cube X).Nonempty) : (polymerVolume cube ν X : ℂ) ≠ 0 := by
  rw [polymerVolume, Complex.ofReal_ne_zero]
  exact mul_ne_zero hν (Nat.cast_ne_zero.2 hX.card_pos.ne')

omit [DecidableEq V] [DecidableEq s] in
/-- **The remainder has no vacuum term** on small polymers at the zero connection
([RN1, eq:rg-remainder-properties]). -/
theorem constCoeff_remainder (hdisj : ∀ a b, ψb a ≠ ψ b) {𝒮 : Finset (Finset C)} {ν : ℝ}
    (hν : ν ≠ 0) (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    {X : Finset C} (hX : X ∈ 𝒮) (hne : (sitesOver cube X).Nonempty) :
    constCoeff (remainder cube ψ ψb 𝒮 ν σ E₀ X (E₀ X)) = 0 := by
  simp only [remainder, hX, ↓reduceIte]
  rw [map_sub, map_sub, map_smul, constCoeff_one, constCoeff_diagBilin hdisj,
    vacuumCoeff, smul_eq_mul, mul_one, sub_zero, mul_comm _ (constCoeff (E₀ X)), mul_assoc,
    inv_mul_cancel₀ (polymerVolume_ne_zero hν hne), mul_one, sub_self]

omit [DecidableEq V] [DecidableEq s] in
/-- **The integral of the remainder's quadratic kernel vanishes** on small polymers at the zero
connection ([RN1, eq:rg-remainder-properties]). -/
theorem sum_pairCoeff_remainder (hψ : Function.Injective ψ) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : ν ≠ 0)
    (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {X : Finset C}
    (hX : X ∈ 𝒮) (hne : (sitesOver cube X).Nonempty) (hσ : ∀ v, σ X v ^ 2 = 1) (β β' : s) :
    ∑ x ∈ sitesOver cube X, ∑ x' ∈ sitesOver cube X, σ X x * σ X x' *
      pairCoeff (ψb (x, β)) (ψ (x', β')) (remainder cube ψ ψb 𝒮 ν σ E₀ X (E₀ X)) = 0 := by
  classical
  have hV := polymerVolume_ne_zero hν hne
  simp only [remainder, hX, ↓reduceIte, map_sub, map_smul, pairCoeff_one, smul_zero, sub_zero,
    pairCoeff_diagBilin hψ hψb hdisj, mul_sub, sum_sub_distrib]
  rw [sub_eq_zero]
  have hdiag : ∑ x ∈ sitesOver cube X, ∑ x' ∈ sitesOver cube X, σ X x * σ X x' *
      (if x = x' ∧ x ∈ sitesOver cube X then (ν : ℂ) * massCoeff cube ψ ψb ν σ E₀ X β β' else 0) =
      (polymerVolume cube ν X : ℂ) * massCoeff cube ψ ψb ν σ E₀ X β β' := by
    have hx (x : V) (hx : x ∈ sitesOver cube X) : ∑ x' ∈ sitesOver cube X, σ X x * σ X x' *
        (if x = x' ∧ x ∈ sitesOver cube X then (ν : ℂ) * massCoeff cube ψ ψb ν σ E₀ X β β'
          else 0) = (ν : ℂ) * massCoeff cube ψ ψb ν σ E₀ X β β' := by
      rw [Finset.sum_eq_single x (fun x' _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hx h)]
      simp only [hx, and_self, ↓reduceIte]
      rw [← sq, hσ, one_mul]
    rw [Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul, polymerVolume]
    push_cast
    ring
  rw [hdiag, massCoeff, Matrix.of_apply, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]

/-! #### Norm bounds -/

variable {w : G → ℝ} {h : ℝ}

omit [DecidableEq V] [DecidableEq s] in
theorem weightedCoeffNorm_diagBilin_le [Fintype G] (hw : 0 ≤ w) (hψw : ∀ a, w (ψ a) = h)
    (hψbw : ∀ a, w (ψb a) = h) {ν : ℝ} (hν : 0 ≤ ν) (A : Matrix s s ℂ) (X : Finset C) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (diagBilin cube ψ ψb ν A X) ≤
      polymerVolume cube ν X * h ^ 2 * ∑ β, ∑ β', ‖A β β'‖ := by
  calc weightedCoeffNorm (Pi.basisFun ℂ G) w (diagBilin cube ψ ψb ν A X)
      ≤ ∑ x ∈ sitesOver cube X, ∑ β, ∑ β', ‖(ν : ℂ) * A β β'‖ * (h * h) := by
        refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun x _ ↦ ?_)
        refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun β _ ↦ ?_)
        refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun β' _ ↦ ?_)
        refine (weightedCoeffNorm_smul_le hw _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (weightedCoeffNorm_mul_le hw _ _).trans (le_of_eq ?_)
        rw [gen, gen, ← Pi.basisFun_apply, ← Pi.basisFun_apply, weightedCoeffNorm_ι_basis,
          weightedCoeffNorm_ι_basis, hψbw, hψw]
    _ = polymerVolume cube ν X * h ^ 2 * ∑ β, ∑ β', ‖A β β'‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hν]
        rw [sum_const, nsmul_eq_mul, polymerVolume, Finset.mul_sum]
        simp only [Finset.mul_sum]
        refine sum_congr rfl fun β _ ↦ sum_congr rfl fun β' _ ↦ ?_
        ring

omit [DecidableEq C] in
theorem norm_constCoeff_le [Fintype G] (hw : 0 ≤ w) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    ‖constCoeff x‖ ≤ weightedCoeffNorm (Pi.basisFun ℂ G) w x := by
  have h := Finset.single_le_sum (f := fun S : Finset G ↦
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr x S‖ * ∏ i ∈ S, w i)
    (fun S _ ↦ mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦ hw i)) (mem_univ ∅)
  rw [weightedCoeffNorm]
  simpa [constCoeff_apply] using h

omit [DecidableEq s] [DecidableEq V] in
/-- **The vacuum and mass coefficients are bounded by the zero-connection activity**
([RN1, eq:rg-single-extraction-bounds], jointly): `|E₀₀| + Vol(X) h² ∑ |a₂(X)| ≤ ‖E₀(X)‖`. -/
theorem norm_constCoeff_add_sum_norm_massCoeff_le [Fintype G] (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (hw : 0 ≤ w)
    (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) {ν : ℝ} (hν : 0 < ν)
    (σ : Finset C → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {X : Finset C}
    (hne : (sitesOver cube X).Nonempty) :
    ‖constCoeff (E₀ X)‖ + polymerVolume cube ν X * h ^ 2 *
      ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ ≤
      weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) := by
  classical
  have hV := polymerVolume_ne_zero (cube := cube) hν.ne' hne
  have hVpos : 0 < polymerVolume cube ν X :=
    mul_pos hν (Nat.cast_pos.2 hne.card_pos)
  have hinj : Function.Injective fun t : (V × s) × (V × s) ↦
      ({ψb t.1, ψ t.2} : Finset G) := by
    intro t t' ht
    simp only at ht
    have h1 : ψb t.1 ∈ ({ψb t'.1, ψ t'.2} : Finset G) := ht ▸ mem_insert_self _ _
    have h2 : ψ t.2 ∈ ({ψb t'.1, ψ t'.2} : Finset G) :=
      ht ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h2.symm (hdisj _ _)
      · exact Prod.ext (hψb h1) (hψ h2)
    · exact absurd h1 (hdisj _ _)
  have hlow := norm_constCoeff_add_sum_le hw (fun t : (V × s) × (V × s) ↦ ψb t.1)
    (fun t ↦ ψ t.2) (fun t ↦ hdisj _ _) hinj (E₀ X)
  refine le_trans ?_ hlow
  gcongr
  simp only [hψbw, hψw]
  have hmass (β β' : s) : polymerVolume cube ν X * ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ ≤
      ∑ x ∈ sitesOver cube X, ∑ x' ∈ sitesOver cube X,
        ‖pairCoeff (ψb (x, β)) (ψ (x', β')) (E₀ X)‖ := by
    rw [massCoeff, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hVpos.le, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun x' _ ↦ ?_))
    rw [norm_mul, norm_mul, hσ, hσ, one_mul, one_mul]
  calc polymerVolume cube ν X * h ^ 2 * ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖
      = h ^ 2 * ∑ β, ∑ β', polymerVolume cube ν X * ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ := by
        simp only [Finset.mul_sum]
        refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ ≤ h ^ 2 * ∑ β, ∑ β', ∑ x ∈ sitesOver cube X, ∑ x' ∈ sitesOver cube X,
          ‖pairCoeff (ψb (x, β)) (ψ (x', β')) (E₀ X)‖ := by
        gcongr with β _ β' _
        exact hmass β β'
    _ ≤ h ^ 2 * ∑ β, ∑ β', ∑ x, ∑ x', ‖pairCoeff (ψb (x, β)) (ψ (x', β')) (E₀ X)‖ := by
        gcongr with β _ β' _
        refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
          sum_nonneg fun _ _ ↦ norm_nonneg _).trans (sum_le_sum fun x _ ↦ ?_)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _
    _ = h ^ 2 * ∑ t : (V × s) × (V × s), ‖pairCoeff (ψb t.1) (ψ t.2) (E₀ X)‖ := by
        congr 1
        rw [← Fintype.sum_equiv
          ⟨fun u : s × s × V × V ↦ ((u.2.2.1, u.1), (u.2.2.2, u.2.1)),
            fun t ↦ (t.1.2, t.2.2, t.1.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
          (fun u ↦ ‖pairCoeff (ψb (u.2.2.1, u.1)) (ψ (u.2.2.2, u.2.1)) (E₀ X)‖) _ fun _ ↦ rfl]
        simp only [Fintype.sum_prod_type]
    _ = ∑ t : (V × s) × (V × s), ‖pairCoeff (ψb t.1) (ψ t.2) (E₀ X)‖ * (h * h) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq s] [DecidableEq V] in
/-- **`‖R F(X)‖ ≤ ‖F(X)‖ + ‖E₀(X)‖`** ([RN1, eq:rg-remainder-properties]): the two subtracted
terms have distinct bidegrees and together are bounded by the zero-connection activity; hence
`‖R𝓔‖ ≤ 2‖𝓔‖` for the activity norm. -/
theorem weightedCoeffNorm_remainder_le [Fintype G] (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (hw : 0 ≤ w)
    (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) {𝒮 : Finset (Finset C)} {ν : ℝ}
    (hν : 0 < ν) (σ : Finset C → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) (X : Finset C)
    (F : ExteriorAlgebra ℂ (G → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ G) w (remainder cube ψ ψb 𝒮 ν σ E₀ X F) ≤
      weightedCoeffNorm (Pi.basisFun ℂ G) w F + weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) := by
  unfold remainder
  split_ifs with hX
  · have hV := polymerVolume_ne_zero (cube := cube) hν.ne' (hne X hX)
    have hcore := norm_constCoeff_add_sum_norm_massCoeff_le hψ hψb hdisj hw hψw hψbw hν σ hσ E₀
      (hne X hX)
    have hdiag := weightedCoeffNorm_diagBilin_le (cube := cube) hw hψw hψbw hν.le
      (massCoeff cube ψ ψb ν σ E₀ X) X
    have hvac : ‖vacuumCoeff cube ν E₀ X * polymerVolume cube ν X‖ = ‖constCoeff (E₀ X)‖ := by
      rw [vacuumCoeff, mul_comm, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have h1 := weightedCoeffNorm_add_le (b := Pi.basisFun ℂ G) hw
      (F + -((vacuumCoeff cube ν E₀ X * polymerVolume cube ν X) • 1))
      (-diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) X)
    have h2 := weightedCoeffNorm_add_le (b := Pi.basisFun ℂ G) hw F
      (-((vacuumCoeff cube ν E₀ X * polymerVolume cube ν X) • 1))
    rw [weightedCoeffNorm_neg] at h1 h2
    rw [weightedCoeffNorm_smul, weightedCoeffNorm_one, mul_one, hvac] at h2
    linarith
  · exact le_add_of_nonneg_right (weightedCoeffNorm_nonneg hw _)

omit [DecidableEq V] in
/-- **The vacuum counterterm bound** ([RN1, prop:rg-scalar-counterterms]): if
`‖E₀(X)‖ ≤ B e^{-κ d(X)}` on small polymers, `Vol(X) ≥ V₀` and
`∑_{X ⊇ □} e^{-κ d(X)} ≤ K` (the polymer sum of [RN1, App. B], `K₀`, `V₀ = M³`), then
`|ε_v(□)| ≤ K B / V₀`. -/
theorem norm_vacuumCounterterm_le [Fintype G] (hw : 0 ≤ w) {𝒮 : Finset (Finset C)} {ν : ℝ}
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {V₀ B κ K : ℝ} (hV₀ : 0 < V₀)
    (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X) (d : Finset C → ℝ)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤ B * Real.exp (-κ * d X))
    (hB0 : 0 ≤ B) (q : C) (hK : ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * d X) ≤ K) :
    ‖vacuumCounterterm cube 𝒮 ν E₀ q‖ ≤ K * B / V₀ := by
  rw [vacuumCounterterm, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ X ∈ 𝒮 with q ∈ X, ‖vacuumCoeff cube ν E₀ X‖
      ≤ ∑ X ∈ 𝒮 with q ∈ X, B / V₀ * Real.exp (-κ * d X) := by
        refine sum_le_sum fun X hX ↦ ?_
        have hX' := (mem_filter.1 hX).1
        have hVX := hV₀.trans_le (hvol X hX')
        rw [vacuumCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hVX.le,
          inv_mul_eq_div, div_le_iff₀ hVX]
        calc ‖constCoeff (E₀ X)‖ ≤ B * Real.exp (-κ * d X) :=
              (norm_constCoeff_le hw _).trans (hB X hX')
          _ ≤ B / V₀ * Real.exp (-κ * d X) * polymerVolume cube ν X := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hV₀]
              exact mul_le_mul_of_nonneg_left (hvol X hX')
                (mul_nonneg hB0 (Real.exp_pos _).le)
    _ = B / V₀ * ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * d X) := by rw [Finset.mul_sum]
    _ ≤ B / V₀ * K := mul_le_mul_of_nonneg_left hK (div_nonneg hB0 hV₀.le)
    _ = K * B / V₀ := by ring

omit [DecidableEq s] [DecidableEq V] in
/-- **The mass counterterm bound** ([RN1, prop:rg-scalar-counterterms]): under the same
hypotheses, `∑_{ββ'} |M(□)_{ββ'}| ≤ K B / (V₀ h²)` (`h⁻² = e_k^{1/2}`). -/
theorem sum_norm_massCounterterm_le [Fintype G] (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (hw : 0 ≤ w)
    (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) (hh : 0 < h)
    {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : 0 < ν) (σ : Finset C → V → ℂ)
    (hσ : ∀ X v, ‖σ X v‖ = 1) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {V₀ B κ K : ℝ} (hV₀ : 0 < V₀)
    (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X) (d : Finset C → ℝ)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤ B * Real.exp (-κ * d X))
    (hB0 : 0 ≤ B) (q : C) (hK : ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * d X) ≤ K) :
    ∑ β, ∑ β', ‖massCounterterm cube ψ ψb 𝒮 ν σ E₀ q β β'‖ ≤ K * B / (V₀ * h ^ 2) := by
  have hbound (X : Finset C) (hX : X ∈ 𝒮) : ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ ≤
      B / (V₀ * h ^ 2) * Real.exp (-κ * d X) := by
    have hcore := norm_constCoeff_add_sum_norm_massCoeff_le hψ hψb hdisj hw hψw hψbw hν σ hσ E₀
      (hne X hX)
    have hVX := hV₀.trans_le (hvol X hX)
    have hpos : 0 < V₀ * h ^ 2 := mul_pos hV₀ (pow_pos hh 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    calc (∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖) * (V₀ * h ^ 2)
        = V₀ * h ^ 2 * ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ := by ring
      _ ≤ polymerVolume cube ν X * h ^ 2 * ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hvol X hX) (sq_nonneg h))
            (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ B * Real.exp (-κ * d X) :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans (hcore.trans (hB X hX))
  calc ∑ β, ∑ β', ‖massCounterterm cube ψ ψb 𝒮 ν σ E₀ q β β'‖
      ≤ ∑ β, ∑ β', ∑ X ∈ 𝒮 with q ∈ X, ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ := by
        simp only [massCounterterm, Matrix.neg_apply, Matrix.sum_apply, norm_neg]
        exact sum_le_sum fun β _ ↦ sum_le_sum fun β' _ ↦ norm_sum_le _ _
    _ = ∑ X ∈ 𝒮 with q ∈ X, ∑ β, ∑ β', ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖ := by
        set f := fun X β β' ↦ ‖massCoeff cube ψ ψb ν σ E₀ X β β'‖
        change ∑ β, ∑ β', ∑ X ∈ 𝒮 with q ∈ X, f X β β' = ∑ X ∈ 𝒮 with q ∈ X, ∑ β, ∑ β', f X β β'
        rw [show (∑ β, ∑ β', ∑ X ∈ 𝒮 with q ∈ X, f X β β') =
          ∑ β, ∑ X ∈ 𝒮 with q ∈ X, ∑ β', f X β β' from sum_congr rfl fun β _ ↦ Finset.sum_comm,
          Finset.sum_comm]
    _ ≤ ∑ X ∈ 𝒮 with q ∈ X, B / (V₀ * h ^ 2) * Real.exp (-κ * d X) :=
        sum_le_sum fun X hX ↦ hbound X (mem_filter.1 hX).1
    _ = B / (V₀ * h ^ 2) * ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * d X) := by rw [Finset.mul_sum]
    _ ≤ B / (V₀ * h ^ 2) * K :=
        mul_le_mul_of_nonneg_left hK (div_nonneg hB0 (mul_pos hV₀ (pow_pos hh 2)).le)
    _ = K * B / (V₀ * h ^ 2) := by ring

/-! #### The exact extraction identity -/

variable (ψ ψb) in
/-- The diagonal bilinear at one site, `ν ψ̄(x)ᵀ A ψ(x)`. -/
noncomputable def siteBilin (ν : ℝ) (A : Matrix s s ℂ) (x : V) : ExteriorAlgebra ℂ (G → ℂ) :=
  ∑ β, ∑ β', ((ν : ℂ) * A β β') • (gen (ψb (x, β)) * gen (ψ (x, β')))

omit [Finite G] [DecidableEq V] [DecidableEq s] in
theorem diagBilin_eq_sum_siteBilin (ν : ℝ) (A : Matrix s s ℂ) (X : Finset C) :
    diagBilin cube ψ ψb ν A X = ∑ x ∈ sitesOver cube X, siteBilin ψ ψb ν A x := rfl

omit [Finite G] [DecidableEq C] [Fintype V] [DecidableEq V] [DecidableEq s] in
theorem siteBilin_sum {ι : Type*} (t : Finset ι) (ν : ℝ) (A : ι → Matrix s s ℂ) (x : V) :
    siteBilin ψ ψb ν (∑ i ∈ t, A i) x = ∑ i ∈ t, siteBilin ψ ψb ν (A i) x := by
  simp only [siteBilin, Matrix.sum_apply, Finset.mul_sum, Finset.sum_smul]
  rw [show (∑ β, ∑ β', ∑ i ∈ t, ((ν : ℂ) * A i β β') • (gen (ψb (x, β)) * gen (ψ (x, β')))) =
    ∑ β, ∑ i ∈ t, ∑ β', ((ν : ℂ) * A i β β') • (gen (ψb (x, β)) * gen (ψ (x, β'))) from
      sum_congr rfl fun β _ ↦ Finset.sum_comm, Finset.sum_comm]

omit [Finite G] [DecidableEq C] [Fintype V] [DecidableEq V] [DecidableEq s] in
theorem siteBilin_smul (ν : ℝ) (c : ℂ) (A : Matrix s s ℂ) (x : V) :
    siteBilin ψ ψb ν (c • A) x = c • siteBilin ψ ψb ν A x := by
  simp only [siteBilin, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact sum_congr rfl fun β _ ↦ sum_congr rfl fun β' _ ↦ by ring_nf

omit [DecidableEq V] in
/-- **The exact extraction identity** ([RN1, eq:rg-exact-extraction-identity]): if every cube has
the same counterterms, `ε_v(□) = ε_v` and `M(□) = m 1` (by translation covariance and the
commutant, `vacuumCounterterm_eq_of_equiv`, `exists_massCounterterm_eq_smul_one`), then for
activities `F` on polymers `Pol ⊇ 𝒮`,
`∑_X F(X) = -ε_v ν |V| - m ⟨ψ̄, ψ⟩ + ∑_X R F(X)`, `ν |V| = ℓ³` the total volume and
`⟨ψ̄, ψ⟩ = ∫ ψ̄ᵀ ψ` the diagonal bilinear of `1` over all cubes. -/
theorem sum_eq_sub_add_sum_remainder [Fintype C] {Pol 𝒮 : Finset (Finset C)} (h𝒮 : 𝒮 ⊆ Pol) (ν : ℝ)
    (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) {εv m : ℂ}
    (hεv : ∀ q, vacuumCounterterm cube 𝒮 ν E₀ q = εv)
    (hm : ∀ q, massCounterterm cube ψ ψb 𝒮 ν σ E₀ q = m • 1) :
    ∑ X ∈ Pol, F X = -(εv * (ν * Fintype.card V : ℝ)) • 1 -
      m • diagBilin cube ψ ψb ν 1 univ + ∑ X ∈ Pol, remainder cube ψ ψb 𝒮 ν σ E₀ X (F X) := by
  -- the remainder sum
  have hR : ∑ X ∈ Pol, remainder cube ψ ψb 𝒮 ν σ E₀ X (F X) = ∑ X ∈ Pol, F X -
      ∑ X ∈ 𝒮, ((vacuumCoeff cube ν E₀ X * polymerVolume cube ν X) • 1 +
        diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) X) := by
    have h1 : ∑ X ∈ Pol, remainder cube ψ ψb 𝒮 ν σ E₀ X (F X) = ∑ X ∈ Pol, (F X -
        if X ∈ 𝒮 then (vacuumCoeff cube ν E₀ X * polymerVolume cube ν X) • 1 +
          diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) X else 0) := by
      refine sum_congr rfl fun X _ ↦ ?_
      unfold remainder
      split_ifs <;> abel
    rw [h1, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 h𝒮]
  -- the vacuum part
  have hvac : ∑ X ∈ 𝒮, vacuumCoeff cube ν E₀ X * polymerVolume cube ν X =
      -(εv * (ν * Fintype.card V : ℝ)) := by
    have hcard (X : Finset C) : polymerVolume cube ν X =
        ∑ v, if cube v ∈ X then ν else 0 := by
      rw [polymerVolume, sitesOver, card_filter, Nat.cast_sum, Finset.mul_sum]
      exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    simp only [hcard, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hv (v : V) : ∑ X ∈ 𝒮, vacuumCoeff cube ν E₀ X * ((if cube v ∈ X then ν else 0 : ℝ) : ℂ) =
        -(εv * ν) := by
      have := hεv (cube v)
      rw [vacuumCounterterm, neg_eq_iff_eq_neg] at this
      rw [← neg_mul, ← this, sum_filter, Finset.sum_mul]
      exact sum_congr rfl fun X _ ↦ by split_ifs <;> simp
    rw [sum_congr rfl fun v _ ↦ hv v, sum_const, card_univ, nsmul_eq_mul]
    push_cast
    ring
  -- the mass part
  have hmass : ∑ X ∈ 𝒮, diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) X =
      -(m • diagBilin cube ψ ψb ν 1 univ) := by
    simp only [diagBilin_eq_sum_siteBilin, sitesOver, sum_filter]
    rw [Finset.sum_comm]
    have hv (v : V) : ∑ X ∈ 𝒮, (if cube v ∈ X then
        siteBilin ψ ψb ν (massCoeff cube ψ ψb ν σ E₀ X) v else 0) =
          -(m • siteBilin ψ ψb ν 1 v) := by
      rw [← sum_filter, ← siteBilin_sum]
      have := hm (cube v)
      rw [massCounterterm, neg_eq_iff_eq_neg] at this
      rw [this, show -(m • (1 : Matrix s s ℂ)) = (-m) • 1 by rw [neg_smul], siteBilin_smul,
        neg_smul]
    rw [sum_congr rfl fun v _ ↦ hv v]
    simp [Finset.smul_sum]
  rw [hR, sum_add_distrib, ← sum_smul, hvac, hmass]
  abel

/-! #### Covariance: the counterterms are cube independent and scalar -/

omit [DecidableEq V] in
/-- **Cube independence** ([RN1, eq:rg-counterterm-maps]): a bijection of polymers carrying the
small polymers containing `q` onto those containing `q'` and preserving `a₀` (a translation by
`M ℤ³`) identifies the vacuum counterterms of `q` and `q'`. -/
theorem vacuumCounterterm_eq_of_equiv {𝒮 : Finset (Finset C)} {ν : ℝ}
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {q q' : C} (e : Finset C ≃ Finset C)
    (he : ∀ X, X ∈ 𝒮 ∧ q ∈ X ↔ e X ∈ 𝒮 ∧ q' ∈ e X)
    (hcov : ∀ X ∈ 𝒮, q ∈ X → vacuumCoeff cube ν E₀ (e X) = vacuumCoeff cube ν E₀ X) :
    vacuumCounterterm cube 𝒮 ν E₀ q = vacuumCounterterm cube 𝒮 ν E₀ q' := by
  rw [vacuumCounterterm, vacuumCounterterm, neg_inj]
  exact Finset.sum_equiv e (fun X ↦ by simpa using he X)
    fun X hX ↦ (hcov X (mem_filter.1 hX).1 (mem_filter.1 hX).2).symm

omit [Fintype s] [DecidableEq V] [DecidableEq s] in
theorem massCounterterm_eq_of_equiv {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ}
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {q q' : C} (e : Finset C ≃ Finset C)
    (he : ∀ X, X ∈ 𝒮 ∧ q ∈ X ↔ e X ∈ 𝒮 ∧ q' ∈ e X)
    (hcov : ∀ X ∈ 𝒮, q ∈ X →
      massCoeff cube ψ ψb ν σ E₀ (e X) = massCoeff cube ψ ψb ν σ E₀ X) :
    massCounterterm cube ψ ψb 𝒮 ν σ E₀ q = massCounterterm cube ψ ψb 𝒮 ν σ E₀ q' := by
  rw [massCounterterm, massCounterterm, neg_inj]
  exact Finset.sum_equiv e (fun X ↦ by simpa using he X)
    fun X hX ↦ (hcov X (mem_filter.1 hX).1 (mem_filter.1 hX).2).symm

omit [DecidableEq V] in
/-- **The mass counterterm commutes with the spin symmetries** ([RN1, proof of
prop:rg-scalar-counterterms], first line of eq:rg-extraction-matrix-symmetries): a bijection of
the small polymers containing `q` (the symmetry `(S, (1 - r(S))z)` fixing the cube) with
`a₂(g̃X) = S a₂(X) S⁻¹` makes `M(q)` commute with `S`. -/
theorem commute_massCounterterm {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ}
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {q : C} {S S' : Matrix s s ℂ}
    (hS : S' * S = 1) (e : Finset C ≃ Finset C) (he : ∀ X, X ∈ 𝒮 ∧ q ∈ X ↔ e X ∈ 𝒮 ∧ q ∈ e X)
    (hcov : ∀ X ∈ 𝒮, q ∈ X →
      massCoeff cube ψ ψb ν σ E₀ (e X) = S * massCoeff cube ψ ψb ν σ E₀ X * S') :
    Commute (massCounterterm cube ψ ψb 𝒮 ν σ E₀ q) S := by
  set Mq := ∑ X ∈ 𝒮 with q ∈ X, massCoeff cube ψ ψb ν σ E₀ X
  have h1 : Mq = S * Mq * S' := by
    calc Mq = ∑ X ∈ 𝒮 with q ∈ X, massCoeff cube ψ ψb ν σ E₀ (e X) :=
          (Finset.sum_equiv e (fun X ↦ by simpa using he X) fun X _ ↦ rfl).symm
      _ = ∑ X ∈ 𝒮 with q ∈ X, S * massCoeff cube ψ ψb ν σ E₀ X * S' :=
          sum_congr rfl fun X hX ↦ hcov X (mem_filter.1 hX).1 (mem_filter.1 hX).2
      _ = S * Mq * S' := by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 : Mq * S = S * Mq := by
    calc Mq * S = S * Mq * S' * S := by rw [← h1]
      _ = S * Mq := by rw [mul_assoc, hS, mul_one]
  change (-Mq) * S = S * (-Mq)
  rw [neg_mul, mul_neg, h2]

omit [DecidableEq V] in
/-- **The mass counterterm is scalar** ([RN1, prop:rg-scalar-counterterms]): if it commutes with a
Clifford family of four generators on four-component spinors (`γ₁, γ₂, γ₃, γ₅`), then
`M(q) = m 1`. -/
theorem exists_massCounterterm_eq_smul_one (hs : Fintype.card s = 4)
    {γ : Fin 4 → Matrix s s ℂ} (hsq : ∀ i, γ i * γ i = 1)
    (hanti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) {𝒮 : Finset (Finset C)} {ν : ℝ}
    {σ : Finset C → V → ℂ} {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {q : C}
    (hcomm : ∀ i, Commute (massCounterterm cube ψ ψb 𝒮 ν σ E₀ q) (γ i)) :
    ∃ m : ℂ, massCounterterm cube ψ ψb 𝒮 ν σ E₀ q = m • 1 := by
  obtain ⟨m, hm⟩ := Matrix.mem_range_scalar_of_commute_clifford hsq hanti two_ne_zero
    (by decide) (by rw [hs]; norm_num) hcomm
  exact ⟨m, by rw [← hm, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

omit [DecidableEq V] in
/-- **The counterterms are complex-linear** in the zero-connection activity. -/
theorem vacuumCounterterm_add {𝒮 : Finset (Finset C)} {ν : ℝ}
    (E₀ E₀' : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    vacuumCounterterm cube 𝒮 ν (E₀ + E₀') q =
      vacuumCounterterm cube 𝒮 ν E₀ q + vacuumCounterterm cube 𝒮 ν E₀' q := by
  simp only [vacuumCounterterm, vacuumCoeff, Pi.add_apply, map_add, mul_add, sum_add_distrib,
    neg_add]

omit [DecidableEq V] in
theorem vacuumCounterterm_smul {𝒮 : Finset (Finset C)} {ν : ℝ} (c : ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    vacuumCounterterm cube 𝒮 ν (c • E₀) q = c * vacuumCounterterm cube 𝒮 ν E₀ q := by
  simp only [vacuumCounterterm, vacuumCoeff, Pi.smul_apply, map_smul, smul_eq_mul, mul_neg,
    Finset.mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun _ _ ↦ by ring)

omit [DecidableEq V] [Fintype s] [DecidableEq s] in
theorem massCounterterm_add {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ}
    (E₀ E₀' : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    massCounterterm cube ψ ψb 𝒮 ν σ (E₀ + E₀') q =
      massCounterterm cube ψ ψb 𝒮 ν σ E₀ q + massCounterterm cube ψ ψb 𝒮 ν σ E₀' q := by
  ext β β'
  simp only [massCounterterm, massCoeff, Pi.add_apply, map_add, mul_add, sum_add_distrib,
    Matrix.neg_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, neg_add]

omit [DecidableEq V] [Fintype s] [DecidableEq s] in
theorem massCounterterm_smul {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ} (c : ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    massCounterterm cube ψ ψb 𝒮 ν σ (c • E₀) q = c • massCounterterm cube ψ ψb 𝒮 ν σ E₀ q := by
  ext β β'
  simp only [massCounterterm, massCoeff, Pi.smul_apply, map_smul, smul_eq_mul,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, mul_neg,
    Finset.mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ by ring)

end Extraction

end AbelianGauge.Extraction
