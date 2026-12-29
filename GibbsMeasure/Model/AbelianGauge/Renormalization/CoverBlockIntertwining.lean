/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverIntertwining
public import GibbsMeasure.Model.ChamberDirac.BlockedInverse

/-!
# The blocked chamber operator intertwines with the antiperiodic pullback

[CV1, eq:rgcov-exact-fermion-intertwining] for the block maps, the penalty pieces and the blocked
chamber operator (S16.b), continuing `Renormalization/CoverIntertwining` (the chamber Dirac
operator). Along a projection `pr` of chamber sites with weight `σ` (`σ² = 1`), a block mean is the
`σ`-weighted image of a block mean (`isWeightedImage_blockMean`) when `pr` maps every block
bijectively onto a block (`Set.BijOn`) and the phases are related by
`φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)` for a block-constant `c`. The identity on the sites tensored
with a spin matrix is its own image (`isWeightedImage_one_kronecker`), and images pass to the
penalty pieces (`Matrix.IsWeightedImage.penaltyPiece`). On an odd cover this gives the
intertwining of the blocked chamber operators (`OddCover.isWeightedImage_blockedChamberDirac`,
`OddCover.fermionProjection_blockedChamberDirac`) and of their inverses
(`OddCover.fermionProjection_inv_blockedChamberDirac`).

A block-constant `σ` is absorbed by `c`: on blocks inside one deck cell (`σ` constant on blocks),
the hypothesis holds for the plain pullback `φ₂ = φ₁ ∘ pr` with `c = σ`. The witnesses on the torus
blocks of side `ℓ ∣ N` are `OddCover.bijOn_siteProj_blockIndex` (the block bijection),
`OddCover.fermionSignCircle_eq_blockIndex` (`σ` is a function of the block) and
`OddCover.eq_fermionSignCircle_mul_mul_blockSign`; together they give
`OddCover.fermionProjection_blockedChamberDirac_torus`.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §4.1, lines 1043–1061.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AffineSignedPerm

section Image

variable {V' V s : Type*} [Fintype V'] [Fintype V] [DecidableEq V'] [DecidableEq V]
  [DecidableEq s] [Fintype s]

omit [DecidableEq V'] in
/-- **A block mean is a weighted image of a block mean** ([CV1,
eq:rgcov-exact-fermion-intertwining] for `Π₁`, `Π_L`): if `pr` maps every block of `β₂` bijectively
onto a block of `β₁`, `σ² = 1` and `φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`, then
`Π_{β₂}(φ₂) (σ · pr^* ψ) = σ · pr^* (Π_{β₁}(φ₁) ψ)`. -/
theorem isWeightedImage_blockMean {B₂ B₁ : Type*} [DecidableEq B₂] [DecidableEq B₁]
    (pr : V' → V) {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    {σ : V' → Circle} (hσ : ∀ v, σ v * σ v = 1) {φ₂ : V' → Circle} {φ₁ : V → Circle}
    (c : B₂ → Circle) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v)) :
    IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ))
      (blockMean β₂ φ₂) (blockMean β₁ φ₁) := by
  intro a j
  have hcard : #({v | β₂ v = β₂ a.1} : Finset V') = #({y | β₁ y = β₁ (pr a.1)} : Finset V) := by
    refine Finset.card_nbij pr (fun v hv ↦ ?_) (fun x hx y hy h ↦ ?_) fun y hy ↦ ?_
    · simpa using (hbij a.1).mapsTo (show β₂ v = β₂ a.1 by simpa using hv)
    · exact (hbij a.1).injOn (by simpa using hx) (by simpa using hy) h
    · obtain ⟨x, hx, rfl⟩ := (hbij a.1).surjOn (by simpa using hy)
      exact ⟨x, by simpa using hx, rfl⟩
  by_cases h : β₁ (pr a.1) = β₁ j.1 ∧ a.2 = j.2
  · obtain ⟨x₀, hx₀, hpx⟩ := (hbij a.1).surjOn (show j.1 ∈ {y | β₁ y = β₁ (pr a.1)} from h.1.symm)
    have hx₀' : β₂ x₀ = β₂ a.1 := hx₀
    beta_reduce
    rw [Finset.sum_eq_single_of_mem (x₀, j.2)
      (by simp only [mem_filter, mem_univ, true_and]; exact Prod.ext hpx rfl)]
    · rw [blockMean_apply, blockMean_apply, ite_eq_left ⟨hx₀'.symm, h.2⟩, ite_eq_left h, hcard,
        ← hpx, hφ, hφ, hx₀']
      have hSx : (σ x₀ : ℂ) * σ x₀ = 1 := by rw [← Circle.coe_mul, hσ, Circle.coe_one]
      have hSa : (σ a.1 : ℂ) * σ a.1 = 1 := by rw [← Circle.coe_mul, hσ, Circle.coe_one]
      have hC : ((c (β₂ a.1) : ℂ))⁻¹ * c (β₂ a.1) = 1 := inv_mul_cancel₀ (Circle.coe_ne_zero _)
      simp only [Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
      rw [inv_eq_of_mul_eq_one_right hSa]
      set K : ℂ := ((φ₁ (pr a.1) : ℂ))⁻¹ * φ₁ (pr x₀) *
        ((#({y | β₁ y = β₁ (pr a.1)} : Finset V) : ℕ) : ℂ)⁻¹
      linear_combination (K * σ a.1 * ((c (β₂ a.1) : ℂ))⁻¹ * c (β₂ a.1)) * hSx +
        (K * σ a.1) * hC
    · intro t ht hne
      rw [blockMean_apply, ite_eq_right, zero_mul]
      rintro ⟨h1, h2⟩
      have hpt := Prod.ext_iff.1 (Finset.mem_filter.1 ht).2
      apply hne
      refine Prod.ext ((hbij a.1).injOn (show β₂ t.1 = β₂ a.1 from h1.symm) hx₀ ?_) hpt.2
      rw [hpx]
      exact hpt.1
  · rw [blockMean_apply, ite_eq_right h, mul_zero]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [blockMean_apply, ite_eq_right, zero_mul]
    rintro ⟨h1, h2⟩
    have hpt := Prod.ext_iff.1 (Finset.mem_filter.1 ht).2
    apply h
    refine ⟨?_, h2.trans hpt.2⟩
    rw [← hpt.1]
    exact ((hbij a.1).mapsTo (show β₂ t.1 = β₂ a.1 from h1.symm)).symm

omit [Fintype V] in
/-- **The site identity tensored with a spin matrix is its own image**, for any weight. -/
theorem isWeightedImage_one_kronecker (pr : V' → V) (w : V' → ℂ) (Γ : Matrix s s ℂ) :
    IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ w a.1)
      ((1 : Matrix V' V' ℂ) ⊗ₖ Γ) ((1 : Matrix V V ℂ) ⊗ₖ Γ) := by
  intro a j
  have e : ∀ t : V' × s, ((1 : Matrix V' V' ℂ) ⊗ₖ Γ) a t =
      if a.1 = t.1 then Γ a.2 t.2 else 0 := fun t ↦ by
    change ((1 : Matrix V' V' ℂ) ⊗ₖ Γ) (a.1, a.2) (t.1, t.2) = _
    rw [kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp
  have e₁ : ((1 : Matrix V V ℂ) ⊗ₖ Γ) (pr a.1, a.2) j =
      if pr a.1 = j.1 then Γ a.2 j.2 else 0 := by
    change ((1 : Matrix V V ℂ) ⊗ₖ Γ) (pr a.1, a.2) (j.1, j.2) = _
    rw [kronecker_apply, Matrix.one_apply]
    split_ifs <;> simp
  beta_reduce
  simp only [e, e₁]
  by_cases h : pr a.1 = j.1
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (a.1, j.2)
      (by simp only [mem_filter, mem_univ, true_and]; exact Prod.ext h rfl), ite_eq_left rfl]
    · ring
    · intro t ht hne
      rw [ite_eq_right, zero_mul]
      intro h1
      exact hne (Prod.ext h1.symm (Prod.ext_iff.1 (Finset.mem_filter.1 ht).2).2)
  · rw [ite_eq_right h, mul_zero]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [ite_eq_right, zero_mul]
    intro h1
    exact h (h1 ▸ (Prod.ext_iff.1 (Finset.mem_filter.1 ht).2).1)

end Image

end AffineSignedPerm

namespace Matrix.IsWeightedImage

open AffineSignedPerm

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
  {π : ι' → ι} {w : ι' → ℂ}

/-- **Images pass to the penalty pieces**: if `S`, `P₁`, `P_L` are images of `S'`, `P₁'`, `P_L'`,
so is every piece `E_σ Y`. -/
theorem penaltyPiece {S P₁ P_L : Matrix ι' ι' ℂ} {S' P₁' P_L' : Matrix ι ι ℂ}
    (hS : IsWeightedImage π w S S') (h₁ : IsWeightedImage π w P₁ P₁')
    (hL : IsWeightedImage π w P_L P_L') (x : Bool × Bool) :
    IsWeightedImage π w (AffineSignedPerm.penaltyPiece S P₁ P_L x)
      (AffineSignedPerm.penaltyPiece S' P₁' P_L' x) := by
  unfold AffineSignedPerm.penaltyPiece
  refine ((IsWeightedImage.one.add (hS.smul _)).smul _).mul ?_
  split_ifs
  · exact hL
  · exact h₁.sub hL

end Matrix.IsWeightedImage

namespace AbelianGauge

namespace OddCover

open AffineSignedPerm LatticeGauge CubicalCell

variable {J N : ℕ} [NeZero J] [NeZero N]

omit [NeZero J] [NeZero N] in
/-- The antiperiodic sign squares to `1` on the circle. -/
theorem fermionSignCircle_mul_self {ι : Type*} [Fintype ι] (x : ι → ZMod (J * N)) :
    fermionSignCircle x * fermionSignCircle x = 1 :=
  Circle.coe_injective (by
    rw [Circle.coe_mul, coe_fermionSignCircle, fermionSign_mul_self, Circle.coe_one])

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

omit [NeZero J] [NeZero N] in
/-- A bijection of the site blocks gives a bijection of the chamber blocks (the labels are
kept). -/
theorem bijOn_chamberBlock {B₂ B₁ : Type*} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
    {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hbij : ∀ x, Set.BijOn (siteProj J N) {x' | β₂ x' = β₂ x} {y | β₁ y = β₁ (siteProj J N x)})
    (v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) :
    Set.BijOn (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦
        (siteProj J N v.1, v.2)) {v' | β₂ v'.1 = β₂ v.1}
      {u | β₁ u.1 = β₁ (siteProj J N v.1)} :=
  ⟨fun v' h ↦ (hbij v.1).mapsTo h,
    fun a ha b hb h ↦ Prod.ext ((hbij v.1).injOn ha hb (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2,
    fun u hu ↦ by
      obtain ⟨x, hx, hxe⟩ := (hbij v.1).surjOn hu
      exact ⟨(x, u.2), hx, Prod.ext hxe rfl⟩⟩

/-- **[CV1, eq:rgcov-exact-fermion-intertwining] for the blocked chamber operator, every row**:
on an odd cover whose blocks (fine `β₂ → β₁`, coarse `βL₂ → βL₁`) project bijectively, with the
antiperiodic signs matching the link fields and the phases related by
`φ₂ = σ (φ₁ ∘ p) (c ∘ β₂)`, `ψ₂ = σ (ψ₁ ∘ p) (c_L ∘ β_{L,2})` (`σ = fermionSignCircle`), the
covering blocked operator is the `σ`-weighted image of the projected one. -/
theorem isWeightedImage_blockedChamberDirac
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    {B₂ B₁ C₂ C₁ : Type*} [DecidableEq B₂] [DecidableEq B₁] [DecidableEq C₂] [DecidableEq C₁]
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hbij : ∀ x, Set.BijOn (siteProj J N) {x' | β₂ x' = β₂ x} {y | β₁ y = β₁ (siteProj J N x)})
    {βL₂ : (Fin (n + 1) → ZMod (J * N)) → C₂} {βL₁ : (Fin (n + 1) → ZMod N) → C₁}
    (hbijL : ∀ x, Set.BijOn (siteProj J N) {x' | βL₂ x' = βL₂ x}
      {y | βL₁ y = βL₁ (siteProj J N x)}) (Γ : Matrix s s ℂ)
    {φ₂ ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → Circle}
    {φ₁ ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (c : B₂ → Circle) (cL : C₂ → Circle)
    (hφ : ∀ v, φ₂ v = fermionSignCircle v.1 * φ₁ (siteProj J N v.1, v.2) * c (β₂ v.1))
    (hψ : ∀ v, ψ₂ v = fermionSignCircle v.1 * ψ₁ (siteProj J N v.1, v.2) * cL (βL₂ v.1))
    (k : Bool × Bool → ℂ) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (blockedChamberDirac γ w ρ p₂ M u₂ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₂ v.1) φ₂)
        (blockMean (fun v ↦ βL₂ v.1) ψ₂) k)
      (blockedChamberDirac γ w ρ p₁ M u₁ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
        (blockMean (fun v ↦ βL₁ v.1) ψ₁) k) := by
  have hw : (fun a : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
      ((fermionSignCircle a.1.1 : Circle) : ℂ)) = fun a ↦ fermionSign J N a.1.1 :=
    funext fun a ↦ coe_fermionSignCircle a.1.1
  have hpr : (fun a : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
      ((siteProj J N a.1.1, a.1.2), a.2)) = chamberProj J N := rfl
  have hP₁ := isWeightedImage_blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    (β₂ := fun v ↦ β₂ v.1) (β₁ := fun u ↦ β₁ u.1) (bijOn_chamberBlock hbij)
    (σ := fun v ↦ fermionSignCircle (J := J) (N := N) v.1)
    (fun v ↦ fermionSignCircle_mul_self (J := J) (N := N) v.1) c hφ
  have hPL := isWeightedImage_blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    (β₂ := fun v ↦ βL₂ v.1) (β₁ := fun u ↦ βL₁ u.1) (bijOn_chamberBlock hbijL)
    (σ := fun v ↦ fermionSignCircle (J := J) (N := N) v.1)
    (fun v ↦ fermionSignCircle_mul_self (J := J) (N := N) v.1) cL hψ
  have hS := isWeightedImage_one_kronecker (s := s)
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
    (fun v ↦ fermionSign J N v.1) Γ
  beta_reduce at hP₁ hPL hS
  rw [hpr, hw] at hP₁ hPL
  rw [hpr] at hS
  exact (isWeightedImage_chamberDirac p₂ p₁ hp γ w ρ M u₂ u₁ hu).add
    (IsWeightedImage.sum _ fun a _ ↦ (hS.penaltyPiece hP₁ hPL a).smul (k a))

/-- **[CV1, eq:rgcov-exact-fermion-intertwining] for the blocked chamber operator**: on an odd
cover, the signed image kernel of the covering blocked operator is the projected one. -/
theorem fermionProjection_blockedChamberDirac (hJ : Odd J)
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    {B₂ B₁ C₂ C₁ : Type*} [DecidableEq B₂] [DecidableEq B₁] [DecidableEq C₂] [DecidableEq C₁]
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hbij : ∀ x, Set.BijOn (siteProj J N) {x' | β₂ x' = β₂ x} {y | β₁ y = β₁ (siteProj J N x)})
    {βL₂ : (Fin (n + 1) → ZMod (J * N)) → C₂} {βL₁ : (Fin (n + 1) → ZMod N) → C₁}
    (hbijL : ∀ x, Set.BijOn (siteProj J N) {x' | βL₂ x' = βL₂ x}
      {y | βL₁ y = βL₁ (siteProj J N x)}) (Γ : Matrix s s ℂ)
    {φ₂ ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → Circle}
    {φ₁ ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (c : B₂ → Circle) (cL : C₂ → Circle)
    (hφ : ∀ v, φ₂ v = fermionSignCircle v.1 * φ₁ (siteProj J N v.1, v.2) * c (β₂ v.1))
    (hψ : ∀ v, ψ₂ v = fermionSignCircle v.1 * ψ₁ (siteProj J N v.1, v.2) * cL (βL₂ v.1))
    (k : Bool × Bool → ℂ) :
    fermionProjection J N (blockedChamberDirac γ w ρ p₂ M u₂ (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₂ v.1) φ₂) (blockMean (fun v ↦ βL₂ v.1) ψ₂) k) =
      blockedChamberDirac γ w ρ p₁ M u₁ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
        (blockMean (fun v ↦ βL₁ v.1) ψ₁) k :=
  (isWeightedImage_blockedChamberDirac p₂ p₁ hp γ w ρ M u₂ u₁ hu hbij hbijL Γ c cL hφ hψ
    k).periodize_eq (chamberLift J N) (chamberProj_chamberLift J N)
      fun a ↦ fermionSign_minimalLift hJ a.1.1

/-- **The blocked resolvents intertwine** ([CV1, L1052–1056]): if the covering blocked operator is
invertible, so is the projected one, and the signed image kernel of the covering inverse is the
projected inverse. -/
theorem fermionProjection_inv_blockedChamberDirac (hJ : Odd J)
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    {B₂ B₁ C₂ C₁ : Type*} [DecidableEq B₂] [DecidableEq B₁] [DecidableEq C₂] [DecidableEq C₁]
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hbij : ∀ x, Set.BijOn (siteProj J N) {x' | β₂ x' = β₂ x} {y | β₁ y = β₁ (siteProj J N x)})
    {βL₂ : (Fin (n + 1) → ZMod (J * N)) → C₂} {βL₁ : (Fin (n + 1) → ZMod N) → C₁}
    (hbijL : ∀ x, Set.BijOn (siteProj J N) {x' | βL₂ x' = βL₂ x}
      {y | βL₁ y = βL₁ (siteProj J N x)}) (Γ : Matrix s s ℂ)
    {φ₂ ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → Circle}
    {φ₁ ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle}
    (c : B₂ → Circle) (cL : C₂ → Circle)
    (hφ : ∀ v, φ₂ v = fermionSignCircle v.1 * φ₁ (siteProj J N v.1, v.2) * c (β₂ v.1))
    (hψ : ∀ v, ψ₂ v = fermionSignCircle v.1 * ψ₁ (siteProj J N v.1, v.2) * cL (βL₂ v.1))
    (k : Bool × Bool → ℂ)
    (hF : IsUnit (blockedChamberDirac γ w ρ p₂ M u₂ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₂ v.1) φ₂)
      (blockMean (fun v ↦ βL₂ v.1) ψ₂) k)) :
    IsUnit (blockedChamberDirac γ w ρ p₁ M u₁ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
        (blockMean (fun v ↦ βL₁ v.1) ψ₁) k) ∧
      fermionProjection J N (blockedChamberDirac γ w ρ p₂ M u₂ (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₂ v.1) φ₂) (blockMean (fun v ↦ βL₂ v.1) ψ₂) k)⁻¹ =
        (blockedChamberDirac γ w ρ p₁ M u₁ (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁)
          (blockMean (fun v ↦ βL₁ v.1) ψ₁) k)⁻¹ := by
  have h := isWeightedImage_blockedChamberDirac p₂ p₁ hp γ w ρ M u₂ u₁ hu hbij hbijL Γ c cL hφ hψ k
  have hπ : Function.Surjective (chamberProj (s := s) (ι := Fin (n + 1)) J N) :=
    fun a ↦ ⟨chamberLift J N a, chamberProj_chamberLift J N a⟩
  have hw : ∀ a : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s,
      fermionSign J N a.1.1 ≠ 0 := fun a h0 ↦ by
    have h1 := fermionSign_mul_self (J := J) (N := N) a.1.1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨h.isUnit hπ hw hF, (h.inv hπ hw hF).periodize_eq (chamberLift J N)
    (chamberProj_chamberLift J N) fun a ↦ fermionSign_minimalLift hJ a.1.1⟩

/-! ### The blocks of the torus -/

section TorusBlocks

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem val_siteProj (x : ι → ZMod (J * N)) (i : ι) : (siteProj J N x i).val = (x i).val % N := by
  simp only [siteProj, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

omit [Fintype ι] in
/-- **The blocks of side `ℓ ∣ N` project bijectively** (`N = ℓ M`): the projection of the cover
`(ℤ/JN)^ι → (ℤ/N)^ι` maps each block `⌊x / ℓ⌋ = b` of the cover onto the block `⌊y / ℓ⌋ = b mod M`
of the base: the hypothesis `hbij` of `isWeightedImage_blockedChamberDirac` for the torus blocks. -/
theorem bijOn_siteProj_blockIndex {ℓ M : ℕ} (hN : N = ℓ * M) (x : ι → ZMod (J * N)) :
    Set.BijOn (siteProj J N) {x' | (fun i ↦ (x' i).val / ℓ) = fun i ↦ (x i).val / ℓ}
      {y | (fun i ↦ (y i).val / ℓ) = fun i ↦ (siteProj J N x i).val / ℓ} := by
  subst hN
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (ℓ * M)))
  have hmod : ∀ v : ℕ, v % (ℓ * M) / ℓ = v / ℓ % M := fun v ↦ Nat.mod_mul_right_div_self v ℓ M
  refine ⟨fun x' hx' ↦ ?_, fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩
  · funext i
    have h : (x' i).val / ℓ = (x i).val / ℓ := congrFun hx' i
    simp only [val_siteProj, hmod, h]
  · funext i
    have ha' : (a i).val / ℓ = (x i).val / ℓ := congrFun ha i
    have hb' : (b i).val / ℓ = (x i).val / ℓ := congrFun hb i
    have hv : (a i).val % (ℓ * M) = (b i).val % (ℓ * M) := by
      have := congrArg ZMod.val (congrFun hab i)
      rwa [val_siteProj, val_siteProj] at this
    have e₁ : (a i).val % ℓ = (b i).val % ℓ := by
      rw [← Nat.mod_mod_of_dvd (a i).val (Dvd.intro M rfl),
        ← Nat.mod_mod_of_dvd (b i).val (Dvd.intro M rfl), hv]
    apply ZMod.val_injective
    rw [← Nat.div_add_mod (a i).val ℓ, ← Nat.div_add_mod (b i).val ℓ, ha', hb', e₁]
  · have hlt : ∀ i, (x i).val / (ℓ * M) * (ℓ * M) + (y i).val < J * (ℓ * M) := fun i ↦ by
      have h1 : (x i).val / (ℓ * M) < J :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (x i)) (Nat.mul_comm _ _))
      have h2 := ZMod.val_lt (y i)
      nlinarith
    refine ⟨fun i ↦ (((x i).val / (ℓ * M) * (ℓ * M) + (y i).val : ℕ) : ZMod (J * (ℓ * M))),
      funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hy' : (y i).val / ℓ = (x i).val / ℓ % M := by
        rw [← hmod, ← val_siteProj]
        exact congrFun hy i
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i)]
      rw [show (x i).val / (ℓ * M) * (ℓ * M) + (y i).val =
          (y i).val + ℓ * ((x i).val / (ℓ * M) * M) by ring, Nat.add_mul_div_left _ _ hℓ, hy',
        ← Nat.div_div_eq_div_mul]
      exact Nat.mod_add_div' _ _
    · apply ZMod.val_injective
      rw [val_siteProj, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i), Nat.add_mod,
        Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (ZMod.val_lt (y i))]

omit [NeZero J] [NeZero N] in
/-- **The antiperiodic sign is constant on the blocks of side `ℓ ∣ N`**: it is
`e^{i π ∑ ⌊⌊x / ℓ⌋ / M⌋}`, a function of the block index. -/
theorem fermionSignCircle_eq_blockIndex {ℓ M : ℕ} (hN : N = ℓ * M) (x : ι → ZMod (J * N)) :
    fermionSignCircle x = Circle.exp (Real.pi * (∑ μ, (x μ).val / ℓ / M : ℕ)) := by
  rw [fermionSignCircle]
  congr 3
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Nat.div_div_eq_div_mul, ← hN]

omit [NeZero J] [NeZero N] in
/-- **The plain pullback of the phases satisfies the phase relation** on the blocks of side
`ℓ ∣ N`: `φ₁ ∘ p = σ (φ₁ ∘ p) (c ∘ β₂)` with `c` the block value of `σ`
(`fermionSignCircle_eq_blockIndex`). -/
theorem eq_fermionSignCircle_mul_mul_blockSign {ℓ m : ℕ} (hN : N = ℓ * m)
    (φ₁ : (ι → ZMod N) × SignedPerm ι → Circle) (v : (ι → ZMod (J * N)) × SignedPerm ι) :
    φ₁ (siteProj J N v.1, v.2) = fermionSignCircle v.1 * φ₁ (siteProj J N v.1, v.2) *
      Circle.exp (Real.pi * (∑ μ, (v.1 μ).val / ℓ / m : ℕ)) := by
  rw [← fermionSignCircle_eq_blockIndex hN, mul_comm (fermionSignCircle v.1), mul_assoc,
    fermionSignCircle_mul_self, mul_one]

end TorusBlocks

/-- **[CV1, eq:rgcov-exact-fermion-intertwining] for the blocked chamber operator on the torus
blocks** (S16.b): on an odd cover `(ℤ/JN)^{n+1} → (ℤ/N)^{n+1}` with unit blocks of side `ℓ ∣ N` and
coarse blocks of side `ℓ_L ∣ N` (`⌊x / ℓ⌋`, `⌊x / ℓ_L⌋`), the antiperiodic signs matching the link
fields and the phases pulled back, the signed image kernel of the covering blocked operator is the
projected blocked operator. -/
theorem fermionProjection_blockedChamberDirac_torus (hJ : Odd J)
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    {ℓ m ℓL mL : ℕ} (hN : N = ℓ * m) (hNL : N = ℓL * mL) (Γ : Matrix s s ℂ)
    (φ₁ ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (k : Bool × Bool → ℂ) :
    fermionProjection J N (blockedChamberDirac γ w ρ p₂ M u₂ (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ fun i ↦ (v.1 i).val / ℓ) fun v ↦ φ₁ (siteProj J N v.1, v.2))
        (blockMean (fun v ↦ fun i ↦ (v.1 i).val / ℓL) fun v ↦ ψ₁ (siteProj J N v.1, v.2)) k) =
      blockedChamberDirac γ w ρ p₁ M u₁ (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ fun i ↦ (v.1 i).val / ℓ) φ₁)
        (blockMean (fun v ↦ fun i ↦ (v.1 i).val / ℓL) ψ₁) k :=
  fermionProjection_blockedChamberDirac hJ p₂ p₁ hp γ w ρ M u₂ u₁ hu
    (β₂ := fun x i ↦ (x i).val / ℓ) (β₁ := fun y i ↦ (y i).val / ℓ)
    (bijOn_siteProj_blockIndex hN) (βL₂ := fun x i ↦ (x i).val / ℓL)
    (βL₁ := fun y i ↦ (y i).val / ℓL) (bijOn_siteProj_blockIndex hNL) Γ
    (fun b ↦ Circle.exp (Real.pi * (∑ μ, b μ / m : ℕ)))
    (fun b ↦ Circle.exp (Real.pi * (∑ μ, b μ / mL : ℕ)))
    (eq_fermionSignCircle_mul_mul_blockSign hN φ₁) (eq_fermionSignCircle_mul_mul_blockSign hNL ψ₁)
    k

end OddCover

end AbelianGauge
