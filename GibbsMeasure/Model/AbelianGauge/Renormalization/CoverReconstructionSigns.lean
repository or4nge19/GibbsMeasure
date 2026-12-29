/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverReconstructionTorus
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLift

/-!
# The reconstruction rows of two tori along the common lift, with the antiperiodic signs

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195 and l.13206–13210 at `k ≥ 1`
("First compare a connection pair with its global pullback ... Their membership indicators agree
by common-lift separation"): the rows `T_Y^{(1)}`, `T_Y^{(2)}` of `sub_{Y,B}` and their barred
forms `C⁻¹ T_Y(-A) C` on two tori correspond under the signs `copySign` of the signed generator
map: `σ(x) T_{Y₁}(pr b̃, pr x̃) = σ_u(b̃) T_{Y₂}(pr b̃, pr x̃)`, when the two connections agree on
the relevant links after the real gauges `Λ_i` whose phases are the antiperiodic signs at `x̃` and
at the centre of the block of `b̃` (at the seam potentials, `circleExp_mul_seamPotential`). The rows
at the gauged connections agree (`reconstructionInC_torusCast_eq`); the gauge moves them by the
phases (`reconstructionInC_expLinkC_sub_gradient`); the signs square to one.

* `ZMod.torusCast_blockCenter_torusLift_torusCast`, `latticeCoarse_blockCenter`,
  `latticeFermionSign_blockCenter`: the centre of the block of side `ℓ` of a unit label.
* `mul_eq_mul_of_gauge_entries`: the sign algebra of the two gauges.
* `copySign_mul_reconstructionInC_eq`, `copySign_mul_reconstructionOutC_eq`,
  `copySign_mul_barRow_reconstructionInC_eq`, `copySign_mul_barRow_reconstructionOutC_eq`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian EuclideanSpace
  AbelianGauge AbelianGauge.OddCover AbelianGauge.Extraction

/-- **The centre of a block of the lift of a reduced unit label** is the reduction of the centre
of the block of the label: `pr (ℓ ⌊lift (pr b)⌋ + ⌊ℓ/2⌋) = pr (ℓ b + ⌊ℓ/2⌋)` on `(ℤ/ℓN)³`. -/
theorem ZMod.torusCast_blockCenter_torusLift_torusCast {ι : Type*} (ℓ N : ℕ) [NeZero N]
    (b : ι → ℤ) :
    ZMod.torusCast (ℓ * N) (blockCenter ℓ (ZMod.torusLift (ZMod.torusCast N b))) =
      ZMod.torusCast (ℓ * N) (blockCenter ℓ b) := by
  conv_rhs => rw [ZMod.eq_torusLift_torusCast_add_smul N b]
  funext μ
  have h0 : ((ℓ : ZMod (ℓ * N)) * (N : ZMod (ℓ * N))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  simp only [ZMod.torusCast_apply, blockCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(((b μ / N : ℤ) : ZMod (ℓ * N)))) * h0

namespace AbelianGauge.OddCover

/-- The block of side `ℓ > 0` of the centre of the block `b` is `b`. -/
theorem latticeCoarse_blockCenter {ι : Type*} {ℓ : ℕ} (hℓ : 0 < ℓ) (b : ι → ℤ) :
    latticeCoarse ℓ (blockCenter ℓ b) = b := by
  funext μ
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  simp only [latticeCoarse, blockCenter]
  rw [show (ℓ : ℤ) * b μ + ((ℓ / 2 : ℕ) : ℤ) = ((ℓ / 2 : ℕ) : ℤ) + ℓ * b μ by ring,
    Int.add_mul_ediv_left _ _ hℓ'.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _), zero_add]
  exact_mod_cast Nat.div_lt_self hℓ (by norm_num)

/-- **The antiperiodic sign at the centre of a block** is the sign of the block on the unit torus
(`latticeFermionSign_mul_eq_latticeCoarse`). -/
theorem latticeFermionSign_blockCenter {ι : Type*} [Fintype ι] {ℓ : ℕ} (hℓ : 0 < ℓ) (N : ℕ)
    (b : ι → ℤ) : latticeFermionSign (ℓ * N) (blockCenter ℓ b) = latticeFermionSign N b := by
  rw [latticeFermionSign_mul_eq_latticeCoarse, latticeCoarse_blockCenter hℓ]

/-- **The sign algebra of the two gauges**: if `F_i = u_i T_i v_i`, `F₁ = F₂` and
`u₁² = v₂² = 1`, then `v₁ v₂ T₁ = u₁ u₂ T₂`. -/
theorem mul_eq_mul_of_gauge_entries {F₁ F₂ T₁ T₂ u₁ u₂ v₁ v₂ : ℂ} (h₁ : F₁ = u₁ * T₁ * v₁)
    (h₂ : F₂ = u₂ * T₂ * v₂) (hF : F₁ = F₂) (hu₁ : u₁ * u₁ = 1) (hv₂ : v₂ * v₂ = 1) :
    v₁ * v₂ * T₁ = u₁ * u₂ * T₂ := by
  linear_combination (u₁ * v₂) * (h₁.symm.trans (hF.trans h₂)) - v₁ * v₂ * T₁ * hu₁ +
    u₁ * u₂ * T₂ * hv₂

/-- The inverse of an antiperiodic sign is the sign. -/
theorem latticeFermionSign_inv {ι : Type*} [Fintype ι] (N : ℕ) (x : ι → ℤ) :
    (latticeFermionSign N x)⁻¹ = latticeFermionSign N x :=
  inv_eq_of_mul_eq_one_right (latticeFermionSign_mul_self N x)

end AbelianGauge.OddCover

namespace AffineSignedPerm

variable {L k N₁ N₂ : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂]
  {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (Y₁ : Set (Fin 3 → ZMod (L ^ k * N₁))) (Y₂ : Set (Fin 3 → ZMod (L ^ k * N₂)))
  [DecidablePred (· ∈ Y₁)] [DecidablePred (· ∈ Y₂)] (η b μ h q : ℝ)

omit [NeZero L] in
/-- The gauge phase of a unit label `pr b̃` (the centre of its block) is its sign. -/
theorem circleExp_blockCenter_torusLift_eq {N : ℕ} [NeZero N] {q : ℝ}
    {Λ : (Fin 3 → ZMod (L ^ k * N)) → ℝ} {bt : Fin 3 → ℤ}
    (hΛ : (Circle.exp (q * Λ (ZMod.torusCast (L ^ k * N) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N bt) :
    (Circle.exp (q * Λ (ZMod.torusCast (L ^ k * N) (blockCenter (L ^ k)
      (ZMod.torusLift (ZMod.torusCast N bt))))) : ℂ) = latticeFermionSign N bt := by
  rw [ZMod.torusCast_blockCenter_torusLift_torusCast]
  exact hΛ

/-- PREMISES, said first: the gauged connections `A_i - ∇Λ_i` agree on the links based in `R`;
the geometric premises of `reconstructionInC_torusCast_eq`; `b̃ ∈ B_u`, `x̃ ∈ B` with the
reductions injective on `B_u` (unit torus `N₁`) and on `B` (site torus `L^k N₁`); the gauge
phases `e^{iqΛ_i}` are the antiperiodic signs at `x̃` and at the centre of the block of `b̃`.
**The first rows of `sub_{Y,B}` of two tori correspond under the signs of the copy** (QED3.tex
31a47c5 l.13195, l.13206–13210 at `k ≥ 1`):
`σ(pr x̃) T_{Y₁}^{(1)}(pr b̃, (pr x̃, g)) = σ_u(pr b̃) T_{Y₂}^{(1)}(pr b̃, (pr x̃, g))`,
`σ`, `σ_u` the signs `copySign` of the copies of `B`, `B_u`. -/
theorem copySign_mul_reconstructionInC_eq (hL : Odd L) (hN : N₁ ∣ N₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    {Λ₁ : (Fin 3 → ZMod (L ^ k * N₁)) → ℝ} {Λ₂ : (Fin 3 → ZMod (L ^ k * N₂)) → ℝ}
    {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
        ⟨ZMod.torusCast (L ^ k * N₁) z, μ⟩ =
      (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ)) ⟨ZMod.torusCast (L ^ k * N₂) z, μ⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ))) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB' : x ∈ B)
    (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hx₃B : latticeCoarse (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hx₃R : ∀ z, blockIndex (L ^ k) z =
      blockIndex (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) → z ∈ R)
    (hlR : ∀ μ, x + g • translationPart (wallReflection (Fin.last 3)) - Pi.single μ 1 ∈ R)
    (hY : ZMod.torusCast (L ^ k * N₁) x ∈ Y₁ ↔ ZMod.torusCast (L ^ k * N₂) x ∈ Y₂)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (hΛx₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₁) x)
    (hΛx₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₂) x)
    (hΛb₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₁ bt)
    (hΛb₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₂ bt) (α β' : s) :
    copySign (L ^ k * N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) x) *
        reconstructionInC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁) Y₁ η b μ
          (expLinkC q fun y ↦ A₁ (LatticeLink.equivCubicalCell.symm y))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A₁ (LatticeLink.equivCubicalCell.symm y))
          (ZMod.torusCast N₁ bt, α) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      copySign N₁ N₂ Bu (latticeProj N₂ bt) *
        reconstructionInC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂) Y₂ η b μ
          (expLinkC q fun y ↦ A₂ (LatticeLink.equivCubicalCell.symm y))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A₂ (LatticeLink.equivCubicalCell.symm y))
          (ZMod.torusCast N₂ bt, α) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have F₁ := congrFun (congrFun (reconstructionInC_expLinkC_sub_gradient γ w ρ k Y₁ η b μ q A₁ Λ₁)
    (ZMod.torusCast N₁ bt, α)) ((ZMod.torusCast (L ^ k * N₁) x, g), β')
  have F₂ := congrFun (congrFun (reconstructionInC_expLinkC_sub_gradient γ w ρ k Y₂ η b μ q A₂ Λ₂)
    (ZMod.torusCast N₂ bt, α)) ((ZMod.torusCast (L ^ k * N₂) x, g), β')
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Circle.exp_neg, Circle.coe_inv,
    circleExp_blockCenter_torusLift_eq hΛb₁, circleExp_blockCenter_torusLift_eq hΛb₂, hΛx₁,
    hΛx₂, latticeFermionSign_inv] at F₁ F₂
  have E := reconstructionInC_torusCast_eq γ w ρ Y₁ Y₂ η b μ q hL hN
    (C₁ := fun y ↦ (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
    (C₂ := fun y ↦ (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
    (fun z hz μ ↦ by simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hC z hz μ)
    hBu g hbt hxB hx₃B hxR hx₃R hlR hY hY₃ α β'
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBu₂ := injOn_latticeProj_of_dvd hN hBu
  rw [copySign_latticeProj hB₂ hxB', copySign_latticeProj hBu₂ hbt]
  exact mul_eq_mul_of_gauge_entries F₁ F₂ E (latticeFermionSign_mul_self _ _)
    (latticeFermionSign_mul_self _ _)

/-- PREMISES, said first: as in `copySign_mul_reconstructionInC_eq`, for the site `x̃` and its
block. **The second rows of `sub_{Y,B}` of two tori correspond under the signs of the copy**
(QED3.tex 31a47c5 l.13195, l.13206–13210 at `k ≥ 1`). -/
theorem copySign_mul_reconstructionOutC_eq (hL : Odd L) (hN : N₁ ∣ N₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    {Λ₁ : (Fin 3 → ZMod (L ^ k * N₁)) → ℝ} {Λ₂ : (Fin 3 → ZMod (L ^ k * N₂)) → ℝ}
    {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
        ⟨ZMod.torusCast (L ^ k * N₁) z, μ⟩ =
      (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ)) ⟨ZMod.torusCast (L ^ k * N₂) z, μ⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ))) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB' : x ∈ B)
    (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (hΛx₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₁) x)
    (hΛx₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₂) x)
    (hΛb₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₁ bt)
    (hΛb₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₂ bt) (α β' : s) :
    copySign (L ^ k * N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) x) *
        reconstructionOutC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁) Y₁ η b h
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A₁ (LatticeLink.equivCubicalCell.symm y))
          (ZMod.torusCast N₁ bt, α) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      copySign N₁ N₂ Bu (latticeProj N₂ bt) *
        reconstructionOutC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂) Y₂ η b h
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q fun y ↦
            A₂ (LatticeLink.equivCubicalCell.symm y))
          (ZMod.torusCast N₂ bt, α) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have F₁ := congrFun (congrFun (reconstructionOutC_expLinkC_sub_gradient γ w ρ k Y₁ η b h q A₁ Λ₁)
    (ZMod.torusCast N₁ bt, α)) ((ZMod.torusCast (L ^ k * N₁) x, g), β')
  have F₂ := congrFun (congrFun (reconstructionOutC_expLinkC_sub_gradient γ w ρ k Y₂ η b h q A₂ Λ₂)
    (ZMod.torusCast N₂ bt, α)) ((ZMod.torusCast (L ^ k * N₂) x, g), β')
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Circle.exp_neg, Circle.coe_inv,
    circleExp_blockCenter_torusLift_eq hΛb₁, circleExp_blockCenter_torusLift_eq hΛb₂, hΛx₁,
    hΛx₂, latticeFermionSign_inv] at F₁ F₂
  have E := reconstructionOutC_torusCast_eq γ w ρ Y₁ Y₂ η b h q hL hN
    (C₁ := (fun y ↦ (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y)))
    (C₂ := (fun y ↦ (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y)))
    (fun z hz μ ↦ by simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]; exact hC z hz μ)
    hBu g hbt hxB hxR hY₃ α β'
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBu₂ := injOn_latticeProj_of_dvd hN hBu
  rw [copySign_latticeProj hB₂ hxB', copySign_latticeProj hBu₂ hbt]
  exact mul_eq_mul_of_gauge_entries F₁ F₂ E (latticeFermionSign_mul_self _ _)
    (latticeFermionSign_mul_self _ _)

/-- PREMISES, said first: as in `copySign_mul_reconstructionInC_eq`.
**The barred first rows `C⁻¹ T_Y(-A) C` of two tori correspond under the signs of the copy**
(QED3.tex 31a47c5 l.13195, l.13206–13210 at `k ≥ 1`; the reversed connections and the inverse
gauge phases, which are the same signs). -/
theorem copySign_mul_barRow_reconstructionInC_eq (C C' : Matrix s s ℂ) (hL : Odd L) (hN : N₁ ∣ N₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    {Λ₁ : (Fin 3 → ZMod (L ^ k * N₁)) → ℝ} {Λ₂ : (Fin 3 → ZMod (L ^ k * N₂)) → ℝ}
    {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
        ⟨ZMod.torusCast (L ^ k * N₁) z, μ⟩ =
      (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ)) ⟨ZMod.torusCast (L ^ k * N₂) z, μ⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ))) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB' : x ∈ B)
    (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hx₃B : latticeCoarse (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hx₃R : ∀ z, blockIndex (L ^ k) z =
      blockIndex (L ^ k) (x + g • translationPart (wallReflection (Fin.last 3))) → z ∈ R)
    (hlR : ∀ μ, x + g • translationPart (wallReflection (Fin.last 3)) - Pi.single μ 1 ∈ R)
    (hY : ZMod.torusCast (L ^ k * N₁) x ∈ Y₁ ↔ ZMod.torusCast (L ^ k * N₂) x ∈ Y₂)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (hΛx₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₁) x)
    (hΛx₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₂) x)
    (hΛb₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₁ bt)
    (hΛb₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₂ bt) (σ β' : s) :
    copySign (L ^ k * N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) x) *
        barRow C C' (reconstructionInC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁)
          Y₁ η b μ (expLinkC q (-fun y ↦ A₁ (LatticeLink.equivCubicalCell.symm y)))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A₁ (LatticeLink.equivCubicalCell.symm y))))
          (ZMod.torusCast N₁ bt, σ) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      copySign N₁ N₂ Bu (latticeProj N₂ bt) *
        barRow C C' (reconstructionInC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂)
          Y₂ η b μ (expLinkC q (-fun y ↦ A₂ (LatticeLink.equivCubicalCell.symm y)))
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A₂ (LatticeLink.equivCubicalCell.symm y))))
          (ZMod.torusCast N₂ bt, σ) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have F₁ := congrFun (congrFun
    (barRow_reconstructionInC_expLinkC_neg_sub_gradient γ w ρ k Y₁ η b μ q A₁ Λ₁ C C')
    (ZMod.torusCast N₁ bt, σ)) ((ZMod.torusCast (L ^ k * N₁) x, g), β')
  have F₂ := congrFun (congrFun
    (barRow_reconstructionInC_expLinkC_neg_sub_gradient γ w ρ k Y₂ η b μ q A₂ Λ₂ C C')
    (ZMod.torusCast N₂ bt, σ)) ((ZMod.torusCast (L ^ k * N₂) x, g), β')
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Circle.exp_neg, Circle.coe_inv,
    circleExp_blockCenter_torusLift_eq hΛb₁, circleExp_blockCenter_torusLift_eq hΛb₂, hΛx₁,
    hΛx₂, latticeFermionSign_inv] at F₁ F₂
  have hC' : ∀ z ∈ R, ∀ μ, (-fun y ↦ (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
      (linkEquiv (ZMod.torusCast (L ^ k * N₁) z, μ)) =
      (-fun y ↦ (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
      (linkEquiv (ZMod.torusCast (L ^ k * N₂) z, μ)) := fun z hz μ ↦ by
    simp only [Pi.neg_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
    rw [hC z hz μ]
  have E := barRow_apply_eq_of_apply_eq C C' (fun σ' β'' ↦
    reconstructionInC_torusCast_eq γ w ρ Y₁ Y₂ η b μ q hL hN hC' hBu g hbt hxB hx₃B hxR hx₃R
      hlR hY hY₃ σ' β'') σ β'
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBu₂ := injOn_latticeProj_of_dvd hN hBu
  rw [copySign_latticeProj hB₂ hxB', copySign_latticeProj hBu₂ hbt]
  exact mul_eq_mul_of_gauge_entries F₁ F₂ E (latticeFermionSign_mul_self _ _)
    (latticeFermionSign_mul_self _ _)

/-- PREMISES, said first: as in `copySign_mul_reconstructionOutC_eq`.
**The barred second rows `C⁻¹ T_Y(-A) C` of two tori correspond under the signs of the copy**
(QED3.tex 31a47c5 l.13195, l.13206–13210 at `k ≥ 1`; the reversed connections and the inverse
gauge phases, which are the same signs). -/
theorem copySign_mul_barRow_reconstructionOutC_eq (C C' : Matrix s s ℂ) (hL : Odd L) (hN : N₁ ∣ N₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    {Λ₁ : (Fin 3 → ZMod (L ^ k * N₁)) → ℝ} {Λ₂ : (Fin 3 → ZMod (L ^ k * N₂)) → ℝ}
    {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ μ, (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
        ⟨ZMod.torusCast (L ^ k * N₁) z, μ⟩ =
      (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ)) ⟨ZMod.torusCast (L ^ k * N₂) z, μ⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ))) {bt x : Fin 3 → ℤ}
    (g : SignedPerm (Fin 3)) (hbt : bt ∈ Bu) (hxB' : x ∈ B)
    (hxB : latticeCoarse (L ^ k) x ∈ Bu)
    (hxR : ∀ z, blockIndex (L ^ k) z = blockIndex (L ^ k) x → z ∈ R)
    (hY₃ : ZMod.torusCast (L ^ k * N₁)
        (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₁ ↔
      ZMod.torusCast (L ^ k * N₂) (x + g • translationPart (wallReflection (Fin.last 3))) ∈ Y₂)
    (hΛx₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₁) x)
    (hΛx₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) x)) : ℂ) =
      latticeFermionSign (L ^ k * N₂) x)
    (hΛb₁ : (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₁ bt)
    (hΛb₂ : (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) (blockCenter (L ^ k) bt))) : ℂ) =
      latticeFermionSign N₂ bt) (σ β' : s) :
    copySign (L ^ k * N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) x) *
        barRow C C' (reconstructionOutC (ZMod.torusCast (L ^ k * N₁)) γ w ρ (torusCoarse (L ^ k) N₁)
          Y₁ η b h 
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A₁ (LatticeLink.equivCubicalCell.symm y))))
          (ZMod.torusCast N₁ bt, σ) ((ZMod.torusCast (L ^ k * N₁) x, g), β') =
      copySign N₁ N₂ Bu (latticeProj N₂ bt) *
        barRow C C' (reconstructionOutC (ZMod.torusCast (L ^ k * N₂)) γ w ρ (torusCoarse (L ^ k) N₂)
          Y₂ η b h 
          (nestedPhase (L := L) (k := k) (ZMod.torusCast _) q (-fun y ↦
            A₂ (LatticeLink.equivCubicalCell.symm y))))
          (ZMod.torusCast N₂ bt, σ) ((ZMod.torusCast (L ^ k * N₂) x, g), β') := by
  have F₁ := congrFun (congrFun
    (barRow_reconstructionOutC_expLinkC_neg_sub_gradient γ w ρ k Y₁ η b h q A₁ Λ₁ C C')
    (ZMod.torusCast N₁ bt, σ)) ((ZMod.torusCast (L ^ k * N₁) x, g), β')
  have F₂ := congrFun (congrFun
    (barRow_reconstructionOutC_expLinkC_neg_sub_gradient γ w ρ k Y₂ η b h q A₂ Λ₂ C C')
    (ZMod.torusCast N₂ bt, σ)) ((ZMod.torusCast (L ^ k * N₂) x, g), β')
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Circle.exp_neg, Circle.coe_inv,
    circleExp_blockCenter_torusLift_eq hΛb₁, circleExp_blockCenter_torusLift_eq hΛb₂, hΛx₁,
    hΛx₂, latticeFermionSign_inv] at F₁ F₂
  have hC' : ∀ z ∈ R, ∀ μ, (-fun y ↦ (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
      (linkEquiv (ZMod.torusCast (L ^ k * N₁) z, μ)) =
      (-fun y ↦ (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ))
      (LatticeLink.equivCubicalCell.symm y))
      (linkEquiv (ZMod.torusCast (L ^ k * N₂) z, μ)) := fun z hz μ ↦ by
    simp only [Pi.neg_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
    rw [hC z hz μ]
  have E := barRow_apply_eq_of_apply_eq C C' (fun σ' β'' ↦
    reconstructionOutC_torusCast_eq γ w ρ Y₁ Y₂ η b h q hL hN hC' hBu g hbt hxB hxR hY₃ σ' β'') σ β'
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBu₂ := injOn_latticeProj_of_dvd hN hBu
  rw [copySign_latticeProj hB₂ hxB', copySign_latticeProj hBu₂ hbt]
  exact mul_eq_mul_of_gauge_entries F₁ F₂ E (latticeFermionSign_mul_self _ _)
    (latticeFermionSign_mul_self _ _)

end AffineSignedPerm
