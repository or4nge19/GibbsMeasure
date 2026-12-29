/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorZeroMode

/-!
# Gauges of the photon tower and its link field at a constant field

Two properties of the objects of the photon tower (QED3_supplement.tex l.4439–4451):

* `AbelianGauge.coarseOperatorC_towerSeamLinkField_sub_gradient`: a real gauge `ω` of the fine
  sites, with the compensating change `e^{-iqω}` of the site phases, leaves the coarse operator
  of the tower; a factor `κ` constant on the blocks conjugates it by `diag(κ)`;
* `AbelianGauge.towerSeamLinkField_zero`,
  `AbelianGauge.exists_linkPhaseC_towerField_dirConst_zero_add_eq`,
  `AbelianGauge.exists_towerSeamLinkField_dirConst_zero_eq`: without block steps the fine link
  field is that of the terminal field; at zero fluctuation and a constant terminal field `c`
  the link field of the fine field of the tower plus any complex shift is that of `L^{-k} c`
  plus the shift, up to a real gauge of the fine sites (the terminal field is in the tower's
  normalisation); the shift by the seam field is the fine link field of the tower.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4451) and its proof, Step 13 (l.4651–4660).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

/-! ### Gauges -/

section Gauge

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Gauge covariance of the coarse operator at the data of the tower** (QED3_supplement.tex
l.4444–4447, l.4493–4500): for balanced weights, a real function `ω` of the fine sites and
units `κ` on the coarse sites, the chamber coarse operator at the gauged fine link field
`e^{i q (A_0 + A_χ - ∇ω)}` with the site phases of the tower multiplied by `e^{-i q ω}` and
divided by `κ` at the block is `diag(κ)⁻¹ 𝒟(ζ) diag(κ)`: a gauge of the fine sites with its
compensating phases leaves the coarse operator of the tower, and a factor on the blocks
conjugates it. -/
theorem coarseOperatorC_towerSeamLinkField_sub_gradient
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (ω : (Fin 3 → ZMod (towerSize L N k)) → ℝ) (κ : (Fin 3 → ZMod N) → ℂˣ) :
    coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q ((fun l ↦ (towerField (Fin 3) L k N A ζ l : ℂ)) +
          chamberSeamField (towerSize L N k) αχ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (fun x ↦ towerSitePhase L k N q αχ A ζ x * Circle.toUnits (Circle.exp (-(q * ω x))) *
          (κ (towerBlockMap L k N x))⁻¹) =
      diagonal (fun a : (Fin 3 → ZMod N) × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
        towerCoarseOperator L γ w ρ k N q αχ m A ζ *
        diagonal (fun a : (Fin 3 → ZMod N) × s ↦ (κ a.1 : ℂ)) :=
  coarseOperatorC_gauge (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) hwb
    (linkPhaseC q ((fun l ↦ (towerField (Fin 3) L k N A ζ l : ℂ)) +
      chamberSeamField (towerSize L N k) αχ))
    (linkPhaseC q ((fun l ↦ (towerField (Fin 3) L k N A ζ l : ℂ)) +
      chamberSeamField (towerSize L N k) αχ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
    (towerSitePhase L k N q αχ A ζ) (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x)))) κ
    (inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne L))))
    (bondPhaseC_linkPhaseC_sub_gradient q _ ω)

end Gauge

/-! ### The fine link field without steps, and at a constant terminal field -/

section ConstantField

variable (L : ℕ) [NeZero L]

/-- **The fine link field without block steps** is the link field of the terminal field at the
boundary character. -/
theorem towerSeamLinkField_zero (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 0) :
    towerSeamLinkField L 0 N q αχ A ζ =
      linkPhaseC q ((fun l ↦ (A l : ℂ)) + chamberSeamField N αχ) :=
  rfl

/-- **The fine field of the tower at zero fluctuation and a constant terminal field, under a
complex shift** (QED3_supplement.tex l.4439–4442, l.4651–4660, `A_0 = Ω_0 - dλ`,
`Ω_0 = L^{-k/2} Ω`, in the tower's normalisation of the terminal field): for a constant terminal
field `c` there is a real function `Ω` of the fine sites such that, for the complex field `a` of
the fine links, the link field `e^{i q (A_0^↓(c, 0) + a)}` is `e^{i q (L^{-k} c + a - ∇Ω)}`. -/
theorem exists_linkPhaseC_towerField_dirConst_zero_add_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (c : Fin 3 → ℝ) (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) :
    ∃ Ω : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      linkPhaseC q ((fun l ↦ (towerField (Fin 3) L k N (fun l ↦ c l.dir) 0 l : ℂ)) + a) =
        linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
          ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + a -
            fun l ↦ (gradient (Pi.single · 1) Ω l : ℂ)) := by
  obtain ⟨Ω, h1, -⟩ := exists_towerSitePhase_zero_eq L q 0 k N (fun l ↦ c l.dir)
  have hPF : chamberPhotonField L k N (towerSize_eq k) (fun l ↦ c l.dir) =
      fun l ↦ ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ) := by
    have h2 : lineLandauMinimizer L N k (fun l ↦ c l.dir) =
        fun l ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir :=
      lineLandauMinimizer_dirConst (L := L) (N := N) k c
    funext l
    obtain ⟨x, ν⟩ := l
    simp only [chamberPhotonField, h2, linkTransport_apply]
  refine ⟨Ω, ?_⟩
  rw [h1, hPF, sub_add_eq_add_sub]

/-- **The fine link field of the tower at zero fluctuation and a constant terminal field**
(QED3_supplement.tex l.4439–4442, l.4651–4660): it is `e^{i q (L^{-k} c + A_χ - ∇Ω)}` for a real
function `Ω` of the fine sites: the case of the seam field of
`exists_linkPhaseC_towerField_dirConst_zero_add_eq`. -/
theorem exists_towerSeamLinkField_dirConst_zero_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (c : Fin 3 → ℝ) :
    ∃ Ω : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
      towerSeamLinkField L k N q αχ (fun l ↦ c l.dir) 0 =
        linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
          ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + chamberSeamField (towerSize L N k) αχ -
            fun l ↦ (gradient (Pi.single · 1) Ω l : ℂ)) :=
  exists_linkPhaseC_towerField_dirConst_zero_add_eq L k N q c
    (chamberSeamField (towerSize L N k) αχ)

end ConstantField

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.coarseOperatorC_towerSeamLinkField_sub_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coarseOperatorC_towerSeamLinkField_sub_gradient

/-- info:
'AbelianGauge.exists_linkPhaseC_towerField_dirConst_zero_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_linkPhaseC_towerField_dirConst_zero_add_eq

/-- info:
'AbelianGauge.exists_towerSeamLinkField_dirConst_zero_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_towerSeamLinkField_dirConst_zero_eq
