/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermionChain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermionInhabitant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamWalkGauge

/-!
# The fermion half at the chain's data: a compiled datum with the seam

`OddCover.exists_projectedSystem_fermion_chain` states the fermion half of the projected system
(ROUTE NOTE: theorem F is not in the print) at the chain's data of the two tori: the link field
`e^{i q (𝒜 + A_χ)}` and the nested phases of `𝒜 + A_χ` on the smaller torus, their pullbacks on
the cover (QED3.tex 31a47c5 l.12925–12932, l.12952, l.7640–7643, l.6428–6431). Its hypotheses ask
the link field to lie within `δ` of a pure gauge `g_k` on every cube neighbourhood `□^{~1}`
(l.7215–7221). The seam field `A_χ` is not a pure gauge on the torus (its holonomy is
`e^{i q α_χ} = -1`), but it is one on every neighbourhood of three consecutive cubes, which never
wraps (`3 s_c + L ℓ₁ ≤ N`). This file applies the statement at the connection `𝒜 = 0` with that
local gauge.

* the local gauge of the seam on every cube neighbourhood, its constancy on the blocks, the link
  field and the block phases of `0 + A_χ` are those of `SeamWalkGauge`
  (`circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites`, `exists_circleExp_seamGauge_mul_eq_one`,
  `linkPhaseC_chamberSeamField`, `chamberSitePhase_chamberSeamField`);
* `val_torusBlockIndex_torusBlockIndex_div`: the cube index read off the composite blocks;
* `exists_projectedSystem_fermion_chain_seam`: the statement applied at the seam datum.

## References

* QED3.tex 31a47c5: l.6428–6431, l.7215–7221, l.7640–7643, l.12925–12956, l.12974–13054.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

namespace AbelianGauge.OddCover

/-- **The cube index read off the composite blocks**: on `(ℤ/ℓ₁ (L (4m)))³`, the cube
`⌊x_ν / (ℓ₁ L m)⌋` of side `s_c = ℓ₁ L m` is `⌊β_ν / m⌋` for the block `β = π(β₁ x)` of side
`L ℓ₁`. -/
theorem val_torusBlockIndex_torusBlockIndex_div (ℓ₁ L m : ℕ) [NeZero ℓ₁] [NeZero L] [NeZero m]
    (y : Fin 3 → ZMod (ℓ₁ * (L * (m * 4)))) (ν : Fin 3) :
    (torusBlockIndex L (m * 4) (torusBlockIndex ℓ₁ (L * (m * 4)) y) ν).val / m =
      (y ν).val / (ℓ₁ * (L * m)) := by
  rw [val_torusBlockIndex, val_torusBlockIndex, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

section ChainSeam

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- **The fermion half at the chain's data, applied at the seam** (ROUTE NOTE: theorem F is not in
the print; a WITNESS of the hypotheses of `exists_projectedSystem_fermion_chain`, the fermion half
of prop:rgcov-projected-system, QED3.tex 31a47c5 l.12974–13054, narrower than the print as that
statement says). WHAT IT DOES NOT SHOW (said first): a connection `𝒜 ≠ 0` (here `𝒜 = 0`, so the
link field is that of the seam field alone, `e^{i q A_χ}`, and the phases are one); a curved field,
`v > 0` or `δ > 0` (the penalized operator EQUALS the blocked chamber operator at the seam field);
the photon part of the chain's connection (eq:photon-minimizer-cover-consistency, l.6356–6358);
coarse phases `ψ_L ≠ 1`; polymer supports other than single cubes; the physics data `γ, w, ρ` stay
binders with the statement's hypotheses (they hold at the Pauli matrices and the standard weights,
`pauli_standardWeights_hypotheses`); the penalty hypotheses force `κ ≤ b`. WHAT IT SHOWS: the
hypotheses of the chain statement are jointly satisfiable at the chain's own data, including the
antiperiodic seam, which is NOT a global pure gauge: on every cube neighbourhood it is the pure
gauge `g_k(y) = exp (i q ∑_ν α_χ{ν} [y_ν < s_c (k_ν - 1)])`
(`circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites`), constant on the blocks of sides `ℓ₁` and
`L ℓ₁` (`exists_circleExp_seamGauge_mul_eq_one`). THE DATUM (that of
`exists_projectedSystem_fermion_pureGauge` with the seam): `N = ℓ₁ (L (4m))`, `K = 4`,
`s_c = ℓ₁ (L m)` with `m` odd, `m ≥ 5`, `m ≥ m₀`; the blocks
`torusBlockIndex`; `ψ_L = 1`, `Γ = 1`; `c(σ, false) = 0`, `c(σ, true) = κ/ℓ₁`; the mass `0`; the
polymer supports `X k = {k}`, `q = siteProj J 4`, `K_c = 1`, `r = 1`; `𝒜 = 0`; every odd `J`,
every antiperiodic character `α_χ` and every phase depth `k_ph` with `L^{k_ph} ∣ N`; `φ₁ = 1`,
`φ₁' = φ_L = 1`, `δ = 0`, `v = 0`. Binder order: `ϑ`, `C`, `m₀` are chosen before `J`, `ℓ₁`, `m`,
`q`, `α_χ` and `k_ph` (uniform in all of them). -/
theorem exists_projectedSystem_fermion_chain_seam
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) (hκb : κ ≤ b) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ,
      ∀ {J : ℕ} [NeZero J] (ℓ₁ : ℕ) [NeZero ℓ₁] (m : ℕ) [NeZero m], Odd m → 5 ≤ m → m₀ ≤ m →
      ∀ (qc : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ), Odd J →
      (∀ ν, Complex.exp (Complex.I * qc * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀ kph : ℕ, L ^ kph ∣ ℓ₁ * (L * (m * 4)) →
      (∀ Z₁ : Finset (Fin (2 + 1) → ZMod 4),
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2 + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField (J * (ℓ₁ * (L *
                      (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin (2 + 1) → ZMod (J * 4) ↦
                      ({k} : Finset (Fin (2 + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1
              (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
              (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                  (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                  (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2 + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField (J * (ℓ₁ * (L *
                      (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin (2 + 1) → ZMod (J * 4) ↦
                      ({k} : Finset (Fin (2 + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1
              (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
              (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                  (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                  (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2 + 1) → ZMod (J * 4)) ↦ Z.image
            (siteProj J 4) = Z₁),
          perturbedPolymerKernelSym L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (J *
                (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField (J * (ℓ₁ * (L *
                      (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
                (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
                (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin (2 + 1) → ZMod (J * 4) ↦
                      ({k} : Finset (Fin (2 + 1) → ZMod (J * 4)))) Z)
        (perturbedPolymerKernelSym L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1
              (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
              (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                  (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                  (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁)) ∧
      (∀ Z₁ : Finset (Fin (2 + 1) → ZMod 4),
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (2 + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (m * 4)) 1
                (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                    (2 + 1)) ↦ chamberSitePhase L kph qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁
                (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                    (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                (2 + 1)) ↦ chamberSitePhase L kph qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                    (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁) : ℝ) ≤
          2 ^ (2 + 4) * 1 ^ 1 * (C * ℓ₁) / 1 ^ #Z₁ ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (2 + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
            (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
                (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
                (torusBlockIndex L (m * 4)) 1
                (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                    (2 + 1)) ↦ chamberSitePhase L kph qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
            (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁
                (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                    (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                (2 + 1)) ↦ chamberSitePhase L kph qc
                ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                    (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                    (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁) : ℝ) ≤
          2 ^ (2 + 4) * 1 ^ 1 * (C * ℓ₁) / 1 ^ #Z₁) ∧
      ∑ Z₁ : Finset (Fin (2 + 1) → ZMod 4), perturbedPolymerKernel L ℓ₁ (3 * ((ℓ₁ * (L * m)) /
          (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1
              (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
              (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                  (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                  (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (linkPhaseC qc
            ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4)))) (Fin 3) → ℂ) + chamberSeamField
                (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin (2 + 1) → ZMod (ℓ₁ * (L *
                (m * 4)))) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) ∧
      ∑ Z₁ : Finset (Fin (2 + 1) → ZMod 4), perturbedPolymerKernelLeft L ℓ₁ (3 * ((ℓ₁ * (L * m)) /
          (L * ℓ₁)) / 2) (ℓ₁ * (L * m))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
              (0 + ρ / 2 * ∑ i, w i) (3 * ((ℓ₁ * (L * m)) / (L * ℓ₁)) / 2) (ℓ₁ * (L * m)) 1
              (torusBlockIndex L (m * 4)) 1
              (linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
              (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
              (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))
          (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (torusBlockIndex ℓ₁ (L *
              (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) 1 (linkPhaseC qc
              ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin
                  (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin
              (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                  (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                  (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) (fun k : Fin
                  (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) Z₁ =
        Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (linkPhaseC qc
            ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4)))) (Fin 3) → ℂ) + chamberSeamField
                (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin (2 + 1) → ZMod (ℓ₁ * (L *
                (m * 4)))) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)) ∧
      IsWeightedImage (chamberProj J (ℓ₁ * (L * (m * 4)))) (fun a ↦ fermionSign J (ℓ₁ * (L *
          (m * 4))) a.1.1)
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (J * (ℓ₁ * (L * (m * 4)))))
            (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L
            (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (J * (m * 4))) 1
              (linkPhaseC qc ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                  (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L * (m * 4))) l.site, l.dir⟩) + chamberSeamField
                  (J * (ℓ₁ * (L * (m * 4)))) αχ))
              (fun v : (Fin (2 + 1) → ZMod (J * (ℓ₁ * (L * (m * 4))))) × SignedPerm (Fin
                  (2 + 1)) ↦ chamberSitePhase L kph qc
                  ((fun l ↦ (0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
                      (Fin 3) → ℂ) ⟨siteProj J (ℓ₁ * (L *
                      (m * 4))) l.site, l.dir⟩) + chamberSeamField (J * (ℓ₁ * (L *
                      (m * 4)))) αχ) v.1) (fun a : Bool × Bool ↦ if a.2 then
                      ((κ / ℓ₁ : ℝ) : ℂ) else 0)))
        (Ring.inverse (penalizedOperatorC γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4))))
            (torusBlockIndex ℓ₁ (L * (m * 4))) (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L
            (m * 4)) 1 (linkPhaseC qc
            ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4)))) (Fin 3) → ℂ) + chamberSeamField
                (ℓ₁ * (L * (m * 4))) αχ)) (fun v : (Fin (2 + 1) → ZMod (ℓ₁ * (L *
                (m * 4)))) × SignedPerm (Fin
            (2 + 1)) ↦ chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L *
                (m * 4)))) (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) v.1)
                (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, _hCV, CC, hCC, H⟩ :=
    exists_projectedSystem_fermion_chain γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, ⌈(2 : ℝ) ^ (2 + 4) * CC * C⌉₊,
    fun {J} _ ℓ₁ _ m _ hmo hm5 hm₀ qc αχ hJ hχ kph hkph ↦ ?_⟩
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hL : 0 < L := NeZero.pos L
  have hm0 : 0 < m := NeZero.pos m
  have hdvd : L * ℓ₁ ∣ ℓ₁ * (L * m) := ⟨m, by ring⟩
  have hdiv : ℓ₁ * (L * m) / (L * ℓ₁) = m := by
    rw [show ℓ₁ * (L * m) = L * ℓ₁ * m by ring]
    exact Nat.mul_div_cancel_left m (Nat.mul_pos hL hℓ)
  have hodd : Odd (ℓ₁ * (L * m) / (L * ℓ₁)) := by
    rw [hdiv]
    exact hmo
  have hN3 : 3 * (ℓ₁ * (L * m)) + L * ℓ₁ ≤ ℓ₁ * (L * (m * 4)) := by
    have e : ℓ₁ * (L * (m * 4)) = 3 * (ℓ₁ * (L * m)) + L * ℓ₁ * m := by ring
    rw [e]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm0) _
  have hsc : 4 * (L * ℓ₁) < ℓ₁ * (L * m) := by
    have e : ℓ₁ * (L * m) = m * (L * ℓ₁) := by ring
    have h5 := Nat.mul_le_mul_right (L * ℓ₁) hm5
    have hpos := Nat.mul_pos hL hℓ
    omega
  have hE := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hβ₁ := isTorusBlocks_torusBlockIndex (ι := Fin (2 + 1)) ℓ₁ (L * (m * 4))
  have hs₁ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) ℓ₁ (L * (m * 4))) :=
    Extraction.torusCoarse_surjective (s := ℓ₁) (K := L * (m * 4))
  have hπ₁ : IsTorusBlocks (L * ℓ₁)
      (torusBlockIndex (ι := Fin (2 + 1)) L (m * 4) ∘ torusBlockIndex ℓ₁ (L * (m * 4))) :=
    isTorusBlocks_torusBlockIndex_comp ℓ₁ L (m * 4)
  have hβ₂ : IsTorusBlocks ℓ₁ (torusBlockIndex (ι := Fin (2 + 1)) ℓ₁ (L * (J * (m * 4))) ∘
      Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4))) :=
    (isTorusBlocks_torusBlockIndex ℓ₁ (L * (J * (m * 4)))).comp_siteCast _
  have hs₂ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) ℓ₁ (L * (J * (m * 4))) ∘
      Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4))) :=
    (Extraction.torusCoarse_surjective (s := ℓ₁) (K := L * (J * (m * 4)))).comp
      (Abelian.siteCast _).surjective
  have hπ₂ : IsTorusBlocks (L * ℓ₁) (torusBlockIndex (ι := Fin (2 + 1)) L (J * (m * 4)) ∘
      (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))) :=
    (isTorusBlocks_torusBlockIndex_comp ℓ₁ L (J * (m * 4))).comp_siteCast _
  have hc := inhabitant_penalty_hypotheses (ℓ := ℓ₁) hκ hκb
  have hm₀' : (2 : ℝ) ^ (2 + 4) * CC * C ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hm₀)
  obtain ⟨u₁, hz, hu⟩ : ∃ u : CubicalCell (Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) (Fin (2 + 1))
      1 → Circle, linkPhaseC qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4)))) (Fin 3) → ℂ) +
        chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) = (fun b ↦ (u b : ℂ)) ∧
      ∀ b, u b = Circle.exp (qc * CubicalCochain.seam (n := fun _ : Fin 3 ↦ ℓ₁ * (L * (m * 4)))
        αχ b) :=
    ⟨fun b ↦ Circle.exp (qc * CubicalCochain.seam (n := fun _ : Fin 3 ↦ ℓ₁ * (L * (m * 4))) αχ b),
      by rw [zero_add]; exact linkPhaseC_chamberSeamField _ qc αχ, fun _ ↦ rfl⟩
  obtain ⟨g₁, hg, hc₁, hcL⟩ : ∃ g : (Fin (2 + 1) → ZMod 4) →
      (Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) → Circle,
      (∀ k x μ, x ∈ cubeSites (ℓ₁ * (L * m)) 4 (cubeNeighbours k) →
        gaugeLinkField (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) (g k) (linkEquiv (x, μ)) =
          u₁ (linkEquiv (x, μ))) ∧
      (∀ k, ∃ c₁ : (Fin (2 + 1) → ZMod (L * (m * 4))) → Circle,
        ∀ x, g k x * c₁ (torusBlockIndex ℓ₁ (L * (m * 4)) x) = 1) ∧
      (∀ k, ∃ cL : (Fin (2 + 1) → ZMod (m * 4)) → Circle,
        ∀ x, g k x * cL (torusBlockIndex L (m * 4) (torusBlockIndex ℓ₁ (L * (m * 4)) x)) = 1) :=
    ⟨fun k y ↦ Circle.exp (∑ ν, qc * αχ (Set.powersetCard.ofSingleton ν) *
        if (y ν).val < ℓ₁ * (L * m) * (k ν - 1).val then 1 else 0),
      fun k x μ hx ↦ by
        rw [hu]
        exact (circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites (by ring) le_rfl qc αχ k hx
          μ).symm,
      fun k ↦ exists_circleExp_seamGauge_mul_eq_one (show ℓ₁ ∣ ℓ₁ * (L * m) from ⟨L * m, rfl⟩)
        qc αχ k hβ₁,
      fun k ↦ exists_circleExp_seamGauge_mul_eq_one hdvd qc αχ k hπ₁⟩
  have hψ : chamberSitePhase L kph qc ((0 : LatticeLink (Fin 3 → ZMod (ℓ₁ * (L * (m * 4))))
      (Fin 3) → ℂ) + chamberSeamField (ℓ₁ * (L * (m * 4))) αχ) = 1 := by
    rw [zero_add]
    exact chamberSitePhase_chamberSeamField L kph hkph qc αχ
  have hF := penalizedOperatorC_one_coe_eq γ w ρ (ZMod.torusCast (ℓ₁ * (L * (m * 4)))) hℓ hβ₁ hs₁
    (0 + ρ / 2 * ∑ i, w i) 1 (torusBlockIndex L (m * 4)) u₁
    (fun _ : (Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (2 + 1)) ↦ (1 : Circle))
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0)
  have hR := fun k : Fin (2 + 1) → ZMod 4 ↦ chartPenalizedOperatorC_one_coe_eq γ w ρ hβ₁ hs₁ hπ₁
    (ℓ₁ * (L * m)) hE (0 + ρ / 2 * ∑ i, w i) 1 u₁
    (fun _ : (Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (2 + 1)) ↦ (1 : Circle))
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) k
  simp only [map_one] at hF hR
  exact H (J := J) (N := ℓ₁ * (L * (m * 4))) (K := 4) ℓ₁ (torusBlockIndex ℓ₁ (L * (m * 4)))
    (torusBlockIndex ℓ₁ (L * (J * (m * 4))) ∘ Abelian.siteCast (cover_side_eq J ℓ₁ L (m * 4)))
    (torusBlockIndex L (m * 4)) (torusBlockIndex L (J * (m * 4))) 1 1 hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂
    (fun _ ↦ rfl) 1 isHermitian_one (mul_one 1)
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) hc.1 hc.2.1 hc.2.2
    0 le_rfl (by positivity) (ℓ₁ * (L * m)) (by ring) hdvd hodd hN3 hsc
    (Fin (2 + 1) → ZMod (J * 4)) (Fin (2 + 1) → ZMod 4)
    (fun k : Fin (2 + 1) → ZMod (J * 4) ↦ ({k} : Finset (Fin (2 + 1) → ZMod (J * 4))))
    (fun k : Fin (2 + 1) → ZMod 4 ↦ ({k} : Finset (Fin (2 + 1) → ZMod 4))) (siteProj J 4)
    (fun k ↦ (image_singleton _ _).symm) 1 (fun k ↦ (card_singleton k).le)
    (fun k ↦ (card_singleton k).le) 1 le_rfl (0 + ρ / 2 * ∑ i, w i) qc αχ hJ hχ 0 kph hkph
    (fun a : Bool × Bool ↦ if a.2 then ((κ / ℓ₁ : ℝ) : ℂ) else 0) 0 (by norm_num)
    (two_pow_mul_div_add_zero_mul_le_half hℓ hL hm0 hm₀') 1
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (2 + 1) → ZMod (ℓ₁ * (L * (m * 4)))) × SignedPerm (Fin (2 + 1)) ↦
        torusBlockIndex ℓ₁ (L * (m * 4)) v.1) (torusBlockIndex L (m * 4)))
    u₁ (fun _ ↦ 1) (fun _ ↦ 1) g₁ 0 le_rfl
    (fun k x μ hx ↦ le_of_eq (by rw [hg k x μ hx, sub_self, norm_zero]))
    (fun k ↦ (hc₁ k).imp fun c₁ hc' v _ ↦ by simp [hc'])
    (fun k ↦ (hcL k).imp fun cL hc' v _ ↦ by simp [hc'])
    (by norm_num)
    (le_of_eq (by
      rw [hz, hψ]
      simp only [Pi.one_apply]
      rw [hF, sub_self, weightedRowNorm_zero, NNReal.coe_zero]))
    (fun k ↦ le_of_eq (by
      rw [hz, hψ]
      simp only [Pi.one_apply]
      rw [hR k, sub_self, weightedRowNorm_zero, NNReal.coe_zero]))

end ChainSeam

end AbelianGauge.OddCover
