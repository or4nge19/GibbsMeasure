/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepMeanField

/-!
# The level-`(k+1)` field maps of the step, relabelled to the output torus

Part of route step A4 (the relabelling of `H_{k+1}`, `H̄_{k+1}`) of the proof of
prop:rg-step-density-identity (QED3.tex 31a47c5 l.10851–10866: "The
induced-field identity eq:rg-step-induced-fields gives `I_k^x[m', 𝓔^r](𝒜, 𝒞; Ψ^c) =
-m'⟨ψ̄'_L, ψ'_L⟩ + ∑_X 𝓔^r(X; 𝒜, 𝒞; ψ^{0,#})`", with `ψ' = H_{k+1}(B') Ψ'`,
`ψ̄' = H̄_{k+1}(B') Ψ̄'`, l.10481–10482). The block integration of the step produces the
level-`(k+1)` field maps `H_{k+1}(B)`, `H̄_{k+1}(B)` on the level-`k` torus `(ℤ/L^k (L N))³` at the
charge `e_k` and the composite connection `B = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`
(`map_meanSubstitution_stepInteraction_chamber`); the outgoing density reads them on the output
torus `(ℤ/L L^k N)³` at the charge `e_{k+1} = L^{1/2} e_k` and the connection
`B' = H_{k+1}^ph A' + 𝒞' + A_{χ'}`. This file proves that the two are the same matrices, read
through the relabelling `siteCast` of the fine sites — the field-map twin of `coarseOperatorC_step`.

* `meanFieldC_linkCongr`, `barMeanFieldC_linkCongr`: the field maps do not depend on the name of
  the fine side.
* `meanFieldC_mul_linkCongr`, `barMeanFieldC_mul_linkCongr`: a real factor of the connection is a
  factor of the charge.
* `meanFieldC_step`, `barMeanFieldC_step`: the relabelling of `H_{k+1}`, `H̄_{k+1}` at the step
  data.

## References

* QED3.tex 31a47c5: l.10444–10454, eq:rg-step-induced-fields l.10481–10486, l.10851–10866.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm

namespace AbelianGauge

section Relabel

variable {T T' : ℕ} [NeZero T] [NeZero T'] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The field map of a relabelled torus** (`H_k(B)` does not depend on the name of the fine
side): for `T' = T`, the entries of the field map on `(ℤ/T')³` of the relabelled block map, link
field and phases are those on `(ℤ/T)³` at the relabelled fine site. -/
theorem meanFieldC_linkCongr (e : T' = T) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc] (β : (Fin 3 → ZMod T) → Bc)
    (η b μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ψ : (Fin 3 → ZMod T) → ℂˣ)
    (a : ((Fin 3 → ZMod T') × SignedPerm (Fin 3)) × s) (c : Bc × s) :
    meanFieldC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC q fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
        (fun x ↦ ψ (siteCast e x)) a c =
      meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B) ψ
        ((siteCast e a.1.1, a.1.2), a.2) c := by
  subst e
  have hB : (fun l ↦ B (LatticeLink.congr (siteCast (rfl : T' = T')) (Equiv.refl (Fin 3)) l)) =
      B := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  simp only [siteCast_rfl, hB, Prod.mk.eta]

/-- **The barred field map of a relabelled torus** (`H̄_k(B)` does not depend on the name of the
fine side). -/
theorem barMeanFieldC_linkCongr (e : T' = T) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc] (β : (Fin 3 → ZMod T) → Bc)
    (η b μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ψ : (Fin 3 → ZMod T) → ℂˣ)
    (a : ((Fin 3 → ZMod T') × SignedPerm (Fin 3)) × s) (c : Bc × s) :
    barMeanFieldC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC q fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
        (fun x ↦ ψ (siteCast e x)) a c =
      barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B) ψ
        ((siteCast e a.1.1, a.1.2), a.2) c := by
  subst e
  have hB : (fun l ↦ B (LatticeLink.congr (siteCast (rfl : T' = T')) (Equiv.refl (Fin 3)) l)) =
      B := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  simp only [siteCast_rfl, hB, Prod.mk.eta]

/-- **The field map at a rescaled charge on a relabelled torus**: if the relabelled `B` is
`c B'`, the field map at `(c q, B')` on `(ℤ/T')³` is the one at `(q, B)` on `(ℤ/T)³` at the
relabelled fine site (the twin of `coarseOperatorC_mul_linkCongr`). -/
theorem meanFieldC_mul_linkCongr (L j : ℕ) (e : T' = T) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc]
    (β : (Fin 3 → ZMod T) → Bc) (η b μ c q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (hB : (c : ℂ) • B' = fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (a : ((Fin 3 → ZMod T') × SignedPerm (Fin 3)) × s) (cc : Bc × s) :
    meanFieldC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC (c * q) B') (chamberSitePhase L j (c * q) B') a cc =
      meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B)
        (chamberSitePhase L j q B) ((siteCast e a.1.1, a.1.2), a.2) cc := by
  rw [← linkPhaseC_mul, chamberSitePhase_mul, hB,
    show chamberSitePhase L j q
        (fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) =
      fun x ↦ chamberSitePhase L j q B (siteCast e x) from
      funext (chamberSitePhase_linkCongr L j e q B)]
  exact meanFieldC_linkCongr e γ w ρ β η b μ q B _ a cc

/-- **The barred field map at a rescaled charge on a relabelled torus.** -/
theorem barMeanFieldC_mul_linkCongr (L j : ℕ) (e : T' = T) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc]
    (β : (Fin 3 → ZMod T) → Bc) (η b μ c q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (hB : (c : ℂ) • B' = fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (a : ((Fin 3 → ZMod T') × SignedPerm (Fin 3)) × s) (cc : Bc × s) :
    barMeanFieldC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC (c * q) B') (chamberSitePhase L j (c * q) B') a cc =
      barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B)
        (chamberSitePhase L j q B) ((siteCast e a.1.1, a.1.2), a.2) cc := by
  rw [← linkPhaseC_mul, chamberSitePhase_mul, hB,
    show chamberSitePhase L j q
        (fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) =
      fun x ↦ chamberSitePhase L j q B (siteCast e x) from
      funext (chamberSitePhase_linkCongr L j e q B)]
  exact barMeanFieldC_linkCongr e γ w ρ β η b μ q B _ a cc

end Relabel

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **Part of route step A4 (the relabelling of `H_{k+1}`, `H̄_{k+1}`): the level-`(k+1)` field
map of the output density is the composite one**
(QED3.tex 31a47c5 l.10851–10866 with eq:rg-step-induced-fields l.10481–10486 and the phase
identification l.10444–10454): `H_{k+1}` on the output torus `(ℤ/L L^k N)³` at the charge
`L^{1/2} q` and the total connection `H_{k+1}^ph A' + 𝒞' + A_{χ'}`, `α_χ' = L^{-1/2} α_χ`, is
`H_{k+1}` on the level-`k` torus at `q` and the composite connection
`L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`, read at the relabelled fine site, for any mesh, penalty,
mass and depth `j` of the block phases. The printed identity of A4 and `m⁺ = L m'` are assembled
in B6c/B7. -/
theorem meanFieldC_step (j : ℕ) (hT' : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (e : L * L ^ k * N = L ^ k * (L * N))
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ η b μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    meanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) η b μ
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L j ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L j q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))).submatrix
        (fun a ↦ ((siteCast e a.1.1, a.1.2), a.2)) id := by
  ext a c
  rw [show (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h (siteCast e x)) from
    funext fun x ↦ by rw [siteCast_siteCast]]
  exact meanFieldC_mul_linkCongr L j e γ w ρ
    (fun y ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h y)) η b μ ((L : ℝ) ^ (1 / 2 : ℝ)) q _ _
    (smul_stepConnection_eq L k N hT' h e αχ A' C') a c

/-- **Part of route step A4 (the relabelling of `H_{k+1}`, `H̄_{k+1}`), barred: the
level-`(k+1)` barred field map of the output density is the composite one** (QED3.tex 31a47c5
l.10851–10866, eq:rg-step-induced-fields l.10481–10486). The printed identity of A4 and
`m⁺ = L m'` are assembled in B6c/B7. -/
theorem barMeanFieldC_step (j : ℕ) (hT' : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (e : L * L ^ k * N = L ^ k * (L * N))
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ η b μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) η b μ
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L j ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L j q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))).submatrix
        (fun a ↦ ((siteCast e a.1.1, a.1.2), a.2)) id := by
  ext a c
  rw [show (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h (siteCast e x)) from
    funext fun x ↦ by rw [siteCast_siteCast]]
  exact barMeanFieldC_mul_linkCongr L j e γ w ρ
    (fun y ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h y)) η b μ ((L : ℝ) ^ (1 / 2 : ℝ)) q _ _
    (smul_stepConnection_eq L k N hT' h e αχ A' C') a c

end Step

end AbelianGauge
