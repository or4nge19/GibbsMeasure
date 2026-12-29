/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChainGauss

/-!
# The chamber Dirac matrix along a chain of the cylinder

The chamber Dirac matrix of a torus `T` (through `π ∘ p`) is local along every chain of levels of
its cylinder `X` (`isChainLocal_chamberDirac`): the bonds of the torus are read from the bonds of
the cylinder (`chamberNeighbor_chamberProj`), which move the key by at most `2`
(`abs_chamberKey_chamberNeighbor_sub_le`). Hence the chamber determinant and the Gaussian Berezin
integral of the torus are transfer-matrix sums over the blocks of the chain
(`berezin_exp_gaussianForm_chain`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2.
-/

@[expose] public section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T]

/-- **The bonds of the torus are read from the bonds of the cylinder.** -/
theorem chamberNeighbor_chamberProj (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T) (v : X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    chamberNeighbor (π.comp p) (chamberProj π v x) i = chamberProj π v (chamberNeighbor p x i) := by
  simp only [chamberNeighbor, chamberAct, chamberProj, AddMonoidHom.comp_apply, map_add,
    Prod.mk.injEq, and_true]
  abel

variable [DecidableEq T] {s : Type*} [DecidableEq s]

/-- **The chamber Dirac matrix of the torus is local along every chain of its cylinder**: its
entries vanish unless the sites are read from chamber sites at most one bond apart, whose keys
differ by at most `2`. -/
theorem isChainLocal_chamberDirac {h : X →+ ℤ} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (p : (Fin (n + 1) → ℤ) →+ X) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v)) (π : X →+ T)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell T (Fin (n + 1)) 1 → Circle) :
    IsChainLocal h m π (chamberDirac (π.comp p) γ w ρ M u) := by
  intro v x σ d' τ hD
  rw [chamberDirac_apply] at hD
  by_cases hxd : chamberProj π v x = d'
  · exact ⟨x, hxd, by simp⟩
  · have hne : ∑ i, (if chamberNeighbor (π.comp p) (chamberProj π v x) i = d' then
        (bondPhase (π.comp p) u (chamberProj π v x) i : ℂ) *
          bondHopping γ w ρ (chamberProj π v x).2 i σ τ else 0) ≠ 0 := by
      have hz : (if ((chamberProj π v x, σ) : (T × SignedPerm (Fin (n + 1))) × s) = (d', τ) then
          (M : ℂ) else 0) = 0 := ite_eq_right_iff.2 fun h ↦ absurd (congrArg Prod.fst h) hxd
      rw [hz, zero_sub, neg_ne_zero] at hD
      exact hD
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi' : chamberNeighbor (π.comp p) (chamberProj π v x) i = d' := by
      by_contra hc
      exact hi (ite_eq_right_iff.2 fun h ↦ absurd h hc)
    refine ⟨chamberNeighbor p x i, ?_, abs_chamberKey_chamberNeighbor_sub_le p hm hh x i⟩
    rw [← chamberNeighbor_chamberProj]
    exact hi'

end AffineSignedPerm
