/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermMembership

/-!
# The lattice clause of the reblocked determinant term

[NL1, §RGNL step] (QED3.tex 31a47c5 l.12672–12673): "The lattice symmetry permutes the reblocking
summands", with `prop:local-determinant-expansion` (l.8295–8296: the `E^d_k` "are covariant under
the lattice step group") at the boundary character of l.6428–6431. This file proves the fine
covariance of `E^d_k` at the step data at every level and every real character, hence the lattice
clause (l.8624–8651 at level `k + 1`) of `𝓛δE_k^det ∈ K_{k+1}^x` with no premise that is another
theorem's conclusion.

* `pullbackSeamAngle`, `pullbackSeamShift`, `pullback_seam_linkEquiv_eq`,
  `exists_pullback_seam_eq_add_gradient`: **the seam under a lattice symmetry**. For every affine
  signed permutation `g = (c, r)` of the torus `(ℤ/N)^{n+1}` the oriented pullback of the seam
  connection `A_χ = seam α` is the seam of the angles `α_g {μ} = ε_{σ μ} α {σ μ}` (`σ = r.right`,
  `ε = r.left`) on a moved wall, hence `φ_g* A_χ = seam α_g + dλ` for a real `λ`. At a reflected
  direction (`ε = -1`) this is `-A_χ + dλ`.
* `pullback_connectionAct_equivCubicalCell`: **the bridge** — the lattice symmetry of a bond field
  (`Extraction.connectionAct`, lattice links) is the inverse of the oriented pullback on the
  cubical cells: `φ_g* (g B) = B`.
* `chamberLocalDeterminant_add_seam_of_exp_eq_one`,
  `chamberLocalDeterminant_add_seam_add_gradient`,
  `symmetrizedTerm_chamberLocalDeterminant_add_seam_add_gradient`: FBM1's `Ẽ_k(X, ·)` and its
  symmetrisation do not see `seam β + dλ` for angles with `e^{i q β} = 1` and real `λ`.
* `symmetrizedTerm_chamberLocalDeterminant_pullback_blockSymm`: the periodic covariance of FBM1
  Proposition 6.1 at the step data, every level (the scale change of `LocalInverseCovariance` and
  `LevelZeroCovariance`).
* **`chamberDeterminantTerm_connectionAct_blockSymm`**: `E^d_{k,α}(g X, g A) = E^d_{k,α'}(X, A)` for
  the fine representative `g = blockSymm (L L^k M) r a'` of every level-`(k+1)` lattice symmetry,
  every real character `α` and every `α'` with `χ'_μ = χ_{σ μ}`: the character is permuted by the
  permutation part of `g`; the reflections do not change a real character.
* **`isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm`**: the lattice clause
  of `𝓛δE_k^det` for every `r` whose permutation part preserves the character (every `r` at the
  step's uniform antiperiodic character), and
  `isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one` for
  the coordinate sign actions of RN1's group (`r.right = 1`, l.8625–8627), at every real character.
* Witnesses: `exists_comp_right_character` (the permuted character exists),
  `exists_antiperiodic_character_comp_right` (the step's antiperiodic character is real and
  invariant under every signed permutation); the windows: `chamberDeterminantStep_window_sq`.

## References

* [NL1] QED3.tex 31a47c5, §RGNL "The step identity and bounds" (l.12637–12693).
* FBM1: QED3.tex 31a47c5 §6, `prop:local-determinant-expansion` (l.8276–8296).
* [RN1] the activity space `K_k^{x,ℂ}` and its symmetries, QED3.tex 31a47c5 l.8611–8671.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

section Seam

variable {n : ℕ}

/-- **The angles of the pulled-back seam**: for `g = (c, r)`, `α_g {μ} = ε_{σ μ} α {σ μ}` with
`σ = r.right`, `ε = r.left` (the oriented pullback reads the seam of direction `σ μ` with the
orientation sign of the direction). -/
def pullbackSeamAngle (g : AffineSignedPerm (Fin (n + 1)))
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) : Set.powersetCard (Fin (n + 1)) 1 → ℝ :=
  fun I ↦ ((g.right.left (g.right.right (Set.powersetCard.ofSingleton.symm I)) : ℤ) : ℝ) *
    α (Set.powersetCard.ofSingleton (g.right.right (Set.powersetCard.ofSingleton.symm I)))

theorem pullbackSeamAngle_ofSingleton (g : AffineSignedPerm (Fin (n + 1)))
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (μ : Fin (n + 1)) :
    pullbackSeamAngle g α (Set.powersetCard.ofSingleton μ) =
      ((g.right.left (g.right.right μ) : ℤ) : ℝ) *
        α (Set.powersetCard.ofSingleton (g.right.right μ)) := by
  simp only [pullbackSeamAngle, Equiv.symm_apply_apply]

/-- **The wall of the pulled-back seam**: for `g = (c, r)` the pullback of the seam of direction
`σ μ` sits on the wall `x_μ = -1 - t_μ`, `t_μ = c_{σ μ}` if `ε_{σ μ} = 1` and
`t_μ = -1 - c_{σ μ}` if `ε_{σ μ} = -1`. -/
def pullbackSeamShift (N : ℕ) (g : AffineSignedPerm (Fin (n + 1))) : Fin (n + 1) → ZMod N :=
  fun μ ↦ if g.right.left (g.right.right μ) = 1 then
    ((translationPart g (g.right.right μ) : ℤ) : ZMod N)
  else -1 - ((translationPart g (g.right.right μ) : ℤ) : ZMod N)

/-- **The oriented pullback of the seam connection by a lattice symmetry, on one link**: for every
affine signed permutation `g` of the torus `(ℤ/N)^{n+1}`,
`(φ_g* A_χ)(x → x + e_μ) = seam α_g (x + t → x + t + e_μ)` with the angles `α_g` of
`pullbackSeamAngle` and the wall shift `t` of `pullbackSeamShift`. -/
theorem pullback_seam_linkEquiv_eq {N : ℕ} (g : AffineSignedPerm (Fin (n + 1)))
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (x : Fin (n + 1) → ZMod N) (μ : Fin (n + 1)) :
    pullback (g.toLatticeIsometry (torusCast_single N)).toFun
        (g.toLatticeIsometry (torusCast_single N)).dirs
        (g.toLatticeIsometry (torusCast_single N)).sign
        (fun ν ↦ torusCast N (Pi.single ν 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) (linkEquiv (x, μ)) =
      ((seam (n := fun _ ↦ N) (pullbackSeamAngle g α)
        (linkEquiv (x + pullbackSeamShift N g, μ)) : ℝ) : ℂ) := by
  have ho : orientation (R := ℂ) (g.toLatticeIsometry (torusCast_single N)).dirs
      (g.toLatticeIsometry (torusCast_single N)).sign
      ((linkEquiv (x, μ)).dirs : Finset (Fin (n + 1))) =
        (((g.toLatticeIsometry (torusCast_single N)).sign μ : ℤ) : ℂ) := by
    simp [orientation]
  have hd : (g.toLatticeIsometry (torusCast_single N)).dirs = g.right.right := rfl
  have hs : (g.toLatticeIsometry (torusCast_single N)).sign =
      fun i ↦ g.right.left (g.right.right i) := rfl
  have hgx : (g • x) (g.right.right μ) =
      ((translationPart g (g.right.right μ) : ℤ) : ZMod N) +
        ((g.right.left (g.right.right μ) : ℤ) : ZMod N) * x μ := by
    rw [AffineSignedPerm.smul_apply, SignedPerm.smul_apply, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply, Units.smul_def, zsmul_eq_mul]
  rw [LatticeIsometry.pullback_eq, LatticeIsometry.cellMap_linkEquiv, ho,
    CubicalCochain.seam_linkEquiv, CubicalCochain.seam_linkEquiv, toLatticeIsometry_toFun, hd, hs,
    pullbackSeamAngle_ofSingleton, Pi.add_apply]
  beta_reduce
  set c : ZMod N := ((translationPart g (g.right.right μ) : ℤ) : ZMod N) with hcdef
  rcases Int.units_eq_one_or (g.right.left (g.right.right μ)) with h | h
  · have hsh : pullbackSeamShift N g μ = c := ite_eq_left h
    have hc : c + (((1 : ℤˣ) : ℤ) : ZMod N) * x μ = -1 ↔ x μ + c = -1 := by
      rw [Units.val_one, Int.cast_one, one_mul, add_comm]
    rw [hsh, h, ite_eq_right (show ¬((1 : ℤˣ) = -1) by decide), sub_zero, hgx, h]
    by_cases hx : x μ + c = -1
    · rw [ite_eq_left (hc.2 hx), ite_eq_left hx]
      simp
    · rw [ite_eq_right (mt hc.1 hx), ite_eq_right hx]
      simp
  · have hsh : pullbackSeamShift N g μ = -1 - c := ite_eq_right (by rw [h]; decide)
    have hc : c + (((-1 : ℤˣ) : ℤ) : ZMod N) * x μ - 1 = -1 ↔ x μ + (-1 - c) = -1 := by
      push_cast
      constructor <;> intro h' <;> linear_combination -h'
    rw [hsh, h, ite_eq_left (show (-1 : ℤˣ) = -1 from rfl), Pi.sub_apply, hgx, h,
      torusCast_single, Pi.single_eq_same]
    by_cases hx : x μ + (-1 - c) = -1
    · rw [ite_eq_left (hc.2 hx), ite_eq_left hx]
      simp
    · rw [ite_eq_right (mt hc.1 hx), ite_eq_right hx]
      simp

/-- **The seam under a lattice symmetry** (QED3.tex 31a47c5 l.8624–8651 at the boundary character
of l.6428–6431; the paper note of the lane: a reflection maps `A_χ` to `-A_χ + dλ`): for every
affine signed permutation `g = (c, r)` of the torus `(ℤ/N)^{n+1}` there is a real potential `λ`
with `φ_g* A_χ = seam α_g + dλ`, `α_g {μ} = ε_{σ μ} α {σ μ}` (`pullbackSeamAngle`): the pullback is
the seam on a moved wall (`pullback_seam_linkEquiv_eq`), and moving the wall is a real gauge
(`exists_seam_linkEquiv_add_eq_add_gradient`). -/
theorem exists_pullback_seam_eq_add_gradient {N : ℕ} [NeZero N]
    (g : AffineSignedPerm (Fin (n + 1))) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) :
    ∃ lam : (Fin (n + 1) → ZMod N) → ℝ, ∀ x μ,
      pullback (g.toLatticeIsometry (torusCast_single N)).toFun
          (g.toLatticeIsometry (torusCast_single N)).dirs
          (g.toLatticeIsometry (torusCast_single N)).sign
          (fun ν ↦ torusCast N (Pi.single ν 1)) 1
          (fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) (linkEquiv (x, μ)) =
        ((seam (n := fun _ ↦ N) (pullbackSeamAngle g α) (linkEquiv (x, μ)) +
          (lam (x + torusCast N (Pi.single μ 1)) - lam x) : ℝ) : ℂ) := by
  obtain ⟨lam, hlam⟩ :=
    exists_seam_linkEquiv_add_eq_add_gradient (pullbackSeamAngle g α) (pullbackSeamShift N g)
  exact ⟨lam, fun x μ ↦ by rw [pullback_seam_linkEquiv_eq, hlam]⟩

end Seam

section Bridge

/-- **The lattice symmetry of a bond field is the inverse of the oriented pullback** (the bridge
between `Extraction.connectionAct` on the lattice links, R/ChamberLattice, and the pullback
`φ_g*` on the cubical cells of FBM1's covariance theorems): `φ_g* (g B) = B` through
`LatticeLink.equivCubicalCell`, for every affine signed permutation `g` of the torus `(ℤ/N)³`. -/
theorem pullback_connectionAct_equivCubicalCell {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    pullback (g.toLatticeIsometry (torusCast_single N)).toFun
        (g.toLatticeIsometry (torusCast_single N)).dirs
        (g.toLatticeIsometry (torusCast_single N)).sign
        (fun μ ↦ torusCast N (Pi.single μ 1)) 1
        (fun b ↦ Extraction.connectionAct g B (LatticeLink.equivCubicalCell.symm b)) =
      fun b ↦ B (LatticeLink.equivCubicalCell.symm b) := by
  funext b
  obtain ⟨l, rfl⟩ := LatticeLink.equivCubicalCell.surjective b
  rw [Equiv.symm_apply_apply]
  change latticeLinkField (pullback (g.toLatticeIsometry (torusCast_single N)).toFun
      (g.toLatticeIsometry (torusCast_single N)).dirs
      (g.toLatticeIsometry (torusCast_single N)).sign
      (fun μ ↦ torusCast N (Pi.single μ 1)) 1
      (fun b ↦ Extraction.connectionAct g B (LatticeLink.equivCubicalCell.symm b))) l = B l
  rw [latticeLinkField_pullback]
  have hl : linkMap (fun μ ↦ torusCast N (Pi.single μ 1)) (MulAction.toPerm g) g.right.right
      (fun i ↦ g.right.left (g.right.right i)) l =
      linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) l := by
    simp only [torusCast_single]
  change ((g.right.left (g.right.right l.dir) : ℤ) : ℂ) *
      Extraction.connectionAct g B (LatticeLink.equivCubicalCell.symm
        (LatticeLink.equivCubicalCell (linkMap (fun μ ↦ torusCast N (Pi.single μ 1))
          (MulAction.toPerm g) g.right.right (fun i ↦ g.right.left (g.right.right i)) l))) = B l
  rw [Equiv.symm_apply_apply, hl]
  simp only [Extraction.connectionAct, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    dir_linkMap]
  rcases Int.units_eq_one_or (g.right.left (g.right.right l.dir)) with h | h <;> simp [h]

end Bridge

section Invariance

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **A character of angles `β` with `e^{i q β} = 1` is invisible to the link field**:
`e^{i q (C + seam β)} = e^{i q C}`. -/
theorem expLinkC_add_seam_of_exp_eq_one {n K : ℕ} (q : ℝ)
    (β : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (hβ : ∀ I, Complex.exp (Complex.I * q * β I) = 1)
    (C : CubicalCell (Fin (n + 1) → ZMod K) (Fin (n + 1)) 1 → ℂ) :
    expLinkC q (C + fun b ↦ ((seam (n := fun _ ↦ K) β b : ℝ) : ℂ)) = expLinkC q C := by
  funext b
  simp only [expLinkC, Pi.add_apply, seam_apply]
  split_ifs
  · rw [mul_add, Complex.exp_add, hβ, mul_one]
  · simp

/-- **FBM1's `Ẽ_k(X, ·)` at the step data does not see a character `β` with `e^{i q β} = 1`**:
`Ẽ_k(X, C + seam β) = Ẽ_k(X, C)` at every level — `Ẽ_k` reads the connection only through the link
field, the phases `e^{i q τ_k}` and the transports `e^{i q τ}` (`expLinkC_add_seam_of_exp_eq_one`,
`nestedPhaseMap_seam_eq_zero`, `coarseTransportMap_seam_eq_zero`). -/
theorem chamberLocalDeterminant_add_seam_of_exp_eq_one (k : ℕ) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K'))) (β : Set.powersetCard (Fin 3) 1 → ℝ)
    (hβ : ∀ I, Complex.exp (Complex.I * q * β I) = 1)
    (C : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    chamberLocalDeterminant ρ L M K' k m q X
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) β b : ℝ) : ℂ)) =
      chamberLocalDeterminant ρ L M K' k m q X C := by
  have h1 := expLinkC_add_seam_of_exp_eq_one q β hβ C
  cases k with
  | zero =>
    have h2 : expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * (M * K')))) L 1 torusLift)
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) β b : ℝ) : ℂ)) =
        expPhaseC q (nestedPhaseMap (torusCast (L ^ 0 * (L * (M * K')))) L 1 torusLift) C := by
      have hτ : nestedPhaseMap (torusCast (L ^ 0 * (L * (M * K')))) L 1 torusLift
          (C + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) β b : ℝ) : ℂ)) =
          nestedPhaseMap (torusCast (L ^ 0 * (L * (M * K')))) L 1 torusLift C := by
        rw [map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) (by simp) β, add_zero]
      funext v
      exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
    simp only [chamberLocalDeterminant, h1, h2]
  | succ k₀ =>
    have h2 : expPhaseC q (nestedPhaseMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1)
        torusLift)
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ (k₀ + 1) * (L * (M * K'))) β b : ℝ) : ℂ)) =
        expPhaseC q (nestedPhaseMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1)
          torusLift) C := by
      have hτ : nestedPhaseMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1) torusLift
          (C + fun b ↦ ((seam (n := fun _ ↦ L ^ (k₀ + 1) * (L * (M * K'))) β b : ℝ) : ℂ)) =
          nestedPhaseMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1) torusLift C := by
        rw [map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) (dvd_mul_right _ _) β, add_zero]
      funext v
      exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
    have h3 : expPhaseC q (coarseTransportMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L
        (k₀ + 1) (L * (M * K')))
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ (k₀ + 1) * (L * (M * K'))) β b : ℝ) : ℂ)) =
        expPhaseC q (coarseTransportMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1)
          (L * (M * K'))) C := by
      have hτ : coarseTransportMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1)
          (L * (M * K'))
          (C + fun b ↦ ((seam (n := fun _ ↦ L ^ (k₀ + 1) * (L * (M * K'))) β b : ℝ) : ℂ)) =
          coarseTransportMap (torusCast (L ^ (k₀ + 1) * (L * (M * K')))) L (k₀ + 1)
            (L * (M * K')) C := by
        rw [map_add, coarseTransportMap_seam_eq_zero, add_zero]
      funext v
      exact Units.ext (by rw [coe_expPhaseC, coe_expPhaseC, hτ])
    simp only [chamberLocalDeterminant, localDeterminantC, h1, h2, h3]

/-- **FBM1's `Ẽ_k(X, ·)` at the step data does not see `seam β + dλ`** for angles with
`e^{i q β} = 1` and a real potential `λ`, at every level: the gauge invariance
(`chamberLocalDeterminant_gauge_of_cubeIndex`, on all links) and
`chamberLocalDeterminant_add_seam_of_exp_eq_one`. Hypotheses: odd `L` and the window conditions. -/
theorem chamberLocalDeterminant_add_seam_add_gradient (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K'))) (β : Set.powersetCard (Fin 3) 1 → ℝ)
    (hβ : ∀ I, Complex.exp (Complex.I * q * β I) = 1)
    (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ)
    (C : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    chamberLocalDeterminant ρ L M K' k m q X (C + fun b ↦
        ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) β b +
          (lam ((linkEquiv.symm b).1 +
            torusCast (L ^ k * (L * (M * K'))) (Pi.single (linkEquiv.symm b).2 1)) -
            lam (linkEquiv.symm b).1) : ℝ) : ℂ)) =
      chamberLocalDeterminant ρ L M K' k m q X C := by
  rw [← chamberLocalDeterminant_add_seam_of_exp_eq_one k m q X β hβ C]
  refine chamberLocalDeterminant_gauge_of_cubeIndex hL hLM hoddM h4 h3 k m q X (-lam)
    fun x μ _ ↦ ?_
  simp only [Pi.add_apply, Equiv.symm_apply_apply, Pi.neg_apply, torusCast_single]
  push_cast
  ring

/-- **`E^d = symmetrizedTerm Ẽ_k(X, ·)` at the step data does not see `seam β + dλ`** for angles
with `e^{i q β} = 1` and a real potential `λ` (`symmetrizedTerm_add_of_invariant`: the shift is
real, and `-(seam β + dλ) = seam (-β) + d(-λ)` is of the same kind). -/
theorem symmetrizedTerm_chamberLocalDeterminant_add_seam_add_gradient (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K'))) (β : Set.powersetCard (Fin 3) 1 → ℝ)
    (hβ : ∀ I, Complex.exp (Complex.I * q * β I) = 1)
    (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ)
    (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q X) (A + fun b ↦
        ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) β b +
          (lam ((linkEquiv.symm b).1 +
            torusCast (L ^ k * (L * (M * K'))) (Pi.single (linkEquiv.symm b).2 1)) -
            lam (linkEquiv.symm b).1) : ℝ) : ℂ)) =
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q X) A := by
  refine symmetrizedTerm_add_of_invariant (funext fun b ↦ Complex.conj_ofReal _)
    (fun C ↦ chamberLocalDeterminant_add_seam_add_gradient (ρ := ρ) hL hLM hoddM h4 h3 k m q X β hβ
      lam C) (fun C ↦ ?_) A
  have hneg : (C - fun b ↦
      ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) β b +
        (lam ((linkEquiv.symm b).1 +
          torusCast (L ^ k * (L * (M * K'))) (Pi.single (linkEquiv.symm b).2 1)) -
          lam (linkEquiv.symm b).1) : ℝ) : ℂ)) = C + fun b ↦
      ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) (-β) b +
        ((-lam) ((linkEquiv.symm b).1 +
          torusCast (L ^ k * (L * (M * K'))) (Pi.single (linkEquiv.symm b).2 1)) -
          (-lam) (linkEquiv.symm b).1) : ℝ) : ℂ) := by
    funext b
    simp only [Pi.sub_apply, Pi.add_apply, map_neg, Pi.neg_apply]
    push_cast
    ring
  rw [hneg]
  refine chamberLocalDeterminant_add_seam_add_gradient (ρ := ρ) hL hLM hoddM h4 h3 k m q X (-β)
    (fun I ↦ ?_) (-lam) C
  rw [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Complex.exp_neg, hβ, inv_one]

end Invariance

section Covariance

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **FBM1 Proposition 6.1, "covariant under the lattice step group", at the step data** (QED3.tex
31a47c5 l.8295–8296, the periodic statement), at every level `k`: for odd `L`, `L ∣ M`, `M / L` odd,
`3 M + L ≤ L M K'`, every symmetry `g = blockSymm (L^k M) r t` of the cubes (side `L^k M` sites)
and every total connection `B`, `E^d_k(X, φ_g* B) = E^d_k(g_c X, B)` with `g_c = blockSymm 1 r t`
on the cubes (`symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks` at
`k = 0`, `symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm` at `k ≥ 1`;
`cubeNeighbours_smul`). -/
theorem symmetrizedTerm_chamberLocalDeterminant_pullback_blockSymm (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod (L * K')))
    (B : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q X)
        (pullback ((blockSymm (L ^ k * M) r t).toLatticeIsometry
            (torusCast_single (L ^ k * (L * (M * K'))))).toFun
          ((blockSymm (L ^ k * M) r t).toLatticeIsometry
            (torusCast_single (L ^ k * (L * (M * K'))))).dirs
          ((blockSymm (L ^ k * M) r t).toLatticeIsometry
            (torusCast_single (L ^ k * (L * (M * K'))))).sign
          (fun μ ↦ torusCast (L ^ k * (L * (M * K'))) (Pi.single μ 1)) 1 B) =
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q
        (X.image (MulAction.toPerm (blockSymm 1 r t)))) B := by
  cases k with
  | zero =>
    rw [show L ^ 0 * M = M by rw [pow_zero, one_mul]]
    exact symmetrizedTerm_localDeterminantZero_levelZero_pullback_blockSymm_fromBlocks
      pauli_mul_add_pauli_mul _ ρ (L := L) (N' := M * K') (K := L * K') (sc := M) hL (by ring)
      hLM hoddM (by rw [pow_zero, one_mul]; exact h3) _ _ q r t _
      (MulAction.toPerm (blockSymm 1 r t)) (fun c ↦ cubeNeighbours_smul _ c) X B
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (NeZero.pos L) _
    have hdvd : L * L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * M := by
      rw [mul_comm L]
      exact mul_dvd_mul_left _ hLM
    have hodd : Odd (L ^ (k₀ + 1) * M / (L * L ^ (k₀ + 1))) := by
      rw [mul_comm L, Nat.mul_div_mul_left M L hpos]
      exact hoddM
    exact symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm
      pauli_mul_add_pauli_mul _ ρ (L := L) (N' := M * K') (K := L * K') (ℓ₁ := L ^ (k₀ + 1))
      (sc := L ^ (k₀ + 1) * M) (k₀ + 1) hL (by ring) (hL.mul hL.pow) hdvd hodd
      (by rw [pow_succ]; exact mul_dvd_mul_left _ hLM)
      (by
        rw [chartWidth_three_mul_div_two hdvd hodd,
          show 3 * (L ^ (k₀ + 1) * M) = L ^ (k₀ + 1) * (3 * M) by ring]
        exact Nat.mul_le_mul_left _ (by omega))
      _ _ _ q r t _ (MulAction.toPerm (blockSymm 1 r t)) (fun c ↦ cubeNeighbours_smul _ c) X B

/-- **`E^d_k` at the step data is covariant under the fine representative of every lattice
symmetry of level `k + 1`, with the character permuted** (QED3.tex 31a47c5 l.8295–8296,
"covariant under the lattice step group", at the boundary character of l.6428–6431; used at
l.12672–12673): for odd
`L`, the window conditions (`L ∣ M`, `M / L` odd, `4 L < M`, `3 M + L ≤ L M K'`), every level `k`,
every real character `α` (`χ_ν = e^{i q α {ν}} = ±1`), every signed permutation `r`, every `α'`
with `χ'_μ = χ_{σ μ}` (`σ = r.right`), every translation `a'`, every polymer `X` and every
connection `A`: `E^d_{k,α}(g_c X, g A) = E^d_{k,α'}(X, A)` with `g = blockSymm (L L^k M) r a'` on
the links of the level-`k` torus (`Extraction.connectionAct`) and `g_c = blockSymm L r a'` on the
cubes.
Proof: `g = blockSymm (L^k M) r t` with `t = L a' + c₀ - r c₀` and `g_c = blockSymm 1 r t`
(`blockSymm_mul_eq`, `blockSymm_one_fineTranslation`; odd `L^k M`); at a real character
`E^d = symmetrizedTerm Ẽ (A + A_χ)` (`chamberDeterminantTerm_eq_add_seam`); the periodic covariance
moves `g` to the pullback (`symmetrizedTerm_chamberLocalDeterminant_pullback_blockSymm`), which
undoes `connectionAct` (`pullback_connectionAct_equivCubicalCell`) and maps `A_χ` to
`seam α_g + dλ` (`exists_pullback_seam_eq_add_gradient`); `seam α_g - seam α'` has angles with
`e^{i q (α_g - α')} = χ_{σ μ}^{±1} χ_{σ μ}^{-1} = 1`, invisible together with `dλ`
(`symmetrizedTerm_chamberLocalDeterminant_add_seam_add_gradient`). -/
theorem chamberDeterminantTerm_connectionAct_blockSymm (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    {α α' : Set.powersetCard (Fin 3) 1 → ℝ} (hα : ∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1)
    (r : SignedPerm (Fin 3))
    (hα' : ∀ μ, Complex.exp (Complex.I * q * α' (Set.powersetCard.ofSingleton μ)) =
      Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton (r.right μ))))
    (a' : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' k m q α
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X)
        (Extraction.connectionAct (blockSymm (L * L ^ k * M) r a') A) =
      chamberDeterminantTerm ρ L M K' k m q α' X A := by
  have hα'2 : ∀ I, Complex.exp (Complex.I * q * α' I) ^ 2 = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hα' μ]
    exact hα _
  have hModd : Odd M := by
    obtain ⟨c, rfl⟩ := hLM
    rw [Nat.mul_div_cancel_left c (NeZero.pos L)] at hoddM
    exact hL.mul hoddM
  set t : Fin 3 → ℤ := (L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
    r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)) with ht
  have hg : blockSymm (L * L ^ k * M) r a' = blockSymm (L ^ k * M) r t := by
    rw [mul_assoc]
    exact blockSymm_mul_eq (hL.pow.mul hModd) hL r a'
  have hc : (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X =
      X.image (MulAction.toPerm (blockSymm 1 r t)) := by
    rw [ht, blockSymm_one_fineTranslation, Equiv.finsetCongr_apply, Finset.map_eq_image]
    rfl
  set N := L ^ k * (L * (M * K')) with hN
  obtain ⟨lam, hlam⟩ := exists_pullback_seam_eq_add_gradient (N := N) (blockSymm (L ^ k * M) r t) α
  set β : Set.powersetCard (Fin 3) 1 → ℝ := pullbackSeamAngle (blockSymm (L ^ k * M) r t) α - α'
    with hβdef
  have hβ : ∀ I, Complex.exp (Complex.I * q * β I) = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hβdef, Pi.sub_apply, pullbackSeamAngle_ofSingleton, blockSymm_right]
    have e₂ := hα' μ
    have e₁ := hα (Set.powersetCard.ofSingleton (r.right μ))
    generalize α (Set.powersetCard.ofSingleton (r.right μ)) = b₁ at e₁ e₂ ⊢
    generalize α' (Set.powersetCard.ofSingleton μ) = b₂ at e₂ ⊢
    rcases Int.units_eq_one_or (r.left (r.right μ)) with h | h
    · rw [h, show Complex.I * q * ((((1 : ℤˣ) : ℤ) : ℝ) * b₁ - b₂ : ℝ) =
          Complex.I * q * b₁ - Complex.I * q * b₂ by push_cast; ring,
        Complex.exp_sub, e₂, div_self (Complex.exp_ne_zero _)]
    · rw [h, show Complex.I * q * ((((-1 : ℤˣ) : ℤ) : ℝ) * b₁ - b₂ : ℝ) =
          -(Complex.I * q * b₁ + Complex.I * q * b₂) by push_cast; ring,
        Complex.exp_neg, Complex.exp_add, e₂, ← sq, e₁, inv_one]
  have hpb : pullback ((blockSymm (L ^ k * M) r t).toLatticeIsometry (torusCast_single N)).toFun
      ((blockSymm (L ^ k * M) r t).toLatticeIsometry (torusCast_single N)).dirs
      ((blockSymm (L ^ k * M) r t).toLatticeIsometry (torusCast_single N)).sign
      (fun μ ↦ torusCast N (Pi.single μ 1)) 1
      (fun b ↦ ((seam (n := fun _ ↦ N) α b : ℝ) : ℂ)) =
      (fun b ↦ ((seam (n := fun _ ↦ N) α' b : ℝ) : ℂ)) + fun b ↦
        ((seam (n := fun _ ↦ N) β b + (lam ((linkEquiv.symm b).1 +
          torusCast N (Pi.single (linkEquiv.symm b).2 1)) - lam (linkEquiv.symm b).1) : ℝ) :
            ℂ) := by
    funext b
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective b
    rw [hlam x μ, Pi.add_apply, Equiv.symm_apply_apply, hβdef, map_sub, Pi.sub_apply]
    dsimp only
    push_cast
    ring
  rw [hg, hc, chamberDeterminantTerm_eq_add_seam hα, chamberDeterminantTerm_eq_add_seam hα'2,
    ← symmetrizedTerm_chamberLocalDeterminant_pullback_blockSymm hL hLM hoddM h3 k m q r t X,
    map_add, pullback_connectionAct_equivCubicalCell, hpb, ← add_assoc]
  exact symmetrizedTerm_chamberLocalDeterminant_add_seam_add_gradient hL hLM hoddM h4 h3 k m q X β
    hβ lam _

/-- **The lattice clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8624–8651 at level
`k + 1`; the source's argument l.12672–12673, "The lattice symmetry permutes the reblocking
summands") at the step data, every level `k`, every real character `α_χ` and every level-`(k+1)`
lattice symmetry `g = blockSymm (L L^k M) r a'` whose permutation part preserves the character
(`χ_{σ μ} = χ_μ`; every `r` at the step's uniform antiperiodic character, every coordinate sign
action at every real character), every generator substitution `a`, generator map `f`, family `𝒳`
of fine polymers invariant under `blockSymm L r a'` and every domain. No premise that is another
theorem's conclusion: the premise `hEd` of
`isLatticeCovariant_reblockFamily_determinantShift_of_forall` is
`chamberDeterminantTerm_connectionAct_blockSymm` at `α' = α`. Hypotheses: odd `L` and the window
conditions (witness `chamberDeterminantStep_window_sq`). -/
theorem isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm (hL : Odd L)
    (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K'))
    (k : ℕ) (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) {G J : Type*}
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (a : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (r : SignedPerm (Fin 3))
    (hr : ∀ μ, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton (r.right μ))) =
      Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton μ)))
    (a' : Fin 3 → ℤ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    Extraction.IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a')).finsetCongr
      (Extraction.connectionPairAct (blockSymm (L * L ^ k * M) r a')) a dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) :=
  isLatticeCovariant_reblockFamily_determinantShift_of_forall hL k m q αχ f a r a' 𝒳 h𝒳 dom
    fun X _ A ↦ chamberDeterminantTerm_connectionAct_blockSymm hL hLM hoddM h4 h3 k m q hχ r
      (fun μ ↦ (hr μ).symm) a' X A

/-- **The lattice clause for RN1's group** (QED3.tex 31a47c5 l.8625–8627: `g̃ = (S, a)` acts by the
coordinate sign action `r(S)`, no permutation of the directions): at `r.right = 1` the clause of
`isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm` holds at every real
character — the reflections map `A_χ` to `-A_χ + dλ`, and `-A_χ ≡ A_χ` at `χ = ±1`. This is the
form of the premise `hlat` of `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`. -/
theorem isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one
    (hL : Odd L) (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M)
    (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) {G J : Type*}
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (a : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (r : SignedPerm (Fin 3))
    (hr : r.right = 1) (a' : Fin 3 → ℤ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    Extraction.IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a')).finsetCongr
      (Extraction.connectionPairAct (blockSymm (L * L ^ k * M) r a')) a dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) :=
  isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm hL hLM hoddM h4 h3 k m
    q hχ f a r (fun μ ↦ by rw [hr, Equiv.Perm.one_apply]) a' 𝒳 h𝒳 dom

end Covariance

section Witness

/-- **The permuted character exists** (witness of the character hypothesis `hα'` of
`chamberDeterminantTerm_connectionAct_blockSymm`): for every `α` and signed permutation `r`,
`α' I = α (σ I)` (`σ = r.right` on the singletons) has `χ'_μ = χ_{σ μ}`. -/
theorem exists_comp_right_character (q : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (r : SignedPerm (Fin 3)) :
    ∃ α' : Set.powersetCard (Fin 3) 1 → ℝ, ∀ μ,
      Complex.exp (Complex.I * q * α' (Set.powersetCard.ofSingleton μ)) =
        Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton (r.right μ))) :=
  ⟨fun I ↦ α (Set.powersetCard.ofSingleton (r.right (Set.powersetCard.ofSingleton.symm I))),
    fun μ ↦ by simp only [Equiv.symm_apply_apply]⟩

/-- **The step's antiperiodic character is real and invariant under every signed permutation**
(witness of the hypotheses `hχ`, `hr` of
`isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm`; QED3.tex 31a47c5
l.948–949: `χ(nk) = (-1)^{k₁+k₂+k₃}`): at every charge `q ≠ 0` the constant angle `α = π / q` has
`χ_ν = e^{i π} = -1` in every direction, `χ_ν² = 1`, and `χ_{σ μ} = χ_μ` for every `r`. -/
theorem exists_antiperiodic_character_comp_right {q : ℝ} (hq : q ≠ 0) :
    ∃ α : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * α I) = -1) ∧
      (∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1) ∧
      ∀ (r : SignedPerm (Fin 3)) (μ : Fin 3),
        Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton (r.right μ))) =
          Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton μ)) := by
  have h1 : Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    rw [show Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast
      field_simp]
    exact Complex.exp_pi_mul_I
  exact ⟨fun _ ↦ Real.pi / q, fun _ ↦ h1, fun _ ↦ by rw [h1]; norm_num, fun _ _ ↦ rfl⟩

end Witness

end AbelianGauge
