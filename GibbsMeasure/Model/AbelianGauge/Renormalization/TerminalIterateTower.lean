/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalIterate

/-!
# The iterated terminal density of the tower itself

The reduction `towerFineDensity_eq_of_integratedStep` of QED3.tex 31a47c5 thm:term-density,
eq:term-iterated-density (l.14140–14148) takes the integrated step at every level, the
level-zero step, `y_0 = w_N` and the domain preservation as premises, on an abstract family of
level densities. This file shows that these premises are jointly satisfiable at **every number
`t` of levels and every external field `a`** (so beyond one level and at a nonzero external
field): the tower's own iterated box densities, `Y d = Y_{t-d, n_d}((L^{t-d})^{1/2} ·)` on the
block torus `n_d = towerSize L N d` with the relabelled external field, satisfy all of them with
`Dom = univ`, through the one-step recursion in the units of the step
(`towerFineDensity_succ_rpow_smul`).

* `towerFineDensity_rpow_smul_eq_fineWeight_of_eq_zero`: the density of `i = 0` levels, for a
  propositional `i = 0` and a heterogeneously equal external field.
* `towerFineDensity_rpow_smul_eq_setIntegral_of_eq_succ`: the one-step recursion for a
  propositional `i = k + 1`, radii `qb` and `qb'` related by a shift, and heterogeneously equal
  external fields.
* `exists_integratedStep_eq_towerFineDensity`: the witness; it applies the reduction.

This is a witness of the reduction, not its instance at the terminal functions
`chamberTerminalDensity` of the trajectory (owed).

## References

* QED3.tex 31a47c5 thm:term-density l.14140–14244.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

section Tower

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The iterated density of a propositional zero number of levels** is the fine weight
(QED3.tex 31a47c5 l.14193): for `i = 0` and an external field `a` heterogeneously equal to
`a'`, `Y_{i, N}((L^i)^{1/2} B) = w_N(B + a')`. -/
theorem towerFineDensity_rpow_smul_eq_fineWeight_of_eq_zero {i : ℕ} (h : i = 0) (N : ℕ)
    [NeZero N] (qb : Fin i → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N i)) (Fin 3) → ℂ)
    (a' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (ha : HEq a a')
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b i N qb εv q M m a (((L : ℝ) ^ i) ^ (1 / 2 : ℝ) • B) =
      fineWeight (ZMod.torusCast N) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a') := by
  subst h
  have hB : ((L : ℝ) ^ 0) ^ (1 / 2 : ℝ) • B = B := by simp
  rw [hB, towerFineDensity_zero γ w ρ b N qb εv q M m a B, eq_of_heq ha]

/-- **The one-step recursion for a propositional number of levels** (QED3.tex 31a47c5
l.14175–14181 in the units of the step): for `i = k + 1`, radii `qb` of the `i` levels whose
first entry is `r₀` and whose shift is `qb'`, and heterogeneously equal external fields,
`Y_{i, N}((L^i)^{1/2} A') = ∫_{[-r₀, r₀]} Y_{k, L N}((L^k)^{1/2} A_k(ζ)) dμ_I(ζ)`. -/
theorem towerFineDensity_rpow_smul_eq_setIntegral_of_eq_succ {i k : ℕ} (h : i = k + 1)
    (N : ℕ) [NeZero N] (qb : Fin i → ℝ) (qb' : Fin k → ℝ) (r₀ : ℝ)
    (hq₀ : ∀ j : Fin i, (j : ℕ) = 0 → qb j = r₀)
    (hq : ∀ (j : Fin i) (j' : Fin k), (j : ℕ) = j' + 1 → qb j = qb' j') (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N i)) (Fin 3) → ℂ)
    (a' : LatticeLink (Fin 3 → ZMod (towerSize L (L * N) k)) (Fin 3) → ℂ) (ha : HEq a a')
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b i N qb εv q M m a (((L : ℝ) ^ i) ^ (1 / 2 : ℝ) • A') =
      ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r₀) r₀,
        towerFineDensity L γ w ρ b k (L * N) qb' εv q M m a'
          (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • chamberBlockField L N k b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  subst h
  have h0 : qb 0 = r₀ := hq₀ 0 (by simp)
  have ht : Fin.tail qb = qb' := funext fun j ↦ hq j.succ j (Fin.val_succ j)
  rw [towerFineDensity_succ_rpow_smul γ w ρ b k N qb εv q M m a A', h0, ht,
    eq_of_heq ((heq_eqRec_complexLinkField (towerSize_succ' k) a).trans ha)]

/-- **Witness of `towerFineDensity_eq_of_integratedStep` at every number of levels and every
external field** (in particular `t ≥ 2` and `a ≠ 0`): the tower's own iterated box densities
`Y d = Y_{t-d, n_d}((L^{t-d})^{1/2} ·)` (`n_d = towerSize L N d`, radii `r (d + j)`, the external
field relabelled to `n_d`; zero for `d > t`) satisfy the integrated step at every level `≥ 1`,
the level-zero step and `y_0 = w_N`, with `Dom = univ` (the domain preservation is trivial); the
reduction then gives `Y 0 A = Y_{t, N}((L^t)^{1/2} A)`. Every premise is discharged by the
one-step recursion `towerFineDensity_succ_rpow_smul`. -/
theorem exists_integratedStep_eq_towerFineDensity (t N : ℕ) [NeZero N] (r : ℕ → ℝ)
    (εv q M m : ℝ) (a : LatticeLink (Fin 3 → ZMod (towerSize L N t)) (Fin 3) → ℂ) :
    ∃ Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ,
      (∀ d, d + 1 < t → ∀ A', Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∧
      (∀ d, d + 1 = t → ∀ A', Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) 0 b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ∧
      (∀ B, Y t B = fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m
        ((fun l ↦ (B l : ℂ)) + a)) ∧
      ∀ A, Y 0 A = towerFineDensity L γ w ρ b t N (fun j ↦ r j) εv q M m a
        (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  have hc : ∀ d, d ≤ t → towerSize L N t = towerSize L (towerSize L N d) (t - d) :=
    fun d hd ↦ by
      simp only [towerSize_eq]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  set Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ :=
    fun d A' ↦ if h : d ≤ t then towerFineDensity L γ w ρ b (t - d) (towerSize L N d)
      (fun j ↦ r (d + j)) εv q M m
      (hc d h ▸ a : LatticeLink (Fin 3 → ZMod (towerSize L (towerSize L N d) (t - d))) (Fin 3) →
        ℂ)
      (((L : ℝ) ^ (t - d)) ^ (1 / 2 : ℝ) • A') else 0 with hY
  have hstep : ∀ d, d < t → ∀ A', Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      Y (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro d hd A'
    rw [show t - 1 - d = t - (d + 1) by omega]
    simp only [hY, dite_eq_left hd.le, dite_eq_left (show d + 1 ≤ t from hd)]
    refine towerFineDensity_rpow_smul_eq_setIntegral_of_eq_succ γ w ρ b (i := t - d)
      (k := t - (d + 1)) (by omega) (towerSize L N d) (fun j ↦ r (d + j))
      (fun j ↦ r (d + 1 + j)) (r d) (fun j hj ↦ by simp [hj])
      (fun j j' hj ↦ congrArg r (by omega)) εv q M m _ _ ?_ A'
    exact (heq_eqRec_complexLinkField _ a).trans (heq_eqRec_complexLinkField _ a).symm
  have hY₀ : ∀ B, Y t B = fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m
      ((fun l ↦ (B l : ℂ)) + a) := by
    intro B
    simp only [hY, dite_eq_left (le_refl t)]
    exact towerFineDensity_rpow_smul_eq_fineWeight_of_eq_zero γ w ρ b (Nat.sub_self t) _ _ εv q
      M m _ a (heq_eqRec_complexLinkField _ a) B
  have hIN₀ : ∀ d, d + 1 = t → ∀ A', Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      Y (d + 1) (chamberBlockField L (towerSize L N d) 0 b A' ζ)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro d hd A'
    have h := hstep d (by omega) A'
    rwa [show t - 1 - d = 0 by omega] at h
  refine ⟨Y, fun d hd A' ↦ hstep d (by omega) A', hIN₀, hY₀, fun A ↦ ?_⟩
  exact towerFineDensity_eq_of_integratedStep γ w ρ b t N Y (fun _ ↦ Set.univ) r εv q M m a
    (fun d hd A' _ ↦ hstep d (by omega) A') (fun d hd A' _ ↦ hIN₀ d hd A')
    (fun B _ ↦ hY₀ B) (fun _ _ _ _ _ _ ↦ Set.mem_univ _) A (Set.mem_univ _)

end Tower

end AbelianGauge
