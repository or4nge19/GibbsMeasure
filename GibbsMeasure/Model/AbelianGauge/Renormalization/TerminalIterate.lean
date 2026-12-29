/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepUnits

/-!
# The iterated terminal density as a reduction on the integrated step

QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148): for every
`A ∈ Dom_k`, `Y_*^x(A; 𝒞_*) = ∫ ∏_{j<k} (1_{Box_j}(ζ_j) dμ_I(ζ_j)) w_N(A_0^↓(A, ζ) + a)`. The
print's proof (l.14166–14198) iterates the exact integrated step
`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`
(l.14175–14181) from `y_0^x(A_0; a) = w_N(A_0 + a)` (l.14092–14095, l.14193), the domains being
preserved by prop:photon-domain-preservation (l.14166–14171).

`towerFineDensity_eq_of_integratedStep` is that iteration as a **REDUCTION, NOT the source
statement**. The integrated densities are an abstract family `Y d`, indexed by the depth `d`
below the terminal level (`d = 0` the terminal level `k = t`, `d = t` the fine level `0`), on the
block tori `(ℤ/towerSize L N d)³` (the tower's own index); the external field of each level is
part of its density. Its premises, named first:
* `hIN`: the integrated step at the levels `j = t - 1 - d ≥ 1`, in the shape of the conclusion
  of the frozen typing (IN) of lanes C9 / C9-B (`lanes/c9det/r7/ExIn.lean`): the step field
  `chamberBlockField`, the box `∏ [-p, p]`, the unnormalised standard Gaussian; OWED by the
  step lanes (it is not thm:rgnl-current-step);
* `hIN₀`: the level-zero integrated step (`j = 0`: the step that integrates the `192 n³`
  weighted chamber pairs, l.14187–14189); OWED (lane C9-B);
* `hY₀`: `y_0 = w_N` on the fine level (l.14092–14095); OWED: the bridge of the level-zero
  Berezin integral to the fine weight, where the level-zero element carries the factor of its
  normalisation (label L9 of review RV112);
* `hP`: the downward step preserves the domains on the boxes (prop:photon-domain-preservation;
  at the step data it is `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField`).
The conclusion is the identity with the iterated box density `towerFineDensity` at the tower
field `(L^t)^{1/2} A` of the printed terminal field `A` (the units of `TowerStepUnits`). No
integrability premise is needed: the identities hold pointwise on the boxes.

The system's data (sides, level data, kernel families, native or projected) are in the family:
nothing here fixes the kernel system of the step.

* `heq_eqRec_complexLinkField`: relabelling the side of a complex link field is heterogeneously
  the identity.
* `towerFineDensity_eq_of_integratedStep_depth`: the iteration at every depth.
* `towerFineDensity_eq_of_integratedStep`: the reduction of eq:term-iterated-density.
* `setIntegral_fineWeight_chamberBlockField_eq_towerFineDensity`: the one-level instance at
  `a = 0`, with every premise discharged (a witness that the premises are jointly satisfiable).

## References

* QED3.tex 31a47c5 thm:term-density l.14140–14244; §subsec:term-photon-tower l.13831–13931.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

/-- **Relabelling the side of a complex link field is heterogeneously the identity.** -/
theorem heq_eqRec_complexLinkField {M M' : ℕ} (h : M = M')
    (x : LatticeLink (Fin 3 → ZMod M) (Fin 3) → ℂ) :
    HEq (h ▸ x : LatticeLink (Fin 3 → ZMod M') (Fin 3) → ℂ) x := by
  subst h
  rfl

section Iterate

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The iteration of the integrated step at every depth**: under the step identities `hstep`
at every depth `d < t` (at the level `t - 1 - d`), the domain preservation `hP` and `y_0 = w_N`
(`hY₀`), the density at depth `d` is the iterated box density of the `i = t - d` levels below it,
for any relabelling `a'` of the external field. -/
theorem towerFineDensity_eq_of_integratedStep_depth (t N : ℕ) [NeZero N]
    (Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N t)) (Fin 3) → ℂ)
    (hstep : ∀ d, d < t → ∀ A' ∈ Dom d,
      Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hY₀ : ∀ B ∈ Dom t, Y t B =
      fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a))
    (hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ ∈ Dom (d + 1)) :
    ∀ i d, d + i = t → ∀ qb : Fin i → ℝ, (∀ j, qb j = r (d + j)) →
      ∀ a' : LatticeLink (Fin 3 → ZMod (towerSize L (towerSize L N d) i)) (Fin 3) → ℂ,
        HEq a' a → ∀ A ∈ Dom d,
          Y d A = towerFineDensity L γ w ρ b i (towerSize L N d) qb εv q M m a'
            (((L : ℝ) ^ i) ^ (1 / 2 : ℝ) • A) := by
  intro i
  induction i with
  | zero =>
    intro d hd qb _ a' ha' A hA
    have hdt : d = t := by omega
    subst hdt
    have h1 : ((L : ℝ) ^ 0) ^ (1 / 2 : ℝ) • A = A := by simp
    rw [h1, hY₀ A hA, towerFineDensity_zero γ w ρ b (towerSize L N d) qb εv q M m a' A,
      eq_of_heq ha']
  | succ i ih =>
    intro d hd qb hqb a' ha' A hA
    have hdt : d < t := by omega
    have hti : t - 1 - d = i := by omega
    have hs := hstep d hdt A hA
    rw [hti] at hs
    have hq0 : qb 0 = r d := (hqb 0).trans (by simp)
    rw [hs, towerFineDensity_succ_rpow_smul γ w ρ b i (towerSize L N d) qb εv q M m a' A, hq0]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun ζ hζ ↦ ?_
    have hP' := hP d hdt A hA ζ hζ
    rw [hti] at hP'
    refine ih (d + 1) (by omega) (Fin.tail qb)
      (fun j ↦ (hqb j.succ).trans (congrArg r (by rw [Fin.val_succ]; omega))) _ ?_ _ hP'
    exact (heq_eqRec_complexLinkField _ _).trans ha'

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148),
on the integrated step at every level `≥ 1` (`hIN`, the shape of the frozen (IN)), the
level-zero integrated step (`hIN₀`), `y_0 = w_N` (`hY₀`, l.14092–14095) and the domain
preservation (`hP`)** — NOT the source statement: the integrated densities `Y d` of the levels
`t - d` are an abstract family (their identification with `chamberTerminalDensity` along the
trajectory, and the transport of the frozen typing's sides `L (M K'_j)` to `towerSize L N d`,
are the instances, owed). Conclusion: for every terminal `A ∈ Dom 0`,
`Y_0(A) = Y_{t, N}((L^t)^{1/2} A)`, the iterated box density `towerFineDensity` of the print's
right side at the tower field of `A`, with the box radii `r d` of the levels `t - 1 - d`. -/
theorem towerFineDensity_eq_of_integratedStep (t N : ℕ) [NeZero N]
    (Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N t)) (Fin 3) → ℂ)
    (hIN : ∀ d, d + 1 < t → ∀ A' ∈ Dom d,
      Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hIN₀ : ∀ d, d + 1 = t → ∀ A' ∈ Dom d,
      Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) 0 b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hY₀ : ∀ B ∈ Dom t, Y t B =
      fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a))
    (hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ ∈ Dom (d + 1)) :
    ∀ A ∈ Dom 0, Y 0 A = towerFineDensity L γ w ρ b t N (fun j ↦ r j) εv q M m a
      (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  have hstep : ∀ d, d < t → ∀ A' ∈ Dom d,
      Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        Y (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro d hd A' hA'
    rcases Nat.lt_or_ge (d + 1) t with h | h
    · exact hIN d h A' hA'
    · have h2 : t - 1 - d = 0 := by omega
      rw [h2]
      exact hIN₀ d (by omega) A' hA'
  intro A hA
  exact towerFineDensity_eq_of_integratedStep_depth γ w ρ b t N Y Dom r εv q M m a hstep hY₀ hP
    t 0 (zero_add t) (fun j ↦ r j) (fun j ↦ congrArg r (zero_add _).symm) a HEq.rfl A hA

/-- **The one-level instance at `a = 0`, every premise discharged** (the witness of
`towerFineDensity_eq_of_integratedStep` at `t = 1`, `Dom = univ`, `Y 0` the box integral of the
fine weight at the level-zero step field, `Y 1` the fine weight): the box integral of the fine
weight at `A_0^min(A) + Sq_0 ζ` is the iterated density of one level at `L^{1/2} A`. -/
theorem setIntegral_fineWeight_chamberBlockField_eq_towerFineDensity (N : ℕ) [NeZero N]
    (p εv q M m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p) p,
        fineWeight (ZMod.torusCast (towerSize L N 1)) γ w ρ εv q M m
          (fun l ↦ (chamberBlockField L N 0 b A ζ l : ℂ))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      towerFineDensity L γ w ρ b 1 N (fun _ ↦ p) εv q M m 0 (((L : ℝ) ^ 1) ^ (1 / 2 : ℝ) • A) := by
  refine towerFineDensity_eq_of_integratedStep γ w ρ b 1 N
    (fun d ↦ Nat.casesOn
      (motive := fun d ↦ (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ) d
      (fun A₀ ↦ ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p) p,
        fineWeight (ZMod.torusCast (towerSize L N 1)) γ w ρ εv q M m
          (fun l ↦ (chamberBlockField L N 0 b A₀ ζ l : ℂ))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
      (fun d' B ↦ fineWeight (ZMod.torusCast (towerSize L N (d' + 1))) γ w ρ εv q M m
        (fun l ↦ (B l : ℂ))))
    (fun _ ↦ Set.univ) (fun _ ↦ p) εv q M m 0 (fun d hd ↦ absurd hd (by omega)) ?_ ?_
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) A (Set.mem_univ _)
  · intro d hd A' _
    obtain rfl : d = 0 := by omega
    rfl
  · intro B _
    exact (congrArg (fineWeight (ZMod.torusCast (towerSize L N 1)) γ w ρ εv q M m)
      (add_zero _)).symm

end Iterate

end AbelianGauge
