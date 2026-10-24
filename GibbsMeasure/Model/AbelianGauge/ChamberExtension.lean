/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination
public import GibbsMeasure.Model.AbelianGauge.CubicBackground
public import GibbsMeasure.Model.AbelianGauge.CubicIsometry
public import GibbsMeasure.Specification.RandomField.TorusMirror
public import GibbsMeasure.Specification.InfiniteVolumeReflectionPositivity

/-!
# The cubic chamber laws on `ℤ³` and their infinite-volume limits

The field strength of the photon–chamber-fermion law on the antiperiodic cubic torus `(ℤ/2N)³`
(Pauli Clifford family, background `cubicBackground` with flux `1` in every direction) is
`cubicChamberFieldLaw`; its periodic extension to the plaquettes of `ℤ³` is
`chamberExtensionLaw` ([LP1] §1, the law `μ_n` for even sides `n = 2N`). This file proves the
finite-volume inputs of a volume limit and passes them to every weak limit:

* `ae_coboundary_chamberExtensionLaw_eq_zero`: the law is carried by closed cochains, `dF = 0`;
* `eventually_lintegral_exp_pairing_chamberExtensionLaw_le`: for each finitely supported `β`,
  `∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}` once the support of `β` embeds in the torus (C10's torus Gaussian
  domination `isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground`);
* `measurePreserving_pullback_chamberExtensionLaw`: invariance under every lattice isometry
  `x ↦ σ_s x + a` of `ℤ³` (`map_pullback_map_fieldStrength_chamberLaw_cubic`);
* `measurePreserving_neg_chamberExtensionLaw`: invariance under `F ↦ -F`;
* `eventually_isReflectionPositiveOn_chamberExtensionLaw_site`, `…_link`: eventual reflection
  positivity at the coordinate mirrors `x_μ = 0` and `x_μ = -1/2` (C9's torus positivity);
* `chamberExtensionLaw_limit`: every weak limit along sides `2 N n → ∞` is Gaussian dominated
  with constant `1/2`, closed, invariant under the lattice isometries and `F ↦ -F`, and reflection
  positive at the coordinate site and link mirrors ([LP1] Theorem A(i), (ii), and (iii) for the
  coordinate families).

The diagonal and antidiagonal families of [LP1] Theorem A(iii) are not carried by the cubic tori;
[LP1] §10 reaches them by comparison with reflected perturbations on adapted tori. This file does
not construct the comparison families; it reduces the nine-mirror statement to one of them:
`chamberExtensionLaw_limit_diagonal_of_isComparisonFamily` takes, as a hypothesis, a comparison
family (`RandomField.IsComparisonFamily`) at the single diagonal mirror `x₀ = x₁` for every real
trigonometric polynomial, and gives reflection positivity of every weak limit at all six diagonal
and six antidiagonal mirrors through `0`
(`RandomField.mem_reflectionPositiveLaws_of_isComparisonFamily` and conjugation by signed
permutations, `exists_isConjugateMirror_diagonal`, `exists_isConjugateMirror_antidiagonal`).

Searched: the carrier (`GibbsMeasure-carrier` 3ad8b93b, re-checked at 22de68b4:
`Model/AbelianGauge`, `Specification/RandomField/{PeriodicExtension,TorusMirror}`,
`Specification/InfiniteVolumeReflectionPositivity`), GibbsMeasure `mc3` 5700da9 and lgt
`pin-v4.34.1` for a periodic extension of the chamber field-strength law or a limit theorem for
it: the generic periodic-extension and limit lemmas exist, the chamber-law instance does not.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §1 and Theorem A.
-/

@[expose] public section

open MeasureTheory CubicalCochain Filter Set Topology MeasureTheory.GibbsMeasure LatticeGauge

open scoped ENNReal NNReal

namespace CubicalCochain

/-- **A finite set of cells embeds in the cubic tori of large side.** -/
theorem eventually_injOn_torusCell_cubicTorusProj {d k : ℕ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (s : Finset (CubicalCell (Fin d → ℤ) (Fin d) k)) :
    ∀ᶠ n in atTop, Set.InjOn (RandomField.torusCell (cubicTorusProj (N n)) k)
      (s : Set (CubicalCell (Fin d → ℤ) (Fin d) k)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ c ∈ s, ∀ c' ∈ s, ∀ i, (c.site i - c'.site i).natAbs ≤ B :=
    ⟨s.sup fun c ↦ s.sup fun c' ↦ Finset.univ.sup fun i ↦ (c.site i - c'.site i).natAbs,
      fun c hc c' hc' i ↦ (Finset.le_sup (f := fun i ↦ (c.site i - c'.site i).natAbs)
        (Finset.mem_univ i)).trans ((Finset.le_sup (f := fun c' ↦ Finset.univ.sup fun i ↦
          (c.site i - c'.site i).natAbs) hc').trans (Finset.le_sup (f := fun c ↦ s.sup fun c' ↦
            Finset.univ.sup fun i ↦ (c.site i - c'.site i).natAbs) hc))⟩
  filter_upwards [hN.eventually_ge_atTop (B + 1)] with n hn c hc c' hc' h
  have hsite : c.site = c'.site := by
    funext i
    have hi := congrFun (congrArg CubicalCell.site h) i
    simp only [RandomField.torusCell, cubicTorusProj] at hi
    have hdvd : ((2 * N n : ℕ) : ℤ) ∣ c.site i - c'.site i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hi.symm
    have hlt : |c.site i - c'.site i| < ((2 * N n : ℕ) : ℤ) := by
      have := hB c hc c' hc' i
      rw [abs_lt]
      push_cast
      constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    omega
  have hdirs := congrArg CubicalCell.dirs h
  simp only [RandomField.torusCell] at hdirs
  cases c; cases c'
  simp_all

end CubicalCochain

namespace AbelianGauge

section Torus

variable (w : Fin 4 → ℝ) (ρ M r : ℝ) (N : ℕ) [NeZero N]

/-- The field-strength law of the chamber law on the antiperiodic cubic torus `(ℤ/2N)³`, with the
Pauli Clifford family. -/
noncomputable def cubicChamberFieldLaw :
    Measure (CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 2 → ℝ) :=
  (chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M (cubicBackground (fun _ ↦ 2 * N) 1)
    r).map (fieldStrength _ r 1)

/-- **The cubic chamber law on `ℤ³`** ([LP1] `μ_n`): the field strength of the
photon–chamber-fermion law on the antiperiodic cubic torus `(ℤ/2N)³`, periodically extended to the
plaquettes of `ℤ³`. -/
noncomputable def chamberExtensionLaw : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) :=
  (cubicChamberFieldLaw w ρ M r N).map (RandomField.periodicExtension (cubicTorusProj N) 2)

variable {w ρ M r N}

/-- **The cubic chamber law is closed**: `dF = 0` almost surely. -/
theorem ae_coboundary_chamberExtensionLaw_eq_zero :
    ∀ᵐ u ∂chamberExtensionLaw w ρ M r N, coboundary (fun i ↦ Pi.single i 1) 2 u = 0 := by
  have hS : MeasurableSet {u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ |
      coboundary (fun i ↦ Pi.single i 1) 2 u = 0} :=
    (RandomField.isClosed_setOf_coboundary_eq_zero 2).measurableSet
  rw [chamberExtensionLaw,
    ae_map_iff (RandomField.measurable_periodicExtension _ 2).aemeasurable hS,
    cubicChamberFieldLaw]
  refine (ae_map_iff measurable_fieldStrength.aemeasurable
    ((RandomField.measurable_periodicExtension _ 2) hS)).2 (ae_of_all _ fun c ↦ ?_)
  refine RandomField.coboundary_periodicExtension_eq_zero
    (fun x i ↦ cubicTorusProj_add_single N x i) ?_
  have h := coboundary_fieldStrength (e := fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) c
  rw [cubicTorusProjHom_steps 3 N]
  exact h

omit [NeZero N] in
/-- The antiperiodic background is real: `τ⁻¹ = τ`. -/
theorem cubicBackground_inv_eq (c : Set.powersetCard (Fin 3) 1 → ℤ) :
    (cubicBackground (fun _ : Fin 3 ↦ 2 * N) c)⁻¹ = cubicBackground (fun _ ↦ 2 * N) c := by
  have h1 : (-1 : Circle)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  funext b
  simp only [Pi.inv_apply, cubicBackground]
  rw [← inv_zpow, h1]

/-- **The cubic chamber law is a probability measure** for nonzero weights and `ρ² ≠ 1`. -/
theorem isProbabilityMeasure_chamberExtensionLaw (hr : 0 < r) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) : IsProbabilityMeasure (chamberExtensionLaw w ρ M r N) := by
  have := isProbabilityMeasure_chamberLaw (cubicTorusProjHom 3 N) Matrix.pauli w ρ M
    (cubicBackground (fun _ ↦ 2 * N) 1) hr Matrix.pauli_mul_add_pauli_mul hw hρ
  unfold chamberExtensionLaw cubicChamberFieldLaw
  infer_instance

/-- **Gaussian domination on the torus** ([LP] Proposition `thm:slab-gaussian`, C10): the
field-strength law of the cubic chamber law has `∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}`. -/
theorem isGaussianDominated_cubicChamberFieldLaw (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (hρ : |ρ| < 1) : RandomField.IsGaussianDominated (1 / 2) (cubicChamberFieldLaw w ρ M r N) :=
  isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground (m := fun _ ↦ 2 * N)
    Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne')
    (hw 0).le (hw _).le hρ M hr (l := [0, 1, 2]) (by decide) (by decide)
    (fun μ _ ↦ by have := NeZero.ne N; omega)

/-- **Invariance of the cubic chamber law on `ℤ³` under the lattice isometries**
`x ↦ σ_s x + a` ([LP1] §3.1): the torus law of the antiperiodic character is invariant under the
isometry of the torus covering it (`map_pullback_map_fieldStrength_chamberLaw_cubic`), and the
invariance passes to the periodic extension (`RandomField.MeasurePreserving.map_periodicExtension`).
-/
theorem measurePreserving_pullback_chamberExtensionLaw (hr : 0 < r) (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → ℤˣ) (a : Fin 3 → ℤ) :
    MeasurePreserving (⇑(pullback (R := ℝ) (fun x ↦ signedPerm σ s x + a) σ s
        (fun i ↦ Pi.single i 1) 2))
      (chamberExtensionLaw w ρ M r N) (chamberExtensionLaw w ρ M r N) := by
  set g : AffineSignedPerm (Fin 3) := AffineSignedPerm.ofIsometry σ s a with hg
  have hT := map_pullback_map_fieldStrength_chamberLaw_cubic (σ := Matrix.pauli)
    Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul w ρ M (fun _ ↦ 2 * N)
    (fun _ ↦ 2 * N) g (fun _ ↦ rfl) 1 hr (n := 2)
  have hc : (fun I ↦ (1 : Set.powersetCard (Fin 3) 1 → ℤ)
      (Set.powersetCard.map 1 g.right.right.toEmbedding I)) = 1 := rfl
  rw [hc] at hT
  have hdirs : (cubicIsometry (fun _ : Fin 3 ↦ 2 * N) (fun _ ↦ 2 * N) g fun _ ↦ rfl).dirs = σ :=
    rfl
  have hsign : (cubicIsometry (fun _ : Fin 3 ↦ 2 * N) (fun _ ↦ 2 * N) g fun _ ↦ rfl).sign = s := by
    funext i
    rw [cubicIsometry_sign]
    exact congrFun (AffineSignedPerm.signs_ofIsometry σ s a) i
  have hstep : ∀ φ : (Fin 3 → ZMod (2 * N)) → Fin 3 → ZMod (2 * N),
      pullback (R := ℝ) φ σ s (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 2 * N) (Pi.single μ 1))
        (1 + 1) = pullback φ σ s (Pi.single · 1) 2 := fun φ ↦ by rw [← cubicProjHom_steps]
  rw [hdirs, hsign, hstep] at hT
  have hTm : MeasurePreserving (⇑(pullback (R := ℝ)
      (cubicIsometry (fun _ : Fin 3 ↦ 2 * N) (fun _ ↦ 2 * N) g fun _ ↦ rfl).toFun σ s
        (Pi.single · 1) 2)) (cubicChamberFieldLaw w ρ M r N) (cubicChamberFieldLaw w ρ M r N) :=
    ⟨(continuous_pullback _ σ s 2).measurable, hT⟩
  refine RandomField.MeasurePreserving.map_periodicExtension
    (fun x i ↦ cubicTorusProj_add_single N x i) (fun x ↦ ?_)
    (continuous_pullback (isometry σ s a) σ s 2).measurable hTm
  have := cubicIsometry_cubicProjHom (fun _ : Fin 3 ↦ 2 * N) (fun _ ↦ 2 * N) g (fun _ ↦ rfl) x
  rw [hg, AffineSignedPerm.ofIsometry_smul, isometry_apply] at this
  exact this.symm

/-- **Charge-conjugation invariance of the cubic chamber law on `ℤ³`**: `F ↦ -F`
(`measurePreserving_neg_chamberLaw_pauli`, the background being real). -/
theorem measurePreserving_neg_chamberExtensionLaw (hr : 0 < r) :
    MeasurePreserving (fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ -u)
      (chamberExtensionLaw w ρ M r N) (chamberExtensionLaw w ρ M r N) := by
  have hC := measurePreserving_neg_chamberLaw_pauli (cubicTorusProjHom 3 N) w ρ M
    (cubicBackground (fun _ ↦ 2 * N) 1) hr (cubicBackground_inv_eq 1)
  have hT : MeasurePreserving (fun u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 2 → ℝ ↦ -u)
      (cubicChamberFieldLaw w ρ M r N) (cubicChamberFieldLaw w ρ M r N) := by
    refine ⟨measurable_neg, ?_⟩
    rw [cubicChamberFieldLaw, Measure.map_map measurable_neg measurable_fieldStrength]
    have e : (fun u : CubicalCell (Fin 3 → ZMod (2 * N)) (Fin 3) 2 → ℝ ↦ -u) ∘
        ⇑(fieldStrength (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1) =
          ⇑(fieldStrength (fun μ ↦ cubicTorusProjHom 3 N (Pi.single μ 1)) r 1) ∘ Neg.neg :=
      funext fun c ↦ (map_neg _ c).symm
    rw [e, ← Measure.map_map measurable_fieldStrength hC.measurable, hC.map_eq]
  refine ⟨measurable_neg, ?_⟩
  rw [chamberExtensionLaw, Measure.map_map measurable_neg
    (RandomField.measurable_periodicExtension _ 2)]
  have e : (fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ -u) ∘
      RandomField.periodicExtension (cubicTorusProj N) 2 =
        RandomField.periodicExtension (cubicTorusProj N) 2 ∘ fun u ↦ -u := rfl
  rw [e, ← Measure.map_map (RandomField.measurable_periodicExtension _ 2) hT.measurable,
    hT.map_eq]

end Torus

section Limit

variable {w : Fin 4 → ℝ} {ρ M r : ℝ}

/-- **Gaussian domination of the cubic chamber laws on `ℤ³`, eventually in the volume**: for a
finitely supported `β`, once the torus is large its support embeds and
`∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}` (`RandomField.lintegral_exp_pairing_map_periodicExtension_le`). -/
theorem eventually_lintegral_exp_pairing_chamberExtensionLaw_le {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (hρ : |ρ| < 1) (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) :
    ∀ᶠ n in atTop, ∫⁻ u, ENNReal.ofReal (Real.exp (RandomField.pairing β u))
        ∂chamberExtensionLaw w ρ M r (N n) ≤
      ENNReal.ofReal (Real.exp ((1 / 2 : ℝ≥0) * RandomField.normSq β)) := by
  filter_upwards [CubicalCochain.eventually_injOn_torusCell_cubicTorusProj hN β.support]
    with n hn
  exact RandomField.lintegral_exp_pairing_map_periodicExtension_le
    (isGaussianDominated_cubicChamberFieldLaw hr hw hρ) hn

/-- **Site reflection positivity of the cubic chamber laws on `ℤ³`, eventually in the volume**
([LP1] Theorem A(i), C9): each finite set of cells of the half space `x_μ ≥ 0` lies, for large
tori, in the upper half of the torus site reflection, where the torus law is reflection positive
(`isReflectionPositiveOn_chamberLaw_cubicBackground_torusSite`, odd flux `1` through the mirror
direction). -/
theorem eventually_isReflectionPositiveOn_chamberExtensionLaw_site {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (μ : Fin 3) (Λ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) 0 2) :
    ∀ᶠ n in atTop, RandomField.IsReflectionPositiveOn (chamberExtensionLaw w ρ M r (N n))
      (pullback (R := ℝ) (LatticeReflection.coordinatePlane μ 0).toFun
        (LatticeReflection.coordinatePlane μ 0).dirs (LatticeReflection.coordinatePlane μ 0).sign
        (unitStep (Fin 3)) 2) Λ :=
  eventually_isReflectionPositiveOn_map_periodicExtension_site hN μ
    (ρ := fun n ↦ cubicChamberFieldLaw w ρ M r (N n))
    (fun n ↦ isReflectionPositiveOn_chamberLaw_cubicBackground_torusSite (N n) 1 μ odd_one
      Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul hw hρ M hr) Λ hΛ

/-- **Link reflection positivity of the cubic chamber laws on `ℤ³`, eventually in the volume**
([LP1] Theorem A(iii), the mirror `x_μ = -1/2`; C9): as for the site mirror, from
`isReflectionPositiveOn_chamberLaw_cubicBackground_torusLink`. -/
theorem eventually_isReflectionPositiveOn_chamberExtensionLaw_link {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (μ : Fin 3) (Λ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) (-1) 2) :
    ∀ᶠ n in atTop, RandomField.IsReflectionPositiveOn (chamberExtensionLaw w ρ M r (N n))
      (pullback (R := ℝ) (LatticeReflection.coordinatePlane μ (-1)).toFun
        (LatticeReflection.coordinatePlane μ (-1)).dirs
        (LatticeReflection.coordinatePlane μ (-1)).sign (unitStep (Fin 3)) 2) Λ :=
  eventually_isReflectionPositiveOn_map_periodicExtension_link hN μ
    (ρ := fun n ↦ cubicChamberFieldLaw w ρ M r (N n))
    (fun n ↦ isReflectionPositiveOn_chamberLaw_cubicBackground_torusLink (N n) 1 μ odd_one
      Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul hw hρ M hr) Λ hΛ

/-- The coordinate reflection `x ↦ x + (a - 2 x_μ) e_μ` in `x_μ = a/2` is the signed permutation
with sign `-1` at `μ`, followed by the translation by `a e_μ`. -/
theorem coordinatePlane_toFun_eq_signedPerm (μ : Fin 3) (a : ℤ) :
    (LatticeReflection.coordinatePlane μ a).toFun = fun x ↦
      signedPerm (Equiv.refl (Fin 3)) (LatticeReflection.coordinatePlane μ a).sign x +
        Pi.single μ a := by
  funext x j
  change Function.update x μ (a - x μ) j =
    ((if j = μ then -1 else 1 : ℤˣ) : ℤ) * x j + (Pi.single μ a : Fin 3 → ℤ) j
  by_cases h : j = μ
  · subst h
    simp only [Function.update_self, ↓reduceIte, Pi.single_eq_same]
    push_cast
    ring
  · simp [h]

/-- **The infinite-volume chamber laws** ([LP1] Theorem A(i)–(ii), the coordinate mirrors): every
weak limit `ν` of the cubic chamber laws on `ℤ³` along tori of sides `2 N n → ∞` is Gaussian
dominated with constant `1/2`, closed, invariant under the lattice isometries and under `F ↦ -F`,
and reflection positive at the coordinate site mirrors `x_i = 0` and link mirrors `x_i = -1/2`.
-/
theorem chamberExtensionLaw_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    (hr : 0 < r) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1)
    (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) [IsProbabilityMeasure ν]
    (hν : Tendsto (β := ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
      (fun n ↦ ⟨chamberExtensionLaw w ρ M r (N n), isProbabilityMeasure_chamberExtensionLaw hr
        (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne⟩) atTop
      (𝓝 ⟨ν, inferInstance⟩)) :
    RandomField.IsGaussianDominated (1 / 2) ν ∧
      (∀ᵐ u ∂ν, coboundary (fun i ↦ Pi.single i 1) 2 u = 0) ∧
      (∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (a : Fin 3 → ℤ),
        MeasurePreserving (⇑(pullback (R := ℝ) (fun x ↦ signedPerm σ s x + a) σ s
          (fun i ↦ Pi.single i 1) 2)) ν ν) ∧
      MeasurePreserving (fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ -u) ν ν ∧
      (∀ i, RandomField.IsReflectionPositive ν
        ((LatticeReflection.coordinatePlane i 0).fieldTransformation 2).toFun
        (halfSpaceCells (Pi.single i 1) 0 2)) ∧
      ∀ i, RandomField.IsReflectionPositive ν
        ((LatticeReflection.coordinatePlane i (-1)).fieldTransformation 2).toFun
        (halfSpaceCells (Pi.single i 1) (-1) 2) := by
  have hGD := eventually_lintegral_exp_pairing_chamberExtensionLaw_le (M := M) hN hr hw hρ
  have hW (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (a : Fin 3 → ℤ) :
      MeasurePreserving (⇑(pullback (R := ℝ) (fun x ↦ signedPerm σ s x + a) σ s
        (fun i ↦ Pi.single i 1) 2)) ν ν :=
    RandomField.measurePreserving_of_tendsto hν
      (continuous_pullback (isometry σ s a) σ s 2)
      (Eventually.of_forall fun n ↦ measurePreserving_pullback_chamberExtensionLaw hr σ s a)
  refine ⟨RandomField.IsGaussianDominated.of_tendsto hν hGD, ?_, hW, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hK : IsClosed {u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ |
        coboundary (fun i ↦ Pi.single i 1) 2 u = 0} :=
      RandomField.isClosed_setOf_coboundary_eq_zero 2
    have h1 : ν _ = 1 := RandomField.measure_eq_one_of_tendsto hν hK
      (Eventually.of_forall fun n ↦ by
        have := isProbabilityMeasure_chamberExtensionLaw (w := w) (ρ := ρ) (M := M) (N := N n) hr
          (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
        change chamberExtensionLaw w ρ M r (N n)
          {u | coboundary (fun i ↦ Pi.single i 1) 2 u = 0} = 1
        exact (prob_compl_eq_zero_iff hK.measurableSet).1
          (ae_iff.1 ae_coboundary_chamberExtensionLaw_eq_zero))
    exact ae_iff.2 ((prob_compl_eq_zero_iff hK.measurableSet).2 h1)
  · exact RandomField.measurePreserving_of_tendsto hν continuous_neg
      (Eventually.of_forall fun n ↦ measurePreserving_neg_chamberExtensionLaw hr)
  · rw [LatticeReflection.toFun_fieldTransformation]
    have hθ := (LatticeReflection.coordinatePlane i 0).continuous_pullback 2
    refine (RandomField.mem_reflectionPositiveLaws_of_tendsto hν hGD hθ
      (Eventually.of_forall fun n ↦ ?_) fun Λ hΛ ↦
        eventually_isReflectionPositiveOn_chamberExtensionLaw_site hN hr (fun j ↦ (hw j).le)
          hρ.le i Λ hΛ).2.2
    rw [coordinatePlane_toFun_eq_signedPerm]
    exact measurePreserving_pullback_chamberExtensionLaw hr _ _ _
  · rw [LatticeReflection.toFun_fieldTransformation]
    have hθ := (LatticeReflection.coordinatePlane i (-1)).continuous_pullback 2
    refine (RandomField.mem_reflectionPositiveLaws_of_tendsto hν hGD hθ
      (Eventually.of_forall fun n ↦ ?_) fun Λ hΛ ↦
        eventually_isReflectionPositiveOn_chamberExtensionLaw_link hN hr (fun j ↦ (hw j).le)
          hρ.le i Λ hΛ).2.2
    rw [coordinatePlane_toFun_eq_signedPerm]
    exact measurePreserving_pullback_chamberExtensionLaw hr _ _ _

/-- **The infinite-volume chamber laws at the diagonal and antidiagonal mirrors, from a comparison
family at one diagonal mirror** ([LP1] Theorem A(iii)). Hypothesis taken (`hcomp`, [LP1] §10):
for every real trigonometric polynomial `O` of the plaquette field there are a lattice isometry
`v = (x ↦ σ'_s x + a)^*` and folded perturbations `μ i k` forming a comparison family
(`RandomField.IsComparisonFamily`) for `O ∘ v` at the diagonal mirror `x₀ = x₁`, positive half
`x₀ - x₁ > 0`, relative to the cubic chamber laws on sides `2 N n`. Then every weak limit `ν` is
reflection positive at every diagonal mirror `x_τ = x_σ` and every antidiagonal mirror
`x_τ = -x_σ`: at the base mirror by `RandomField.mem_reflectionPositiveLaws_of_isComparisonFamily`
(with `v` a symmetry of `ν`, `chamberExtensionLaw_limit`), at the others as its conjugates under
coordinate permutations and sign changes (`exists_isConjugateMirror_diagonal`,
`exists_isConjugateMirror_antidiagonal`, `RandomField.mem_reflectionPositiveLaws.conj`). -/
theorem chamberExtensionLaw_limit_diagonal_of_isComparisonFamily {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hr : 0 < r) (hw : ∀ i, 0 < w i)
    (hρ : |ρ| < 1)
    (hcomp : ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ (σ' : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (a : Fin 3 → ℤ)
        (Θs : Set (Function.End (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)))
        (μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)),
        RandomField.IsComparisonFamily atTop
          (fun n ↦ ⟨chamberExtensionLaw w ρ M r (N n), isProbabilityMeasure_chamberExtensionLaw
            hr (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne⟩) (1 / 2)
          (pullback (R := ℝ)
            (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
            (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
          (halfSpaceCells (diagonalNormal 0 1) 0 2) O
          (pullback (R := ℝ) (fun x ↦ signedPerm σ' s x + a) σ' s (fun i ↦ Pi.single i 1) 2)
          Θs μ)
    (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) [IsProbabilityMeasure ν]
    (hν : Tendsto (β := ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
      (fun n ↦ ⟨chamberExtensionLaw w ρ M r (N n), isProbabilityMeasure_chamberExtensionLaw hr
        (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne⟩) atTop
      (𝓝 ⟨ν, inferInstance⟩)) :
    (∀ τ σ (h : τ ≠ σ), RandomField.IsReflectionPositive ν
      ((LatticeReflection.diagonalPlane h 0).fieldTransformation 2).toFun
      (halfSpaceCells (Pi.single τ 1 - Pi.single σ 1) 0 2)) ∧
    ∀ τ σ (h : τ ≠ σ), RandomField.IsReflectionPositive ν
      ((LatticeReflection.antidiagonalPlane h 0).fieldTransformation 2).toFun
      (halfSpaceCells (Pi.single τ 1 + Pi.single σ 1) 0 2) := by
  obtain ⟨-, -, hW, -, -, -⟩ := chamberExtensionLaw_limit hN hr hw hρ ν hν
  have h₀ : (0 : Fin 3) ≠ 1 := by decide
  have hbase : (⟨ν, inferInstance⟩ : ProbabilityMeasure _) ∈ RandomField.reflectionPositiveLaws
      (1 / 2) (pullback (R := ℝ) (LatticeReflection.diagonalPlane h₀ 0).toFun (Equiv.swap 0 1) 1
        (unitStep (Fin 3)) 2) (halfSpaceCells (diagonalNormal 0 1) 0 2) :=
    RandomField.mem_reflectionPositiveLaws_of_isComparisonFamily le_rfl hν
      ((LatticeReflection.diagonalPlane h₀ 0).continuous_pullback 2) fun O hO ↦ by
        obtain ⟨σ', s, a, Θs, μ, hfam⟩ := hcomp O hO
        exact ⟨_, Θs, μ, hW σ' s a, hfam⟩
  have hiso (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) :
      MeasurePreserving (fieldTransformation (isometry π s 0) π s (unitStep (Fin 3)) 2).toFun
        ν ν := by
    rw [toFun_fieldTransformation]
    exact hW π s 0
  refine ⟨fun τ σ h ↦ ?_, fun τ σ h ↦ ?_⟩
  · obtain ⟨π, hπ⟩ := exists_isConjugateMirror_diagonal h₀ h 0 2
    simp only [mul_zero] at hπ
    rw [LatticeReflection.toFun_fieldTransformation]
    exact (RandomField.mem_reflectionPositiveLaws.conj hbase (hiso π 1) hπ.1 hπ.2.1 hπ.2.2).2.2
  · obtain ⟨π, s, hπ⟩ := exists_isConjugateMirror_antidiagonal h₀ h 0 2
    simp only [mul_zero] at hπ
    rw [LatticeReflection.toFun_fieldTransformation]
    exact (RandomField.mem_reflectionPositiveLaws.conj hbase (hiso π s) hπ.1 hπ.2.1 hπ.2.2).2.2

end Limit

end AbelianGauge
