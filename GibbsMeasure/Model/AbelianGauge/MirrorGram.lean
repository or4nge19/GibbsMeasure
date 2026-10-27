/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SplitGram
public import GibbsMeasure.Model.AbelianGauge.ChamberReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional
public import GibbsMeasure.Mathlib.Analysis.Complex.SesquilinearCauchySchwarz
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffBound

/-!
# Reflection positivity of the chamber functional with Grassmann insertions

Let `C` be a chamber mirror (`AffineSignedPerm.ChamberMirror`): a split of the chamber sites, the
photon split reflection, the seam `C.seam` and a gauge `C.gauge` carrying the seam to the adapted
twist. For a background `τ₀` invariant under the reflection and trivial on the cut links, the
Grassmann functional `Z[G] = chamberFunctional p γ w ρ M (τ₀ · seam) r G` is **reflection
positive on even Grassmann insertions of the closed upper half**:

  `0 ≤ Z[Θ(G) G]`, `G(c) = U(g(upperData c))`, `(Θ G)(c) = Θ (G (θ c))`

(`chamberFunctional_reflect_mul_nonneg`), for every Hermitian Clifford family `γ`, weights
`wᵢ ≥ 0`, `|ρ| ≤ 1`, every real mass, and every even-valued `g` of the closed-upper data with
measurable and bounded coefficients. Here `U` embeds the upper chamber generators in the gauge of
the seam (`upperIns`) and `Θ` is the Grassmann reflection of the split in that gauge
(`reflect`, [LP1] `eq:reg-grassmann-reflection`). This is [M] Theorem 4.10 / [LP1]
`thm:reg-adapted-positivity` for Grassmann insertions, the Gram representation of the reflected
Grassmann functional: by `ChamberSplit.berezin_exp_twistedDirac_mul_eq_sum`,

  `Z[Θ(G) G] = ∑ₜ ∫ e^{-‖F‖²/2} u^{qₜ} Φₜ(θ c)⋆ Φₜ(c)`,

`Φₜ` the insertion moments of the upper block (`ExteriorAlgebra.insertionMoment`) and `qₜ` the
charges of the crossing modes on the cut links, each term nonnegative by the charged photon
reflection positivity (`AbelianGauge.integral_rpIntegrand_nonneg`).

## Main definitions

* `AffineSignedPerm.gaugeSubst g`: the gauge substitution `ψ ↦ g ψ`, `ψ̄ ↦ g⁻¹ ψ̄`.
* `AffineSignedPerm.ChamberMirror.upperIns`, `AffineSignedPerm.ChamberMirror.reflect`.

## Main results

* `AffineSignedPerm.berezin_map_gaugeSubst`, `map_gaugeSubst_gaussianForm`: gauge covariance.
* `AffineSignedPerm.ChamberMirror.berezin_exp_chamberDirac_reflect_mul_eq_sum`: the Gram
  expansion at a fixed link field.
* `AffineSignedPerm.ChamberMirror.chamberFunctional_reflect_mul_nonneg`: reflection positivity.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3: `eq:reg-grassmann-reflection`, `eq:reg-two-crossings`, `eq:reg-half-berezin`,
  `thm:reg-adapted-positivity`.
* [M] the QED₃ manuscript, Proposition 4.1, Theorem 4.10.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra
open scoped ComplexOrder

namespace AffineSignedPerm

/-! ### Gauge substitutions -/

section Diagonal

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The diagonal substitution** of phases `d`: `ψ_a ↦ d a ψ_a`, `ψ̄_a ↦ (d a)⁻¹ ψ̄_a`. -/
def diagSubst (d : κ → Circle) : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ) :=
  pairMap (diagonal fun a ↦ (d a : ℂ)) (diagonal fun a ↦ ((d a : ℂ))⁻¹)

/-- **Diagonal substitutions compose**: the substitution of `d⁻¹` inverts that of `d`. -/
theorem diagSubst_inv_comp (d : κ → Circle) : diagSubst d⁻¹ ∘ₗ diagSubst d = LinearMap.id := by
  rw [diagSubst, diagSubst, pairMap_comp_pairMap, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have h1 : (fun a ↦ ((d⁻¹ a : Circle) : ℂ) * (d a : ℂ)) = fun _ ↦ 1 := funext fun a ↦ by
    rw [Pi.inv_apply, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  have h2 : (fun a ↦ ((d⁻¹ a : Circle) : ℂ)⁻¹ * ((d a : ℂ))⁻¹) = fun _ ↦ 1 := funext fun a ↦ by
    rw [Pi.inv_apply, Circle.coe_inv, inv_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  rw [h1, h2, diagonal_one, pairMap_one_one]

theorem diagSubst_comp_inv (d : κ → Circle) : diagSubst d ∘ₗ diagSubst d⁻¹ = LinearMap.id := by
  simpa only [inv_inv] using diagSubst_inv_comp d⁻¹

theorem map_diagSubst_map_diagSubst_inv (d : κ → Circle)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    map (diagSubst d) (map (diagSubst d⁻¹) x) = x := by
  rw [← AlgHom.comp_apply, map_comp_map, diagSubst_comp_inv, ExteriorAlgebra.map_id,
    AlgHom.id_apply]

/-- **The diagonal substitution preserves the Berezin integral**: `∏ d ∏ d⁻¹ = 1`. -/
theorem berezin_map_diagSubst (d : κ → Circle) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (map (diagSubst d) x) = berezin (Pi.basisFun ℂ _) x := by
  rw [diagSubst, berezin_map_pairMap, det_diagonal, det_diagonal, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun a _ ↦ mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

end Diagonal

section Gauge

variable {n : ℕ} {X : Type*} [Fintype X] {s : Type*} [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The gauge substitution** of a gauge `g` of the chamber sites: `ψ_a ↦ g ψ_a`,
`ψ̄_a ↦ g⁻¹ ψ̄_a`. -/
def gaugeSubst (g : X × SignedPerm (Fin (n + 1)) → Circle) :
    (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  diagSubst fun a ↦ g a.1

theorem map_gaugeSubst_map_gaugeSubst_inv (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    map (gaugeSubst g) (map (gaugeSubst g⁻¹) x) = x :=
  map_diagSubst_map_diagSubst_inv _ x

/-- **The gauge substitution preserves the Berezin integral.** -/
theorem berezin_map_gaugeSubst (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (map (gaugeSubst g) x) = berezin (Pi.basisFun ℂ _) x :=
  berezin_map_diagSubst _ x

variable [AddCommGroup X] [DecidableEq X] [DecidableEq s] {p : (Fin (n + 1) → ℤ) →+ X}
  (S : ChamberSplit p) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Gauge covariance of the chamber action**: a gauge carrying the bond phases of `τ` to the
adapted twists carries the chamber action of `τ v` to the twisted action of `v`. -/
theorem map_gaugeSubst_gaussianForm (τ v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (hg : ∀ x i, ((g x : ℂ))⁻¹ * (bondPhase p τ x i : ℂ) * (g (chamberNeighbor p x i) : ℂ) =
      (((S.twist x i : ℤˣ) : ℤ) : ℂ)) :
    map (gaugeSubst g) (gaussianForm (chamberDirac p γ w ρ M (τ * v))) =
      gaussianForm (S.twistedDirac γ w ρ M v) := by
  rw [gaugeSubst, diagSubst, map_pairMap_gaussianForm,
    ← S.diagonal_mul_chamberDirac_mul_diagonal γ w ρ M τ v g hg]
  congr 1
  ext a b
  simp only [mul_apply, diagonal_apply, transpose_apply]
  congr
  funext j
  by_cases h : j = b
  · subst h
    simp
  · simp [h, Ne.symm h]

end Gauge

/-! ### The adapted Grassmann reflection of a chamber mirror -/

namespace ChamberMirror

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} (C : ChamberMirror p) (γ : Fin (n + 1) → Matrix s s ℂ)

/-- **The upper insertions**: the Grassmann algebra of the upper chamber sites (`upperEmb`), in
the gauge of the seam. -/
def upperIns (g : ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (gaugeSubst C.gauge⁻¹) (map C.split.upperEmb g)

/-- **The Grassmann reflection adapted to the seam**: the reflection of the split
(`ChamberSplit.reflect`, [LP1] `eq:reg-grassmann-reflection`) conjugated by the gauge carrying
the seam to the adapted twist. -/
def reflect (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (gaugeSubst C.gauge⁻¹) (C.split.reflect γ (map (gaugeSubst C.gauge) ξ))

variable {γ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)

/-- **The Gram expansion at a fixed link field** ([LP1] `eq:reg-two-crossings`,
`eq:reg-half-berezin`): for even elements `g', g` of the upper algebra and every link field `v`,
`∫ e^{-S(seam · v)} Θ(U g') U g = ∑ₜ cₜ(v) (∫ e^{-S₊(θ* v)} g' ζₜ)⋆ ∫ e^{-S₊(v)} g ζₜ`. -/
theorem berezin_exp_chamberDirac_reflect_mul_eq_sum
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {g' g : ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hg' : g' ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hg : g ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ))) :
    berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M (C.seam * v))) *
        (C.reflect γ (C.upperIns g') * C.upperIns g)) =
      ∑ t, (∏ m ∈ t, C.split.crossCoeff v m) *
        star (insertionMoment (C.split.upperMatrix γ w ρ M (reflectLinkField C.split.refl v))
          g' (C.split.crossModes γ w ρ t)) *
        insertionMoment (C.split.upperMatrix γ w ρ M v) g (C.split.crossModes γ w ρ t) := by
  rw [← berezin_map_gaugeSubst C.gauge, map_mul (ExteriorAlgebra.map (gaugeSubst C.gauge)),
    map_mul (ExteriorAlgebra.map (gaugeSubst C.gauge)),
    IsNilpotent.map_exp (isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)),
    map_gaugeSubst_gaussianForm C.split γ w ρ M C.seam v C.gauge C.gauge_spec]
  simp only [reflect, upperIns, map_gaugeSubst_map_gaugeSubst_inv]
  exact C.split.berezin_exp_twistedDirac_mul_eq_sum M hγγ hγ hρ hw v hg' hg

/-! ### The insertion moments of the closed-upper data -/

variable {r : ℝ}

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The upper block depends only on the closed-upper data.** -/
theorem upperMatrix_upperLinkField (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ (AbelianGauge.upperData C.photon c)) =
      C.split.upperMatrix γ w ρ M (τ₀ * AbelianGauge.linkField c) := by
  have h := C.split.upperBlock_congr γ w ρ M (v := C.upperLinkField τ₀
    (AbelianGauge.upperData C.photon c)) (v' := τ₀ * AbelianGauge.linkField c)
    fun x hx hy ↦ C.bondPhase_upperLinkField τ₀ c hx hy
  simp only [ChamberSplit.upperMatrix, h]

variable (γ w ρ) in
/-- **The insertion moment of the closed-upper data**: `Φₜ(q) = ∫ e^{-S₊} g(q) ζₜ`, the upper
block in the link field `τ₀ · u` of the closed-upper data `q`. -/
def momentOfData (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ))
    (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))))
    (q : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ)) : ℂ :=
  insertionMoment (C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ q)) (g q)
    (C.split.crossModes γ w ρ t)

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The insertion moment in the coefficients of the insertion. -/
theorem insertionMoment_eq_sum_repr {κ : Type*} [Fintype κ] [LinearOrder κ] (A : Matrix κ κ ℂ)
    (ξ : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (l : List (κ ×ₗ Fin 2 → ℂ)) :
    insertionMoment A ξ l = ∑ S, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr ξ S *
      insertionMoment A ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra S) l := by
  conv_lhs => rw [← ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra).sum_repr ξ]
  simp only [insertionMoment, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm,
    smul_mul_assoc, map_smul, smul_eq_mul]

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The insertion moment of a fixed element is continuous in the matrix. -/
theorem continuous_insertionMoment {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ξ : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (l : List (κ ×ₗ Fin 2 → ℂ)) :
    Continuous fun A : Matrix κ κ ℂ ↦ insertionMoment A ξ l := by
  simp only [insertionMoment, mul_assoc]
  exact continuous_berezin_exp_gaussianForm_mul _

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
variable (γ w ρ) in
/-- **The upper block of the closed-upper link phases is continuous** in the phases. -/
theorem continuous_upperMatrix_upperLinkField (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (z : AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) :
    Continuous fun a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r ↦
      C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ (a, z)) := by
  classical
  have hv : Continuous fun a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r ↦
      C.upperLinkField τ₀ (a, z) := by
    refine continuous_const.mul (continuous_pi fun b ↦ ?_)
    by_cases h : b ∈ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1
    · simp only [dite_eq_left h]
      exact AddCircle.continuous_toCircle.comp (continuous_apply _)
    · simp only [dite_eq_right h]
      exact continuous_const
  have hD := continuous_chamberDirac p γ w ρ M
  have hA : Continuous fun v : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      C.split.upperMatrix γ w ρ M v :=
    continuous_matrix fun i j ↦ by
      set a := (C.split.compEquiv (s := s)).symm i
      set b := (C.split.compEquiv (s := s)).symm j
      exact (continuous_apply_apply (a.1.1, a.2) (b.1.1, b.2)).comp hD
  exact hA.comp hv

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
variable (γ w ρ) in
/-- **The insertion moments of the closed-upper data are measurable**, for an insertion with
measurable coefficients. -/
theorem measurable_momentOfData (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hgm : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S)
    (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    Measurable (C.momentOfData γ w ρ M τ₀ g t) := by
  have h (q : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ)) :
      C.momentOfData γ w ρ M τ₀ g t q = ∑ S,
        (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (g q) S * insertionMoment (C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ (q.1, 0)))
            ((Pi.basisFun ℂ _).ExteriorAlgebra S) (C.split.crossModes γ w ρ t) :=
    insertionMoment_eq_sum_repr _ _ _
  simp only [funext h]
  refine Finset.measurable_sum _ fun S _ ↦ (hgm S).mul ?_
  exact ((continuous_insertionMoment _ _).comp
    (C.continuous_upperMatrix_upperLinkField γ w ρ M τ₀ 0)).measurable.comp measurable_fst

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
variable (γ w ρ) in
/-- **The insertion moments of the closed-upper data are bounded**, for an insertion with bounded
coefficients: the upper block ranges over the compact torus of link phases. -/
theorem exists_norm_momentOfData_le (hr : 0 < r) (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    {K : ℝ} (hgb : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S‖ ≤ K)
    (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    ∃ L, ∀ q, ‖C.momentOfData γ w ρ M τ₀ g t q‖ ≤ L := by
  have : Fact (0 < r) := ⟨hr⟩
  have hL (S : Finset (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)) :
      ∃ L, ∀ a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r,
      ‖insertionMoment (C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ (a, 0)))
        ((Pi.basisFun ℂ _).ExteriorAlgebra S) (C.split.crossModes γ w ρ t)‖ ≤ L := by
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_insertionMoment _ _).comp
        (C.continuous_upperMatrix_upperLinkField γ w ρ M τ₀ (r := r) 0)).continuousOn
    exact ⟨L, fun a ↦ hL a (Set.mem_univ a)⟩
  choose L hL using hL
  refine ⟨∑ S, K * L S, fun q ↦ ?_⟩
  rw [momentOfData, insertionMoment_eq_sum_repr]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hgb q S) (hL S q.1) (norm_nonneg _) ((norm_nonneg _).trans (hgb q S))

/-! ### The Gram representation and reflection positivity -/

variable (γ w ρ) in
/-- **The mixed reflected integrand** of two moments: `Φ'(θ c)⋆ Φ(c) u^q e^{-‖F‖²/2}`; for
`Φ' = Φ` it is `AbelianGauge.rpIntegrand`. -/
def mixedIntegrand
    (Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ) (q : C.photon.Ct 1 → ℤ)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : ℂ :=
  (starRingEnd ℂ) (Φ' (AbelianGauge.upperData C.photon
    (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
    Φ (AbelianGauge.upperData C.photon c) * AbelianGauge.cutCharge C.photon q c *
      (Real.exp (-(∑ σ, AbelianGauge.fieldStrength _ r 1 c σ ^ 2) / 2) : ℂ)

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem integrable_mixedIntegrand (hr : 0 < r)
    {Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ} (hΦ' : Measurable Φ')
    (hΦ : Measurable Φ) {L' L : ℝ} (hL' : ∀ q, ‖Φ' q‖ ≤ L') (hL : ∀ q, ‖Φ q‖ ≤ L)
    (q : C.photon.Ct 1 → ℤ) : Integrable (C.mixedIntegrand Φ' Φ q) := by
  have hF : Measurable fun c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      ((Real.exp (-(∑ σ, AbelianGauge.fieldStrength _ r 1 c σ ^ 2) / 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun σ _ ↦ ((measurable_pi_apply σ).comp
        AbelianGauge.measurable_fieldStrength).pow_const 2).neg.div_const 2))
  have hm : Measurable (C.mixedIntegrand Φ' Φ q) :=
    (((RCLike.continuous_conj.measurable.comp (hΦ'.comp
      ((AbelianGauge.measurable_upperData C.photon).comp
        (AbelianGauge.measurePreserving_reflect C.photon.toLatticeReflection hr).measurable))).mul
      (hΦ.comp (AbelianGauge.measurable_upperData C.photon))).mul
        (AbelianGauge.measurable_cutCharge C.photon q)).mul hF
  refine ((AbelianGauge.integrable_exp_neg_sum_sq_fieldStrength hr).const_mul (L' * L)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  have h1 : ‖AbelianGauge.cutCharge C.photon q c‖ = 1 := Circle.norm_coe _
  rw [mixedIntegrand, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, h1, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hL' _) (hL _) (norm_nonneg _)
    ((norm_nonneg _).trans (hL' (AbelianGauge.upperData C.photon c)))) (Real.exp_pos _).le

variable (γ w ρ) in
/-- **The Gram representation of the reflected chamber functional** ([M] Theorem 4.10, [LP1]
`eq:reg-two-crossings`, `eq:reg-half-berezin`, Grassmann insertions): for a background `τ₀`
invariant under the reflection and trivial on the cut links, and even insertions `g', g` of the
closed-upper data with measurable bounded coefficients,
`Z[Θ(U g'(θ c)) U g(c)] = ∑ₜ ∫ Φ'ₜ(θ c)⋆ Φₜ(c) u^{qₜ} e^{-‖F‖²/2}`, `Φₜ` the insertion moments
(`momentOfData`) and `qₜ` the charges of the crossing modes on the cut links. -/
theorem chamberFunctional_reflect_mul_eq_sum
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {g' g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hge' : ∀ q, g' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hge : ∀ q, g q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hgm' : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g' q) S)
    (hgm : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S)
    {K' K : ℝ} (hgb' : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g' q) S‖ ≤ K')
    (hgb : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S‖ ≤ K) :
    AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (C.upperIns (g' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
        C.upperIns (g (AbelianGauge.upperData C.photon c))) =
      ∑ t, ∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
        (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c := by
  rw [AbelianGauge.chamberFunctional_eq_integral]
  have hpt (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      (Real.exp (-(∑ b, AbelianGauge.fieldStrength _ r 1 c b ^ 2) / 2) : ℂ) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M
          (τ₀ * C.seam * AbelianGauge.linkField c))) *
          (C.reflect γ (C.upperIns (g' (AbelianGauge.upperData C.photon
            (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
          C.upperIns (g (AbelianGauge.upperData C.photon c)))) =
      ∑ t, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
        (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c := by
    have hτ : τ₀ * C.seam * AbelianGauge.linkField c =
        C.seam * (τ₀ * AbelianGauge.linkField c) := by
      rw [mul_comm τ₀ C.seam, mul_assoc]
    have hrefl : reflectLinkField C.split.refl (τ₀ * AbelianGauge.linkField c) =
        τ₀ * AbelianGauge.linkField (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c) := by
      rw [reflectLinkField_mul, hτ₀, AbelianGauge.linkField_reflect, C.photon_eq]
    rw [hτ, C.berezin_exp_chamberDirac_reflect_mul_eq_sum M hγγ hγ hρ hw _ (hge' _) (hge _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc := C.crossCoeff_mul_star_eq_cutCharge τ₀ hτ₀cut c (t, ∅)
    simp only [Finset.prod_empty, star_one, mul_one] at hc
    rw [hc, hrefl, mixedIntegrand, momentOfData, momentOfData, C.upperMatrix_upperLinkField,
      C.upperMatrix_upperLinkField, Complex.star_def]
    ring
  simp_rw [hpt]
  refine integral_finsetSum _ fun t _ ↦ ?_
  obtain ⟨L', hL'⟩ := C.exists_norm_momentOfData_le γ w ρ M hr τ₀ hgb' t
  obtain ⟨L, hL⟩ := C.exists_norm_momentOfData_le γ w ρ M hr τ₀ hgb t
  exact C.integrable_mixedIntegrand hr (C.measurable_momentOfData γ w ρ M τ₀ hgm' t)
    (C.measurable_momentOfData γ w ρ M τ₀ hgm t) hL' hL _

variable (γ w ρ) in
/-- **Reflection positivity of the chamber functional with Grassmann insertions** ([M] Theorem
4.10 in full, [LP1] `thm:reg-adapted-positivity`): for a Hermitian Clifford family `γ`,
`wᵢ ≥ 0`, `|ρ| ≤ 1`, every real mass, a background `τ₀` invariant under the reflection and
trivial on the cut links, and every even insertion `g` of the closed-upper data with measurable
bounded coefficients, `0 ≤ Z[Θ(U g(θ c)) U g(c)]`. -/
theorem chamberFunctional_reflect_mul_nonneg
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hge : ∀ q, g q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hgm : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S)
    {K : ℝ} (hgb : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S‖ ≤ K) :
    0 ≤ AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (C.upperIns (g (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
        C.upperIns (g (AbelianGauge.upperData C.photon c))) := by
  rw [C.chamberFunctional_reflect_mul_eq_sum γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr hge hge hgm hgm
    hgb hgb]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  obtain ⟨L, hL⟩ := C.exists_norm_momentOfData_le γ w ρ M hr τ₀ hgb t
  exact AbelianGauge.integral_rpIntegrand_nonneg C.photon hr
    (C.measurable_momentOfData γ w ρ M τ₀ hgm t) hL _

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The mixed integrand is sesquilinear**: the expansion of `Φ + λ Φ'` in both slots. -/
theorem mixedIntegrand_add_smul
    (Φ Φ' : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ) (l : ℂ) (q : C.photon.Ct 1 → ℤ)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    C.mixedIntegrand (fun x ↦ Φ x + l * Φ' x) (fun x ↦ Φ x + l * Φ' x) q c =
      C.mixedIntegrand Φ Φ q c + l * C.mixedIntegrand Φ Φ' q c +
        (starRingEnd ℂ) l * C.mixedIntegrand Φ' Φ q c +
          (Complex.normSq l : ℂ) * C.mixedIntegrand Φ' Φ' q c := by
  simp only [mixedIntegrand, map_add, map_mul, Complex.normSq_eq_conj_mul_self]
  ring

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
variable (γ w ρ) in
theorem momentOfData_add_smul (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g g' : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)) (l : ℂ)
    (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    C.momentOfData γ w ρ M τ₀ (fun q ↦ g q + l • g' q) t =
      fun q ↦ C.momentOfData γ w ρ M τ₀ g t q + l * C.momentOfData γ w ρ M τ₀ g' t q := by
  funext q
  simp only [momentOfData, insertionMoment_add, insertionMoment_smul]

variable (γ w ρ) in
/-- **Cauchy–Schwarz for the reflected chamber functional** ([LP1] `eq:slab-fold-holder`, the
reflection-positive form): for even insertions `g', g` of the closed-upper data with measurable
bounded coefficients,
`‖Z[Θ(U g'(θ c)) U g(c)]‖² ≤ ‖Z[Θ(U g(θ c)) U g(c)]‖ ‖Z[Θ(U g'(θ c)) U g'(c)]‖`. Nonnegativity of
the sesquilinear form forces its Hermitian symmetry
(`Complex.norm_sq_le_re_mul_re_of_forall_nonneg`). -/
theorem norm_chamberFunctional_reflect_mul_sq_le
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {g' g : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
    (hge' : ∀ q, g' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hge : ∀ q, g q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
    (hgm' : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g' q) S)
    (hgm : ∀ S, Measurable fun q ↦
      (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S)
    {K' K : ℝ} (hgb' : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g' q) S‖ ≤ K')
    (hgb : ∀ q S,
      ‖(Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (g q) S‖ ≤ K) :
    ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (C.upperIns (g' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
        C.upperIns (g (AbelianGauge.upperData C.photon c)))‖ ^ 2 ≤
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (C.upperIns (g (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
        C.upperIns (g (AbelianGauge.upperData C.photon c)))‖ *
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (C.upperIns (g' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c)))) *
        C.upperIns (g' (AbelianGauge.upperData C.photon c)))‖ := by
  set b := (Pi.basisFun ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2)).ExteriorAlgebra
  set F := fun g₁ g₂ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ) ↦
    ∑ t, ∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g₁ t)
      (C.momentOfData γ w ρ M τ₀ g₂ t) (C.pairCharge (t, ∅)) c with hF
  have hrep := fun {g₁ g₂} h₁ h₂ hm₁ hm₂ {K₁ K₂} hb₁ hb₂ ↦
    C.chamberFunctional_reflect_mul_eq_sum γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr (g' := g₁)
      (g := g₂) h₁ h₂ hm₁ hm₂ (K' := K₁) (K := K₂) hb₁ hb₂
  have hint {g₁ g₂ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)}
      (hm₁ : ∀ S, Measurable fun q ↦ b.repr (g₁ q) S)
      (hm₂ : ∀ S, Measurable fun q ↦ b.repr (g₂ q) S) {K₁ K₂ : ℝ}
      (hb₁ : ∀ q S, ‖b.repr (g₁ q) S‖ ≤ K₁) (hb₂ : ∀ q S, ‖b.repr (g₂ q) S‖ ≤ K₂) (t) :
      Integrable (C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g₁ t)
        (C.momentOfData γ w ρ M τ₀ g₂ t) (C.pairCharge (t, ∅))) := by
    obtain ⟨L₁, hL₁⟩ := C.exists_norm_momentOfData_le γ w ρ M hr τ₀ hb₁ t
    obtain ⟨L₂, hL₂⟩ := C.exists_norm_momentOfData_le γ w ρ M hr τ₀ hb₂ t
    exact C.integrable_mixedIntegrand hr (C.measurable_momentOfData γ w ρ M τ₀ hm₁ t)
      (C.measurable_momentOfData γ w ρ M τ₀ hm₂ t) hL₁ hL₂ _
  have hquad (l : ℂ) : 0 ≤ F g g + l * F g g' + (starRingEnd ℂ) l * F g' g +
      (Complex.normSq l : ℂ) * F g' g' := by
    set gl := fun q ↦ g q + l • g' q with hgl
    have hle : ∀ q, gl q ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)) :=
      fun q ↦ add_mem (hge q) (Subalgebra.smul_mem _ (hge' q) l)
    have hrepr (q) (S) : b.repr (gl q) S = b.repr (g q) S + l * b.repr (g' q) S := by
      simp [hgl, b]
    have hlm : ∀ S, Measurable fun q ↦ b.repr (gl q) S := fun S ↦ by
      simp only [hrepr]
      exact (hgm S).add (measurable_const.mul (hgm' S))
    have hlb : ∀ q S, ‖b.repr (gl q) S‖ ≤ K + ‖l‖ * K' := fun q S ↦ by
      rw [hrepr]
      refine (norm_add_le _ _).trans (add_le_add (hgb q S) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hgb' q S) (norm_nonneg _)
    have h0 := C.chamberFunctional_reflect_mul_nonneg γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr hle hlm
      hlb
    rw [C.chamberFunctional_reflect_mul_eq_sum γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr hle hle hlm
      hlm hlb hlb] at h0
    convert h0 using 1
    simp only [hF, hgl, C.momentOfData_add_smul γ w ρ M τ₀, C.mixedIntegrand_add_smul]
    have ht (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
        ∫ c, (C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
          (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c +
          l * C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
            (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅)) c +
          (starRingEnd ℂ) l * C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
            (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c +
          (Complex.normSq l : ℂ) * C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
            (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅)) c) =
        (∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
          (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c) +
          l * (∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
            (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅)) c) +
          (starRingEnd ℂ) l * (∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
            (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅)) c) +
          (Complex.normSq l : ℂ) * (∫ c, C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
            (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅)) c) := by
      have I1 := hint hgm hgm hgb hgb t
      have I2 := hint hgm hgm' hgb hgb' t
      have I3 := hint hgm' hgm hgb' hgb t
      have I4 := hint hgm' hgm' hgb' hgb' t
      set A := C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
        (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅))
      set B := C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g t)
        (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅))
      set D₁ := C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
        (C.momentOfData γ w ρ M τ₀ g t) (C.pairCharge (t, ∅))
      set D₂ := C.mixedIntegrand (C.momentOfData γ w ρ M τ₀ g' t)
        (C.momentOfData γ w ρ M τ₀ g' t) (C.pairCharge (t, ∅))
      have e1 : ∫ c, (A c + l * B c + (starRingEnd ℂ) l * D₁ c +
          (Complex.normSq l : ℂ) * D₂ c) = (∫ c, (A c + l * B c + (starRingEnd ℂ) l * D₁ c)) +
            ∫ c, (Complex.normSq l : ℂ) * D₂ c :=
        integral_add ((I1.add (I2.const_mul l)).add (I3.const_mul _)) (I4.const_mul _)
      have e2 : ∫ c, (A c + l * B c + (starRingEnd ℂ) l * D₁ c) =
          (∫ c, (A c + l * B c)) + ∫ c, (starRingEnd ℂ) l * D₁ c :=
        integral_add (I1.add (I2.const_mul l)) (I3.const_mul _)
      have e3 : ∫ c, (A c + l * B c) = (∫ c, A c) + ∫ c, l * B c :=
        integral_add I1 (I2.const_mul l)
      rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [Finset.sum_congr rfl fun t _ ↦ ht t]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hcs := Complex.norm_sq_le_re_mul_re_of_forall_nonneg hquad
  have hpos (g₁) (h₁ : ∀ q, g₁ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)))
      (hm₁ : ∀ S, Measurable fun q ↦ b.repr (g₁ q) S) {K₁ : ℝ}
      (hb₁ : ∀ q S, ‖b.repr (g₁ q) S‖ ≤ K₁) : 0 ≤ (F g₁ g₁).re := by
    have h := C.chamberFunctional_reflect_mul_nonneg γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr h₁ hm₁
      hb₁
    rw [C.chamberFunctional_reflect_mul_eq_sum γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr h₁ h₁ hm₁ hm₁
      hb₁ hb₁] at h
    exact (Complex.nonneg_iff.1 h).1
  rw [hrep hge' hge hgm' hgm hgb' hgb, hrep hge hge hgm hgm hgb hgb,
    hrep hge' hge' hgm' hgm' hgb' hgb']
  refine hcs.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _)
    (hpos g' hge' hgm' hgb') (norm_nonneg _))

/-! ### Insertions supported on the upper chamber sites -/

/-- The spinor components of the upper chamber sites. -/
def upperComps : Set ((X × SignedPerm (Fin (n + 1))) × s) := {a | a.1 ∈ C.split.upper}

/-- **The projection onto the generators of the upper chamber sites**, in the enumeration of the
upper components: a left inverse of `upperEmb`. -/
def upperProj : (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
    (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun q : Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 ↦
    toLex (toLex (Sum.inr (ofLex q).1), (ofLex q).2)) ∘ₗ
      (relabel C.split.blockEquiv).toLinearMap

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem upperEmb_upperProj {v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ C.upperComps) : C.split.upperEmb (C.upperProj v) = v := by
  ext q
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  rw [ChamberSplit.upperEmb_apply]
  by_cases h : a.1 ∈ C.split.upper
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [upperProj, LinearMap.comp_apply, LinearMap.funLeft_apply, ofLex_toLex,
      LinearEquiv.coe_coe, relabel_apply, ChamberSplit.blockEquiv_symm_inr,
      Equiv.symm_apply_apply]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (mem_supportSpan.1 hv _ (by simpa [upperComps] using h)).symm

omit [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem map_upperEmb_map_upperProj
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ C.upperComps) :
    map C.split.upperEmb (map C.upperProj x) = x := by
  rw [← AlgHom.comp_apply, map_comp_map]
  exact map_eq_self_of_mem_supportAlg _ (fun v hv ↦ C.upperEmb_upperProj hv) hx

omit [DecidableEq s] in
theorem map_gaugeSubst_mem_supportAlg (g : X × SignedPerm (Fin (n + 1)) → Circle)
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ C.upperComps) :
    map (gaugeSubst g) x ∈ supportAlg ℂ C.upperComps := by
  classical
  exact map_mem_supportAlg _ (fun v hv ↦ pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ by
    by_cases hkj : k = j
    · exact hkj ▸ hj
    · exfalso
      rcases hk with hk | hk <;> exact hk (by simp [Matrix.diagonal, hkj])) hv) hx

omit [DecidableEq s] in
/-- **An insertion supported on the upper chamber sites is an upper insertion**: `U` of the
projection of its gauge transform. -/
theorem upperIns_map_upperProj
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ C.upperComps) :
    C.upperIns (map C.upperProj (map (gaugeSubst C.gauge) x)) = x := by
  classical
  rw [upperIns, C.map_upperEmb_map_upperProj (C.map_gaugeSubst_mem_supportAlg _ hx)]
  have h := map_gaugeSubst_map_gaugeSubst_inv (s := s) C.gauge⁻¹ x
  rwa [inv_inv] at h

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **Coefficients after a linear substitution**: measurable and bounded if those before are. -/
theorem measurable_bounded_repr_map {I J α : Type*} [Finite I] [LinearOrder I] [Finite J]
    [LinearOrder J] [MeasurableSpace α] (f : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    {Φ : α → ExteriorAlgebra ℂ (I → ℂ)}
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr (Φ q) S) {K : ℝ}
    (hb : ∀ q S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr (Φ q) S‖ ≤ K) :
    (∀ T, Measurable fun q ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (map f (Φ q)) T) ∧
      ∃ K', ∀ q T, ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr (map f (Φ q)) T‖ ≤ K' := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have hF : ∀ x : ExteriorAlgebra ℂ (I → ℂ), map f x = ∑ S,
      id ((Pi.basisFun ℂ I).ExteriorAlgebra.repr x S) •
        map f ((Pi.basisFun ℂ I).ExteriorAlgebra S) := fun x ↦ map_eq_sum_repr_smul f x
  refine ⟨fun T ↦ measurable_repr_of_expansion (F := map f) measurable_id hF hm T,
    K * ∑ S, ∑ T, ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr
      (map f ((Pi.basisFun ℂ I).ExteriorAlgebra S)) T‖, fun q T ↦ ?_⟩
  rw [repr_eq_sum_of_expansion (F := map f) hF, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [norm_mul, id]
  refine mul_le_mul (hb q S) (Finset.single_le_sum (f := fun T ↦
    ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr (map f ((Pi.basisFun ℂ I).ExteriorAlgebra S)) T‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ T)) (norm_nonneg _)
      ((norm_nonneg _).trans (hb q S))

variable (γ w ρ) in
/-- **Reflection positivity with Grassmann insertions supported on the upper chamber sites**
([M] Theorem 4.10 in full, [LP1] `thm:reg-adapted-positivity`): for an even insertion `Φ` of the
closed-upper data with values in the Grassmann algebra of the upper chamber sites and measurable
bounded coefficients, `0 ≤ Z[Θ(Φ(θ c)) Φ(c)]`, `Θ` the reflection adapted to the seam. -/
theorem chamberFunctional_reflect_mul_nonneg_of_mem
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs : ∀ q, Φ q ∈ supportAlg ℂ C.upperComps)
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) {K : ℝ}
    (hb : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K) :
    0 ≤ AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c)) := by
  set f := C.upperProj ∘ₗ gaugeSubst (s := s) C.gauge
  have hU (q) : C.upperIns (map f (Φ q)) = Φ q := by
    rw [← map_comp_map, AlgHom.comp_apply, C.upperIns_map_upperProj (hs q)]
  obtain ⟨hgm, K', hgb⟩ := measurable_bounded_repr_map f hm hb
  have h := C.chamberFunctional_reflect_mul_nonneg γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr
    (g := fun q ↦ map f (Φ q)) (fun q ↦ map_mem_even _ (he q)) hgm hgb
  simpa only [hU] using h

variable (γ w ρ) in
/-- **Cauchy–Schwarz with Grassmann insertions supported on the upper chamber sites**:
`‖Z[Θ(Φ'(θ c)) Φ(c)]‖² ≤ ‖Z[Θ(Φ(θ c)) Φ(c)]‖ ‖Z[Θ(Φ'(θ c)) Φ'(c)]‖`. -/
theorem norm_chamberFunctional_reflect_mul_sq_le_of_mem
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs' : ∀ q, Φ' q ∈ supportAlg ℂ C.upperComps) (hs : ∀ q, Φ q ∈ supportAlg ℂ C.upperComps)
    (he' : ∀ q, Φ' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hm' : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S)
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) {K' K : ℝ}
    (hb' : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S‖ ≤ K')
    (hb : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K) :
    ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ ^ 2 ≤
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ *
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r (fun c ↦
        C.reflect γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
        Φ' (AbelianGauge.upperData C.photon c))‖ := by
  set f := C.upperProj ∘ₗ gaugeSubst (s := s) C.gauge
  have hU {Ψ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
      (h : ∀ q, Ψ q ∈ supportAlg ℂ C.upperComps) (q) : C.upperIns (map f (Ψ q)) = Ψ q := by
    rw [← map_comp_map, AlgHom.comp_apply, C.upperIns_map_upperProj (h q)]
  obtain ⟨hgm', K₁, hgb'⟩ := measurable_bounded_repr_map f hm' hb'
  obtain ⟨hgm, K₂, hgb⟩ := measurable_bounded_repr_map f hm hb
  have h := C.norm_chamberFunctional_reflect_mul_sq_le γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr
    (g' := fun q ↦ map f (Φ' q)) (g := fun q ↦ map f (Φ q)) (fun q ↦ map_mem_even _ (he' q))
    (fun q ↦ map_mem_even _ (he q)) hgm' hgm hgb' hgb
  simpa only [hU hs', hU hs] using h

end ChamberMirror

end AffineSignedPerm
