/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberHeights
public import GibbsMeasure.Model.AbelianGauge.SpatialBlock
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Powers

/-!
# Unequal slab folds of the chamber functional (coordinate case)

The chamber functional on `T × Y` with fixed even half-slab insertions and bounded measurable
scalar insertions of thick slabs of different heights is the trace of the ordered product of the
slab operators of their step-product integrands
(`chamberFunctional_heights_eq_tsum_inner_slabOp`, [LP1] `eq:slab-trace` for slabs of different
heights). The step-product integrand of a thick slab depends only on the cross-section `Y`, not
on the time cycle (`stepChamberIntegrand_eq_of`, through `spatialBlock_eq`), and the reflection
carries it to the step-product integrand of the reflected insertions
(`reflectIntegrand_stepChamberIntegrand`). On a torus of `2N + 2` thick slabs of equal height, the
fold of a scalar insertion (`foldScalar`) has the partition function `Tr (𝔖⋆ 𝔖)^{N+1} ≥ 0`
(`chamberFunctional_fold_eq_trace`, `chamberFunctional_fold_nonneg`, [LP1] `eq:sides-slab-norm`).
The trace Hölder inequality (`norm_chamberFunctional_heights_pow_le_prod_trace`) then gives
**the unequal slab folds** ([LP1] `prop:unequal-slabs`, `eq:sides-holder`, coordinate mirrors and
straight closing): for scalar insertions `Gⱼ` of `2N + 2` thick slabs of heights `hⱼ` of `𝕋`,

`|Z_𝕋[∏ⱼ Gⱼ]|^{2N+2} ≤ ∏ⱼ |Z_{𝕋ⱼ}[fold Gⱼ]|`,

`𝕋ⱼ` any torus with the same cross-section and `2N + 2` slabs of height `hⱼ`
(`norm_chamberFunctional_heights_pow_le_prod_fold`). The volumes satisfy
`(2N + 2) |𝕋| = ∑ⱼ |𝕋ⱼ|` ([LP1] `eq:sides-volumes`, `card_mul_eq_sum_card`).

The diagonal mirrors of [LP1] `prop:unequal-slabs` (diagonal cross-sections, characters and the
parity operator in the closing factor) are not covered here.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4 `eq:slab-trace`, `prop:slab-fold-holder`, §10 `prop:unequal-slabs`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The slab integrands do not see the time cycle -/

section TimeCycle

variable {T T' Y : Type*} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup Y] [DecidableEq T]
  [DecidableEq T'] [DecidableEq Y] [Fintype Y] {n : ℕ} (τ : T) (τ' : T') (e' : Fin n → Y)
  {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]

theorem chamberSymSlabMatrix_eq_of (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl =
      chamberSymSlabMatrix (r := r) τ' e' s γ w ρ M ev Yu Yl := by
  funext z
  simp only [chamberSymSlabMatrix, spatialBlock_eq τ τ']

theorem chamberSymSlabIntegrand_eq_of (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs Yu Yl =
      chamberSymSlabIntegrand τ' e' s γ w ρ M ev bgs Yu Yl := by
  funext D
  simp only [chamberSymSlabIntegrand, chamberSymSlabMatrix_eq_of τ τ']

/-- **The step-product integrand of a thick slab does not depend on the time cycle.** -/
theorem stepChamberIntegrand_eq_of {L : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (G : SlabData e' r L → ℂ)
    (Yu Yl : Fin (L + 1) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    stepChamberIntegrand τ e' s γ w ρ M ev bgs G Yu Yl =
      stepChamberIntegrand τ' e' s γ w ρ M ev bgs G Yu Yl := by
  funext D
  simp only [stepChamberIntegrand, chamberSymSlabIntegrand_eq_of τ τ']

end TimeCycle

/-! ### The reflection rule -/

/-- The conjugate transpose of an ordered product of matrices is the ordered product of the
conjugate transposes in the reverse order. -/
theorem _root_.Matrix.conjTranspose_list_prod_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {H : ℕ} (A : Fin H → Matrix ι ι ℂ),
      (List.ofFn A).prodᴴ = (List.ofFn fun l ↦ (A l.rev)ᴴ).prod
  | 0, A => by simp
  | H + 1, A => by
    rw [List.ofFn_succ, List.prod_cons, conjTranspose_mul, Matrix.conjTranspose_list_prod_ofFn,
      List.ofFn_succ', List.prod_concat]
    simp only [Fin.rev_castSucc, Fin.rev_last]

section Reflect

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]
  {L : ℕ}

/-- **The reflection of a step-product integrand** is the step-product integrand of the reflected
scalar and of the reflected half-slab insertions, the steps in the reverse order. -/
theorem reflectIntegrand_stepChamberIntegrand (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (G : SlabData e' r L → ℂ)
    (Yu Yl : Fin (L + 1) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    reflectIntegrand (stepChamberIntegrand τ e' s γ w ρ M ev bgs G Yu Yl) =
      stepChamberIntegrand τ e' s γ w ρ M ev bgs (fun D ↦ star (G (reflectSlabData D)))
        (fun q d ↦ CliffordAlgebra.reverse (mapSemilinear pairConj (Yl q.rev (reflectSlabData d))))
        (fun q d ↦ CliffordAlgebra.reverse (mapSemilinear pairConj (Yu q.rev (reflectSlabData d))))
    := by
  funext D
  rw [reflectIntegrand, stepChamberIntegrand, stepChamberIntegrand, conjTranspose_smul,
    Matrix.conjTranspose_list_prod_ofFn]
  congr 1
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun q ↦ ?_))
  rw [Fin.rev_rev, slabStep_reflectSlabData]
  exact congrFun (reflectIntegrand_chamberSymSlabIntegrand τ e' γ w ρ M ev bgs (Yu q.rev)
    (Yl q.rev)) (slabStep D q.rev)

end Reflect

/-! ### The fold of a scalar insertion -/

section FoldScalar

variable {Y : Type*} [AddCommGroup Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {N L : ℕ}

/-- **The fold of a scalar insertion of a thick slab** over `2N + 2` slabs: the reflected insertion
`D ↦ conj (G (Θ D))` on the even slabs, the insertion on the odd ones. -/
def foldScalar (G : SlabData e' r L → ℂ) (J : Fin (2 * N + 2)) : SlabData e' r L → ℂ :=
  if (J : ℕ) % 2 = 0 then fun D ↦ star (G (reflectSlabData D)) else G

theorem measurable_foldScalar [Finite Y] {G : SlabData e' r L → ℂ} (hG : Measurable G)
    (J : Fin (2 * N + 2)) : Measurable (foldScalar G J) := by
  have := Fintype.ofFinite Y
  unfold foldScalar
  split_ifs
  · exact continuous_star.measurable.comp (hG.comp measurable_reflectSlabData)
  · exact hG

theorem norm_foldScalar_le {G : SlabData e' r L → ℂ} {CG : ℝ} (hG : ∀ D, ‖G D‖ ≤ CG)
    (J : Fin (2 * N + 2)) (D : SlabData e' r L) : ‖foldScalar G J D‖ ≤ CG := by
  unfold foldScalar
  split_ifs
  · rw [norm_star]
    exact hG _
  · exact hG D

end FoldScalar

section FoldStep

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]
  {N L : ℕ}

/-- **The step-product integrand of the fold of a scalar insertion** is the fold of its
step-product integrand. -/
theorem stepChamberIntegrand_foldScalar (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (G : SlabData e' r L → ℂ)
    (J : Fin (2 * N + 2)) :
    stepChamberIntegrand τ e' s γ w ρ M ev bgs (foldScalar G J) (fun _ _ ↦ 1) (fun _ _ ↦ 1) =
      foldIntegrand (stepChamberIntegrand τ e' s γ w ρ M ev bgs G (fun _ _ ↦ 1) (fun _ _ ↦ 1))
        J := by
  unfold foldScalar foldIntegrand
  split_ifs
  · rw [reflectIntegrand_stepChamberIntegrand]
    simp only [map_one, CliffordAlgebra.reverse.map_one]
  · rfl

end FoldStep

/-! ### The slab trace, the fold identity and the unequal slab folds -/

section Unequal

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

open MeasureTheory ContinuousLinearMap
open scoped ComplexOrder

/-- `0 ≤ (A⋆ A)^m`. -/
theorem _root_.ContinuousLinearMap.adjoint_mul_self_pow_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (m : ℕ) :
    0 ≤ (adjoint A * A) ^ m := by
  have h0 : 0 ≤ adjoint A * A := by
    rw [← star_eq_adjoint]
    exact star_mul_self_nonneg A
  exact CStarAlgebra.pow_nonneg _ m h0

/-- **The slab trace formula for thick slabs of different heights** ([LP] `eq:slab-trace`,
coordinate mirrors, straight closing): the chamber functional with fixed even half-slab
insertions and bounded measurable scalar insertions `G J` of the thick slabs is the trace of the
ordered product of the slab operators of their step-product integrands. -/
theorem chamberFunctional_heights_eq_tsum_inner_slabOp (hr : 0 < r) {K k : ℕ}
    {L : Fin (K + 2) → ℕ} (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    {G : (J : Fin (K + 2)) → SlabData e' r (L J) → ℂ} (hG : ∀ J, Measurable (G J))
    {CG : Fin (K + 2) → ℝ} (hGb : ∀ J D, ‖G J D‖ ≤ CG J)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))))) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) •
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks Yu Yl j)).prod) =
      ∑' i, ⟪b i, (List.ofFn fun J ↦ slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
        (fun p _ ↦ Yu (thickSlabSigma hk J p)) (fun p _ ↦ Yl (thickSlabSigma hk J p)))).prod
          (b i)⟫_ℂ :=
  (chamberFunctional_heights_eq_integral_trace τ e' hk e he hγ hγγ hγ0 hev hw0 hwl hρ M bgs t₀
    (fun i _ ↦ Yu i) (fun i _ ↦ Yl i) (fun i _ ↦ hYu i) (fun i _ ↦ hYl i) G).trans
    (integral_trace_eq_tsum_inner_slabOp_sigma hr (thickTimesSigma_castSucc_add hk he)
      (thickTimesSigma_last_add hk he)
      (fun J ↦ measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs (hG J) _ _)
      (fun J ↦ lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev
        bgs (hGb J) _ _) b)

omit [AddCommGroup Y] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The fermionic insertion `1` of every slab. -/
theorem list_prod_ofFn_map_pairBlocks_one {k : ℕ} (e : Fin (k + 2) ≃ T) (ev : s → ℝ) :
    (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j)
      (pairBlocks (fun _ : Fin (k + 2) ↦
        (1 : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) (fun _ ↦ 1) j)).prod = 1 := by
  simp only [pairBlocks_const, map_one, List.ofFn_const, List.prod_replicate, one_pow]

/-- **The fold identity of a scalar insertion** ([LP] `eq:sides-slab-norm`, coordinate mirrors):
on a torus of `2N + 2` thick slabs of `L + 1` steps, the chamber functional of the fold of a
bounded measurable scalar insertion `G` is `Tr (𝔖[G]⋆ 𝔖[G])^{N+1}`, `𝔖[G]` the slab operator of
the step-product integrand of `G`. -/
theorem chamberFunctional_fold_eq_trace (hr : 0 < r) {N L k : ℕ}
    (hk : k + 2 = ∑ _J : Fin (2 * N + 2), (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    {G : SlabData e' r L → ℂ} (hG : Measurable G) {CG : ℝ} (hGb : ∀ D, ‖G D‖ ≤ CG)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, foldScalar G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) • 1) =
      ContinuousLinearMap.trace ((adjoint (slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs G
        (fun _ _ ↦ 1) (fun _ _ ↦ 1))) * slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs G
          (fun _ _ ↦ 1) (fun _ _ ↦ 1))) ^ (N + 1)) := by
  refine (exists_countable_hilbertBasis_slice (e := e') (k := 1)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr).elim fun v hv ↦ hv.elim fun hv hb ↦
      hb.elim fun b ↦ ?_
  have h := chamberFunctional_heights_eq_tsum_inner_slabOp τ e' hr hk e he hγ hγγ hγ0 hev hw0 hwl
    hρ M bgs t₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Subalgebra.one_mem _)
    (fun _ ↦ Subalgebra.one_mem _) (G := foldScalar G) (measurable_foldScalar hG)
    (norm_foldScalar_le hGb) b
  rw [list_prod_ofFn_map_pairBlocks_one] at h
  refine h.trans ?_
  have hops : (List.ofFn fun J : Fin (2 * N + 2) ↦ slabOp (stepChamberIntegrand τ e' s γ w ρ M ev
      bgs (foldScalar G J) (fun _ _ ↦ 1) (fun _ _ ↦ 1))).prod =
      (adjoint (slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs G (fun _ _ ↦ 1)
        (fun _ _ ↦ 1))) * slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs G (fun _ _ ↦ 1)
          (fun _ _ ↦ 1))) ^ (N + 1) := by
    simp only [stepChamberIntegrand_foldScalar]
    have hf := list_prod_ofFn_slabOp_foldIntegrand (M := N) hr
      (measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs hG (fun _ ↦ 1) (fun _ ↦ 1))
      (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs hGb
        (fun _ ↦ 1) (fun _ ↦ 1))
    rw [mul_def]
    exact hf
  rw [trace_eq_traceOfBasis (adjoint_mul_self_pow_nonneg _ _).of_nonneg b, traceOfBasis]
  exact congrArg (fun X ↦ ∑' i, ⟪b i, X (b i)⟫_ℂ) hops

/-- **The fold of a scalar insertion has a nonnegative partition function** ([LP1]
`eq:sides-slab-norm`). -/
theorem chamberFunctional_fold_nonneg (hr : 0 < r) {N L k : ℕ}
    (hk : k + 2 = ∑ _J : Fin (2 * N + 2), (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    {G : SlabData e' r L → ℂ} (hG : Measurable G) {CG : ℝ} (hGb : ∀ D, ‖G D‖ ≤ CG) :
    0 ≤ chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, foldScalar G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) • 1) := by
  let : MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  exact le_of_le_of_eq (trace_nonneg (adjoint_mul_self_pow_nonneg _ _))
    (chamberFunctional_fold_eq_trace τ e' hr hk e he hγ hγγ hγ0 hev hw0 hwl hρ M bgs t₀ hG
      hGb).symm

/-- **The trace Hölder bound over thick slabs of different heights** ([LP] `eq:sides-holder`
before the fold identity, coordinate mirrors and straight closing): for `2N + 2` thick slabs
with fixed even half-slab insertions and bounded measurable scalar insertions `G J`,
`|Z_𝕋[∏ⱼ Gⱼ]|^{2N+2} ≤ ∏ⱼ |Tr (𝔖ⱼ⋆ 𝔖ⱼ)^{N+1}|`, `𝔖ⱼ` the slab operator of the thick slab `j`. -/
theorem norm_chamberFunctional_heights_pow_le_prod_trace (hr : 0 < r) {N k : ℕ}
    {L : Fin (2 * N + 2) → ℕ} (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    {G : (J : Fin (2 * N + 2)) → SlabData e' r (L J) → ℂ} (hG : ∀ J, Measurable (G J))
    {CG : Fin (2 * N + 2) → ℝ} (hGb : ∀ J D, ‖G J D‖ ≤ CG J)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) •
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks Yu Yl j)).prod)‖ ^
        (2 * (N + 1)) ≤
      ∏ J, ‖ContinuousLinearMap.trace ((adjoint (slabOp (stepChamberIntegrand τ e' s γ w ρ M ev
        bgs (G J) (fun p _ ↦ Yu (thickSlabSigma hk J p)) (fun p _ ↦ Yl (thickSlabSigma hk J p)))) *
          slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
            (fun p _ ↦ Yu (thickSlabSigma hk J p)) (fun p _ ↦ Yl (thickSlabSigma hk J p)))) ^
              (N + 1))‖ := by
  refine (exists_countable_hilbertBasis_slice (e := e') (k := 1)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr).elim fun v hv ↦ hv.elim fun hv hb ↦
      hb.elim fun b ↦ ?_
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
  have hHS : ∀ J, ∑' i, ‖slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
      (fun p _ ↦ Yu (thickSlabSigma hk J p)) (fun p _ ↦ Yl (thickSlabSigma hk J p))) (b i)‖ₑ ^ 2 ≠
        ⊤ := fun J ↦
    tsum_enorm_apply_sq_ne_top_of_hasL2Kernel
      (hasL2Kernel_slabOp hr (measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs (hG J) _ _)
        (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs
          (hGb J) _ _))
      (memLp_slabKernel hr (measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs (hG J) _ _)
        (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs
          (hGb J) _ _)) b
  have hZ := chamberFunctional_heights_eq_tsum_inner_slabOp τ e' hr hk e he hγ hγγ hγ0 hev hw0
    hwl hρ M bgs t₀ Yu Yl hYu hYl hG hGb b
  refine (le_of_eq (congrArg (‖·‖ ^ (2 * (N + 1))) hZ)).trans
    ((norm_tsum_inner_prod_ofFn_pow_le b (N + 1) _ hHS).trans
      (le_of_eq (Finset.prod_congr rfl fun J _ ↦ ?_)))
  exact congrArg norm (trace_eq_traceOfBasis (adjoint_mul_self_pow_nonneg _ _).of_nonneg b).symm

/-- **The unequal slab folds** ([LP] `prop:unequal-slabs`, `eq:sides-holder` with
`eq:sides-slab-norm`, coordinate mirrors and straight closing): for bounded measurable scalar
insertions `G J` of `2N + 2` thick slabs of heights `L J + 1` of the torus `T × Y`, and tori
`Tf J × Y` with the same cross-section and `2N + 2` slabs of height `L J + 1`,
`|Z_𝕋[∏ⱼ Gⱼ]|^{2N+2} ≤ ∏ⱼ |Z_{𝕋ⱼ}[fold Gⱼ]|`. -/
theorem norm_chamberFunctional_heights_pow_le_prod_fold (hr : 0 < r) {N k : ℕ}
    {L : Fin (2 * N + 2) → ℕ} (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    {G : (J : Fin (2 * N + 2)) → SlabData e' r (L J) → ℂ} (hG : ∀ J, Measurable (G J))
    {CG : Fin (2 * N + 2) → ℝ} (hGb : ∀ J D, ‖G J D‖ ≤ CG J)
    {Tf : Fin (2 * N + 2) → Type*} [∀ J, AddCommGroup (Tf J)] [∀ J, DecidableEq (Tf J)]
    [∀ J, Fintype (Tf J)] [∀ J, LinearOrder (((Tf J × Y) × SignedPerm (Fin (n + 1))) × s)]
    (τf : (J : Fin (2 * N + 2)) → Tf J) {kf : Fin (2 * N + 2) → ℕ}
    (hkf : ∀ J, kf J + 2 = ∑ _J' : Fin (2 * N + 2), (L J + 1))
    (ef : (J : Fin (2 * N + 2)) → Fin (kf J + 2) ≃ Tf J)
    (hef : ∀ J i, ef J (finRotate (kf J + 2) i) + τf J = ef J i)
    (t₀f : (J : Fin (2 * N + 2)) → Tf J) :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (∏ J, G J (restrictSlabSigma τ e' r (thickTimesSigma hk e) J (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) • 1)‖ ^ (2 * (N + 1)) ≤
      ∏ J, ‖chamberFunctional (timeHom (τf J) e') γ w ρ M (slabBackground bgs (t₀f J)) r (fun c ↦
        (∏ J', foldScalar (G J) J' (restrictSlabSigma (τf J) e' r (thickTimesSigma (hkf J) (ef J))
          J' (sliceData (τf J) e' r (configurationCongr r 1 (fun_timeHom_single (τf J) e') c)))) •
            1)‖ := by
  let : MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  refine (exists_countable_hilbertBasis_slice (e := e') (k := 1)
    (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr).elim fun v hv ↦ hv.elim fun hv hb ↦
      hb.elim fun b ↦ ?_
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := Finset (SlabIndex s n Y ×ₗ Fin 2)) hr
  have hHS : ∀ J, ∑' i, ‖slabOp (stepChamberIntegrand τ e' s γ w ρ M ev bgs (G J)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1)) (b i)‖ₑ ^ 2 ≠ ⊤ := fun J ↦
    tsum_enorm_apply_sq_ne_top_of_hasL2Kernel
      (hasL2Kernel_slabOp hr (measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs (hG J)
        (fun _ ↦ 1) (fun _ ↦ 1))
        (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs
          (hGb J) (fun _ ↦ 1) (fun _ ↦ 1)))
      (memLp_slabKernel hr (measurable_stepChamberIntegrand_const τ e' γ w ρ M ev bgs (hG J)
        (fun _ ↦ 1) (fun _ ↦ 1))
        (lintegral_slabAbsKernel_stepChamberIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs
          (hGb J) (fun _ ↦ 1) (fun _ ↦ 1))) b
  have hZ := chamberFunctional_heights_eq_tsum_inner_slabOp τ e' hr hk e he hγ hγγ hγ0 hev hw0
    hwl hρ M bgs t₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Subalgebra.one_mem _)
    (fun _ ↦ Subalgebra.one_mem _) hG hGb b
  rw [list_prod_ofFn_map_pairBlocks_one] at hZ
  refine (le_of_eq (congrArg (‖·‖ ^ (2 * (N + 1))) hZ)).trans
    ((norm_tsum_inner_prod_ofFn_pow_le b (N + 1) _ hHS).trans
      (le_of_eq (Finset.prod_congr rfl fun J _ ↦ ?_)))
  have hf := chamberFunctional_fold_eq_trace (τf J) e' hr (hkf J) (ef J) (hef J) hγ hγγ hγ0 hev
    hw0 hwl hρ M bgs (t₀f J) (hG J) (hGb J)
  have hS := stepChamberIntegrand_eq_of (τf J) τ e' γ w ρ M ev bgs (G J) (fun _ _ ↦ 1)
    (fun _ _ ↦ 1)
  refine congrArg norm
    ((trace_eq_traceOfBasis (adjoint_mul_self_pow_nonneg _ _).of_nonneg b).symm.trans
    (hf.trans (congrArg (fun X ↦ ContinuousLinearMap.trace
      ((adjoint (slabOp X) * slabOp X) ^ (N + 1))) hS)).symm)

end Unequal

/-! ### The volumes -/

/-- **The volumes of the unequal slab folds** ([LP] `eq:sides-volumes`): a torus `T × Y` of
`2N + 2` thick slabs of heights `L J + 1` and tori `Tf J × Y` of `2N + 2` slabs of height `L J + 1`
satisfy `(2N + 2) |T × Y| = ∑ⱼ |Tf J × Y|`. -/
theorem card_mul_eq_sum_card {T Y : Type*} [Fintype T] [Fintype Y] {N k : ℕ}
    {L : Fin (2 * N + 2) → ℕ} (hk : k + 2 = ∑ J, (L J + 1)) (e : Fin (k + 2) ≃ T)
    {Tf : Fin (2 * N + 2) → Type*} [∀ J, Fintype (Tf J)] {kf : Fin (2 * N + 2) → ℕ}
    (hkf : ∀ J, kf J + 2 = ∑ _J' : Fin (2 * N + 2), (L J + 1))
    (ef : (J : Fin (2 * N + 2)) → Fin (kf J + 2) ≃ Tf J) :
    (2 * N + 2) * Fintype.card (T × Y) = ∑ J, Fintype.card (Tf J × Y) := by
  rw [Fintype.card_prod, ← Fintype.card_congr e, Fintype.card_fin, hk, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Fintype.card_prod, ← Fintype.card_congr (ef J), Fintype.card_fin, hkf J, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end AbelianGauge
