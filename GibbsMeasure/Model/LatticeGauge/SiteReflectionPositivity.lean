/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ReflectionPositivity
public import GibbsMeasure.Specification.PeriodicGibbs

/-!
# Site reflection positivity of the Wilson weight

GibbsMeasure's reflection `hatReflAt N k : x_k ↦ -x_k` of the cubic torus `(ℤ/2N)ᵈ` (Georgii
(17.15)) passes through sites: it fixes the planes `x_k = 0` and `x_k = N`
(`hatReflAt_eq_self_iff`) and exchanges the closed slabs `0 ≤ x_k ≤ N` and `N ≤ x_k ≤ 2N` that
they bound. It is the link reflection `torusReflAt` followed by the step `e_k`
(`hatReflAt_eq_torusReflAt_add_single`). On gauge fields
(`gaugeHatReflAt`) it fixes the links inside the two planes and reverses the links of direction
`k`, none of which it fixes: `⟨x, k⟩` goes to `⟨torusReflAt x, k⟩` (`hatReflAt_sub_single`,
`torusReflAt_ne_self`). Splitting every link at its midpoint as for `gaugeReflAt` turns it into a
permutation of half-links (`halfLinkHatReflAt`), which fixes the halves of the plane links. The
plaquettes inside the two planes are fixed together with their links, and they are the only
fixed ones (`plaquetteHatReflAt_eq_self`); every other plaquette lies in exactly one of the slabs
(`val_le_and_iff_of_plaquetteHatReflAt_ne`). So no plaquette is cut: in
`integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg` the plane plaquettes are positive plaquettes
fixed by the reflection, the cut hypothesis is void, and site reflection positivity holds for
every bounded observable of the links of the slab
(`LatticeGauge.integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg`, Osterwalder–Seiler).
A `k`-link of the slab starts in `0 ≤ x_k < N`; on `ℤ/2` (`N = 1`) this picks one of the two links
joining the planes, which the reflection exchanges.
-/

public section

open MeasureTheory Matrix
open MeasureTheory.GibbsMeasure
open scoped ComplexOrder ComplexConjugate

namespace LatticeGauge

variable {G 𝕜 n : Type*} [Group G] [RCLike 𝕜] [Fintype n] [DecidableEq n] {d N : ℕ}

/-! ### Gauge fields, half-links and plaquettes -/

/-- The reflection of a gauge field on the links `⟨x, μ⟩ : x → x + e_μ` through `x_k = 0`:
`⟨x, μ⟩`, `μ ≠ k`, goes to `⟨R̂ x, μ⟩`, and `⟨x, k⟩` to `⟨R̂ x - e_k, k⟩` reversed. -/
@[expose]
def gaugeHatReflAt {G : Type*} [Inv G] (N : ℕ) (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G := fun l ↦
  if l.dir = k then (U ⟨hatReflAt N k l.site - Pi.single k 1, k⟩)⁻¹
  else U ⟨hatReflAt N k l.site, l.dir⟩

/-- The permutation of the links under the reflection through `x_k = 0`: `⟨x, μ⟩`, `μ ≠ k`, goes
to `⟨R̂ x, μ⟩`; `⟨x, k⟩` goes to the reversed link `⟨R̂ x - e_k, k⟩`. -/
@[expose]
def linkHatReflAt (N : ℕ) (k : Fin d) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ≃ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm (fun l ↦ if l.dir = k then ⟨hatReflAt N k l.site - Pi.single k 1, k⟩
      else ⟨hatReflAt N k l.site, l.dir⟩) <| by
    rintro ⟨x, μ⟩
    by_cases h : μ = k
    · subst h
      simp [hatReflAt_sub_single_self, hatReflAt_hatReflAt]
    · simp [h, hatReflAt_hatReflAt]

variable (G) in
/-- **The site reflection of gauge fields as a transformation** of the link configurations
(Georgii (5.1)): the links move by `linkHatReflAt` and those of direction `k` are inverted. It
acts on configurations as `gaugeHatReflAt` (`gaugeHatReflectionAt_toFun`). -/
@[expose]
def gaugeHatReflectionAt [MeasurableSpace G] [MeasurableInv G] (N : ℕ) (k : Fin d) :
    Transformation (LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) G where
  sites := linkHatReflAt N k
  spin l := if l.dir = k then MeasurableEquiv.inv G else MeasurableEquiv.refl G

theorem gaugeHatReflectionAt_toFun [MeasurableSpace G] [MeasurableInv G] (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    (gaugeHatReflectionAt G N k).toFun U = gaugeHatReflAt N k U := by
  funext ⟨x, σ⟩
  by_cases h : σ = k
  · subst h
    simp [Transformation.toFun, gaugeHatReflectionAt, linkHatReflAt, gaugeHatReflAt]
  · simp [Transformation.toFun, gaugeHatReflectionAt, linkHatReflAt, gaugeHatReflAt, h]

/-- On gauge fields, the site reflection is the link reflection of the field translated by
`e_k`. -/
theorem gaugeHatReflAt_eq_gaugeReflAt (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    gaugeHatReflAt N k U = gaugeReflAt N k fun l ↦ U ⟨l.site + Pi.single k 1, l.dir⟩ := by
  funext ⟨x, μ⟩
  simp only [gaugeHatReflAt, gaugeReflAt, hatReflAt_eq_torusReflAt_add_single, sub_add_cancel,
    add_sub_cancel_right]

theorem measurable_gaugeHatReflAt [MeasurableSpace G] [MeasurableInv G] (k : Fin d) :
    Measurable (gaugeHatReflAt (G := G) N k) :=
  Measurable.of_eval fun l ↦ by
    unfold gaugeHatReflAt
    split_ifs
    exacts [(measurable_pi_apply _).inv, measurable_pi_apply _]

/-- The character of a reflected square is that of its mirror image, based at `R̂ x`, or at
`R̂ x - e_k` if the square spans direction `k`. -/
theorem re_trace_squareHolonomy_gaugeHatReflAt (ρ : G →* unitaryGroup n 𝕜) (k : Fin d)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) (x : Fin d → ZMod (2 * N)) {μ ν : Fin d}
    (h : μ ≠ ν) :
    RCLike.re (trace (ρ (squareHolonomy (Pi.single · 1) (gaugeHatReflAt N k U) x μ ν) :
      Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (squareHolonomy (Pi.single · 1) U (if μ = k ∨ ν = k then
        hatReflAt N k x - Pi.single k 1 else hatReflAt N k x) μ ν) : Matrix n n 𝕜)) := by
  rw [gaugeHatReflAt_eq_gaugeReflAt, re_trace_squareHolonomy_gaugeReflAt ρ k _ x h,
    squareHolonomy_translate, hatReflAt_sub_single, hatReflAt_eq_torusReflAt_add_single]
  split_ifs <;> simp only [sub_add_cancel]

/-- The reflection of half-links through `x_k = 0`. The link `l = ⟨x, μ⟩` is split at its
midpoint into `.inl l`, ending at `x`, and `.inr l`, ending at `x + e_μ`; the reflection maps them
onto the halves of the reflected link, exchanging the two kinds on the links of direction `k`,
which it reverses. It fixes the halves of `⟨x, μ⟩`, `μ ≠ k`, exactly when `x` lies in a plane
`x_k ∈ {0, N}` (`hatReflAt_eq_self_iff`). -/
@[expose]
def halfLinkHatReflAt (N : ℕ) (k : Fin d) :
    LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ≃
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm
    (Sum.elim (fun l ↦ if l.dir = k then .inr ⟨hatReflAt N k l.site - Pi.single k 1, k⟩
        else .inl ⟨hatReflAt N k l.site, l.dir⟩)
      fun l ↦ if l.dir = k then .inl ⟨hatReflAt N k l.site - Pi.single k 1, k⟩
        else .inr ⟨hatReflAt N k l.site, l.dir⟩) <| by
    rintro (⟨x, μ⟩ | ⟨x, μ⟩) <;> by_cases hμ : μ = k <;>
      simp [hμ, hatReflAt_sub_single_self, hatReflAt_hatReflAt]

theorem halfLinkHatReflAt_inl_self (k : Fin d) (x : Fin d → ZMod (2 * N)) :
    halfLinkHatReflAt N k (.inl ⟨x, k⟩) = .inr ⟨hatReflAt N k x - Pi.single k 1, k⟩ := by
  simp [halfLinkHatReflAt, Function.Involutive.coe_toPerm]

theorem halfLinkHatReflAt_inr_self (k : Fin d) (x : Fin d → ZMod (2 * N)) :
    halfLinkHatReflAt N k (.inr ⟨x, k⟩) = .inl ⟨hatReflAt N k x - Pi.single k 1, k⟩ := by
  simp [halfLinkHatReflAt, Function.Involutive.coe_toPerm]

theorem halfLinkHatReflAt_inl_of_ne {k μ : Fin d} (h : μ ≠ k) (x : Fin d → ZMod (2 * N)) :
    halfLinkHatReflAt N k (.inl ⟨x, μ⟩) = .inl ⟨hatReflAt N k x, μ⟩ := by
  simp [halfLinkHatReflAt, Function.Involutive.coe_toPerm, h]

theorem halfLinkHatReflAt_inr_of_ne {k μ : Fin d} (h : μ ≠ k) (x : Fin d → ZMod (2 * N)) :
    halfLinkHatReflAt N k (.inr ⟨x, μ⟩) = .inr ⟨hatReflAt N k x, μ⟩ := by
  simp [halfLinkHatReflAt, Function.Involutive.coe_toPerm, h]

/-- Gluing half-links commutes with the reflections: `Φ (V ∘ r̂) = Θ̂ (Φ V)` for
`Φ V l = (V (.inl l))⁻¹ * V (.inr l)`. -/
theorem inv_mul_comp_halfLinkHatReflAt (k : Fin d)
    (V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕ LatticeLink (Fin d → ZMod (2 * N)) (Fin d) →
      G) :
    (fun l ↦ ((V ∘ halfLinkHatReflAt N k) (.inl l))⁻¹ * (V ∘ halfLinkHatReflAt N k) (.inr l)) =
      gaugeHatReflAt N k fun l ↦ (V (.inl l))⁻¹ * V (.inr l) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = k
  · subst hμ
    simp [halfLinkHatReflAt_inl_self, halfLinkHatReflAt_inr_self, gaugeHatReflAt,
      _root_.mul_inv_rev]
  · simp [halfLinkHatReflAt_inl_of_ne hμ, halfLinkHatReflAt_inr_of_ne hμ, gaugeHatReflAt, hμ]

/-- The reflection of the plaquettes `⟨x, μ, ν⟩`, `μ < ν`, through `x_k = 0`: the image is based
at `R̂ x - e_k` if the plaquette spans direction `k` (it is then reversed), else at `R̂ x`. -/
@[expose]
def plaquetteHatReflAt (N : ℕ) (k : Fin d) :
    LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d) ≃
      LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d) :=
  Function.Involutive.toPerm (fun p ↦ ⟨if p.dir1 = k ∨ p.dir2 = k then
    hatReflAt N k p.site - Pi.single k 1 else hatReflAt N k p.site, p.dir1, p.dir2,
      p.dir1_lt_dir2⟩) <| by
    rintro ⟨x, μ, ν, h⟩
    by_cases hμν : μ = k ∨ ν = k <;>
      simp [hμν, hatReflAt_sub_single_self, hatReflAt_hatReflAt]

theorem plaquetteHatReflAt_apply (k : Fin d) (x : Fin d → ZMod (2 * N)) {μ ν : Fin d}
    (h : μ < ν) :
    plaquetteHatReflAt N k ⟨x, μ, ν, h⟩ = ⟨if μ = k ∨ ν = k then
      hatReflAt N k x - Pi.single k 1 else hatReflAt N k x, μ, ν, h⟩ :=
  rfl

/-- A plaquette fixed by the reflection lies in one of the planes `x_k ∈ {0, N}`: those spanning
direction `k` are all moved. -/
theorem plaquetteHatReflAt_eq_self [NeZero N] {k : Fin d} {x : Fin d → ZMod (2 * N)}
    {μ ν : Fin d} {h : μ < ν} (hp : plaquetteHatReflAt N k ⟨x, μ, ν, h⟩ = ⟨x, μ, ν, h⟩) :
    ¬(μ = k ∨ ν = k) ∧ (x k = 0 ∨ x k = N) := by
  have h' := congrArg LatticePlaquette.site hp
  rw [plaquetteHatReflAt_apply] at h'
  by_cases hμν : μ = k ∨ ν = k
  · rw [ite_eq_left hμν, hatReflAt_sub_single] at h'
    exact absurd h' (torusReflAt_ne_self k x)
  · rw [ite_eq_right hμν, hatReflAt_eq_self_iff] at h'
    exact ⟨hμν, h'⟩

/-- Off the planes `x_k ∈ {0, N}`, the reflection exchanges the plaquettes of the slab
`0 ≤ x_k ≤ N` (based at `x_k ≤ N`, and at `x_k < N` if they span direction `k`) and those of the
slab `N ≤ x_k ≤ 2N`. -/
theorem val_le_and_iff_of_plaquetteHatReflAt_ne [NeZero N] {k : Fin d}
    {x : Fin d → ZMod (2 * N)} {μ ν : Fin d} {h : μ < ν}
    (hp : plaquetteHatReflAt N k ⟨x, μ, ν, h⟩ ≠ ⟨x, μ, ν, h⟩) :
    ((x k).val ≤ N ∧ (μ = k ∨ ν = k → (x k).val < N)) ↔
      ¬(((plaquetteHatReflAt N k ⟨x, μ, ν, h⟩).site k).val ≤ N ∧
        (μ = k ∨ ν = k → ((plaquetteHatReflAt N k ⟨x, μ, ν, h⟩).site k).val < N)) := by
  rw [plaquetteHatReflAt_apply]
  simp only
  by_cases hμν : μ = k ∨ ν = k
  · simp only [hμν, ite_true, forall_const, hatReflAt_sub_single, and_iff_right_of_imp le_of_lt]
    rw [torusReflAt_mem_filter_iff, not_not]
  · have hx : hatReflAt N k x ≠ x := fun hx ↦
      hp (by rw [plaquetteHatReflAt_apply, ite_eq_right hμν, hx])
    simp only [hμν, ite_false, false_implies, and_true]
    rw [val_hatReflAt_le_iff hx, not_not]

/-! ### Reflection positivity -/

/-- **Site reflection positivity of the Wilson weight on the cubic torus** (Osterwalder–Seiler).
On `(ℤ/2N)ᵈ` with independent links of law `ν`, a left-invariant probability (Haar measure of a
compact group), `0 ≤ ∫ conj (F (Θ̂ U)) * F U * exp (β * ∑ₚ re tr ρ (U_p))` for `β ≥ 0`,
`Θ̂ = gaugeHatReflAt N k`, and every bounded `F` of the links of the slab `0 ≤ x_k ≤ N` (a link of
direction `k` starts below `N`). The midpoint split `U l = a⁻¹ * b`
(`measurePreserving_pi_sum_inv_mul`) makes `Θ̂` the permutation `halfLinkHatReflAt` and uses
only the left invariance of `ν` (inverting the `k`-links of one slab instead would need `ν`
inversion invariant); the plaquettes of the planes `x_k ∈ {0, N}` are fixed with their links and
count as positive, and no plaquette is cut. -/
theorem integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg [NeZero N] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (k : Fin d) (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) {β : ℝ} (hβ : 0 ≤ β)
    {F : (LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) → 𝕜} (hF : Measurable F)
    (hFP : DependsOn F {l | (l.site k).val ≤ N ∧ (l.dir = k → (l.site k).val < N)})
    {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    0 ≤ ∫ U, conj (F (gaugeHatReflAt N k U)) * F U *
      Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜)))
          ∂Measure.pi fun _ ↦ ν := by
  have hN : N < 2 * N := by have := NeZero.pos N; omega
  have hk {σ : Fin d} (hσ : σ ≠ k) (y : Fin d → ZMod (2 * N)) :
      (y + Pi.single σ 1 : Fin d → ZMod (2 * N)) k = y k := by
    simp [Ne.symm hσ]
  -- half-links, and the half-links of the links of the slab
  have hΦ := measurePreserving_pi_sum_inv_mul (ι := LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ν
  have hΦm := hΦ.measurable
  let S : Set (LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) :=
    {l | (l.site k).val ≤ N ∧ (l.dir = k → (l.site k).val < N)}
  let P' : Set (LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) :=
    {z | Sum.elim id id z ∈ S}
  have hP' : ∀ z, halfLinkHatReflAt N k z ≠ z → (z ∈ P' ↔ halfLinkHatReflAt N k z ∉ P') := by
    rintro (⟨x, μ⟩ | ⟨x, μ⟩) hz <;> by_cases hμ : μ = k
    · subst hμ
      simp only [halfLinkHatReflAt_inl_self, hatReflAt_sub_single, P', S, Set.mem_ofPred_eq,
        Sum.elim_inl, Sum.elim_inr, id, forall_const, and_iff_right_of_imp le_of_lt]
      rw [torusReflAt_mem_filter_iff, not_not]
    · have hx : hatReflAt N k x ≠ x := fun h ↦ hz (by rw [halfLinkHatReflAt_inl_of_ne hμ, h])
      simp only [halfLinkHatReflAt_inl_of_ne hμ, P', S, Set.mem_ofPred_eq, Sum.elim_inl, id, hμ,
        false_implies, and_true]
      rw [val_hatReflAt_le_iff hx, not_not]
    · subst hμ
      simp only [halfLinkHatReflAt_inr_self, hatReflAt_sub_single, P', S, Set.mem_ofPred_eq,
        Sum.elim_inl, Sum.elim_inr, id, forall_const, and_iff_right_of_imp le_of_lt]
      rw [torusReflAt_mem_filter_iff, not_not]
    · have hx : hatReflAt N k x ≠ x := fun h ↦ hz (by rw [halfLinkHatReflAt_inr_of_ne hμ, h])
      simp only [halfLinkHatReflAt_inr_of_ne hμ, P', S, Set.mem_ofPred_eq, Sum.elim_inr, id, hμ,
        false_implies, and_true]
      rw [val_hatReflAt_le_iff hx, not_not]
  have hΦP (l : LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) (hl : l ∈ S)
      {V V' : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G}
      (h : ∀ z ∈ P', V z = V' z) :
      (V (.inl l))⁻¹ * V (.inr l) = (V' (.inl l))⁻¹ * V' (.inr l) := by
    rw [h (.inl l) hl, h (.inr l) hl]
  -- the plaquettes of the slab see only its links
  let Q : Set (LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :=
    {p | (p.site k).val ≤ N ∧ (p.dir1 = k ∨ p.dir2 = k → (p.site k).val < N)}
  have hs : ∀ p, plaquetteHatReflAt N k p ≠ p → (p ∈ Q ↔ plaquetteHatReflAt N k p ∉ Q) := by
    rintro ⟨x, μ, ν, hμν⟩ hp
    exact val_le_and_iff_of_plaquetteHatReflAt_ne hp
  have hS {x : Fin d → ZMod (2 * N)} {μ ν : Fin d} (hμν : μ ≠ ν) (h₁ : (x k).val ≤ N)
      (h₂ : μ = k ∨ ν = k → (x k).val < N) :
      (⟨x + Pi.single μ 1, ν⟩ : LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈ S := by
    by_cases hμ : μ = k
    · subst hμ
      have hv := h₂ (.inl rfl)
      have h₃ : ((x + Pi.single μ 1 : Fin d → ZMod (2 * N)) μ).val = (x μ).val + 1 := by
        rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add_one_eq_ite, ite_eq_right (by omega)]
      simp only [S, Set.mem_ofPred_eq, h₃]
      exact ⟨by omega, fun h ↦ absurd h hμν.symm⟩
    · simp only [S, Set.mem_ofPred_eq, hk hμ]
      exact ⟨h₁, fun hν ↦ h₂ (.inr hν)⟩
  have hQ : ∀ p ∈ Q,
      DependsOn (fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
          plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p) P' := by
    rintro ⟨x, μ, ν, hμν⟩ ⟨h₁, h₂⟩ V V' h
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hΦP ⟨x, μ⟩ ⟨h₁, fun hμ ↦ h₂ (.inl hμ)⟩ h, hΦP _ (hS hμν.ne h₁ h₂) h,
      hΦP _ (hS hμν.ne' h₁ fun h ↦ h₂ h.symm) h, hΦP ⟨x, ν⟩ ⟨h₁, fun hν ↦ h₂ (.inr hν)⟩ h]
  -- every plaquette is reflected onto its mirror image; the fixed ones are positive
  have hsQ : ∀ p ∈ Q,
      ∀ V, RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) (plaquetteHatReflAt N k p)) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ ((V ∘ halfLinkHatReflAt N k) (.inl l))⁻¹ * (V ∘ halfLinkHatReflAt N k) (.inr l))
          p) : Matrix n n 𝕜)) := by
    rintro ⟨x, μ, ν, hμν⟩ - V
    rw [inv_mul_comp_halfLinkHatReflAt]
    exact (re_trace_squareHolonomy_gaugeHatReflAt ρ k _ x hμν.ne).symm
  have hfix : ∀ p, plaquetteHatReflAt N k p = p → p ∈ Q := by
    rintro ⟨x, μ, ν, hμν⟩ hp
    obtain ⟨h, hx⟩ := plaquetteHatReflAt_eq_self hp
    refine ⟨?_, fun h' ↦ absurd h' h⟩
    rcases hx with hx | hx <;> simp [hx, ZMod.val_cast_of_lt hN]
  have hholm (p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d)) :
      Measurable fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
        LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
          plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p :=
    (measurable_plaquetteHolonomy _ p).comp hΦm
  have hFP' : DependsOn (fun V : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) ⊕
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦ F fun l ↦ (V (.inl l))⁻¹ * V (.inr l))
        P' := fun V V' h ↦
    hFP fun l hl ↦ hΦP l hl h
  have h := integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg (ν := fun _ ↦ ν)
    (halfLinkHatReflAt N k) (fun _ ↦ rfl) hP' ρ hρ
    (hol := fun p V ↦ plaquetteHolonomy (Pi.single · 1) (fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) p)
    hholm (plaquetteHatReflAt N k) (Q := Q) hs hQ
  replace h := h hsQ (g := fun _ _ ↦ 1) (fun _ _ _ ↦ measurable_const)
    (fun _ _ _ _ _ _ ↦ rfl) (fun p hp hQp ↦ absurd (hfix p hp) hQp) hβ
    (F := fun V ↦ F fun l ↦ (V (.inl l))⁻¹ * V (.inr l)) (hF.comp hΦm) hFP' fun V ↦ hC _
  have hfm : Measurable fun U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G ↦
      conj (F (gaugeHatReflAt N k U)) * F U *
        (Real.exp (β * ∑ p : LatticePlaquette (Fin d → ZMod (2 * N)) (Fin d),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U p) : Matrix n n 𝕜))) : 𝕜) := by
    have hc : Measurable (starRingEnd 𝕜) := RCLike.continuous_conj.measurable
    exact ((hc.comp (hF.comp (measurable_gaugeHatReflAt k))).mul hF).mul
      (RCLike.continuous_ofReal.measurable.comp (Real.measurable_exp.comp (measurable_const.mul
        (Finset.measurable_sum _ fun p _ ↦ RCLike.continuous_re.measurable.comp
          (Finset.measurable_sum _ fun i _ ↦ (hρ i i).comp
            (measurable_plaquetteHolonomy _ p))))))
  rw [← hΦ.map_eq, integral_map hΦm.aemeasurable hfm.aestronglyMeasurable]
  simpa only [inv_mul_comp_halfLinkHatReflAt] using h

end LatticeGauge
