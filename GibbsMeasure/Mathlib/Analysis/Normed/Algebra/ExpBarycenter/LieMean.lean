/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The exponential mean of a family in a Lie subalgebra

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, Comm. Math.
Phys. 109 (1987), §0 before (0.5) and (0.10): for a compact group `G` with complexified Lie
algebra `𝔤ᶜ`, the mean `M({U_j})` of a family of elements of `Gᶜ` close to each other is the
element `U` near the `U_j` with `∑ j, (1/i) log (U_j U⁻¹) = 0`, the logarithm taking values in
`𝔤ᶜ`. The source does not quantify the neighbourhood: the domain of `M` is part of its data.

In a normed ring `A` with a submodule `𝔤` (the Lie algebra; `sl(n, ℂ)` in the complex matrices,
`(LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule`):

* `NormedSpace.IsLieExpBarycenter 𝔤 r U V`: `U j = exp (X j) * V` with `X j ∈ 𝔤`, `‖X j‖ < r`
  and `∑ j, X j = 0`; at `𝔤 = ⊤` it is `NormedSpace.IsExpBarycenter`
  (`NormedSpace.isLieExpBarycenter_top`).
* `NormedSpace.lieExpMeanDomain 𝔤`: the families with a barycenter in `𝔤` which is the only one
  within its own radius. No radius is chosen: two such barycenters are equal, whatever their
  radii (`NormedSpace.IsLieExpBarycenter.eq_of_unique`, from
  `NormedSpace.IsExpBarycenter.eq_of_unique`). A ring endomorphism of norm at most one carries
  barycenters within `r` to barycenters within `r` (`NormedSpace.IsExpBarycenter.map`).
* `NormedSpace.lieExpMean 𝔤 U`: that barycenter on the domain
  (`NormedSpace.lieExpMean_eq_of_unique`, `NormedSpace.isLieExpBarycenter_lieExpMean`), and `1`
  off the domain, a value no statement about the domain reads. It is invariant under permuting
  the family (0.7) (`NormedSpace.lieExpMean_comp_equiv`) and right covariant under units (0.6,
  right factor) (`NormedSpace.lieExpMean_mul_right`).

Witnesses: in a complete normed algebra the constant family of a unit `V` lies in the domain,
with mean `V` (`NormedSpace.const_mem_lieExpMeanDomain`, `NormedSpace.lieExpMean_const`); at
`𝔤 = ⊤` the domain is a neighbourhood of the diagonal
(`NormedSpace.lieExpMeanDomain_top_mem_nhds`, from `NormedSpace.eventually_exists_isExpBarycenter`)
and the mean of a family of units is its
barycenter within every small radius (`NormedSpace.eventually_lieExpMean_top_eq`). In a
C⋆-algebra the unitary barycenter of a family of unitaries of diameter `< ε` with exactly one
barycenter within `r` is its mean at `𝔤 = ⊤`
(`NormedSpace.unitaryExpBarycenter_eq_lieExpMean_top`), and for all small `r` and `ε` this holds
for every family of diameter `< ε`
(`NormedSpace.eventually_unitaryExpBarycenter_eq_lieExpMean_top`).

For `𝔤 = sl(n, ℂ)` and families of determinant `1` the means at `sl(n, ℂ)` and at `⊤` agree
(`Matrix.eventually_lieExpMean_sl_eq_lieExpMean_top`, in `…ExpBarycenter.LieMeanMatrix`). The
domain in `sl(n, ℂ)` contains the families of determinant `1` near the diagonal
(`Matrix.eventually_mem_lieExpMeanDomain_sl`), and there the mean is the restriction of the
analytic function `expBarycenter r`
(`Matrix.eventually_analyticAt_expBarycenter_and_lieExpMean_sl_eq`). The analyticity of the mean
on its domain for a general closed Lie subalgebra `𝔤` is not proved here (owed to Divergences
DEF-AVERAGE-BRANCH).
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {A ι R : Type*} [Fintype ι]

section Def

variable [NormedRing A]

/-- **Two barycenters, each the only one within its radius, are equal**, whatever the radii: the
barycenter within the smaller radius is one within the larger (`IsExpBarycenter.mono`), where
there is only one. -/
theorem IsExpBarycenter.eq_of_unique {r r' : ℝ} {U : ι → A} {V V' : A}
    (h : IsExpBarycenter r U V) (hu : ∀ W, IsExpBarycenter r U W → W = V)
    (h' : IsExpBarycenter r' U V') (hu' : ∀ W, IsExpBarycenter r' U W → W = V') : V = V' := by
  rcases le_total r r' with hr | hr
  · exact hu' V (h.mono hr)
  · exact (hu V' (h'.mono hr)).symm

/-- **A ring endomorphism of norm at most one carries barycenters to barycenters** within the
same radius: the logarithms are `f (X j)` (`f ∘ exp = exp ∘ f`, `f` Lipschitz). -/
theorem IsExpBarycenter.map [NormedAlgebra ℚ A] [CompleteSpace A] {F : Type*} [FunLike F A A]
    [RingHomClass F A A] (f : F) (hn : ∀ x, ‖f x‖ ≤ ‖x‖) {r : ℝ} {U : ι → A} {V : A}
    (h : IsExpBarycenter r U V) : IsExpBarycenter r (fun j ↦ f (U j)) (f V) := by
  have hf : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x ↦ by
    rw [one_mul]; exact hn x
  obtain ⟨X, hX, hU, hs⟩ := h
  refine ⟨fun j ↦ f (X j), fun j ↦ (hn _).trans_lt (hX j), fun j ↦ ?_, ?_⟩
  · change f (U j) = exp (f (X j)) * f V
    rw [hU j, map_mul, map_exp f hf]
  · rw [← map_sum, hs, map_zero]

variable [Semiring R] [Module R A]

/-- `V` is an **exponential barycenter of `U` in the Lie algebra `𝔤`** within `r` (CMP 109
(0.10) for the group of `𝔤`): `U j = exp (X j) * V` with `X j ∈ 𝔤` and `‖X j‖ < r` for every
`j`, and `∑ j, X j = 0`. -/
def IsLieExpBarycenter (𝔤 : Submodule R A) (r : ℝ) (U : ι → A) (V : A) : Prop :=
  ∃ X : ι → A, (∀ j, X j ∈ 𝔤) ∧ (∀ j, ‖X j‖ < r) ∧ (∀ j, U j = exp (X j) * V) ∧ ∑ j, X j = 0

variable {𝔤 : Submodule R A} {r r' : ℝ} {U : ι → A} {V : A}

/-- A barycenter in `𝔤` is an exponential barycenter. -/
theorem IsLieExpBarycenter.isExpBarycenter (h : IsLieExpBarycenter 𝔤 r U V) :
    IsExpBarycenter r U V := by
  obtain ⟨X, -, hX, hU, hs⟩ := h
  exact ⟨X, hX, hU, hs⟩

/-- **At `𝔤 = ⊤` the barycenters in `𝔤` are the exponential barycenters.** -/
theorem isLieExpBarycenter_top :
    IsLieExpBarycenter (⊤ : Submodule R A) r U V ↔ IsExpBarycenter r U V := by
  refine ⟨IsLieExpBarycenter.isExpBarycenter, ?_⟩
  rintro ⟨X, hX, hU, hs⟩
  exact ⟨X, fun _ ↦ Submodule.mem_top, hX, hU, hs⟩

theorem IsLieExpBarycenter.mono (h : IsLieExpBarycenter 𝔤 r U V) (hr : r ≤ r') :
    IsLieExpBarycenter 𝔤 r' U V := by
  obtain ⟨X, hg, hX, hU, hs⟩ := h
  exact ⟨X, hg, fun j ↦ (hX j).trans_le hr, hU, hs⟩

/-- **Two barycenters in `𝔤`, each the only one in `𝔤` within its radius, are equal**, whatever
the radii. -/
theorem IsLieExpBarycenter.eq_of_unique {V' : A} (h : IsLieExpBarycenter 𝔤 r U V)
    (hu : ∀ W, IsLieExpBarycenter 𝔤 r U W → W = V) (h' : IsLieExpBarycenter 𝔤 r' U V')
    (hu' : ∀ W, IsLieExpBarycenter 𝔤 r' U W → W = V') : V = V' := by
  rcases le_total r r' with hr | hr
  · exact hu' V (h.mono hr)
  · exact (hu V' (h'.mono hr)).symm

variable (𝔤) in
/-- **The domain of the mean in `𝔤`** (CMP 109 (0.10)): the families with a barycenter in `𝔤`
which is the only barycenter in `𝔤` within its own radius. No radius is fixed. -/
def lieExpMeanDomain : Set (ι → A) :=
  {U | ∃ r V, IsLieExpBarycenter 𝔤 r U V ∧ ∀ W, IsLieExpBarycenter 𝔤 r U W → W = V}

variable (𝔤) in
open scoped Classical in
/-- **The exponential mean in the Lie algebra `𝔤`** (CMP 109 (0.10), `M({U_j})`): on
`lieExpMeanDomain 𝔤` the barycenter in `𝔤` which is the only one within its radius
(independent of the radius, `lieExpMean_eq_of_unique`); `1` off the domain, where no statement
reads it. -/
noncomputable def lieExpMean (U : ι → A) : A :=
  if h : U ∈ lieExpMeanDomain 𝔤 then h.choose_spec.choose else 1

/-- **On its domain the mean is a barycenter in `𝔤`**, the only one within some radius. -/
theorem isLieExpBarycenter_lieExpMean (hU : U ∈ lieExpMeanDomain 𝔤) :
    ∃ r, IsLieExpBarycenter 𝔤 r U (lieExpMean 𝔤 U) ∧
      ∀ W, IsLieExpBarycenter 𝔤 r U W → W = lieExpMean 𝔤 U := by
  have h : lieExpMean 𝔤 U = hU.choose_spec.choose := by
    unfold lieExpMean
    simp only [hU, ↓reduceDIte]
  rw [h]
  exact ⟨hU.choose, hU.choose_spec.choose_spec⟩

/-- **The mean is the barycenter which is the only one within its radius**, whatever the
radius: a family with such a barycenter `V` lies in the domain and its mean is `V`. -/
theorem lieExpMean_eq_of_unique (h : IsLieExpBarycenter 𝔤 r U V)
    (hu : ∀ W, IsLieExpBarycenter 𝔤 r U W → W = V) : lieExpMean 𝔤 U = V := by
  obtain ⟨r', h', hu'⟩ := isLieExpBarycenter_lieExpMean (𝔤 := 𝔤) ⟨r, V, h, hu⟩
  exact (h.eq_of_unique hu h' hu').symm

theorem mem_lieExpMeanDomain_of_unique (h : IsLieExpBarycenter 𝔤 r U V)
    (hu : ∀ W, IsLieExpBarycenter 𝔤 r U W → W = V) : U ∈ lieExpMeanDomain 𝔤 :=
  ⟨r, V, h, hu⟩

/-- **Permutation invariance of the barycenters in `𝔤`** (CMP 109 (0.7)), and invariance under
reindexing the family. -/
theorem isLieExpBarycenter_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) :
    IsLieExpBarycenter 𝔤 r (U ∘ σ) V ↔ IsLieExpBarycenter 𝔤 r U V := by
  constructor
  · rintro ⟨X, hg, hX, hU, hs⟩
    refine ⟨X ∘ σ.symm, fun j ↦ hg _, fun j ↦ hX _, fun j ↦ by simpa using hU (σ.symm j), ?_⟩
    rw [← hs]
    exact Equiv.sum_comp σ.symm X
  · rintro ⟨X, hg, hX, hU, hs⟩
    exact ⟨X ∘ σ, fun j ↦ hg _, fun j ↦ hX _, fun j ↦ hU (σ j),
      by rw [← hs]; exact Equiv.sum_comp σ X⟩

/-- **Permutation invariance of the mean** (CMP 109 (0.7)), and invariance under reindexing: on
and off the domain. -/
theorem lieExpMean_comp_equiv {κ : Type*} [Fintype κ] (σ : κ ≃ ι) (U : ι → A) :
    lieExpMean 𝔤 (U ∘ σ) = lieExpMean 𝔤 U := by
  by_cases hU : U ∈ lieExpMeanDomain 𝔤
  · obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
    exact lieExpMean_eq_of_unique ((isLieExpBarycenter_comp_equiv σ).2 h)
      fun W hW ↦ hu W ((isLieExpBarycenter_comp_equiv σ).1 hW)
  · have hU' : U ∘ σ ∉ lieExpMeanDomain 𝔤 := fun ⟨r, V, h, hu⟩ ↦
      hU ⟨r, V, (isLieExpBarycenter_comp_equiv σ).1 h,
        fun W hW ↦ hu W ((isLieExpBarycenter_comp_equiv σ).2 hW)⟩
    unfold lieExpMean
    simp only [hU, hU', ↓reduceDIte]

/-- **Right covariance of the mean** (CMP 109 (0.6), right factor): on the domain, multiplying the
family on the right by a unit `g` multiplies the mean on the right by `g`. -/
theorem lieExpMean_mul_right (g : Aˣ) (hU : U ∈ lieExpMeanDomain 𝔤) :
    lieExpMean 𝔤 (fun j ↦ U j * g) = lieExpMean 𝔤 U * g := by
  obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hU
  refine lieExpMean_eq_of_unique (r := r) ?_ fun W hW ↦ ?_
  · obtain ⟨X, hg, hX, hUV, hs⟩ := h
    exact ⟨X, hg, hX, fun j ↦ by simp only [hUV j, mul_assoc], hs⟩
  · obtain ⟨X, hg, hX, hUW, hs⟩ := hW
    have h' : IsLieExpBarycenter 𝔤 r U (W * ↑g⁻¹) :=
      ⟨X, hg, hX, fun j ↦ by rw [← mul_assoc, ← hUW j, mul_assoc, Units.mul_inv, mul_one], hs⟩
    rw [← hu _ h', mul_assoc, Units.inv_mul, mul_one]

end Def

section Banach

variable {𝕂 : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Semiring R] [Module R A]

variable (𝕂) in
include 𝕂 in
/-- **Witness of the domain: the constant families of units.** In a complete normed algebra, for
every `𝔤` the constant family of a unit `V` has the barycenter `V` in `𝔤` (all `X j = 0`), the
only one within every small radius (`eventually_isExpBarycenter_unique`). -/
theorem exists_isLieExpBarycenter_const_unique [Nonempty ι] (𝔤 : Submodule R A) {V : A}
    (hV : IsUnit V) : ∃ r, IsLieExpBarycenter 𝔤 r (fun _ : ι ↦ V) V ∧
      ∀ W, IsLieExpBarycenter 𝔤 r (fun _ : ι ↦ V) W → W = V := by
  obtain ⟨r, huniq, hr⟩ := ((eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι)).and
    self_mem_nhdsWithin).exists
  have h : IsLieExpBarycenter 𝔤 r (fun _ : ι ↦ V) V :=
    ⟨0, fun _ ↦ 𝔤.zero_mem, fun _ ↦ by simpa using hr, fun _ ↦ by simp, by simp⟩
  exact ⟨r, h, fun W hW ↦
    (huniq _ V W (fun _ ↦ hV) h.isExpBarycenter hW.isExpBarycenter).symm⟩

variable (𝕂) in
include 𝕂 in
/-- **The constant family of a unit lies in the domain of the mean.** -/
theorem const_mem_lieExpMeanDomain [Nonempty ι] (𝔤 : Submodule R A) {V : A} (hV : IsUnit V) :
    (fun _ : ι ↦ V) ∈ lieExpMeanDomain 𝔤 := by
  obtain ⟨r, h, hu⟩ := exists_isLieExpBarycenter_const_unique 𝕂 (ι := ι) 𝔤 hV
  exact ⟨r, V, h, hu⟩

variable (𝕂) in
include 𝕂 in
/-- **The mean of the constant family of a unit is that unit.** -/
theorem lieExpMean_const [Nonempty ι] (𝔤 : Submodule R A) {V : A} (hV : IsUnit V) :
    lieExpMean 𝔤 (fun _ : ι ↦ V) = V := by
  obtain ⟨r, h, hu⟩ := exists_isLieExpBarycenter_const_unique 𝕂 (ι := ι) 𝔤 hV
  exact lieExpMean_eq_of_unique h hu

variable (𝕂) in
include 𝕂 in
/-- **The mean at `⊤` of a family of units is its barycenter within every small radius**: for all
small `r`, a barycenter within `r` of a family of units is the only one
(`eventually_isExpBarycenter_unique`). -/
theorem eventually_lieExpMean_top_eq [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (U : ι → A) (V : A), (∀ j, IsUnit (U j)) →
      IsExpBarycenter r U V → lieExpMean (⊤ : Submodule R A) U = V := by
  filter_upwards [eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι)] with r huniq U V hU hV
  exact lieExpMean_eq_of_unique (isLieExpBarycenter_top.2 hV)
    fun W hW ↦ huniq U W V hU (isLieExpBarycenter_top.1 hW) hV

variable (𝕂) in
include 𝕂 in
/-- **Barycenters within a fixed radius exist near the diagonal**: for every `r > 0`, every
family close enough to the constant family of a unit `V₀` consists of units and has a
barycenter within `r`, a unit (`exists_isExpBarycenter`, `Units.nhds`). -/
theorem eventually_exists_isExpBarycenter [Nonempty ι] {r : ℝ} (hr : 0 < r) (V₀ : Aˣ) :
    ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : A)),
      (∀ j, IsUnit (U j)) ∧ ∃ V, IsUnit V ∧ IsExpBarycenter r U V := by
  obtain ⟨ε, hε, hex⟩ := exists_isExpBarycenter 𝕂 (A := A) (ι := ι) hr
  have h1 : ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : A)), ∀ j : ι,
      ‖U j * ((V₀⁻¹ : Aˣ) : A) - 1‖ < ε := by
    refine Filter.eventually_all.2 fun j ↦ ?_
    have hc : Continuous fun U : ι → A ↦ U j * ((V₀⁻¹ : Aˣ) : A) - 1 := by fun_prop
    have ht : Tendsto (fun U : ι → A ↦ U j * ((V₀⁻¹ : Aˣ) : A) - 1)
        (𝓝 fun _ ↦ (V₀ : A)) (𝓝 0) := by
      simpa using hc.tendsto (fun _ : ι ↦ (V₀ : A))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hε)] with U hU
    simpa using hU
  have h2 : ∀ᶠ U in 𝓝 (fun _ : ι ↦ (V₀ : A)), ∀ j : ι, IsUnit (U j) :=
    Filter.eventually_all.2 fun j ↦
      ((continuous_apply j).tendsto (fun _ : ι ↦ (V₀ : A))).eventually_mem (Units.nhds V₀)
  filter_upwards [h1, h2] with U hU hUu
  exact ⟨hUu, hex U V₀ hU⟩

variable (𝕂) in
include 𝕂 in
/-- **At `𝔤 = ⊤` the domain of the mean is a neighbourhood of the diagonal** (CMP 109 (0.10):
the mean is defined on the families close to each other): in a complete normed algebra every
family close enough to the constant family of a unit `V₀` has a barycenter within a small `r`
(`eventually_exists_isExpBarycenter`), the only one within `r`
(`eventually_isExpBarycenter_unique`). -/
theorem lieExpMeanDomain_top_mem_nhds [Nonempty ι] (V₀ : Aˣ) :
    lieExpMeanDomain (⊤ : Submodule R A) ∈ 𝓝 (fun _ : ι ↦ (V₀ : A)) := by
  obtain ⟨r, huniq, hr⟩ := ((eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι)).and
    self_mem_nhdsWithin).exists
  filter_upwards [eventually_exists_isExpBarycenter 𝕂 (ι := ι) hr V₀] with U hU
  obtain ⟨hUu, V, -, hV⟩ := hU
  exact ⟨r, V, isLieExpBarycenter_top.2 hV,
    fun W hW ↦ huniq U W V hUu (isLieExpBarycenter_top.1 hW) hV⟩

end Banach

section CStar

variable [CStarAlgebra A]

/-- **The unitary barycenter of a family with exactly one barycenter is that barycenter**, at
every tolerance within which the family lies, whatever the default. -/
theorem unitaryExpBarycenter_eq_of_unique {r ε : ℝ} {U : ι → unitary A} {V : unitary A}
    (d : unitary A) (hε : ∀ j k, ‖(U j : A) - U k‖ < ε)
    (hV : IsExpBarycenter r (fun j ↦ (U j : A)) V)
    (hu : ∀ W, IsExpBarycenter r (fun j ↦ (U j : A)) W → W = V) :
    unitaryExpBarycenter r ε U d = V := by
  have he : expBarycenter r (fun j ↦ (U j : A)) = V := hV.expBarycenter_eq hu
  unfold unitaryExpBarycenter
  split_ifs with h
  · exact Subtype.ext he
  · exact absurd ⟨hε, by rw [he]; exact V.2⟩ h

/-- **The unitary barycenter is the mean at `𝔤 = ⊤`** (the operation of the carrier at a pair
`(r, ε)` is CMP 109's mean (0.10) of `U(n)`): for a family of unitaries of diameter `< ε` with
exactly one barycenter within `r`, `unitaryExpBarycenter r ε U d` is `lieExpMean ⊤`. -/
theorem unitaryExpBarycenter_eq_lieExpMean_top {r ε : ℝ} {U : ι → unitary A} {V : unitary A}
    (d : unitary A) (hε : ∀ j k, ‖(U j : A) - U k‖ < ε)
    (hV : IsExpBarycenter r (fun j ↦ (U j : A)) V)
    (hu : ∀ W, IsExpBarycenter r (fun j ↦ (U j : A)) W → W = V) :
    (unitaryExpBarycenter r ε U d : A) =
      lieExpMean (⊤ : Submodule ℂ A) fun j ↦ (U j : A) := by
  rw [unitaryExpBarycenter_eq_of_unique d hε hV hu]
  exact (lieExpMean_eq_of_unique (isLieExpBarycenter_top.2 hV)
    fun W hW ↦ hu W (isLieExpBarycenter_top.1 hW)).symm

/-- **For all small tolerances the unitary barycenter is the mean at `𝔤 = ⊤`** on every family
of diameter `< ε` (`eventually_unitaryExpBarycenter`, `unitaryExpBarycenter_eq_lieExpMean_top`).
-/
theorem eventually_unitaryExpBarycenter_eq_lieExpMean_top [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : ι → unitary A) (d : unitary A),
      (∀ j k, ‖(U j : A) - U k‖ < ε) →
        (unitaryExpBarycenter r ε U d : A) =
          lieExpMean (⊤ : Submodule ℂ A) fun j ↦ (U j : A) := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι)] with r h
  filter_upwards [h] with ε hε U d hU
  obtain ⟨hb, hu, -, -⟩ := hε U d hU
  exact (lieExpMean_eq_of_unique (isLieExpBarycenter_top.2 hb)
    fun W hW ↦ hu W (isLieExpBarycenter_top.1 hW)).symm

end CStar

end NormedSpace
