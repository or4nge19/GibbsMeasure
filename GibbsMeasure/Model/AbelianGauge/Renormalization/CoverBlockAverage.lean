/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockIntertwining

/-!
# Block averages under the antiperiodic pullback; coarse families at full strength on covers

Along a projection `pr` of chamber sites with weight `σ` (`σ² = 1`) that maps every block of `β₂`
bijectively onto a block of `β₁`, with a block map `bp` (`β₁ ∘ pr = bp ∘ β₂`) and phases
`φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)` for a block phase `c`, the block average `𝒬` (`blockAverageUnits`)
takes `σ`-weighted pullbacks of chamber fields to `c`-weighted pullbacks of block fields, and its
reverse `𝒬♯` (`blockLiftUnits`) takes `c`-weighted pullbacks of block fields to `σ`-weighted
pullbacks (QED3.tex 31a47c5 l.12944–12946: "nested block averages and transports commute with
pullback", for the two rectangular maps separately). With them, the full-strength forms of the
coarse families of eq:local-coarse-families (l.7745–7753) on a cover follow from the intertwining
of the inverse of the fine operator:

* `blockLiftUnits_mulVec_apply`, `blockAverageUnits_mulVec_apply`: the maps on one torus;
* `blockLiftUnits_mulVec_comp`, `blockAverageUnits_mulVec_comp`: `𝒬♯` and `𝒬` on covers;
* `smul_inv_mul_blockLiftUnits_mulVec_comp`: `a b F⁻¹ 𝒬♯` (the value of `H_k(1)`) on covers;
* `smul_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_comp`: `a b² 𝒬 F⁻¹ 𝒬♯` (the value
  of `∑_X M_k(X)`) on covers.

Both are REDUCTIONS on the weighted image of the inverse; that the carrier's `H(1)` and
`∑_X M(X)` take these values is the one-torus spec (`weakenedMeanField_one_eq_meanFieldC`,
`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC` take it as a premise). `Γ_k(1)` and the
polymer-by-polymer form `M̃(X) = ∑_{p X' = X} M(X')` are not stated here.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

variable {V' V s : Type*} [Fintype V'] [Fintype V] [DecidableEq s] [Fintype s]

omit [Fintype V] in
/-- **`𝒬♯` on one torus**: `(𝒬♯ g)(v, α) = φ(v)⁻¹ g(β v, α)`. -/
theorem blockLiftUnits_mulVec_apply {B : Type*} [DecidableEq B] [Fintype B] (β : V → B)
    (φ : V → ℂˣ) (g : B × s → ℂ) (a : V × s) :
    (blockLiftUnits β φ *ᵥ g) a = (((φ a.1)⁻¹ : ℂˣ) : ℂ) * g (β a.1, a.2) := by
  simp only [mulVec, dotProduct, blockLiftUnits_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (β a.1, a.2)]
  · simp
  · intro e _ he
    exact ite_eq_right fun h ↦ he (Prod.ext h.1.symm h.2.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **`𝒬` on one torus**: `(𝒬 f)(e, α) = |E_e|⁻¹ ∑_{β v = e} φ(v) f(v, α)`. -/
theorem blockAverageUnits_mulVec_apply {B : Type*} [DecidableEq B] (β : V → B) (φ : V → ℂˣ)
    (f : V × s → ℂ) (e : B × s) :
    (blockAverageUnits β φ *ᵥ f) e =
      ((#{v | β v = e.1} : ℕ) : ℂ)⁻¹ * ∑ v with β v = e.1, (φ v : ℂ) * f (v, e.2) := by
  simp only [mulVec, dotProduct, blockAverageUnits_apply, ite_mul, zero_mul,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : β v = e.1
  · rw [Finset.sum_eq_single e.2 (fun t _ ht ↦ ite_eq_right fun h ↦ ht h.2)
      (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left (show β v = e.1 ∧ e.2 = e.2 from ⟨hv, rfl⟩), ite_eq_left hv]
    ring
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ hv h.1

omit [Fintype V'] [Fintype V] in
/-- **`𝒬♯` takes `c`-weighted pullbacks of block fields to `σ`-weighted pullbacks** (QED3.tex
31a47c5 l.12944–12946 for the reverse block average): if `β₁ ∘ pr = bp ∘ β₂`, `σ² = 1` and
`φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`, then `𝒬♯₂ (c · bp^* g) = σ · pr^* (𝒬♯₁ g)`. WEAKER THAN THE
PRINT: nothing (the print's antiperiodic signs are `σ`, its block characters `c`). -/
theorem blockLiftUnits_mulVec_comp {B₂ B₁ : Type*} [DecidableEq B₂] [DecidableEq B₁] [Fintype B₂]
    [Fintype B₁] (pr : V' → V) (bp : B₂ → B₁) {β₂ : V' → B₂} {β₁ : V → B₁}
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) {σ : V' → ℂˣ} (hσ : ∀ v, σ v * σ v = 1) {φ₂ : V' → ℂˣ}
    {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (g : B₁ × s → ℂ) :
    blockLiftUnits β₂ φ₂ *ᵥ (fun e ↦ (c e.1 : ℂ) * g (bp e.1, e.2)) =
      fun a ↦ (σ a.1 : ℂ) * (blockLiftUnits β₁ φ₁ *ᵥ g) (pr a.1, a.2) := by
  funext a
  simp only [blockLiftUnits_mulVec_apply]
  rw [hβ, hφ]
  have hS : (σ a.1 : ℂ) * σ a.1 = 1 := by rw [← Units.val_mul, hσ, Units.val_one]
  have hC : ((c (β₂ a.1) : ℂ))⁻¹ * c (β₂ a.1) = 1 := inv_mul_cancel₀ (Units.ne_zero _)
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, mul_inv]
  rw [inv_eq_of_mul_eq_one_right hS]
  linear_combination ((σ a.1 : ℂ) * ((φ₁ (pr a.1) : ℂ))⁻¹ * g (bp (β₂ a.1), a.2)) * hC

/-- **`𝒬` takes `σ`-weighted pullbacks of chamber fields to `c`-weighted pullbacks** (QED3.tex
31a47c5 l.12944–12946 for the block average): if `pr` maps every block of `β₂` bijectively onto a
block of `β₁`, `β₁ ∘ pr = bp ∘ β₂`, every block of `β₂` is inhabited, `σ² = 1` and
`φ₂ = σ · (φ₁ ∘ pr) · (c ∘ β₂)`, then `𝒬₂ (σ · pr^* f) = c · bp^* (𝒬₁ f)`. WEAKER THAN THE
PRINT: nothing (the print's blocks are inhabited). -/
theorem blockAverageUnits_mulVec_comp {B₂ B₁ : Type*} [DecidableEq B₂] [DecidableEq B₁]
    (pr : V' → V) (bp : B₂ → B₁) {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hs₂ : Function.Surjective β₂) {σ : V' → ℂˣ}
    (hσ : ∀ v, σ v * σ v = 1) {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ)
    (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v)) (f : V × s → ℂ) :
    blockAverageUnits β₂ φ₂ *ᵥ (fun a ↦ (σ a.1 : ℂ) * f (pr a.1, a.2)) =
      fun e ↦ (c e.1 : ℂ) * (blockAverageUnits β₁ φ₁ *ᵥ f) (bp e.1, e.2) := by
  funext e
  obtain ⟨v₀, hv₀⟩ := hs₂ e.1
  have hb := hbij v₀
  rw [hv₀, hβ v₀, hv₀] at hb
  have hcard : #({v | β₂ v = e.1} : Finset V') = #({y | β₁ y = bp e.1} : Finset V) := by
    refine Finset.card_nbij pr (fun v hv ↦ ?_) (fun x hx y hy h ↦ ?_) fun y hy ↦ ?_
    · simpa using hb.mapsTo (show β₂ v = e.1 by simpa using hv)
    · exact hb.injOn (by simpa using hx) (by simpa using hy) h
    · obtain ⟨x, hx, rfl⟩ := hb.surjOn (by simpa using hy)
      exact ⟨x, by simpa using hx, rfl⟩
  have hsum : ∑ v with β₂ v = e.1, (φ₂ v : ℂ) * ((σ v : ℂ) * f (pr v, e.2)) =
      (c e.1 : ℂ) * ∑ y with β₁ y = bp e.1, (φ₁ y : ℂ) * f (y, e.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij pr (fun v hv ↦ ?_) (fun x hx y hy h ↦ ?_) (fun y hy ↦ ?_)
      fun v hv ↦ ?_
    · simpa using hb.mapsTo (show β₂ v = e.1 by simpa using hv)
    · exact hb.injOn (by simpa using hx) (by simpa using hy) h
    · obtain ⟨x, hx, rfl⟩ := hb.surjOn (by simpa using hy)
      exact ⟨x, by simpa using hx, rfl⟩
    · have hve : β₂ v = e.1 := by simpa using hv
      have hS : (σ v : ℂ) * σ v = 1 := by rw [← Units.val_mul, hσ, Units.val_one]
      rw [hφ, hve]
      simp only [Units.val_mul]
      linear_combination ((φ₁ (pr v) : ℂ) * c e.1 * f (pr v, e.2)) * hS
  simp only [blockAverageUnits_mulVec_apply]
  rw [hsum, hcard]
  ring

/-- **REDUCTION (premise first: the inverse of the fine operator of the cover is the `σ`-weighted
image of the smaller torus's inverse). `a b F⁻¹ 𝒬♯`, the value of `H_k(1)`, on covers** (QED3.tex
31a47c5 l.12977–12978 at `H_k`, eq:local-coarse-families l.7747 at parameter value one): under
the hypotheses of `blockLiftUnits_mulVec_comp`, `a b F₂⁻¹ 𝒬♯₂ (c · bp^* g) =
σ · pr^* (a b F₁⁻¹ 𝒬♯₁ g)`. WEAKER THAN THE PRINT: the carrier's `H(1)` is this value by the
one-torus spec (`weakenedMeanField_one_eq_meanFieldC` takes it as a premise); the weighted image
of the inverse is a premise. -/
theorem smul_inv_mul_blockLiftUnits_mulVec_comp {B₂ B₁ : Type*} [DecidableEq B₂]
    [DecidableEq B₁] [Fintype B₂] [Fintype B₁] [DecidableEq V'] [DecidableEq V]
    (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {F₂ : Matrix (V' × s) (V' × s) ℂ} {F₁ : Matrix (V × s) (V × s) ℂ}
    (hF : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) F₂⁻¹ F₁⁻¹)
    {β₂ : V' → B₂} {β₁ : V → B₁} (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (ab : ℂ) (g : B₁ × s → ℂ) :
    (ab • (F₂⁻¹ * blockLiftUnits β₂ φ₂)) *ᵥ (fun e ↦ (c e.1 : ℂ) * g (bp e.1, e.2)) =
      fun a ↦ (σ a.1 : ℂ) * ((ab • (F₁⁻¹ * blockLiftUnits β₁ φ₁)) *ᵥ g) (pr a.1, a.2) := by
  have hL := blockLiftUnits_mulVec_comp (s := s) pr bp hβ hσ c hφ g
  have hI := hF.mulVec (blockLiftUnits β₁ φ₁ *ᵥ g)
  funext a
  simp only [smul_mulVec, ← mulVec_mulVec, hL, Pi.smul_apply, smul_eq_mul]
  simp only [hI]
  ring

/-- **REDUCTION (premise first: the inverse of the fine operator of the cover is the `σ`-weighted
image of the smaller torus's inverse). `a b² 𝒬 F⁻¹ 𝒬♯`, the value of `∑_X M_k(X)`, on covers**
(QED3.tex 31a47c5 l.12983–12984, "the polymer sum identities give the exact polymer operators",
at the total sum; eq:local-coarse-families l.7752): under the hypotheses of
`blockAverageUnits_mulVec_comp`, `a b² 𝒬₂ F₂⁻¹ 𝒬♯₂ (c · bp^* g) = c · bp^* (a b² 𝒬₁ F₁⁻¹ 𝒬♯₁ g)`.
WEAKER THAN THE PRINT: the carrier's `∑_X M(X)` is this value by the one-torus spec
(`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC` takes it as a premise); the weighted
image of the inverse is a premise; the polymer-by-polymer form `M̃(X)` is not stated. -/
theorem smul_blockAverageUnits_mul_inv_mul_blockLiftUnits_mulVec_comp {B₂ B₁ : Type*}
    [DecidableEq B₂] [DecidableEq B₁] [Fintype B₂] [Fintype B₁] [DecidableEq V'] [DecidableEq V]
    (pr : V' → V) (bp : B₂ → B₁) {σ : V' → ℂˣ}
    {F₂ : Matrix (V' × s) (V' × s) ℂ} {F₁ : Matrix (V × s) (V × s) ℂ}
    (hF : IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) (fun a ↦ (σ a.1 : ℂ)) F₂⁻¹ F₁⁻¹)
    {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)})
    (hβ : ∀ v, β₁ (pr v) = bp (β₂ v)) (hs₂ : Function.Surjective β₂) (hσ : ∀ v, σ v * σ v = 1)
    {φ₂ : V' → ℂˣ} {φ₁ : V → ℂˣ} (c : B₂ → ℂˣ) (hφ : ∀ v, φ₂ v = σ v * φ₁ (pr v) * c (β₂ v))
    (ab2 : ℂ) (g : B₁ × s → ℂ) :
    (ab2 • (blockAverageUnits β₂ φ₂ * F₂⁻¹ * blockLiftUnits β₂ φ₂)) *ᵥ
        (fun e ↦ (c e.1 : ℂ) * g (bp e.1, e.2)) =
      fun e ↦ (c e.1 : ℂ) *
        ((ab2 • (blockAverageUnits β₁ φ₁ * F₁⁻¹ * blockLiftUnits β₁ φ₁)) *ᵥ g) (bp e.1, e.2) := by
  have hL := blockLiftUnits_mulVec_comp (s := s) pr bp hβ hσ c hφ g
  have hI := hF.mulVec (blockLiftUnits β₁ φ₁ *ᵥ g)
  have hA := blockAverageUnits_mulVec_comp (s := s) pr bp hbij hβ hs₂ hσ c hφ
    (F₁⁻¹ *ᵥ (blockLiftUnits β₁ φ₁ *ᵥ g))
  funext e
  simp only [smul_mulVec, ← mulVec_mulVec, hL, Pi.smul_apply, smul_eq_mul]
  simp only [hI, hA]
  ring

end AffineSignedPerm
