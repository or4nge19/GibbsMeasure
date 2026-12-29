/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HessianCurvatureRow
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.DualBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionJetNorm

/-!
# The first variation of the action at a small field, up to the covariant curl-curl

T. Bałaban, CMP 102 (1985), 277, (127)–(136), pp. 297–298: on a domain sequence, at a background of
the class, the derivative `𝒜′(y)` of the action at a field `y` of small norm (43) is the operator
`D⋆ D y` up to terms of the order `ℓ⁻³`. In the weak form one derivative stays on the direction, so
only the norm (43) of `y` is read.

* `norm_fderiv_fderiv_weightedWilsonActionC_sub_curlAdjointCurl_single_le`: the curvature term;
* `exists_norm_fderiv_weightedWilsonActionC_single_sub_curlAdjointCurl_le`: at one link;
* `exists_norm_fderiv_weightedWilsonActionC_le_sum_unitaryConj_sub`: the weak form.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped ComplexOrder

variable {ι A : Type*} [CStarAlgebra A] [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
  [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

section Site

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The curvature term of the second variation at one link, on a domain sequence**: at a
background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and for a field `Z` of covariant jet norm at most `r`,
`𝒜″(0)(Z, u δ_l)` differs from `τ(u (D⋆ D Z)(l))` by at most
`14 (d - 1) L³ τ(1) α r ℓ(l)⁻³ ‖u‖`. -/
theorem norm_fderiv_fderiv_weightedWilsonActionC_sub_curlAdjointCurl_single_le
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2)
    (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ l, layerScale L K Ω l.site ≤ w l)
    (hwl' : ∀ k, layerScale L K Ω k.1.site ^ 2 ≤ w' k)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}
    (hZ : ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) :
    ‖fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 Z (Pi.single l u) -
        τ (u * curlAdjointCurl (Pi.single · 1) W 1 Z l)‖ ≤
      14 * (Fintype.card ι - 1) * (L : ℝ) ^ 3 * (τ (star (1 : A) * 1)).re * α * r *
        (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (layerScale L K Ω l.site)⁻¹ := ⟨_, rfl⟩
  have hone : 1 ≤ layerScale L K Ω l.site := one_le_layerScale NeZero.one_le _
  have ht0 : 0 ≤ t := ht ▸ inv_nonneg.2 (zero_le_one.trans hone)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(τ (star (1 : A) * 1)).re := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s * s = (τ (star (1 : A) * 1)).re := by
    rw [hs]
    exact Real.mul_self_sqrt (τ.re_map_star_mul_self_nonneg 1)
  have hsem (z : A) : √(τ (star z * z)).re ≤ ‖z‖ * s := by
    have h := τ.sqrt_re_map_star_mul_mul_le z 1
    rwa [mul_one, ← hs] at h
  -- the sites of the squares through the link
  have hx (y : ι → ZMod (towerSize L N K)) (ν : ι)
      (hy : y ∈ ({l.site, l.site - Pi.single ν 1} : Set (ι → ZMod (towerSize L N K)))) :
      torusDist l.site y ≤ 1 := by
    rcases hy with rfl | rfl
    · rw [torusDist_self]
      exact zero_le_one
    · have h := torusDist_add_single_le (l.site - Pi.single ν 1) ν
      rw [sub_add_cancel] at h
      exact (torusDist_comm _ _).trans_le h
  have hx1 (y : ι → ZMod (towerSize L N K)) (ν μ : ι)
      (hy : y ∈ ({l.site, l.site - Pi.single ν 1} : Set (ι → ZMod (towerSize L N K)))) :
      torusDist l.site (y + Pi.single μ 1) ≤ 2 := by
    have h1 := torusDist_triangle l.site y (y + Pi.single μ 1)
    have h2 := torusDist_add_single_le y μ
    linarith [hx y ν hy]
  have hε0 : 0 ≤ α * L ^ 2 * t ^ 2 := by positivity
  have hrow := sqrt_trace_fderiv_currentRemainder_sub_commutator_le
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W τ hτ 1 Z l (κ := 1)
    (ε := α * L ^ 2 * t ^ 2) (h := L * r * t * s) le_rfl (fun ν _ y hy ↦ ?_)
    (fun ν _ y _ j _ z ↦ ?_) (fun ν _ y hy l' hl' ↦ ?_)
  · -- the pairing with the direction
    have hid := fderiv_fderiv_wilsonActionC_sub_curlAdjointCurl_eq
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W τ hτ one_ne_zero
      (ContinuousLinearMap.id ℂ A) (𝔤 := ⊤) (fun _ _ _ ↦ rfl) Z (Pi.single l u)
      (fun _ ↦ Submodule.mem_top)
    simp only [Complex.ofReal_one, one_pow, one_mul, ContinuousLinearMap.id_apply] at hid
    have hsum (F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
        ∑ l', τ ((Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l' * F l') =
          τ (u * F l) := by
      rw [sum_eq_single l (fun l' _ h ↦ by rw [Pi.single_eq_of_ne h, zero_mul, map_zero])
        (fun h ↦ absurd (mem_univ l) h), Pi.single_eq_same]
    rw [hsum, hsum] at hid
    refine (congrArg norm hid).trans_le ((τ.norm_map_mul_le_of_trace hτ _ _).trans ?_)
    refine (mul_le_mul (hsem u) hrow (Real.sqrt_nonneg _)
      (mul_nonneg (norm_nonneg _) hs0)).trans_eq ?_
    rw [abs_one, one_pow, one_pow, div_one, ← hs2, ← inv_pow, ← ht]
    ring
  · have h1 := norm_pathHolonomy_stapleWord_sub_one_le
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W y l.dir ν hε0 (fun p hp ↦ by
        rw [ht]
        refine norm_plaquetteHolonomy_sub_one_le_of_torusDist_le_two hΩ hϱ W hα hW ?_
        rcases hp with h | h
        · rw [h]
          exact (hx y ν hy).trans one_le_two
        · have h2 := torusDist_add_single_le p.site ν
          have h3 := torusDist_triangle l.site y p.site
          rw [show p.site + Pi.single ν 1 = y by rw [h, sub_add_cancel], torusDist_comm] at h2
          linarith [hx y ν hy]) true
    refine ⟨?_, ?_⟩
    · rw [Submonoid.smul_def, smul_eq_mul, mul_one]
      exact h1
    · rw [Submonoid.smul_def, smul_eq_mul, mul_one, CStarRing.norm_coe_unitary_inv_sub_one]
      exact h1
  · rw [one_mul]
    exact ⟨(sqrt_trace_smulOneHom_unitary_smul τ hτ _ z).le,
      (sqrt_trace_smulOneHom_unitary_smul τ hτ _ z).le⟩
  · refine (hsem _).trans (mul_le_mul_of_nonneg_right ?_ hs0)
    rw [ht]
    refine (norm_le_and_norm_unitaryConj_sub_le_of_torusDist_le_two hΩ hϱ W hw hw' hwl hwl' Z
      hZ ?_).1
    rcases hl' with rfl | rfl | rfl | rfl
    · exact (hx y ν hy).trans one_le_two
    · exact hx1 y ν l.dir hy
    · exact hx1 y ν ν hy
    · exact (hx y ν hy).trans one_le_two

end Site

/-- **The first variation of the action at one link is the covariant curl-curl up to `ℓ⁻³`**: for a
trace `τ` there is `C ≥ 0`, bound before the volume, the depth, the domain sequence and the
background, such that at a background of the class with threshold `α ≤ 1` and for a field `Z` of
covariant jet norm at most `r ≤ 1`,
`‖𝒜′(Z)(u δ_l) - τ(u (D⋆ D Z)(l))‖ ≤ C (α + r²) ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_fderiv_weightedWilsonActionC_single_sub_curlAdjointCurl_le
    (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K Mc ϱ Ω → 4 * (L : ℝ) ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ}, 0 ≤ α → α ≤ 1 →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
      {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k),
      (∀ l, layerScale L K Ω l.site ≤ w l) → (∀ k, layerScale L K Ω k.1.site ^ 2 ≤ w' k) →
    ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}, r ≤ 1 →
      ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r →
    ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) Z (Pi.single l u) -
          τ (u * curlAdjointCurl (Pi.single · 1) W 1 Z l)‖ ≤
        C * (α + r ^ 2) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] ℂ, T = PositiveContinuousLinearMap.ofClass τ := ⟨_, rfl⟩
  have hTτ : ∀ z, T z = τ z := fun z ↦ by rw [hT]; rfl
  have hTs : ∀ u, T (star u) = star (T u) := by
    rw [hT]
    exact map_star_of_forall_mul_star_nonneg _ fun z ↦ map_nonneg τ (mul_star_self_nonneg z)
  have hTm : ∀ u v, T (u * v) = T (v * u) := fun u v ↦ by rw [hTτ, hTτ, hτ]
  have hτ1 : 0 ≤ (τ (star (1 : A) * 1)).re := τ.re_map_star_mul_self_nonneg 1
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, le_rfl, ?_⟩
    intro N K Mc _ ϱ Ω _ _ W α _ _ _ w _ w' _ _ _ Z r _ _ l
    exact isEmptyElim l.dir
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have h : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 14 * (Fintype.card ι - 1) * (L : ℝ) ^ 3 *
      (τ (star (1 : A) * 1)).re := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = ‖T‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (8 * (22 + 32) + 16 + 64 / 3 * Real.exp (4 * L)) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₁ + C₂ + ‖T‖, by positivity, ?_⟩
  intro N K Mc _ ϱ Ω hΩ hϱ W α hα hα1 hW w hw w' hw' hwl hwl' Z r hr1 hZ l u
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hL1 : 1 ≤ L := NeZero.one_le
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  rw [← hT]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg (layerScale_pos (NeZero.pos L) _).le 3))
      (norm_nonneg _)
  -- the three terms
  have h1 : ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) Z (Pi.single l u) -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) 0 (Pi.single l u) -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W)) 0 Z
        (Pi.single l u)‖ ≤ C₂ * r ^ 2 * X := by
    refine (norm_fderiv_weightedWilsonActionC_sub_single_le_of_covariantGradScaling
      hΩ hϱ W hα hWp T hTm hTs hw hw' hwl hwl' Z hZ l u).trans ?_
    have he : r * Real.exp (4 * L * r) ≤ Real.exp (4 * L) := by
      have h : Real.exp (4 * L * r) ≤ Real.exp (4 * L) :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hr1)
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hr1).trans h
    have h2 : 8 * (22 + 32 * α) + 16 * α + 64 / 3 * r * Real.exp (4 * L * r) ≤
        8 * (22 + 32) + 16 + 64 / 3 * Real.exp (4 * L) := by linarith
    have h4 : 0 ≤ ‖T‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by positivity
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h4) (sq_nonneg r)
    rw [← hC₂] at h5
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h5 hX0)
    rw [hX]
    ring
  have h2 : ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) 0
      (Pi.single l u)‖ ≤ ‖T‖ * α * X := by
    refine (norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet T hTm hL1 hα
      (fun _ _ ↦ le_rfl) hW _).trans_eq ?_
    rw [sum_eq_single l (fun l' _ h ↦ by rw [Pi.single_eq_of_ne h, norm_zero, mul_zero])
      (fun h ↦ absurd (mem_univ l) h), Pi.single_eq_same, hX]
  have h3 : ‖fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W)) 0 Z
      (Pi.single l u) - τ (u * curlAdjointCurl (Pi.single · 1) W 1 Z l)‖ ≤ C₁ * α * X := by
    have h := norm_fderiv_fderiv_weightedWilsonActionC_sub_curlAdjointCurl_single_le hΩ hϱ W hα hWp
      τ hτ hw hw' hwl hwl' Z hZ l u
    rw [← hT] at h
    refine h.trans ?_
    have h4 : C₁ * α * r * X ≤ C₁ * α * 1 * X := by gcongr
    rw [hC₁, hX] at h4 ⊢
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> ring
  have key : ∀ a b c d : ℂ, a - d = a - b - c + b + (c - d) := fun a b c d ↦ by ring
  rw [key _ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) 0 (Pi.single l u))
    (fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W)) 0 Z
      (Pi.single l u))]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h3).trans ?_)
  rw [mul_assoc _ (layerScale L K Ω l.site ^ 3)⁻¹, ← hX, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hX0
  have := mul_nonneg hC₂0 hα
  have := mul_nonneg (norm_nonneg T) (sq_nonneg r)
  have := mul_nonneg hC₁0 (sq_nonneg r)
  linarith

/-- **The weak form of the first variation of the action at a small field**: for a trace `τ` there
is `C ≥ 0`, bound before the volume, the depth, the domain sequence and the background, such that at
a background of the class with threshold `α ≤ 1`, for a field `Z` of covariant jet norm at most
`r ≤ 1` and every field `h`,
`‖𝒜′(Z) h‖ ≤ C (α + r) ∑_l (ℓ(l)⁻³ ‖h(l)‖ + ℓ(l)⁻² ∑_ν ‖(∇_ν h)(l)‖)`, `∇_ν` the covariant
difference of `W`. -/
theorem exists_norm_fderiv_weightedWilsonActionC_le_sum_unitaryConj_sub
    (τ : A →ₚ[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K Mc ϱ Ω → 4 * (L : ℝ) ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α : ℝ}, 0 ≤ α → α ≤ 1 →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ {w : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hw : ∀ l, 0 < w l)
      {w' : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k),
      (∀ l, layerScale L K Ω l.site ≤ w l) → (∀ k, layerScale L K Ω k.1.site ^ 2 ≤ w' k) →
    ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ}, r ≤ 1 →
      ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w hw w' hw') Z‖ ≤ r →
    ∀ h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) Z h‖ ≤
        C * (α + r) * ∑ l, ((layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ +
          (layerScale L K Ω l.site ^ 2)⁻¹ *
            ∑ ν, ‖unitaryConj (W ⟨l.site, ν⟩) (h ⟨l.site + Pi.single ν 1, l.dir⟩) - h l‖) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_norm_fderiv_weightedWilsonActionC_single_sub_curlAdjointCurl_le
    (ι := ι) (L := L) τ hτ
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] ℂ, T = PositiveContinuousLinearMap.ofClass τ := ⟨_, rfl⟩
  have hTτ : ∀ z, T z = τ z := fun z ↦ by rw [hT]; rfl
  refine ⟨C + 4 * ‖T‖, by positivity, ?_⟩
  intro N K Mc _ ϱ Ω hΩ hϱ W α hα hα1 hW w hw w' hw' hwl hwl' Z r hr1 hZ h
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hZ
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 < layerScale L K Ω x :=
    layerScale_pos (NeZero.pos L) x
  have hr2 : r ^ 2 ≤ r := by
    rw [sq]
    exact mul_le_of_le_one_left hr0 hr1
  have H1 (l) (u : A) := (H hΩ hϱ W hα hα1 hW hw hw' hwl hwl' Z hr1 hZ l u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hr2) hC) (inv_nonneg.2 (pow_nonneg (hℓ _).le 3))) (norm_nonneg _))
  rw [← hT] at H1 ⊢
  obtain ⟨g, hg⟩ : ∃ g : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ, g = fun k ↦
      (layerScale L K Ω k.1.site ^ 2)⁻¹ *
        ‖unitaryConj (W ⟨k.1.site, k.2⟩) (h ⟨k.1.site + Pi.single k.2 1, k.1.dir⟩) - h k.1‖ :=
    ⟨_, rfl⟩
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by
    rw [hg]
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _)
  -- the curl of a field through its covariant differences
  have hcurl (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      covariantExtCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W Y p =
        (unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) -
          Y ⟨p.site, p.dir2⟩) -
        (unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) -
          Y ⟨p.site, p.dir1⟩) := by
    rw [covariantExtCurl_apply, covariantSquareCurl_apply]
    abel
  have hZc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖covariantExtCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W Z p‖ ≤
        2 * r * (layerScale L K Ω p.site ^ 2)⁻¹ := by
    have hh (μ ν : ι) : ‖unitaryConj (W ⟨p.site, μ⟩) (Z ⟨p.site + Pi.single μ 1, ν⟩) -
        Z ⟨p.site, ν⟩‖ ≤ r * (layerScale L K Ω p.site ^ 2)⁻¹ := by
      have h1 := (mul_le_mul_of_nonneg_right (hwl' (⟨p.site, ν⟩, μ)) (norm_nonneg _)).trans
        ((derWeight_mul_norm_le_covariantGradScaling (Pi.single · 1) W hw hw' Z ⟨p.site, ν⟩
          μ).trans hZ)
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hℓ _) 2), mul_comm]
      exact h1
    rw [hcurl]
    refine (norm_sub_le _ _).trans ((add_le_add (hh _ _) (hh _ _)).trans_eq ?_)
    ring
  have hhc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      (layerScale L K Ω p.site ^ 2)⁻¹ *
        ‖covariantExtCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W h p‖ ≤
        g (⟨p.site, p.dir2⟩, p.dir1) + g (⟨p.site, p.dir1⟩, p.dir2) := by
    rw [hcurl, hg, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 (sq_nonneg _))
  -- the form of the curls
  have hform : ‖∑ l, τ (h l * curlAdjointCurl (Pi.single · 1) W 1 Z l)‖ ≤
      ‖T‖ * (2 * r) * (2 * ∑ k, g k) := by
    have h1 : ∑ l, τ (h l * curlAdjointCurl (Pi.single · 1) W 1 Z l) = ∑ p,
        T (covariantExtCurl (Pi.single · 1) W h p * covariantExtCurl (Pi.single · 1) W Z p) := by
      have h2 := sum_bilinear_covariantExtCurl_smul
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        ((LinearMap.mul ℂ A).compr₂ (T : A →ₗ[ℂ] ℂ)) (fun u v v' ↦ ?_) h
        (covariantExtCurl (Pi.single · 1) W Z)
      · refine Eq.trans (sum_congr rfl fun l _ ↦ ?_) h2.symm
        rw [curlAdjointCurl, one_pow, inv_one, one_smul, ← hTτ]
        rfl
      · change T (_ * _) = T (v * v')
        have h3 : (u : A) * v * star (u : A) * (u * v' * star (u : A)) =
            u * (v * v') * star (u : A) := by
          simp only [mul_assoc]
          rw [← mul_assoc (star (u : A)) (u : A), Unitary.coe_star_mul_self, one_mul]
        rw [smulOneHom_smul_eq_unitaryConj, smulOneHom_smul_eq_unitaryConj, unitaryConj_apply,
          unitaryConj_apply, h3, hTτ, hTτ, hτ, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rw [h1]
    have hsum {j : LatticePlaquette (ι → ZMod (towerSize L N K)) ι →
        LatticeLink (ι → ZMod (towerSize L N K)) ι × ι} (hj : Function.Injective j) :
        ∑ p, g (j p) ≤ ∑ k, g k :=
      (sum_map univ ⟨j, hj⟩ g).symm.trans_le (sum_le_univ_sum_of_nonneg hg0)
    calc ‖∑ p, T (covariantExtCurl (Pi.single · 1) W h p *
          covariantExtCurl (Pi.single · 1) W Z p)‖
        ≤ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, ‖T‖ * (2 * r) *
            (g (⟨p.site, p.dir2⟩, p.dir1) + g (⟨p.site, p.dir1⟩, p.dir2)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
          refine (T.le_opNorm _).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          refine (mul_le_mul_of_nonneg_left (hZc p) (norm_nonneg _)).trans ?_
          have h4 := mul_le_mul_of_nonneg_left (hhc p) (mul_nonneg zero_le_two hr0)
          rwa [← mul_assoc, mul_comm] at h4
      _ = ‖T‖ * (2 * r) *
            (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, g (⟨p.site, p.dir2⟩, p.dir1) +
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              g (⟨p.site, p.dir1⟩, p.dir2)) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ ‖T‖ * (2 * r) * (2 * ∑ k, g k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [two_mul]
          refine add_le_add (hsum (j := fun p ↦ (⟨p.site, p.dir2⟩, p.dir1)) fun p q h ↦ ?_)
            (hsum (j := fun p ↦ (⟨p.site, p.dir1⟩, p.dir2)) fun p q h ↦ ?_)
          · simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
            exact LatticePlaquette.ext h.1.1 h.2 h.1.2
          · simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
            exact LatticePlaquette.ext h.1.1 h.1.2 h.2
  -- the superposition of the links
  have hdec : fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) Z h =
      ∑ l, (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) Z
        (Pi.single l (h l)) - τ (h l * curlAdjointCurl (Pi.single · 1) W 1 Z l)) +
      ∑ l, τ (h l * curlAdjointCurl (Pi.single · 1) W 1 Z l) := by
    rw [sum_sub_distrib, sub_add_cancel]
    conv_lhs => rw [← Finset.univ_sum_single h]
    exact map_sum _ _ _
  have hgs : ∑ k, g k = ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 2)⁻¹ *
        ∑ ν, ‖unitaryConj (W ⟨l.site, ν⟩) (h ⟨l.site + Pi.single ν 1, l.dir⟩) - h l‖ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum, hg]
  rw [hdec, sum_add_distrib, ← hgs]
  have hS0 : 0 ≤ ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ :=
    sum_nonneg fun l _ ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (hℓ _).le 3)) (norm_nonneg _)
  have hG0 : 0 ≤ ∑ k, g k := sum_nonneg fun k _ ↦ hg0 k
  have h3 : ‖∑ l, (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) Z
      (Pi.single l (h l)) - τ (h l * curlAdjointCurl (Pi.single · 1) W 1 Z l))‖ ≤
      C * (α + r) * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun l _ ↦ (H1 l (h l)).trans_eq (by ring)
  refine (norm_add_le _ _).trans ((add_le_add h3 hform).trans ?_)
  have e1 : 0 ≤ ‖T‖ * α * ∑ k, g k := mul_nonneg (mul_nonneg (norm_nonneg _) hα) hG0
  have e2 : 0 ≤ C * (α + r) * ∑ k, g k := mul_nonneg (mul_nonneg hC (add_nonneg hα hr0)) hG0
  have e3 : 0 ≤ ‖T‖ * (α + r) * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg hα hr0)) hS0
  nlinarith [e1, e2, e3]

end LatticeGauge
