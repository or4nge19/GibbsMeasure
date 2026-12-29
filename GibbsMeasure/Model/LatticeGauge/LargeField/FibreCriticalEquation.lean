/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FibreCriticalRegularity

/-!
# The equation of a critical field of a fibre

T. Bałaban, CMP 102 (1985), 277, (157)–(158), p. 302: a critical field `y` of the action on the
configurations with given averages satisfies `D⋆ D y + F = 0` against the variations of zero linear
averages, with a source `F` of the second order. Here the background is any one of the class (14),
the averages have any value and neither `y` nor the variations are in a gauge.

* `Multiscale.exists_source_curlAdjointCurl_of_isCriticalConfiguration_subrepresentation`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  [𝔤.IsUnitaryConjInvariant]

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

include htr in
/-- **The equation of a critical field of a fibre**, on a colour subspace, every `L ≥ 2` (T.
Bałaban, CMP 102 (1985), 277, (157)–(158), p. 302, in weak form). There are `r > 0`, `C ≥ 0`,
`α_* > 0`, `ϱ_*`, `ν_*`, bound before the volume, the depth, the domain sequence and the background,
such that a `𝔤`-valued `y` with `‖y‖ < r`, critical for the action of `exp(i y) W` among the
`𝔤`-valued fields with the logarithmic averages of `y`, has a source `F` with
`‖F(l)‖ ≤ C (α + ‖y‖²) ℓ(l)⁻³` and `∑_l τ(d(l) ((D⋆ D y)(l) + F(l))) = 0` for every field `d` of
zero linear averages. The source is the first variation less its linear part, less the functional of
`exists_fderiv_action_of_isCriticalConfiguration_subrepresentation`.

AGAINST THE PRINT: the print has the background `1`, the variable `A′` of (47) and the solution
operator; the change to `A′` is made at the use. No gauge condition is put on `d`, as in (123). -/
theorem exists_source_curlAdjointCurl_of_isCriticalConfiguration_subrepresentation [Nontrivial A]
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r C αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 ≤ C ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let act := fun y : FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) τᵣ univ (twistField W y)
    let data := fun (y : FineField ι A L N K) (i : Fin (K + 1)) (c : retainedBonds L N K Ω i) ↦
      towerNewCoord contourFamily W i y c.1
    ∀ y : FineField ι A L N K, (∀ l, (y l : A) ∈ 𝔤) →
      ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ < r →
      IsCriticalConfiguration id act data {z | ∀ l, (z l : A) ∈ 𝔤} (data y) y →
      ∃ F : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        (∀ l, F l ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
        (∀ l, ‖F l‖ ≤ C * (α + ‖ScaledSup.ofFun S fun l ↦ (y l : A)‖ ^ 2) *
          (layerScale L K Ω l.site ^ 3)⁻¹) ∧
        ∀ d : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
          (∀ l, d l ∈ Submodule.span ℂ (𝔤 : Set A)) →
          (∀ (j : Fin (K + 1)) (i : retainedBonds L N K Ω j),
            (towerBlockSumAverage contourFamily W j (fun l ↦ realPart (d l)) i.1 : A) +
              Complex.I • (towerBlockSumAverage contourFamily W j
                (fun l ↦ imaginaryPart (d l)) i.1 : A) = 0) →
          ∑ l, τ (d l * (curlAdjointCurl (Pi.single · 1) W 1 (fun l ↦ (y l : A)) l + F l)) = 0 := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ 𝔤 := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨κ, _, _, b, hb⟩ := Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := 𝔤) (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) fun x hx h ↦
      hτ0 ⟨x, h𝔤 hx⟩ fun hh ↦ h (congrArg Subtype.val hh)
  obtain ⟨r, C₁, αs, ϱs, νs, hr, hC₁, hαs, H1⟩ :=
    exists_fderiv_action_of_isCriticalConfiguration_subrepresentation (ι := ι) τ htr h𝔤 hτ0 hL
  obtain ⟨C₄, hC₄, H4⟩ := exists_norm_fderiv_weightedWilsonActionC_single_sub_curlAdjointCurl_le
    (ι := ι) (L := L) τ htr
  refine ⟨min r 1, (∑ i, ‖(b i : A)‖ ^ 2) * (C₄ + C₁), min αs 1, max ϱs (4 * L), νs,
    lt_min hr one_pos, by positivity, lt_min hαs one_pos,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hα1 hW ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  simp only [le_min_iff] at hα1
  obtain ⟨hϱ1, hϱL⟩ := hϱ
  obtain ⟨hαs, hαone⟩ := hα1
  intro S act data y hy𝔤 hyr hcrit
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 < layerScale L K Ω x :=
    layerScale_pos (NeZero.pos L) x
  obtain ⟨-, g, hg, hgd⟩ := H1 N K Mc hN ϱ Ω hΩ hϱ1 W α hα hαs hW y hy𝔤
    (hyr.trans_le (min_le_left _ _)) hcrit
  obtain ⟨Y, hY⟩ : ∃ Y : ScaledSup S, Y = ScaledSup.ofFun S fun l ↦ (y l : A) := ⟨_, rfl⟩
  rw [← hY] at hyr ⊢
  have hY1 : ‖Y‖ ≤ 1 := hyr.le.trans (min_le_right _ _)
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] ℂ, T = PositiveContinuousLinearMap.ofClass τ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ, f =
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) T (fun _ ↦ 1) W) fun l ↦ (y l : A) :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      Z = curlAdjointCurl (Pi.single · 1) W 1 fun l ↦ (y l : A) := ⟨_, rfl⟩
  have h4 (l) (u : A) := H4 hΩ hϱL W hα hαone hW
    (w := fun l ↦ (L : ℝ) ^ linkLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun d ↦ ((L : ℝ) ^ linkLayer
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω d.1) ^ 2)
    (fun _ ↦ sq_nonneg _) (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l)
    (fun k ↦ pow_le_pow_left₀ (hℓ _).le (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
    (fun l ↦ (y l : A)) hY1 (by rw [hY]) l u
  simp only [← hT, ← hf, ← hZ] at h4 hgd ⊢
  replace hg (l) (u : A) (hu : u ∈ Submodule.span ℂ (𝔤 : Set A)) : ‖g (Pi.single l u)‖ ≤
      C₁ * ((α + ‖Y‖) * ‖Y‖) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    rw [hY]
    exact hg l u hu
  -- the first variation less its linear part and the functional, at one link
  obtain ⟨ψ, hψ⟩ : ∃ ψ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A →ₗ[ℂ] ℂ, ∀ l u,
      ψ l u = f (Pi.single l u) - τ (u * Z l) - g (Pi.single l u) :=
    ⟨fun l ↦ f.toLinearMap ∘ₗ LinearMap.single ℂ _ l -
      τ.toLinearMap ∘ₗ LinearMap.mulRight ℂ (Z l) - g.toLinearMap ∘ₗ LinearMap.single ℂ _ l,
      fun _ _ ↦ rfl⟩
  have hψb (l) (i : κ) : ‖ψ l (b i)‖ ≤
      (C₄ + C₁) * (α + ‖Y‖ ^ 2) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖(b i : A)‖ := by
    have h3 : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ := inv_nonneg.2 (pow_nonneg (hℓ _).le 3)
    have h5 : (α + ‖Y‖) * ‖Y‖ ≤ α + ‖Y‖ ^ 2 := by
      nlinarith [mul_le_of_le_one_right hα hY1]
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 hC₁) h3) (norm_nonneg (b i : A))
    rw [hψ]
    refine (norm_sub_le _ _).trans ((add_le_add (h4 l _)
      ((hg l _ (Submodule.subset_span (b i).2)).trans h6)).trans_eq ?_)
    ring
  refine ⟨fun l ↦ ∑ i, ψ l (b i) • (b i : A), fun l ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (b i).2), fun l ↦ ?_, fun d hd hd0 ↦ ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (hψb l i) (norm_nonneg _)).trans_eq ?_
    ring
  · have hF (l) : τ (d l * ∑ i, ψ l (b i) • (b i : A)) = ψ l (d l) := by
      conv_rhs => rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
        (fun i j ↦ htr (b i) (b j)) hb (hd l)]
      simp only [mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
      exact sum_congr rfl fun i _ ↦ by rw [htr, mul_comm]
    have hsum (h : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) :
        ∑ l, h (Pi.single l (d l)) = h d := by
      rw [← map_sum, univ_sum_single]
    simp only [mul_add, map_add, hF]
    simp only [hψ]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hsum f, hsum g, hgd d hd hd0]
    ring

end LatticeGauge.Multiscale
