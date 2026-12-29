/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSolution
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnStencil
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPerturbedFrame

/-!
# Analyticity on the relative Landau slice

The contour frame supplies both inverses. The regularity class controls the
loops on each retained cone. The resulting graph applies to any choice on
a product of admissible fields and forcings, at every sufficiently small pair.
-/

@[expose] public section

open Finset Filter Topology Matrix

namespace LatticeGauge.LargeField

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The frame and the regularity bounds discharge the inverse and loop
hypotheses of the analytic graph for joint changes in all three data. -/
theorem analyticWithinAt_normalisedLandauStep_of_regular (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hcoord : ∃ p' : κ → A →L[ℂ] ℂ, (∀ i j, p' i (b j : A) = if i = j then 1 else 0) ∧
      ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p' i (unitaryConj u y)) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p' i y))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ α₀ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (W : LatticeLink X ι → unitary A)
      (D : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (α : ℝ),
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    0 ≤ α → α ≤ α₀ →
    W ∈ domainRegularSet (Pi.single · 1) D L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let H := J → ℂ
    let Y := FineField ι A L N K
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ (Z : E → Y) (f : E → H)
      (R₀ : E → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
    let s := fun (y : H) x ↦
      let v := b.equivFun.symm (fun i ↦ (y ⟨(x, i), mem_univ x⟩).re)
      (⟨v, h𝔤 v.2⟩ : selfAdjoint A)
    let u := fun y x ↦ selfAdjoint.expUnitary (-s y x)
    AnalyticAt ℝ Z 0 → Z 0 = 0 → AnalyticAt ℝ f 0 → f 0 = 0 →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun x ↦ (R₀ x i z : A)) 0 ∧ R₀ 0 i z = 1) →
    ∃ ε > 0, ∀ᶠ x₀ in 𝓝 (0 : E), ∀ S : Set E, x₀ ∈ S →
    ∀ (l : E → H) (V : E → Y),
    (∀ᶠ x in 𝓝[S] x₀, ‖l x‖ < ε ∧ (∀ e, ‖(V x e : A)‖ < ε) ∧ star (l x) = l x ∧
      twistField W (V x) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u (l x)) (twistField W (Z x)) ∧
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V x) q.1.1)) = f x ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u (l x)) (twistField W (Z x)) i z = R₀ x i z) →
    AnalyticWithinAt ℝ l S x₀ ∧ AnalyticWithinAt ℝ V S x₀ := by
  obtain ⟨_, _, _, ϱ₁, ε₁, ν₁, _, _, _, hε₁, frame⟩ :=
    exists_norm_multiscaleLandauOperators_contourFrame_le (ι := ι) σ hCσ hσ hL ha
  obtain ⟨r, hr, hT⟩ := analyticWithinAt_normalisedLandauStep b h𝔤 p hpb σ hcoord hF
  let d := (Fintype.card ι : ℝ)
  let c := 432 * (Real.pi * (d + 1) * (2 * d + 3)) ^ 2
  let c' := 8 * (d + 1) ^ 2
  have hc : 0 < c := by unfold c d; positivity
  have hc' : 0 < c' := by unfold c' d; positivity
  let m := min ((1 / 3) / c) ((r / 2) / c')
  let ν₂ := 2 * ((2 * Fintype.card ι + 3) * L + 1)
  let ϱ₂ := 2 * ((d + 1) * (3 * (d + 1) + 5 * L + 2)) * L
  refine ⟨max ν₁ ν₂, max ϱ₁ ϱ₂, min ε₁ (m / (L : ℝ) ^ 2), by unfold m; positivity, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X W D α hW hα hsmall hreg J H Y Q R E _ _ _
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hα (fun _ _ ↦ le_rfl) hreg
  obtain ⟨_, hB, hK, _⟩ := frame N K K Ω hg.isMultiscaleGeometry le_rfl (le_of_max_le_left hN)
    (fun j _ hj x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_of_max_le_left hϱ) (by positivity)) (hg.separated j hj x hx y hy))
    (univ : Finset ι).toList (nodup_toList _) (fun i ↦ mem_toList.mpr (mem_univ i))
    F hF W α hα (le_of_le_min_left hsmall) hpl
  have hm : (L : ℝ) ^ 2 * α ≤ m := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (le_of_le_min_right hsmall)
  have hc₀ : c * ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (le_of_le_min_left hm)
  have hc₁ : c' * ((L : ℝ) ^ 2 * α) < r := by
    rw [mul_comm]
    exact ((le_div_iff₀ hc').mp (le_of_le_min_right hm)).trans_lt (half_lt_self hr)
  have hN₂ : ν₂ ≤ L * N :=
    (le_of_max_le_right hN).trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have loops (i) (hi : i ≤ K) (z) (hz : z ∈ levelSites L N K Ω i) (j)
      (hij : i + 1 ≤ j) (hj : j < K) (e : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (he : towerIndex L N j i e.site = z) (he' : towerIndex L N j i (e.target (Pi.single · 1)) = z)
      (t) (ht : t ∈ loopIndex L) :
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K W (j + 1))
        (torusBlockCenter L (towerSize L N j) e.site)
        (blockLoopWord L e.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r := by
    let b₀ : LatticeLink (ι → ZMod (towerSize L N i)) ι := ⟨z, e.dir⟩
    have hl : layer K Ω (towerCorner L N K i b₀.site) = K - i :=
      ((mem_levelSites_towerIndex_iff hg hi _).mp (by
        rw [towerIndex_towerCorner hi]
        exact hz)).2
    exact (norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet hL hN₂ hg hΩ
      (le_of_max_le_right hϱ) hα hc₀ (Set.subset_univ _) hreg b₀ (by rw [hl]; omega)
      (Nat.le_of_succ_le hij) hj e ⟨Or.inl he, Or.inl he'⟩ ht).trans_lt hc₁
  exact hT (L := L) (N := N) (K := K) (E := E) hg.isMultiscaleGeometry hΩ W hW a hB hK loops

/-- Uniform background thresholds for the relative equation with identity target.
The neighbourhoods for the data, site parameters and link logarithms can depend
on the finite system. The admissible sets need not be open. -/
theorem analyticWithinAt_relativeLandauStep_of_regular (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hcoord : ∃ p' : κ → A →L[ℂ] ℂ, (∀ i j, p' i (b j : A) = if i = j then 1 else 0) ∧
      ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p' i (unitaryConj u y)) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p' i y))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ α₀ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (W : LatticeLink X ι → unitary A)
      (D : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (α : ℝ),
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    0 ≤ α → α ≤ α₀ →
    W ∈ domainRegularSet (Pi.single · 1) D L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let H := J → ℂ
    let Y := FineField ι A L N K
    let u := fun (l : H) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      selfAdjoint.expUnitary (-(⟨y, h𝔤 y.2⟩ : selfAdjoint A))
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ σ (W l)) Q a
    let V := twistField W
    let div := fun y : Y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    ∃ ε > 0, ∀ᶠ t₀ in 𝓝 (0 : Y × H), ∀ (C B : Set Y) (Λ T : Set H),
    t₀.1 ∈ C → t₀.2 ∈ T → (∀ l ∈ Λ, ‖l‖ < ε) → (∀ y ∈ B, ∀ e, ‖(y e : A)‖ < ε) →
    let sol := fun (t : Y × H) (l : H) (y : Y) ↦
      l ∈ Λ ∧ star l = l ∧ y ∈ B ∧ V y = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u l) (V t.1) ∧ div y = t.2 ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u l) (V t.1) i z = 1) ∧ ∀ z ∉ Ω 0, u l z = 1
    ∀ (l : Y × H → H) (r : Y × H → Y),
      (∀ᶠ t in 𝓝[C ×ˢ T] t₀, sol t (l t) (r t)) →
      AnalyticWithinAt ℝ l (C ×ˢ T) t₀ ∧ AnalyticWithinAt ℝ r (C ×ˢ T) t₀ := by
  obtain ⟨ν, ϱ₀, α₀, hα₀, graph⟩ :=
    analyticWithinAt_normalisedLandauStep_of_regular b h𝔤 p hpb σ hCσ hσ
      hcoord hL ha hF
  refine ⟨ν, ϱ₀, α₀, hα₀, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X W D α hW hα hsmall hreg J H Y u Q R V div
  obtain ⟨ε, hε, step⟩ := graph hN hϱ hg hΩ W D α hW hα hsmall hreg (E := Y × H)
    Prod.fst Prod.snd (fun _ _ _ ↦ 1)
    analyticAt_fst rfl analyticAt_snd rfl (fun _ _ _ _ ↦ ⟨analyticAt_const, rfl⟩)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [step] with t₀ ht
  intro C B Λ T hx hf hΛ hB' sol l r' hs
  apply ht (C ×ˢ T) ⟨hx, hf⟩ l r'
  filter_upwards [hs] with t h
  obtain ⟨hl, hstar, hy, hv, hd, hn, _⟩ := h
  exact ⟨hΛ _ hl, hB' _ hy, hstar, hv, hd, hn⟩

end LatticeGauge.LargeField
