/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep

/-!
# The retained normaliser estimate at a change of depth

An arbitrary extension of the colour coordinates need only represent conjugation
on the basis. Remove its scalar part before estimating the mean. This does not
change any coordinate of the logarithmic difference on the special unitary branch.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

omit [Nonempty n] in
/-- Coordinates of the traceless projection intertwine on the ambient self-adjoint
space, even when the given dual functionals need not vanish on scalars. -/
theorem exists_tracelessCoordinates_unitaryConj {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A))) :
    ∃ q : κ → A →L[ℂ] ℂ, (∀ i y, y ∈ tracelessSelfAdjoint n → q i y = p i y) ∧
      ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ q i (unitaryConj u y)) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ q i y) := by
  let q := fun i ↦ (p i).comp (Matrix.tracelessPartCLM n)
  refine ⟨q, fun i y hy ↦ congrArg (p i) (tracelessPartCLM_of_trace_eq_zero hy.2), ?_⟩
  intro u y
  let x : 𝔤 := ⟨tracelessPartCLM n y, hge ⟨isSelfAdjoint_tracelessPartCLM y.2,
    trace_tracelessPartCLM _⟩⟩
  let v : 𝔼 := WithLp.toLp 2 fun i ↦ p i (x : A)
  have he : ∑ i, v i • (b i : A) = (x : A) := by
    have hx : ∑ i, ((b.repr x i : ℝ) : ℂ) • (b i : A) = (x : A) := by
      simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
        using congrArg (fun t : 𝔤 ↦ (t : A)) (b.sum_repr x)
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hx
    change p i (x : A) • _ = _
    rw [← hx]
    simp [map_sum, hpb]
  have hu : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint u (htr hy))
  have hs := sum_smul_unitaryConj_of_apply_single b u hu p hpb _ (hU u) v
  rw [he] at hs
  ext i
  change p i (tracelessPartCLM n (unitaryConj u y)) = (σ u : 𝔼 →L[ℂ] 𝔼) v i
  have hz : tracelessPartCLM n (unitaryConj u y) = unitaryConj u (x : A) :=
    tracelessPartCLM_unitary_conj u y
  rw [hz, ← hs]
  simp [map_sum, hpb]

/-- At every truncation below a regular depth, the weighted jet controls all
normaliser rows on the closed ball. The smallness threshold is chosen after
the required branch radius and Lipschitz constant, before the depth or volume. -/
theorem exists_normalisedLandauStep_truncatedDomains_bounds {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ δ₀ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A)
      (α : ℝ) (U : LevelField ι n L N K) (W : LatticeLink X ι → unitary A) (k : ℕ),
    0 ≤ α → α ≤ ε → toUnitaryLevelField U = W →
    let Δ := truncatedDomains Ω
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) (Δ k) K Set.univ →
    ∀ (x s r : ℝ), x ≤ τ → s ≤ τ → r < δ₀ →
    ∀ j ≤ k, ∀ (V : LevelField ι n L N K) (v : X → SU) (Y : FineField ι A L N K),
    toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y) →
    let Ω' := Δ j
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω' l
    ‖ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖ ≤ x →
    let g := layerScale L K Ω'
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let U' := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω' (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω' W c z σ)
    let Q' := averageOn univ L K Ω' Q
    let D := (torusDiffMatrix U').submatrix id (Subtype.val : J → X × κ)
    let hg := fun x ↦ layerScale_pos (k := K) (Ω := Ω') (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ g q.1.1) (fun _ ↦ hg _) 0
      (fun j ↦ g j.1.1) (fun _ ↦ (hg _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex L K Ω' univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (g q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hg _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer contourFamily W (twistField W Y) i z ∈
          (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) ∧
    ∀ R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A,
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
      R₀ i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) →
    let t := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, (htr y.2).1⟩ : selfAdjoint A)
    let TN := fun l ↦ towerNormalizerQuotient contourFamily W
      (fun x ↦ selfAdjoint.expUnitary (-t l x)) (twistField W Y)
    let logU := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let err := fun l i y ↦ logU (TN l i y) - logU (R₀ i y)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω' q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (err l i (towerIndex L N K i q.1.1)) -
        (Q' *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) s
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, ‖(R₀ i z : A) - 1‖ ≤ r) →
    (∀ l ∈ ball, ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i,
      ‖(TN l i z : A) - 1‖ < δ ∧ err l i z ∈ 𝔤) ∧
    ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖ := by
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, δ₀, hδ₀, run⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ
      (exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU) hreal hL hδ hη
  refine ⟨ν, ϱ₀, ε, hε, τ, hτ, δ₀, hδ₀, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ h0 X H α U W k hα hε' hW Δ hreg x s r hx hs hr j hj
    V v Y hV Ω' w hjet g J U' Q Q' D hg E Z
  have hu : W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω' K Set.univ := by
    refine domainRegularSet_subset_of_le NeZero.one_le hα le_rfl (fun i ↦ ?_) le_rfl hreg
    unfold Ω' Δ truncatedDomains
    split_ifs <;> first | exact le_rfl | exact empty_subset _ | omega
  have hy (l : LatticeLink X ι) : g l.site * ‖(Y l : A)‖ ≤ τ := by
    have hh := weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W
      (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun z ↦ w z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun l ↦ (Y l : A)) l
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _)) (norm_nonneg _)).trans
        (hh.trans (hjet.trans hx))
  obtain ⟨htarg, estimate⟩ := run hN hϱ (isDomainSequence_truncatedDomains hΩ j)
    ((truncatedDomains_of_le (Nat.zero_le j)).trans h0) H α U V W Y v s hα hε' hW hu hV
    (fun l _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy)))
    hy hs
  refine ⟨htarg, ?_⟩
  intro R₀ hSU t TN logU err re 𝒞 ball hR
  obtain ⟨hb, hlip⟩ := estimate R₀ hSU (fun i hi z hz ↦ (hR i hi z hz).trans_lt hr)
  exact ⟨fun l hl i hi z hz ↦ ⟨(hb l hl i hi z hz).1, hge (hb l hl i hi z hz).2⟩, hlip⟩

end LatticeGauge.LargeField
