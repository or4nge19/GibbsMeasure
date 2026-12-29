/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDual
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.DotProductNorm

/-!
# Local heat identities for the multiscale covariant scalar equation

The exact cutoff identity for the existing scalar operator `multiscaleOperatorW` uses the
componentwise flat heat semigroup. Its perturbation is the native covariant Laplacian defect,
expanded in `CovariantLaplacianExpansion`; no global gauge or parity restriction is needed.
The weighted bootstrap is proved in `MultiscaleGauge` using these patch and mass bounds.
The periodic mixed Landau endpoint is proved in `MultiscaleGaugeLandau`; its source
Dirichlet counterpart remains rs17 O-7 in Divergences row REG-X.
-/

@[expose] public section

open Finset Matrix NormedSpace

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The exact localized heat identity for the nonflat scalar equation, rs17 (51.18b), with the
cutoff commutator written out. The averaging term uses the actual matrix `Q` and arbitrary
cell weights `W`. Only an equation is needed; neither link smallness nor a bound on a derivative
of the source enters this identity. -/
theorem exp_add_intervalIntegral_multiscaleOperatorW_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (χ : (ι → ZMod n) → ℝ) (T : ℝ)
    {u f : (ι → ZMod n) × κ → ℂ} (hu : multiscaleOperatorW U Q W *ᵥ u = f) :
    let φ := euclideanField u
    let V := euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u)
    let Δ := LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1
    let D := LatticeResolvent.latticeDerivCLM 𝔼 (Pi.single · 1) 1
    let Dχ := LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1
    exp ((-T) • Δ) (χ • φ) + (∫ t in (0 : ℝ)..T, exp ((-t) • Δ))
      (χ • euclideanField f - χ • V +
        (fun x ↦ LatticeResolvent.latticeLaplacianCLM ℝ (Pi.single · 1) 1 χ x • φ x -
          ∑ μ, (Dχ μ χ x • D μ φ x +
            Dχ μ χ (x - Pi.single μ 1) • D μ φ (x - Pi.single μ 1))) -
        χ • (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ)) =
      χ • φ := by
  dsimp only
  have heq (x : ι → ZMod n) : euclideanField f x =
      euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) x +
        euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) x := by
    rw [← hu, multiscaleOperatorW, add_mulVec]
    ext i
    rfl
  have hsource : χ • euclideanField f -
      χ • euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) +
      (fun x ↦ LatticeResolvent.latticeLaplacianCLM ℝ (Pi.single · 1) 1 χ x •
        euclideanField u x - ∑ μ,
          (LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1 μ χ x •
              LatticeResolvent.latticeDerivCLM 𝔼 (Pi.single · 1) 1 μ (euclideanField u) x +
            LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1 μ χ (x - Pi.single μ 1) •
              LatticeResolvent.latticeDerivCLM 𝔼 (Pi.single · 1) 1 μ
                (euclideanField u) (x - Pi.single μ 1))) -
      χ • (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) -
        LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 (euclideanField u)) =
      LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 (χ • euclideanField u) := by
    funext x
    rw [LatticeResolvent.latticeLaplacianCLM_smul_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply', heq]
    module
  rw [hsource]
  exact LatticeResolvent.exp_add_intervalIntegral_latticeLaplacian_apply _ 1 T _

/-- Localization of the actual covariant equation with a divergence source. The flat source
stays under a divergence, so the integrated Hodge identity can cancel its longitudinal part.
The annular source commutator and the connection defect are displayed separately. -/
theorem exp_add_intervalIntegral_multiscaleOperatorW_conjTranspose_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (χ : (ι → ZMod n) → ℝ) (T : ℝ)
    (u : (ι → ZMod n) × κ → ℂ) (h : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : multiscaleOperatorW U Q W *ᵥ u = (torusDiffMatrix U)ᴴ *ᵥ h) :
    let φ := euclideanField u
    let V := euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u)
    let Δ := LatticeResolvent.latticeLaplacianCLM 𝔼
      (Pi.single · 1 : ι → ι → ZMod n) 1
    let K := ∫ t in (0 : ℝ)..T, exp ((-t) • Δ)
    let v := fun b : ((ι → ZMod n) × ι) × κ ↦ (χ b.1.1 : ℂ) * h b
    let J := Δ (χ • φ) - χ • Δ φ +
      (fun z ↦ ∑ μ, (χ z - χ (z - Pi.single μ 1)) •
        euclideanField h (z - Pi.single μ 1, μ))
    let E := χ • (fun z ↦ ∑ μ, (star (U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
      (euclideanField h (z - Pi.single μ 1, μ))) -
      χ • (euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u) - Δ φ)
    exp ((-T) • Δ) (χ • φ) +
      K (euclideanField ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ v)) - K (χ • V) + K J + K E = χ • φ := by
  dsimp only
  let φ := euclideanField u
  let V := euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u)
  let Δ := LatticeResolvent.latticeLaplacianCLM 𝔼
      (Pi.single · 1 : ι → ι → ZMod n) 1
  let K := ∫ t in (0 : ℝ)..T, exp ((-t) • Δ)
  let v := fun b : ((ι → ZMod n) × ι) × κ ↦ (χ b.1.1 : ℂ) * h b
  let η := euclideanField ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
    unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ v)
  let S : (ι → ZMod n) → 𝔼 := fun z ↦ ∑ μ, (χ z - χ (z - Pi.single μ 1)) •
    euclideanField h (z - Pi.single μ 1, μ)
  let H : (ι → ZMod n) → 𝔼 := fun z ↦ ∑ μ,
    (star (U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
    (euclideanField h (z - Pi.single μ 1, μ))
  let Ψ := euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u)
  let J := Δ (χ • φ) - χ • Δ φ + S
  let E := χ • H - χ • (Ψ - Δ φ)
  have heq : euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) = Ψ + V := by
    rw [← hu, multiscaleOperatorW, add_mulVec]
    ext z i
    rfl
  have hsource : χ • euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) = η + S + χ • H := by
    funext z
    exact euclideanField_smul_conjTranspose_covariantDiffMatrix (Pi.single · 1) U χ h z
  have hη : η = χ • Ψ + χ • V - S - χ • H := by
    calc
      η = (η + S + χ • H) - S - χ • H := by abel
      _ = _ := by rw [← hsource, heq, smul_add]
  have hΔ : Δ (χ • φ) = η - χ • V + J + E := by
    dsimp only [J, E]
    rw [hη]
    module
  have heq := LatticeResolvent.exp_add_intervalIntegral_latticeLaplacian_apply
    (Pi.single · 1 : ι → ι → ZMod n) 1 T (χ • φ)
  change exp ((-T) • Δ) (χ • φ) + K (Δ (χ • φ)) = χ • φ at heq
  change exp ((-T) • Δ) (χ • φ) + K η - K (χ • V) + K J + K E = χ • φ
  rw [hΔ, map_add, map_add, map_sub] at heq
  simpa only [← add_assoc, add_sub_assoc] using heq

/-- Parity-free patch `L²` decay, extracted by duality from the scalar Hilbert estimates.
The source keeps its exact weighted `L²` norm. To obtain the scale-normalized form of
rs17 (51.18a), the source-cell size and the local scale ratio must still be estimated. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperator_le
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (f : (ι → ZMod n) × κ → ℂ),
      (∀ y, f y ≠ 0 → y.1 ∈ F) →
      ∀ (P : Finset (ι → ZMod n)) (m D₀ : ℝ), 0 ≤ m →
      (∀ y ∈ P, layerScale L k Ω y ≤ m ∧ D₀ ≤ ε * infLayerDist L k Ω F hF y) →
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f
      let S := Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * Real.exp (-D₀) * m * S ∧
        Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) b‖ ^ 2) ≤ C * Real.exp (-D₀) * S := by
  obtain ⟨ε, C, hε, hε1, hC, hest⟩ :=
    exists_norm_star_dotProduct_inv_multiscaleOperator_le ι κ a ha hγ
  refine ⟨ε, C, hε, hε1, hC, fun n _ L k Ω U Q hgeom hQ F hF f hf P m D₀ hm hP ↦ ?_⟩
  dsimp only
  obtain ⟨hval, hgrad⟩ := hest n L k Ω U Q hgeom hQ F hF f hf D₀
  constructor
  · apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    have hweight : Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) ≤
        m * Real.sqrt (∑ y, ‖g y‖ ^ 2) := by
      calc
        _ ≤ Real.sqrt (m ^ 2 * ∑ y, ‖g y‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_sum]
          refine sum_le_sum fun y _ ↦ ?_
          by_cases hy : g y = 0
          · simp [hy]
          · have hyP := (hP y.1 (mem_filter.1 (hg y hy)).2).1
            have hy0 := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y.1).le
            calc
              ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 ≤ ‖g y‖ ^ 2 * m ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyP 2) (sq_nonneg _)
              _ = m ^ 2 * ‖g y‖ ^ 2 := by ring
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
    have hv := hval g (fun y hy ↦ (hP y.1 (mem_filter.1 (hg y hy)).2).2)
    calc
      _ ≤ C * Real.exp (-D₀) * (m * Real.sqrt (∑ y, ‖g y‖ ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) :=
        hv.trans (by gcongr)
      _ = _ := by ring
  · apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    have hv := hgrad g (fun b hb ↦ (hP b.1.1 (mem_filter.1 (hg b hb)).2).2)
    exact hv.trans (le_of_eq (by ring))

/-- Hilbert patch estimates used in rs17 (51.18a), with the source-cell scale absorbed into decay.
The constants precede the volume, depth and domains. This holds for every `L ≥ 2`, with no
smallness assumption on the connection beyond the existing cell-average lower bound. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperator_le_of_cell
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b C ϱ : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f
      let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
      let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * m₀ * m ^ 2 * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) ∧
        Real.sqrt (∑ e ∈ univ.filter (fun e : ((ι → ZMod n) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
          C * m₀ * m * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) := by
  obtain ⟨ε, C, hε, hε1, hC, hest⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperator_le ι κ a ha hγ
  let d := Fintype.card ι
  let q := d + 2
  let ϱ := 2 * R * L + 2 + 2 * q * Real.log L / ε
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hRL : 0 ≤ 2 * R * L := by positivity
  have hquot : 0 ≤ 2 * q * Real.log L / ε := by positivity
  have hϱ1 : 1 < ϱ := by dsimp only [ϱ]; linarith
  have hϱR : 2 * R * L ≤ ϱ := by dsimp only [ϱ]; linarith
  have hϱε : q * Real.log L ≤ ε / 2 * (ϱ - 1) := by
    have heq : ε / 2 * (ϱ - 1) = ε / 2 * (2 * R * L + 1) + q * Real.log L := by
      dsimp only [ϱ]
      field_simp
      ring
    rw [heq]
    nlinarith
  let K := C * (L : ℝ) ^ (d + 3) * Real.exp (ε * R * L)
  refine ⟨ε / 2, K, ϱ, by positivity, by dsimp only [K]; positivity,
    fun n _ k Ω U Q hgeom hQ hsep c hc f m₀ hf hm x ↦ ?_⟩
  let m := layerScale L k Ω x
  let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let S := Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)
  have hmpos : 0 < m := layerScale_pos hgeom.one_le x
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  have hρ : 0 ≤ ρ x := infLayerDist_nonneg _ x
  have hpatch (y : ι → ZMod n) (hy : y ∈ P) :
      layerScale L k Ω y ≤ L * m ∧ ε * (ρ x - R * L) ≤ ε * ρ y := by
    have hy' := (mem_filter.1 hy).2
    have hloc := local_layers_radius (by omega : 1 ≤ L) hgeom.nested hsep hR hϱR hy'
    constructor
    · calc
        layerScale L k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) :=
          pow_le_pow_right₀ hL1 hloc.2.1
        _ = L * m := by rw [pow_succ]; dsimp only [m, layerScale]; ring
    · have hdist := abs_infLayerDist_sub_infLayerDist_le
        (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) x y
      have habs := le_abs_self (ρ x - ρ y)
      have : ρ x - R * L ≤ ρ y := by linarith [hloc.2.2]
      exact mul_le_mul_of_nonneg_left this hε.le
  have hsupp : ∀ y, f y ≠ 0 → y.1 ∈ cellSites L k Ω c :=
    fun y hy ↦ mem_filter.2 ⟨mem_univ _, hf y hy⟩
  obtain ⟨hval, hgrad⟩ := hest n L k Ω U Q hgeom hQ _ (cellSites_nonempty hc) f hsupp
    P (L * m) (ε * (ρ x - R * L)) (by positivity) hpatch
  have hcross := pow_mul_natDist_le_exp hgeom hsep hϱ1 (by positivity : 0 ≤ ε / 2)
    q hϱε hc x
  let X := (L : ℝ) ^ q * Real.exp (ε / 2 * ρ x)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1)
    (Real.one_le_exp (by positivity))
  have hscale : layerScale L k Ω c ^ q ≤ m ^ q * X := by
    have hj : layer k Ω c ≤ layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x) := by
      simp only [Nat.dist]
      omega
    calc
      layerScale L k Ω c ^ q = (L : ℝ) ^ (q * layer k Ω c) := by
        rw [layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ (L : ℝ) ^ (q * (layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x))) :=
        pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left q hj)
      _ = m ^ q * (L : ℝ) ^ (q * Nat.dist (layer k Ω c) (layer k Ω x)) := by
        rw [Nat.mul_add, pow_add]
        congr 1
        simp only [m, layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ m ^ q * X := mul_le_mul_of_nonneg_left hcross (by positivity)
  have hS : S ≤ m₀ * (m * Real.sqrt (m ^ d)) * X := by
    have hsource := sum_norm_sq_mul_layerScale_sq_le_of_cell hgeom hc hf hm
    have hsource' : ∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 ≤ m₀ ^ 2 * (m ^ q * X) :=
      hsource.trans (mul_le_mul_of_nonneg_left hscale (sq_nonneg _))
    have hroot : Real.sqrt (m ^ q) = m * Real.sqrt (m ^ d) := by
      dsimp only [q]
      rw [pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le, mul_comm]
    calc
      S ≤ Real.sqrt (m₀ ^ 2 * (m ^ q * X)) := Real.sqrt_le_sqrt hsource'
      _ = m₀ * (m * Real.sqrt (m ^ d)) * Real.sqrt X := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm₀,
          Real.sqrt_mul (by positivity : 0 ≤ m ^ q), hroot]
        ring
      _ ≤ m₀ * (m * Real.sqrt (m ^ d)) * X := by
        gcongr
        calc
          Real.sqrt X ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = X := Real.sqrt_sq (by linarith)
  have hExp : Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x) =
      Real.exp (ε * R * L) * Real.exp (-(ε / 2 * ρ x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  dsimp only
  constructor
  · calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * (L * m) *
          (m₀ * (m * Real.sqrt (m ^ d)) * X) := hval.trans (by gcongr)
      _ = K * m₀ * m ^ 2 * Real.sqrt (m ^ d) * Real.exp (-(ε / 2 * ρ x)) := by
        dsimp only [K, X, q]
        rw [pow_succ (L : ℝ) (d + 2)]
        calc
          _ = C * (L : ℝ) ^ (d + 2) * L * m₀ * m ^ 2 * Real.sqrt (m ^ d) *
              (Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x)) := by ring
          _ = _ := by rw [hExp]; ring
  · calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * S := hgrad
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * L *
          (m₀ * (m * Real.sqrt (m ^ d)) * X) := by
        have hCS : 0 ≤ C * Real.exp (-(ε * (ρ x - R * L))) := by positivity
        calc
          _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) *
              (m₀ * (m * Real.sqrt (m ^ d)) * X) := mul_le_mul_of_nonneg_left hS hCS
          _ ≤ (C * Real.exp (-(ε * (ρ x - R * L))) *
              (m₀ * (m * Real.sqrt (m ^ d)) * X)) * L :=
            le_mul_of_one_le_right (by positivity) hL1
          _ = _ := by ring
      _ = K * m₀ * m * Real.sqrt (m ^ d) * Real.exp (-(ε / 2 * ρ x)) := by
        dsimp only [K, X, q]
        rw [pow_succ (L : ℝ) (d + 2)]
        calc
          _ = C * (L : ℝ) ^ (d + 2) * L * m₀ * m * Real.sqrt (m ^ d) *
              (Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x)) := by ring
          _ = _ := by rw [hExp]; ring

/-- The inverse cell-volume factor in the actual scalar mass. The kernel is sum-normalized;
a contracting kernel gives `a ℓ⁻² / √(ℓᵈ)` times the cell's Euclidean norm. -/
theorem norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼}
    (hM : ∀ c x, ‖M c x‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
    ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ v) x‖ ≤
      a / (layerScale L k Ω x ^ 2 * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) *
        Real.sqrt (∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          ‖euclideanField v y‖ ^ 2) := by
  have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
  have hscale : layerScale L k Ω (layerCorner L k Ω x) = layerScale L k Ω x := by
    rw [layerScale, layerScale, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
  have hm := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hmass := norm_euclideanField_cellKernelMatrix_mass_mulVec_le
    (L := L) (k := k) (Ω := Ω) hM (cellWeight L k Ω a) v x
  dsimp only at hmass
  rw [card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hc,
    cellWeight, hscale, abs_of_nonneg (by positivity)] at hmass
  refine hmass.trans_eq ?_
  congr 1
  rw [pow_add]
  have hs := Real.sq_sqrt (show 0 ≤ layerScale L k Ω x ^ Fintype.card ι by positivity)
  have hspos : 0 < Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) := by positivity
  field_simp
  nlinarith only [congrArg (fun t : ℝ ↦ a * t) hs]

/-- Parity-free decay of the actual averaging term in the scalar equation, for a source
on one cell. The cell-volume factor cancels exactly against the local Hilbert estimate;
neither a pointwise bound on the solution nor a global near-identity gauge is assumed. -/
theorem exists_norm_cellKernelMatrix_mass_inv_multiscaleOperator_le_of_cell
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b C ϱ : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (M : (ι → ZMod n) → (ι → ZMod n) →
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      IsMultiscaleGeometry L k Ω → (∀ c x, ‖M c x‖ ≤ 1) →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      let Q := cellKernelMatrix L k Ω M
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) * Q) *ᵥ u) x‖ ≤
        C * m₀ * Real.exp (-(b * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) := by
  obtain ⟨b, C, ϱ, hb, hC, hest⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperator_le_of_cell ι κ hL a ha hγ
      (Fintype.card ι) (by positivity)
  refine ⟨b, a * C * Real.exp (b * Fintype.card ι), ϱ, hb, by positivity,
    fun n _ k Ω U M hgeom hM hQ hsep c hc f m₀ hf hm x ↦ ?_⟩
  dsimp only
  let q := layerCorner L k Ω x
  let u := (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let m := layerScale L k Ω x
  have hmpos : 0 < m := layerScale_pos hgeom.one_le x
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  have hq := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
  have hscale : layerScale L k Ω q = m := by
    dsimp only [q, m]
    rw [layerScale, layerScale, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
  let P := univ.filter (fun y : ι → ZMod n ↦
    torusDist q y ≤ Fintype.card ι * layerScale L k Ω q)
  have hsub : cellSites L k Ω q ⊆ P := by
    intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    exact torusDist_le_of_layerCorner_eq hgeom (hq.trans (mem_filter.1 hy).2.symm)
  have hsum : ∑ y ∈ P, ‖euclideanField u y‖ ^ 2 =
      ∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2 := by
    symm
    calc
      _ = ∑ y, if y ∈ P then ∑ i, ‖u (y, i)‖ ^ 2 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ P <;> simp [hy]
      _ = ∑ y ∈ P, ∑ i, ‖u (y, i)‖ ^ 2 := by
        rw [← sum_filter]
        simp
      _ = _ := by
        refine sum_congr rfl fun y _ ↦ ?_
        exact (EuclideanSpace.norm_sq_eq (euclideanField u y)).symm
  have hlocal := (hest n k Ω U (cellKernelMatrix L k Ω M) hgeom hQ hsep c hc f m₀ hf hm q).1
  change Real.sqrt (∑ y ∈ univ.filter
    (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤ _ at hlocal
  rw [← hsum, hscale] at hlocal
  have hcell : Real.sqrt (∑ y ∈ cellSites L k Ω q, ‖euclideanField u y‖ ^ 2) ≤
      C * m₀ * m ^ 2 * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ q)) :=
    (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)).trans
      hlocal
  have hmass := norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le hgeom hM ha u x
  have hcancel : a / (m ^ 2 * Real.sqrt (m ^ Fintype.card ι)) *
      (C * m₀ * m ^ 2 * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ q))) =
      a * C * m₀ * Real.exp (-(b * ρ q)) := by
    have hs : 0 < Real.sqrt (m ^ Fintype.card ι) := by positivity
    field_simp
  have hdist := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
    (cellSites_nonempty hc) q x
  have hqx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have hexp : Real.exp (-(b * ρ q)) ≤
      Real.exp (b * Fintype.card ι) * Real.exp (-(b * ρ x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := le_abs_self (ρ x - ρ q)
    rw [abs_sub_comm] at this
    have : ρ x - ρ q ≤ (Fintype.card ι : ℝ) := by linarith
    nlinarith
  calc
    _ ≤ a / (m ^ 2 * Real.sqrt (m ^ Fintype.card ι)) *
        Real.sqrt (∑ y ∈ cellSites L k Ω q, ‖euclideanField u y‖ ^ 2) := hmass
    _ ≤ a * C * m₀ * Real.exp (-(b * ρ q)) := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left hcell (by positivity)
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ a * C * m₀ by positivity)

/-- Substitution of the covariant scalar equation into the flat heat source. Every bound
is needed only where the cutoff is nonzero. There is no derivative of the averaging kernel
or of the source. This is the local perturbation estimate used in rs17 (51.18c). -/
theorem norm_cutoff_smul_latticeLaplacianCLM_le_of_multiscaleOperatorW
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (W : (ι → ZMod n) → ℝ) (χ : (ι → ZMod n) → ℝ)
    {u f : (ι → ZMod n) × κ → ℂ} (hu : multiscaleOperatorW U Q W *ᵥ u = f)
    {α β A B F V : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : 0 ≤ F) (hV : 0 ≤ V) (hχ : ∀ z, |χ z| ≤ 1)
    (hU : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α ∧
        ‖(U ⟨z - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ∀ z, χ z ≠ 0 →
      ‖divergence (Pi.single · 1) (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) z‖ ≤ β)
    (hv : ∀ z, χ z ≠ 0 → ‖euclideanField u z‖ ≤ A)
    (hv' : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖euclideanField u (z + Pi.single μ 1)‖ ≤ A ∧
        ‖euclideanField u (z - Pi.single μ 1)‖ ≤ A)
    (hDv : ∀ z, χ z ≠ 0 → ∀ μ,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B ∧
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (z - Pi.single μ 1, μ)‖ ≤ B)
    (hf : ∀ z, χ z ≠ 0 → ‖euclideanField f z‖ ≤ F)
    (hmass : ∀ z, χ z ≠ 0 →
      ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ V) :
    ‖χ • LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1 (euclideanField u)‖ ≤
      F + V + β * A + 2 * Fintype.card ι * α * B + 3 * Fintype.card ι * α ^ 2 * A := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro z
  by_cases hz : χ z = 0
  · simp only [Pi.smul_apply', hz, zero_smul, norm_zero]
    positivity
  have hdefect := norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff
    (Pi.single · 1) U u z hα (hU z hz) (hdiv z hz) (hv z hz) (hv' z hz) (hDv z hz)
  let Δ := LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1
  let ψ := euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ u)
  let v := euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ u)
  have heq : euclideanField f z = ψ z + v z := by
    rw [← hu, multiscaleOperatorW, add_mulVec]
    ext i
    rfl
  have hΔ : Δ (euclideanField u) z = euclideanField f z - v z -
      (ψ z - Δ (euclideanField u) z) := by rw [heq]; abel
  have hbound : ‖Δ (euclideanField u) z‖ ≤
      F + V + (β * A + 2 * Fintype.card ι * α * B + 3 * Fintype.card ι * α ^ 2 * A) := by
    rw [hΔ]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (add_le_add (add_le_add (hf z hz) (hmass z hz)) hdefect)
  calc
    _ = |χ z| * ‖Δ (euclideanField u) z‖ := by rw [Pi.smul_apply', norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * (F + V + (β * A + 2 * Fintype.card ι * α * B +
        3 * Fintype.card ι * α ^ 2 * A)) := mul_le_mul (hχ z) hbound (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- Both mixed Hilbert patch energies for the actual compressed scalar inverse on every
Dirichlet support. No collar, extension regularity or source-curl hypothesis is needed.
This is the support-uniform Hilbert input to rs17 O-7, not its pointwise endpoint. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      ∀ (S F : Finset (ι → ZMod n)) (hF : F.Nonempty)
      (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → b.1.1 ∈ F) →
      ∀ (P : Finset (ι → ZMod n)) (m D₀ : ℝ), 0 ≤ m →
      (∀ y ∈ P, layerScale L k Ω y ≤ m ∧ D₀ ≤ ε * infLayerDist L k Ω F hF y) →
      let u := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)
      let H := Real.sqrt (∑ b, ‖h b‖ ^ 2)
      Real.sqrt (∑ y ∈ univ.filter
        (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ y.1.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * Real.exp (-D₀) * m * H ∧
        Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ P),
          ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ u) b‖ ^ 2) ≤
          C * Real.exp (-D₀) * H := by
  obtain ⟨ε, hε, hε1, hs⟩ :=
    exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  let s := multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε
  let η := Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)
  have hη : η ^ 2 = 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ :=
    Real.sq_sqrt (by positivity)
  let C₀ := Real.sqrt (2 * (1 + η ^ 2)) * (1 - s)⁻¹ * Real.sqrt γ⁻¹
  let C₁ := (1 + η) ^ 2 * (1 - s)⁻¹
  have hs1 : 0 < 1 - s := sub_pos.2 hs
  refine ⟨ε, max C₀ C₁, hε, hε1, le_max_of_le_left (by positivity),
    fun n _ L k Ω U Q hgeom hQ S F hF h hh P m D₀ hm hP ↦ ?_⟩
  dsimp only
  constructor
  · by_cases hPne : P.Nonempty
    · apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
      intro g hg
      have hsep : ∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω P hPne b.1.1 := by
        intro b hb
        apply (div_le_iff₀' hε).1
        apply le_inf' hPne _
        intro y hy
        have hdist : infLayerDist L k Ω F hF y ≤
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y b.1.1 := by
            rw [layerDist_comm (Nat.cast_nonneg L)]
            exact inf'_le _ (hh b hb)
        exact (div_le_iff₀' hε).2 ((hP y hy).2.trans
          (mul_le_mul_of_nonneg_left hdist hε.le))
      have hv := norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le
        hgeom ha hγ hQ S hPne hε.le hε1 hs (g := g) (h := h)
        (fun y hy ↦ (mem_filter.1 (hg y hy)).2) hsep
      rw [sum_norm_sq_div_eq, Real.sqrt_mul (inv_pos.2 hγ).le, ← hη] at hv
      have hw : Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1.1 ^ 2) ≤
          m * Real.sqrt (∑ y, ‖g y‖ ^ 2) := by
        calc
          _ ≤ Real.sqrt (m ^ 2 * ∑ y, ‖g y‖ ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [mul_sum]
            refine sum_le_sum fun y _ ↦ ?_
            by_cases hy : g y = 0
            · simp [hy]
            · have hyP := (hP y.1.1 (mem_filter.1 (hg y hy)).2).1
              have hy0 := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y.1.1).le
              nlinarith [sq_nonneg ‖g y‖,
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyP 2) (sq_nonneg ‖g y‖)]
          _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
      calc
        _ ≤ Real.sqrt (2 * (1 + η ^ 2)) * (1 - s)⁻¹ * Real.exp (-D₀) *
            ((Real.sqrt γ⁻¹ * (m * Real.sqrt (∑ y, ‖g y‖ ^ 2))) *
              Real.sqrt (∑ b, ‖h b‖ ^ 2)) := hv.trans (by gcongr)
        _ = C₀ * Real.exp (-D₀) * m * Real.sqrt (∑ b, ‖h b‖ ^ 2) *
            Real.sqrt (∑ y, ‖g y‖ ^ 2) := by dsimp only [C₀]; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have : P = ∅ := not_nonempty_iff_eq_empty.1 hPne
      simpa [this] using (show 0 ≤ max C₀ C₁ * Real.exp (-D₀) * m *
        Real.sqrt (∑ b, ‖h b‖ ^ 2) by positivity)
  · apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    have hv :=
      norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le
        hgeom ha hγ hQ S hF hε.le hε1 hs hh
        (fun b hb ↦ (hP b.1.1 (mem_filter.1 (hg b hb)).2).2)
    calc
      _ ≤ C₁ * Real.exp (-D₀) * Real.sqrt (∑ b, ‖h b‖ ^ 2) *
          Real.sqrt (∑ b, ‖g b‖ ^ 2) := hv.trans_eq (by dsimp only [C₁, η, s]; ring)
      _ ≤ _ := by gcongr; exact le_max_right _ _


/-- Mixed derivative-input patch energies from the covariant Hilbert estimates. The source
keeps its exact bond `L²` norm; only the observation patch has a scale bound. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperator_conjTranspose_le
    (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty)
      (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → b.1.1 ∈ F) →
      ∀ (P : Finset (ι → ZMod n)) (m D₀ : ℝ), 0 ≤ m →
      (∀ y ∈ P, layerScale L k Ω y ≤ m ∧ D₀ ≤ ε * infLayerDist L k Ω F hF y) →
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
      let H := Real.sqrt (∑ b, ‖h b‖ ^ 2)
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * Real.exp (-D₀) * m * H ∧
        Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) b‖ ^ 2) ≤ C * Real.exp (-D₀) * H := by
  obtain ⟨ε, C, hε, hε1, hC, hest⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le ι κ a ha hγ
  refine ⟨ε, C, hε, hε1, hC,
    fun n _ L k Ω U Q hgeom hQ F hF h hh P m D₀ hm hP ↦ ?_⟩
  classical
  let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
      (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
  let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
  have hu : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h) = u ∘ e := by
    change ((multiscaleOperator L k Ω U Q a).submatrix e e)⁻¹ *ᵥ
      ((torusDiffMatrix U).submatrix id e)ᴴ *ᵥ h = u ∘ e
    rw [inv_submatrix_equiv, conjTranspose_submatrix]
    change ((multiscaleOperator L k Ω U Q a)⁻¹).submatrix e e *ᵥ
      (((torusDiffMatrix U)ᴴ *ᵥ h) ∘ e) = u ∘ e
    rw [submatrix_mulVec_equiv]
    rfl
  have hd : (torusDiffMatrix U).submatrix id Subtype.val *ᵥ (u ∘ e) =
      torusDiffMatrix U *ᵥ u := by
    change (torusDiffMatrix U).submatrix id e *ᵥ (u ∘ e) = _
    rw [submatrix_mulVec_equiv]
    rfl
  have hv : (∑ y ∈ univ.filter
      (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ y.1.1 ∈ P),
      ‖(u ∘ e) y‖ ^ 2) =
      ∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2 := by
    simp only [sum_filter]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hres := hest n L k Ω U Q hgeom hQ univ F hF h hh P m D₀ hm hP
  dsimp only at hres ⊢
  rw [hu] at hres
  simpa only [hv, hd] using hres

/-- Scale-normalized mixed patch energies on every support for a bond source on one cell.
This is the
one-source-cell step toward rs17 (52.2); summation over weighted sources is separate.
The constants precede the volume, depth, domains and connection. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le_of_cell
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b C ϱ : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)) (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (h : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ b, h b ≠ 0 → layerCorner L k Ω b.1.1 = c) →
      (∀ z μ, ‖euclideanField h (z, μ)‖ ≤ H / layerScale L k Ω c) →
      ∀ x : ι → ZMod n,
      let m := layerScale L k Ω x
      let u := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
      let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
      Real.sqrt (∑ y ∈ univ.filter
        (fun y : {z : (ι → ZMod n) × κ // z.1 ∈ S} ↦ y.1.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * H * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) ∧
        m * Real.sqrt (∑ e ∈ univ.filter (fun e : ((ι → ZMod n) × ι) × κ ↦ e.1.1 ∈ P),
          ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ u) e‖ ^ 2) ≤
          C * H * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) := by
  obtain ⟨ε, C, hε, hε1, hC, hest⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le ι κ a ha hγ
  let d := Fintype.card ι
  let q := d + 1
  let ϱ := 2 * R * L + 2 + 2 * q * Real.log L / ε
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hRL : 0 ≤ 2 * R * L := by positivity
  have hquot : 0 ≤ 2 * q * Real.log L / ε := by positivity
  have hϱ1 : 1 < ϱ := by dsimp only [ϱ]; linarith
  have hϱR : 2 * R * L ≤ ϱ := by dsimp only [ϱ]; linarith
  have hϱε : q * Real.log L ≤ ε / 2 * (ϱ - 1) := by
    have heq : ε / 2 * (ϱ - 1) = ε / 2 * (2 * R * L + 1) + q * Real.log L := by
      dsimp only [ϱ]
      field_simp
      ring
    rw [heq]
    nlinarith
  let K := C * L * Real.sqrt d * (L : ℝ) ^ q * Real.exp (ε * R * L)
  refine ⟨ε / 2, K, ϱ, by positivity, by dsimp only [K]; positivity,
    fun n _ k Ω U Q hgeom hQ hsep S c hc h H hH hh hbound x ↦ ?_⟩
  let m := layerScale L k Ω x
  let ℓ := layerScale L k Ω c
  let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  have hm : 0 < m := layerScale_pos hgeom.one_le x
  have hℓ : 0 < ℓ := layerScale_pos hgeom.one_le c
  have hpatch (y : ι → ZMod n) (hy : y ∈ P) :
      layerScale L k Ω y ≤ L * m ∧ ε * (ρ x - R * L) ≤ ε * ρ y := by
    have hy' := (mem_filter.1 hy).2
    have hloc := local_layers_radius (by omega : 1 ≤ L) hgeom.nested hsep hR hϱR hy'
    constructor
    · calc
        layerScale L k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) :=
          pow_le_pow_right₀ hL1 hloc.2.1
        _ = L * m := by rw [pow_succ]; dsimp only [m, layerScale]; ring
    · have hdist := abs_infLayerDist_sub_infLayerDist_le
        (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) x y
      have habs := le_abs_self (ρ x - ρ y)
      have : ρ x - R * L ≤ ρ y := by linarith [hloc.2.2]
      exact mul_le_mul_of_nonneg_left this hε.le
  have hsupp : ∀ b, h b ≠ 0 → b.1.1 ∈ cellSites L k Ω c :=
    fun b hb ↦ mem_filter.2 ⟨mem_univ _, hh b hb⟩
  obtain ⟨hval, hgrad⟩ := hest n L k Ω U Q hgeom hQ S _ (cellSites_nonempty hc) h hsupp
    P (L * m) (ε * (ρ x - R * L)) (by positivity) hpatch
  have hsource : Real.sqrt (∑ b, ‖h b‖ ^ 2) ≤
      Real.sqrt d * (H / ℓ) * Real.sqrt (ℓ ^ d) := by
    have heq : ∑ b, ‖h b‖ ^ 2 =
        ∑ l : LatticeLink (ι → ZMod n) ι, ‖euclideanField h (l.site, l.dir)‖ ^ 2 := by
      have he : (∑ l : LatticeLink (ι → ZMod n) ι,
          ‖euclideanField h (l.site, l.dir)‖ ^ 2) =
          ∑ p : (ι → ZMod n) × ι, ‖euclideanField h p‖ ^ 2 :=
        Fintype.sum_equiv LatticeLink.equivProd _ _ fun _ ↦ rfl
      rw [he, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, euclideanField]
    have hs : ∀ l : LatticeLink (ι → ZMod n) ι,
        ‖euclideanField h (l.site, l.dir)‖ ≠ 0 → l.site ∈ cellSites L k Ω c := by
      intro l hl
      by_contra hn
      apply hl
      have hz : euclideanField h (l.site, l.dir) = 0 := by
        ext i
        simp only [euclideanField, PiLp.zero_apply]
        by_contra hi
        exact hn (hsupp ((l.site, l.dir), i) hi)
      rw [hz, norm_zero]
    have hs := sum_link_sq_le_of_support hs (fun l ↦ by rw [abs_norm]; exact hbound _ _)
    rw [show (#(cellSites L k Ω c) : ℝ) = ℓ ^ d from
      card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hc] at hs
    rw [heq]
    refine (Real.sqrt_le_sqrt hs).trans_eq ?_
    change Real.sqrt ((d : ℝ) * ℓ ^ d * (H / ℓ) ^ 2) = _
    rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) * ℓ ^ d),
      Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ)), Real.sqrt_sq (by positivity : 0 ≤ H / ℓ)]
    ring
  let A := (L : ℝ) ^ Nat.dist (layer k Ω c) (layer k Ω x)
  have hA : 1 ≤ A := one_le_pow₀ hL1
  have hscale : ℓ ≤ m * A ∧ m ≤ ℓ * A := by
    constructor
    · calc
        ℓ ≤ (L : ℝ) ^ (layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x)) := by
          apply pow_le_pow_right₀ hL1
          simp only [Nat.dist]
          omega
        _ = m * A := by rw [pow_add]; rfl
    · calc
        m ≤ (L : ℝ) ^ (layer k Ω c + Nat.dist (layer k Ω c) (layer k Ω x)) := by
          apply pow_le_pow_right₀ hL1
          simp only [Nat.dist]
          omega
        _ = ℓ * A := by rw [pow_add]; rfl
  have hroot : Real.sqrt (ℓ ^ d) ≤ Real.sqrt (m ^ d) * A ^ d := by
    calc
      _ ≤ Real.sqrt ((m * A) ^ d) := Real.sqrt_le_sqrt (pow_le_pow_left₀ hℓ.le hscale.1 d)
      _ = Real.sqrt (m ^ d) * Real.sqrt (A ^ d) := by
        rw [mul_pow, Real.sqrt_mul (by positivity : 0 ≤ m ^ d)]
      _ ≤ Real.sqrt (m ^ d) * A ^ d := by
        gcongr
        have hp := one_le_pow₀ hA (n := d)
        calc
          Real.sqrt (A ^ d) ≤ Real.sqrt ((A ^ d) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = A ^ d := Real.sqrt_sq (by positivity)
  have hcross := pow_mul_natDist_le_exp hgeom hsep hϱ1 (by positivity : 0 ≤ ε / 2)
    q hϱε hc x
  have hscaled : m * (Real.sqrt (ℓ ^ d) / ℓ) ≤
      Real.sqrt (m ^ d) * ((L : ℝ) ^ q * Real.exp (ε / 2 * ρ x)) := by
    calc
      _ = (m / ℓ) * Real.sqrt (ℓ ^ d) := by ring
      _ ≤ A * (Real.sqrt (m ^ d) * A ^ d) :=
        mul_le_mul ((div_le_iff₀ hℓ).2 (by simpa only [mul_comm A] using hscale.2))
          hroot (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt (m ^ d) * A ^ (d + 1) := by rw [pow_succ']; ring
      _ = Real.sqrt (m ^ d) * (L : ℝ) ^
          (q * Nat.dist (layer k Ω c) (layer k Ω x)) := by
        dsimp only [A, q]
        rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross (Real.sqrt_nonneg _)
  have hS : m * Real.sqrt (∑ b, ‖h b‖ ^ 2) ≤
      Real.sqrt d * H * Real.sqrt (m ^ d) *
        ((L : ℝ) ^ q * Real.exp (ε / 2 * ρ x)) := by
    calc
      _ ≤ m * (Real.sqrt d * (H / ℓ) * Real.sqrt (ℓ ^ d)) :=
        mul_le_mul_of_nonneg_left hsource hm.le
      _ = Real.sqrt d * H * (m * (Real.sqrt (ℓ ^ d) / ℓ)) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hscaled
          (mul_nonneg (Real.sqrt_nonneg _) hH) using 1; ring
  have hExp : Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x) =
      Real.exp (ε * R * L) * Real.exp (-(ε / 2 * ρ x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have henergy : C * Real.exp (-(ε * (ρ x - R * L))) * L *
      (m * Real.sqrt (∑ b, ‖h b‖ ^ 2)) ≤
      K * H * Real.sqrt (m ^ d) * Real.exp (-(ε / 2 * ρ x)) := by
    calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * L *
          (Real.sqrt d * H * Real.sqrt (m ^ d) *
            ((L : ℝ) ^ q * Real.exp (ε / 2 * ρ x))) := by gcongr
      _ = _ := by
        dsimp only [K]
        calc
          _ = C * L * Real.sqrt d * (L : ℝ) ^ q * H * Real.sqrt (m ^ d) *
              (Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x)) := by ring
          _ = _ := by rw [hExp]; ring
  dsimp only
  constructor
  · exact hval.trans (by convert henergy using 1; ring)
  · refine (mul_le_mul_of_nonneg_left hgrad hm.le).trans ?_
    calc
      _ ≤ L * (m * (C * Real.exp (-(ε * (ρ x - R * L))) *
          Real.sqrt (∑ b, ‖h b‖ ^ 2))) := by
        apply le_mul_of_one_le_left (by positivity) hL1
      _ = C * Real.exp (-(ε * (ρ x - R * L))) * L *
          (m * Real.sqrt (∑ b, ‖h b‖ ^ 2)) := by ring
      _ ≤ _ := henergy

/-- The periodic single-cell estimate is the full-support case of the Dirichlet estimate. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOperator_conjTranspose_le_of_cell
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ b C ϱ : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (h : ((ι → ZMod n) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ b, h b ≠ 0 → layerCorner L k Ω b.1.1 = c) →
      (∀ z μ, ‖euclideanField h (z, μ)‖ ≤ H / layerScale L k Ω c) →
      ∀ x : ι → ZMod n,
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
      let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * H * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) ∧
        m * Real.sqrt (∑ e ∈ univ.filter (fun e : ((ι → ZMod n) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
          C * H * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b * ρ)) := by
  obtain ⟨b, C, ϱ, hb, hC, hest⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le_of_cell ι κ hL a ha hγ R hR
  refine ⟨b, C, ϱ, hb, hC,
    fun n _ k Ω U Q hgeom hQ hsep c hc h H hH hh hbound x ↦ ?_⟩
  let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * layerScale L k Ω x)
  classical
  let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
      (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
  let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
  have hu : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ h) = u ∘ e := by
    change ((multiscaleOperator L k Ω U Q a).submatrix e e)⁻¹ *ᵥ
      ((torusDiffMatrix U).submatrix id e)ᴴ *ᵥ h = u ∘ e
    rw [inv_submatrix_equiv, conjTranspose_submatrix]
    change ((multiscaleOperator L k Ω U Q a)⁻¹).submatrix e e *ᵥ
      (((torusDiffMatrix U)ᴴ *ᵥ h) ∘ e) = u ∘ e
    rw [submatrix_mulVec_equiv]
    rfl
  have hd : (torusDiffMatrix U).submatrix id Subtype.val *ᵥ (u ∘ e) =
      torusDiffMatrix U *ᵥ u := by
    change (torusDiffMatrix U).submatrix id e *ᵥ (u ∘ e) = _
    rw [submatrix_mulVec_equiv]
    rfl
  have hv : (∑ y ∈ univ.filter
      (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ y.1.1 ∈ P),
      ‖(u ∘ e) y‖ ^ 2) =
      ∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2 := by
    simp only [sum_filter]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hres := hest n k Ω U Q hgeom hQ hsep univ c hc h H hH hh hbound x
  dsimp only at hres ⊢
  rw [hu, hv, hd] at hres
  exact hres


end LatticeGauge.Multiscale
