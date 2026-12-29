/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# Scalar Green estimates on the domain regularity class

The plaquette condition in `domainRegularSet` is imposed at the largest layer of a corner.
It therefore implies the base-site scale bound used by `MultiscaleGaugePlaquette`, also on
an arbitrary patch. Domain sequences supply the geometry and separation through
`IsDomainSequence.separated_of_one_le`. The resulting scalar estimates hold on every periodic
volume and for every `L ≥ 2`, as do the mixed patch energies (52.2). Both mixed Landau bounds
(52.20) hold at the source varying couplings. The periodic scalar O-3 / (44.5) corollary is the
weighted covariant curl norm bound (44.5), at the native `multiscaleLandauGauge`.

Regularity only on `Ω 0` supplies cell coercivity and both mixed Hilbert patch estimates
on every Dirichlet support, including arbitrary layer-Lipschitz weights. The corresponding
source sup endpoints and Dirichlet Landau correction remain rs17 O-7 in REG-X.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge

/-- For a plaquette meeting the regular region, an upper bound on its layer thresholds
gives the same plaquette bound at the base-site scale. The plaquette's layer is the largest
layer of its four corners, so its spacing is at most the base site's spacing. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_meets
    {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {e : ι → X} {proj : A →L[ℂ] A} {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset X} {ε εl : ℕ → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hε : ∀ j ≤ k, ε j ≤ ε₀) {Y : Set X} {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e (current e proj 1) L ε εl Ω k Y) (p : LatticePlaquette X ι)
    (hp : p.Meets e Y) :
    ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤
      ε₀ * levelSpacing L (Multiscale.layer k Ω p.site) ^ 2 := by
  have hlayer : Multiscale.layer k Ω p.site ≤ plaquetteLayer e k Ω p :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine (hU.1 p hp).le.trans ((mul_le_mul_of_nonneg_right
    (hε _ (plaquetteLayer_le e k Ω p)) (sq_nonneg _)).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (levelSpacing_pos (by omega) _).le
      (levelSpacing_anti hL hlayer) 2) hε₀

/-- The base-site bound for a plaquette whose four corners lie in the regular region. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet
    {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {e : ι → X} {proj : A →L[ℂ] A} {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset X} {ε εl : ℕ → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hε : ∀ j ≤ k, ε j ≤ ε₀) {Y : Set X} {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e (current e proj 1) L ε εl Ω k Y) (p : LatticePlaquette X ι)
    (hp : ({p.site, p.site + e p.dir1, p.site + e p.dir2,
      p.site + e p.dir1 + e p.dir2} : Set X) ⊆ Y) :
    ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤
      ε₀ * levelSpacing L (Multiscale.layer k Ω p.site) ^ 2 := by
  exact norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_meets
    hL hε₀ hε hU p (Or.inl (hp (Set.mem_insert _ _)))

namespace Multiscale

/-- The actual represented contour average is coercive under source regularity on `Ω 0`.
Positive-layer comparison patches lie inside `Ω 0` by separation, including separation at
index zero. The singleton cells outside `Ω 1` need no curvature control. Constants are
chosen before volume, depth, domains, support and contour family. -/
theorem exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_mem_domainRegularSet_map
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * (L ^ 2 * ε₀)) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  obtain ⟨γ, ε₁, hγ, hε₁, hcell⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map
      ι κ ρ hCρ hρ hL ha
  let r : ℝ := 4 * (Fintype.card ι + 1) * L
  refine ⟨γ, ε₁ / (L : ℝ) ^ 2, 2 * r * L, hγ, by positivity,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  have hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      (2 * r * L) * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j _ hj x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated j (hj.trans_le hkK) x hx y hy)
  refine hcell N K k Ω hgeom hkK o ho ho' F hF U (L ^ 2 * ε₀)
    (by positivity) (by rwa [le_div_iff₀ (by positivity), mul_comm] at hε₁)
    (fun c _ hj p hp ↦ ?_)
  have hpow : (L : ℝ) ^ layer k Ω c = L * (L : ℝ) ^ (layer k Ω c - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hbound : r * layerScale L k Ω c ≤ ϱ * (L : ℝ) ^ (layer k Ω c - 1) := by
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    have hρ : r * L ≤ ϱ := (by nlinarith only [hr, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)] :
      r * L ≤ 2 * r * L).trans hϱ
    calc
      _ = (r * L) * (L : ℝ) ^ (layer k Ω c - 1) := by rw [layerScale, hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hρ (by positivity)
  have hp0 : p.site ∈ Ω 0 := by
    apply hΩ.antitone_le (Nat.zero_le (layer k Ω c - 1))
      ((Nat.sub_le _ _).trans ((layer_le k Ω c).trans hkK))
    by_contra hpout
    have hc := mem_of_le_layer hgeom.nested hj le_rfl
    have hdist := hΩ.separated (layer k Ω c - 1) (by have := layer_le k Ω c; omega)
      p.site hpout c (by simpa only [Nat.sub_add_cancel hj] using hc)
    have hp' := hp.trans hbound
    rw [torusDist_eq_dist] at hp'
    exact (not_lt_of_ge hp') hdist
  have hplaquette := norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet_of_meets
    (by omega) hε₀ hε hU p (Or.inl hp0)
  have hnear : torusDist c p.site ≤ r * layerScale L k Ω c := by
    rwa [torusDist_comm]
  refine (show ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
    ε₀ / layerScale L k Ω p.site ^ 2 by
      simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using hplaquette).trans ?_
  exact div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested hsep
    (by dsimp only [r]; positivity) le_rfl hnear hε₀

/-- Source-local coercivity and both mixed Hilbert patch estimates for the physical adjoint
contour average, on every Dirichlet support. The background is regular only on `Ω 0`.
The constants precede volume, depth, domains, support and contour choice. These are the
Hilbert inputs to rs17 O-7; the source sup endpoints and actual Landau correction remain owed. -/
theorem exists_isCellAverage_and_mixed_dirichlet_bounds_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ γ δ C ε₁ ϱ₀ : ℝ, 0 < γ ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      IsCellAverage L k Ω (ρ ∘ U) Q a γ ∧
      ∀ (S Z : Finset (ι → ZMod (towerSize L N K))) (hZ : Z.Nonempty)
        (h : (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
      (∀ e, h e ≠ 0 → e.1.1 ∈ Z) →
      ∀ (P : Finset (ι → ZMod (towerSize L N K))) (m D₀ : ℝ), 0 ≤ m →
      (∀ y ∈ P, layerScale L k Ω y ≤ m ∧ D₀ ≤ δ * infLayerDist L k Ω Z hZ y) →
      let D := torusDiffMatrix (ρ ∘ U)
      let u := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((D.submatrix id Subtype.val)ᴴ *ᵥ h)
      let H := Real.sqrt (∑ e, ‖h e‖ ^ 2)
      Real.sqrt (∑ y ∈ univ.filter
        (fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ y.1.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * Real.exp (-D₀) * m * H ∧
        Real.sqrt (∑ e ∈ univ.filter
          (fun e : (((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ e.1.1 ∈ P),
          ‖(D.submatrix id Subtype.val *ᵥ u) e‖ ^ 2) ≤ C * Real.exp (-D₀) * H := by
  dsimp only
  obtain ⟨γ, ε₁, ϱ₀, hγ, hε₁, hcell⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_mem_domainRegularSet_map
      ι κ (selfAdjoint.adjointColour b τ hτ hb)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha
  obtain ⟨δ, C, hδ, hδ1, hC, henergy⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_le ι κ a ha.le hγ
  refine ⟨γ, δ, C, ε₁, ϱ₀, hγ, hδ, hδ1, hC, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  obtain ⟨-, hQ⟩ := hcell N K k M ϱ Ω hΩ hkK hϱ o ho ho' F hF
    proj ε εl ε₀ hε₀ hε₁ hε U hU
  refine ⟨hQ, fun S Z hZ h hh P m D₀ hm hP ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  exact henergy (towerSize L N K) L k Ω _ _ hgeom hQ S Z hZ h hh P m D₀ hm hP

/-- Both weighted mixed Hilbert patch bounds on every support, from regularity only on
`Ω 0`, for the actual physical adjoint contour average. The source may have arbitrary support;
its weight is any layer-Lipschitz function. The full O-7 sup endpoints remain owed. -/
theorem exists_mixed_dirichlet_weighted_patch_bounds_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℝ) (hR : 0 ≤ R) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ b₀ C ϱ₀ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
      ∀ (S : Finset (ι → ZMod (towerSize L N K))) (b : ℝ), 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        (((torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * w x))
      Real.sqrt (∑ y ∈ univ.filter
        (fun y : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ S}
          ↦ y.1.1 ∈ P), ‖u y‖ ^ 2) ≤
          C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖((torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val *ᵥ u) e‖ ^ 2) ≤ C * H *
            Real.sqrt (m ^ Fintype.card ι) * E := by
  dsimp only
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hcell⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_mem_domainRegularSet_map
      ι κ (selfAdjoint.adjointColour b τ hτ hb)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha
  obtain ⟨b₀, C, ϱ₂, hb₀, hC, henergy⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOperatorOn_conjTranspose_weighted_le_of_weight
      ι κ hL a ha.le hγ R hR
  refine ⟨b₀, C, max ϱ₁ ϱ₂, ε₁, hb₀, hC, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  obtain ⟨-, hQ⟩ := hcell N K k M ϱ Ω hΩ hkK
    ((le_max_left _ _).trans hϱ) o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine henergy (towerSize L N K) k Ω _ _ hgeom hQ (fun j _ hj x hx y hy ↦ ?_)
  exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hϱ)
    (by positivity)).trans_lt (hΩ.separated j (hj.trans_le hkK) x hx y hy)

/-- The scalar value and covariant-gradient estimates on `domainRegularSet`, for a domain
sequence, every `L ≥ 2` and every periodic volume, with the actual contour gauge average.
These are the scalar value and covariant-gradient estimates in CMP 99 (1985) (3.42).
The regularity class supplies the plaquettes; the domain sequence supplies the geometry and
separation. The thresholds may vary with the layer, subject to their displayed uniform upper
bound. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) →L[ℂ]
          (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨B, δ', ϱ₀, ε₁, hB, hδ', hε₁, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverage_le_of_plaquette ι κ hL ha
  refine ⟨B, δ', ϱ₀, ε₁, hB, hδ', hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_) o ho ho' F hF U ε₀ hε₀
    hε₁ (fun p ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)

/-- The mixed patch energies of rs17 (52.2) on `domainRegularSet`, with the actual contour
average, every `L ≥ 2` and every periodic volume. The domain sequence supplies separation,
and the regularity class supplies the plaquette bound. -/
theorem exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b₀ C ϱ₀ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) →L[ℂ]
          (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (v : ι → ZMod (towerSize L N K))
        (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ
          ((torusDiffMatrix U)ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x v))
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod (towerSize L N K)) × κ ↦ y.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
            C * H * Real.sqrt (m ^ Fintype.card ι) * E := by
  obtain ⟨b₀, C, ϱ₀, ε₁, hb₀, hC, hε₁, hmain⟩ :=
    exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette
      ι κ hL ha R hR
  refine ⟨b₀, C, ϱ₀, ε₁, hb₀, hC, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_) o ho ho' F hF U ε₀ hε₀
    hε₁ (fun p ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)

/-- The mixed averaging term at a regular background has weight `ℓ⁻²`, with the
actual contour average and with constants chosen before every domain sequence. -/
theorem exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ b₀ C ϱ₀ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) →L[ℂ]
          (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (v : ι → ZMod (towerSize L N K))
        (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let Q := cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)
      let u := (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((torusDiffMatrix U)ᴴ *ᵥ h)
      ‖euclideanField ((Qᴴ * diagonal (fun c ↦ (cellWeight L k Ω a c.1 : ℂ)) * Q) *ᵥ u) x‖ ≤
        C * H / layerScale L k Ω x ^ 2 * Real.exp (-(b * layerDist
          (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x v)) := by
  obtain ⟨b₀, C, ϱ₀, ε₁, hb₀, hC, hε₁, hmain⟩ :=
    exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette
      ι κ hL ha
  refine ⟨b₀, C, ϱ₀, ε₁, hb₀, hC, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁ hε U hU ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_) o ho ho' F hF U ε₀ hε₀
    hε₁ (fun p ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)

/-- The two periodic mixed Landau bounds on the domain regularity class, at the
source varying couplings and the printed (52.20) constants. A domain sequence supplies
geometry and separation; membership in `domainRegularSet` supplies plaquette smallness. -/
theorem exists_landau_adjointColour_balaban_bounds_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ₀ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ v : ι → ZMod (towerSize L N K),
      let w := fun z : ι → ZMod (towerSize L N K) ↦ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ A₀ * H := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landau_adjointColour_balaban_bounds_explicit_of_plaquette
      ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁' hε U hU t ht htt v ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_)
    o ho ho' F hF U ε₀ hε₀ hε₁' (fun p ↦ ?_) t ht htt
    (fun z ↦ layerDist _ (L : ℝ) k Ω z v) ?_
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)
  · intro y z
    have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) y z v
    have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) z y v
    rw [layerDist_comm (Nat.cast_nonneg L) z y] at h₂
    exact abs_le.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Both original-algebra (52.20) bounds on `domainRegularSet`, with the source anchor,
every periodic volume and every `L ≥ 2`. These discharge the periodic scalar O-3 bounds. -/
theorem exists_landau_balaban_algebra_bounds_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ₀ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ v : ι → ZMod (towerSize L N K),
      let w := fun z : ι → ZMod (towerSize L N K) ↦ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let φ := fun z ↦ ∑ i, u (z, i) • (b i : A)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖φ x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖unitaryConj (U ⟨x, μ⟩) (φ (x + Pi.single μ 1)) - φ x‖ ≤ A₀ * H := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landau_balaban_algebra_bounds_explicit_of_plaquette
      ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁' hε U hU t ht htt v ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_)
    o ho ho' F hF U ε₀ hε₀ hε₁' (fun p ↦ ?_) t ht htt
    (fun z ↦ layerDist _ (L : ℝ) k Ω z v) ?_
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)
  · intro y z
    have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) y z v
    have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) z y v
    rw [layerDist_comm (Nat.cast_nonneg L) z y] at h₂
    exact abs_le.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- The periodic scalar O-3 / (44.5) norm estimate on the domain regularity class: the actual
Landau correction obeys the printed factor of (44.5), with the (52.20) constants,
source varying couplings, every periodic volume and every `L ≥ 2`. -/
theorem exists_landauGaugeFix_covariantCurlScaling_bounds_of_mem_domainRegularSet
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ₀ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (proj : A →L[ℂ] A) (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      U ∈ domainRegularSet (Pi.single · 1) (current (Pi.single · 1) proj 1) L ε εl Ω k
        Set.univ →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ v : ι → ZMod (towerSize L N K),
      let w := fun z : ι → ZMod (towerSize L N K) ↦ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v
      ∀ Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A,
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let u := fun p ↦ (multiscaleLandauGauge univ L k Ω (ρ ∘ U) Q a *ᵥ h) ⟨p, mem_univ _⟩
      let φ := fun x ↦ ∑ i, u (x, i) • (b i : A)
      let sc := fun x ↦ (layerScale L k Ω x)⁻¹
      let S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A :=
        { covariantCurlScaling (Pi.single · 1) U sc
          (fun x ↦ inv_pos.2 (layerScale_pos (by omega) x)) with
        weight := fun l ↦ Real.exp (t * w l.site) / sc l.site
        weight_pos := fun l ↦ div_pos (Real.exp_pos _) (inv_pos.2 (layerScale_pos (by omega) _))
        derWeight := fun p ↦ Real.exp (t * w p.site) / sc p.site ^ 2
        derWeight_nonneg := fun p ↦
          div_nonneg (Real.exp_pos (t * w p.site)).le (sq_nonneg (sc p.site)) }
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A) -
        (unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site))‖ ≤
          max (1 + A₀) (1 + 2 * ε₀ * A₀) *
            ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A))‖ := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landauGaugeFix_covariantCurlScaling_bounds
      ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF proj ε εl ε₀ hε₀ hε₁' hε U hU t ht htt v ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L k Ω :=
    { one_le := by omega
      pow_dvd := (pow_dvd_pow L hkK).trans hΩ.isMultiscaleGeometry.pow_dvd
      nested := fun j _ hj ↦ hΩ.antitone j (hj.trans_le hkK)
      block := fun j _ hj _ _ hxy hx ↦ hΩ.mem_of_blockCorner_eq (by omega)
        (hj.trans hkK) hxy hx }
  refine hmain N K k Ω hgeom hkK (fun j hj hjk x hx y hy ↦ ?_)
    o ho ho' F hF U ε₀ hε₀ hε₁' (fun p ↦ ?_) t ht htt
    (fun z ↦ layerDist _ (L : ℝ) k Ω z v) ?_
  · exact (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hΩ.separated_of_one_le j hj (hjk.trans_le hkK) x hx y hy)
  · simpa only [levelSpacing, layerScale, inv_pow, div_eq_mul_inv] using
      norm_plaquetteHolonomy_sub_one_le_of_mem_domainRegularSet (by omega) hε₀ hε hU p
        (Set.subset_univ _)
  · intro y z
    have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) y z v
    have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) z y v
    rw [layerDist_comm (Nat.cast_nonneg L) z y] at h₂
    exact abs_le.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩

end Multiscale

end LatticeGauge
