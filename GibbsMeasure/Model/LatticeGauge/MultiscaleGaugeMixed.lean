/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Mixed scalar estimates in the physical adjoint representation

The local heat estimate is instantiated with the original gauge, its adjoint colour action,
and the constructed trace-coordinate map. Its energies and output norms remain in the
original frame. The source is the full holonomy one-form; no bound on its divergence or
individual first differences enters. Both weighted bounds hold on every periodic volume,
with constants chosen before volume, depth and domains. The theorem
`exists_mixed_adjointColour_bounds_of_plaquette` gives both bounds of (52.14)
with its printed `C₀` and the literal heat constant of (30.2). Its stronger form
`exists_mixed_adjointColour_bounds_explicit_of_plaquette` allows every layer-Lipschitz weight.
The actual Landau correction (52.20), its source varying coupling and the covariant norm
bound (44.5) are proved in `MultiscaleGaugeLandau`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-- At layers at least two, separation places the cutoff support inside `Ω 1`.
The actual Dirichlet solution therefore satisfies the mixed local equation for every
support containing `Ω 1`, with no collar condition on that support. The lower two layers,
patch estimates and coarse correction remain the other obligations of rs17 O-7. -/
theorem multiscaleOperator_mulVec_dirichletSolution_eq_on_torusCutoff_of_two_le_layer
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist z y)
    (hϱ : 2 * (4 * Fintype.card ι) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) (hS : Ω 1 ⊆ S)
    (h : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n)
    (hx : 2 ≤ layer k Ω x) (z : ι → ZMod n)
    (hz : torusCutoff (L ^ layer k Ω x) (3 * L ^ layer k Ω x) x z ≠ 0) :
    euclideanField (multiscaleOperatorW U Q (cellWeight L k Ω a) *ᵥ
      dirichletSolution S L k Ω U Q a ((torusDiffMatrix U)ᴴ *ᵥ h)) z =
        euclideanField ((torusDiffMatrix U)ᴴ *ᵥ h) z := by
  let m := L ^ layer k Ω x
  have hm : 0 < m := pow_pos hgeom.one_le _
  have hdist := torusDist_le_of_torusCutoff_ne_zero hz
  have hsub : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  change torusDist x z ≤ (Fintype.card ι : ℝ) * ((3 * m + (m - 1) : ℕ) : ℝ) at hdist
  push_cast at hdist
  rw [hsub] at hdist
  have hnear : torusDist x z ≤ (4 * Fintype.card ι : ℝ) *
      (L : ℝ) ^ layer k Ω x := by
    have hcast : (m : ℝ) = (L : ℝ) ^ layer k Ω x := by simp [m]
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith only [hdist, hcast, hd]
  have hl := (local_layers_radius hgeom.one_le hgeom.nested hsep
    (by positivity : (0 : ℝ) ≤ 4 * Fintype.card ι) hϱ hnear).1
  have hzS : z ∈ S := hS (mem_of_le_layer hgeom.nested le_rfl (by omega))
  ext i
  exact multiscaleOperator_mulVec_dirichletSolution hgeom ha hγ hQ S
    ((torusDiffMatrix U)ᴴ *ᵥ h) (p := (z, i)) hzS

/-- The physical adjoint mixed heat estimate from an equation on its cutoff support.
This is a reduction step for rs17 O-7; the full source Dirichlet endpoint remains owed. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_adjointColour_of_local_eq
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    (Ω : ℕ → Finset (ι → ZMod n)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff m (3 * m) x z ≠ 0 →
      euclideanField (multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u) z =
      euclideanField ((torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ))) z) {α β δ A₀ B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hA : 0 ≤ A₀) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A₀)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (z, μ)‖ ≤ B)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ δ)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖(Y (l.site, l.dir) : A)‖ ≤ H)
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤ V) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    let h := fun p : ((ι → ZMod n) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let H₁ := C * H
    let F₁ := C * (F + 32 * δ * H)
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H₁ + V + β * A₀ + 2 * d * α * B + 3 * d * α ^ 2 * A₀
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H₁ +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H₁ + 4 * (d - 1 : ℕ) * m * (F₁ + 2 * (m : ℝ)⁻¹ * H₁)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A₀ := by
  obtain ⟨f, hfnorm, -, hfrepr⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b hb
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  let T := gaugeLink (ρ ∘ g) (ρ ∘ U)
  let h := fun p : ((ι → ZMod n) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
  let Z := fun l : LatticeLink (ι → ZMod n) ι ↦ (Y (l.site, l.dir) : A)
  let hg := fun p : ((ι → ZMod n) × ι) × κ ↦
    f (frameConjC g Z ⟨p.1.1, p.1.2⟩) p.2
  have hcoords : hg = gaugeField (fun e : (ι → ZMod n) × ι ↦ (ρ ∘ g) e.1) h := by
    change hg = gaugeField (ρ ∘ (fun e : (ι → ZMod n) × ι ↦ g e.1)) h
    rw [gaugeField_adjointColour b τ hτ hb]
    funext p
    change f ((selfAdjoint.unitaryConjLinear (g p.1.1) (Y p.1) : selfAdjoint A) : A) p.2 = _
    exact congrArg (fun v : EuclideanSpace ℂ κ ↦ v p.2)
      (hfrepr (selfAdjoint.unitaryConjLinear (g p.1.1) (Y p.1)))
  have heq (z) (hz : torusCutoff m (3 * m) x z ≠ 0) :
      euclideanField (multiscaleOperatorW T
        (cellKernelMatrix L k Ω (gaugeKernel (ρ ∘ g) M)) W *ᵥ
          gaugeField (ρ ∘ g) u) z =
        euclideanField ((torusDiffMatrix T)ᴴ *ᵥ hg) z := by
    rw [hcoords, multiscaleOperatorW_gaugeTransform_mulVec,
      conjTranspose_torusDiffMatrix_gaugeTransform_mulVec]
    simp only [euclideanField_gaugeField]
    exact congrArg (fun v : EuclideanSpace ℂ κ ↦
      ((ρ ∘ g) z : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v) (hu z hz)
  have hn (z) : ‖euclideanField (gaugeField (ρ ∘ g) u) z‖ = ‖euclideanField u z‖ :=
    norm_euclideanField_gaugeField (ρ ∘ g) u z
  have hdn (z) (μ) :
      ‖euclideanField (torusDiffMatrix T *ᵥ gaugeField (ρ ∘ g) u) (z, μ)‖ =
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (z, μ)‖ := by
    rw [torusDiffMatrix_gaugeTransform_mulVec, norm_euclideanField_gaugeField]
  have hhn (z) (μ) : ‖euclideanField hg (z, μ)‖ = ‖euclideanField h (z, μ)‖ := by
    rw [hcoords, norm_euclideanField_gaugeField]
  have hmn' (z) :
      ‖euclideanField (((cellKernelMatrix L k Ω (gaugeKernel (ρ ∘ g) M))ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) *
          cellKernelMatrix L k Ω (gaugeKernel (ρ ∘ g) M)) *ᵥ gaugeField (ρ ∘ g) u) z‖ =
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ := by
    rw [cellKernelMatrix_mass_gaugeTransform_mulVec, norm_euclideanField_gaugeField]
  have hlocal :=
    norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_of_holonomyCurl_of_local_eq
      hm hmn T (cellKernelMatrix L k Ω (gaugeKernel (ρ ∘ g) M)) W
      (gaugeField (ρ ∘ g) u) f U g Z x heq hα hβ hδ hA hB hH hF hV hU hdiv
      (fun z hz ↦ (hn z).symm ▸ hv z hz)
      (fun z hz μ ↦ (hdn z μ).symm ▸ hDv z hz μ) hUg hY hcY
      (fun z hz ↦ (hmn' z).symm ▸ hmass z hz)
  dsimp only at hlocal ⊢
  change _ ∧ ∀ μ, _ at hlocal
  change _ ∧ ∀ μ, _
  dsimp only [hg] at hhn
  simp only [hn, hdn, hhn] at hlocal
  refine ⟨hlocal.1.trans ?_, fun μ ↦ (hlocal.2 μ).trans ?_⟩
  · gcongr
  · gcongr

/-- The mixed heat estimate in the physical adjoint representation. All solution energies
and output norms are measured in the original frame. Only the original holonomy source curl
is bounded; the coordinate map and the transformed equation are constructed in the proof.
The printed bounds of `exists_mixed_adjointColour_bounds_explicit_of_plaquette`
consume this local input. -/
theorem norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_adjointColour
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    (Ω : ℕ → Finset (ι → ZMod n)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (hu : multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u =
      (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)))
    (x : ι → ZMod n) {α β δ A₀ B H F V : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hA : 0 ≤ A₀) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ β)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ A₀)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (z, μ)‖ ≤ B)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ δ)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖(Y (l.site, l.dir) : A)‖ ≤ H)
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤ F)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤ V) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    let h := fun p : ((ι → ZMod n) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let H₁ := C * H
    let F₁ := C * (F + 32 * δ * H)
    let d := Fintype.card ι
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
    let E₀ := Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2)
    let E₁ := Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (z, μ)‖ ^ 2)
    let Eₕ := ∑ μ, Real.sqrt (∑ z ∈ P, ‖euclideanField h (z, μ)‖ ^ 2)
    let S := d * α * H₁ + V + β * A₀ + 2 * d * α * B + 3 * d * α ^ 2 * A₀
    let J := (2 * d / (m : ℝ) ^ 2) * E₀ + 2 * d / m * (E₁ + α * E₀) + (m : ℝ)⁻¹ * Eₕ
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * E₀ + 4 * d * m * H₁ +
      (m : ℝ) ^ 2 * S + Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * J ∧
    ∀ μ, ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * E₀ +
      (2 * H₁ + 4 * (d - 1 : ℕ) * m * (F₁ + 2 * (m : ℝ)⁻¹ * H₁)) + 2 * m * S +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * J + α * A₀ := by
  exact norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_adjointColour_of_local_eq
    Ω hm hmn b τ hτ hb U g M W u Y x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)
    hα hβ hδ hA hB hH hF hV hU hdiv hv hDv hUg hY hcY hmass

/-- The physical adjoint mixed solution has both patch energies and the inverse-square
cell-mass bound, on every periodic volume and for every layer-Lipschitz weight. Constants
precede volume, depth, domains and contours. The printed bounds of
`exists_mixed_adjointColour_bounds_explicit_of_plaquette` consume these Hilbert inputs. -/
theorem exists_mixed_adjointColour_patch_bounds_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 ≤ R) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ b₀ C ϱ ε₁ : ℝ, 0 < b₀ ∧ 0 ≤ C ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          A) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ b : ℝ, 0 ≤ b → b ≤ b₀ →
      ∀ (w : (ι → ZMod (towerSize L N K)) → ℝ),
      (∀ y z, w y ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z) →
      ∀ (h : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
        H * Real.exp (-(b * w z))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let m := layerScale L k Ω x
      let u := (multiscaleOperator L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a)⁻¹ *ᵥ
          ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      let P := univ.filter (fun y : ι → ZMod (towerSize L N K) ↦ torusDist x y ≤ R * m)
      let E := Real.exp (-(b * w x))
      Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod (towerSize L N K)) × κ ↦ y.1 ∈ P),
          ‖u y‖ ^ 2) ≤ C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        m * Real.sqrt (∑ e ∈ univ.filter
          (fun e : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ e.1.1 ∈ P),
          ‖(torusDiffMatrix (ρ ∘ U) *ᵥ u) e‖ ^ 2) ≤
            C * H * Real.sqrt (m ^ Fintype.card ι) * E ∧
        ‖euclideanField (((cellKernelMatrix L k Ω
            (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))ᴴ *
          diagonal (fun p ↦ (cellWeight L k Ω a p.1 : ℂ)) *
          cellKernelMatrix L k Ω
            (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) *ᵥ u) x‖ ≤
          C * H / m ^ 2 * E := by
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  have hCρ : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨bE, CE, ϱE, εE, hbE, hCE, hεE, henergy⟩ :=
    exists_sqrt_sum_norm_sq_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map
      ι κ ρ hCρ (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha R hR
  obtain ⟨bV, CV, ϱV, εV, hbV, hCV, hεV, hmass⟩ :=
    exists_norm_mass_inv_gaugeAverage_conjTranspose_weighted_le_of_plaquette_of_weight_map
      ι κ ρ hCρ (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha
  refine ⟨min bE bV, CE + CV, max ϱE ϱV, min εE εV, lt_min hbE hbV,
    add_nonneg hCE hCV, lt_min hεE hεV,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htb w hw h H hH hh x ↦ ?_⟩
  have hsep' {ϱ : ℝ} (hϱ : ϱ ≤ max ϱE ϱV) := fun j hj hjk z hz y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk z hz y hy)
  obtain ⟨he₀, he₁⟩ := henergy N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U
    ε hε (hε₁.trans (min_le_left _ _)) hU t ht (htb.trans (min_le_left _ _)) w hw h H hH hh x
  have hv := hmass N K k Ω hgeom hkK (hsep' (le_max_right _ _)) o ho ho' F hF U
    ε hε (hε₁.trans (min_le_right _ _)) hU t ht (htb.trans (min_le_right _ _)) w hw h H hH hh x
  refine ⟨he₀.trans ?_, he₁.trans ?_, hv.trans ?_⟩
  · gcongr; exact le_add_of_nonneg_right hCV
  · gcongr; exact le_add_of_nonneg_right hCV
  · gcongr; exact le_add_of_nonneg_left hCE

/-- The scaled adjoint mixed estimate from an equation on its cutoff support.
This is a reduction step for rs17 O-7; the full source Dirichlet endpoint remains owed. -/
theorem norm_and_mul_norm_torusDiffMatrix_le_of_scaled_adjointColour_of_local_eq
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    (Ω : ℕ → Finset (ι → ZMod n)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff m (3 * m) x z ≠ 0 →
      euclideanField (multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u) z =
      euclideanField ((torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ))) z) {α N H F V K Q : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / m)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ α / (m : ℝ) ^ 2)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ N)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (z, μ)‖ ≤ N / m)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ α / m)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖(Y (l.site, l.dir) : A)‖ ≤ H / m)
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤ F / (m : ℝ) ^ 2)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤ V / (m : ℝ) ^ 2)
    (hE₀ : Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField u z‖ ^ 2) ≤ K * Real.sqrt ((m : ℝ) ^ Fintype.card ι))
    (hE₁ : Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ^ 2) ≤ K / m * Real.sqrt ((m : ℝ) ^ Fintype.card ι))
    (hEₕ : ∑ μ, Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ^ 2) ≤
      Q / m * Real.sqrt ((m : ℝ) ^ Fintype.card ι)) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let d := Fintype.card ι
    let S := d * C * H + V + (1 + 5 * d) * α * N
    let J := 6 * d * K + Q
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d) * K + 4 * d * C * H + S +
        Real.sqrt (d.factorial * 160 ^ d) * J ∧
      ∀ μ, (m : ℝ) * ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤
        Real.sqrt (15 * 20 ^ d) * K +
          (2 * C * H + 4 * (d - 1 : ℕ) * C * (F + 34 * H)) + 2 * S +
          Real.sqrt (444 * (d + 2).factorial * 320 ^ d) * J + α * N := by
  let d := Fintype.card ι
  let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
  let s := Real.sqrt ((m : ℝ) ^ d)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < s := by dsimp only [s]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hS : d * (α / m) * (C * (H / m)) + V / (m : ℝ) ^ 2 +
      (α / (m : ℝ) ^ 2) * N + 2 * d * (α / m) * (N / m) +
      3 * d * (α / m) ^ 2 * N ≤
        (d * C * H + V + (1 + 5 * d) * α * N) / (m : ℝ) ^ 2 := by
    have hsq : α ^ 2 ≤ α := by nlinarith only [hα, hα1]
    have hprod := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ 3 * (d : ℝ) * N by positivity)
    have hsource := mul_le_mul_of_nonneg_right hα1
      (show 0 ≤ (d : ℝ) * C * H by positivity)
    apply (le_div_iff₀ (sq_pos_of_pos hmpos)).2
    field_simp
    nlinarith only [hprod, hsource]
  have hJ : 2 * d / (m : ℝ) ^ 2 * (K * s) +
      2 * d / m * (K / m * s + α / m * (K * s)) +
      (m : ℝ)⁻¹ * (Q / m * s) ≤ (6 * d * K + Q) / (m : ℝ) ^ 2 * s := by
    have heq : 2 * d / (m : ℝ) ^ 2 * (K * s) +
        2 * d / m * (K / m * s + α / m * (K * s)) +
        (m : ℝ)⁻¹ * (Q / m * s) =
          ((4 * d + 2 * d * α) * K + Q) / (m : ℝ) ^ 2 * s := by field_simp; ring
    rw [heq]
    gcongr
    nlinarith only [mul_nonneg (show 0 ≤ (2 : ℝ) * d by positivity)
      (sub_nonneg.2 hα1)]
  have hs₀ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r / (m : ℝ) ^ d) = Real.sqrt r / s := Real.sqrt_div hr _
  have hs₂ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r * (m : ℝ) ^ 4 / (m : ℝ) ^ d) = Real.sqrt r * (m : ℝ) ^ 2 / s := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hr,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have ht₀ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r / (m : ℝ) ^ (d + 2)) = Real.sqrt r / (s * m) := by
    rw [Real.sqrt_div hr, pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le]
  have ht₂ (r : ℝ) (hr : 0 ≤ r) :
      Real.sqrt (r * (m : ℝ) ^ 4 / (m : ℝ) ^ (d + 2)) =
        Real.sqrt r * (m : ℝ) ^ 2 / (s * m) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hr,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le]
  obtain ⟨h₀, h₁⟩ :=
    norm_and_norm_torusDiffMatrix_le_of_torusCutoff_conjTranspose_adjointColour_of_local_eq
      Ω hm hmn b τ hτ hb U g M W u Y x hu
      (show 0 ≤ α / m by positivity) (show 0 ≤ α / (m : ℝ) ^ 2 by positivity)
      (show 0 ≤ α / m by positivity) hN (show 0 ≤ N / m by positivity)
      (show 0 ≤ H / m by positivity) (show 0 ≤ F / (m : ℝ) ^ 2 by positivity)
      (show 0 ≤ V / (m : ℝ) ^ 2 by positivity) hU hdiv hv hDv hUg hY hcY hmass
  dsimp only at h₀ h₁ ⊢
  have hJ' : (2 * d / (m : ℝ) ^ 2) *
      Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ)), ‖euclideanField u z‖ ^ 2) +
      2 * d / m * (Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ)),
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ^ 2) + α / m * Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ)), ‖euclideanField u z‖ ^ 2)) +
      (m : ℝ)⁻¹ * (∑ μ, Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ)),
        ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ^ 2)) ≤
      (6 * d * K + Q) / (m : ℝ) ^ 2 * s := by
    refine le_trans ?_ hJ
    gcongr
  refine ⟨h₀.trans ?_, fun μ ↦ (mul_le_mul_of_nonneg_left (h₁ μ) hmpos.le).trans ?_⟩
  · calc
      _ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * (K * s) + 4 * d * m * (C * (H / m)) +
          (m : ℝ) ^ 2 * ((d * C * H + V + (1 + 5 * d) * α * N) / (m : ℝ) ^ 2) +
          Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) *
            ((6 * d * K + Q) / (m : ℝ) ^ 2 * s) := by gcongr
      _ = _ := by rw [hs₀ _ (by positivity), hs₂ _ (by positivity)]; field_simp; ring
  · have hcurl : C * (F / (m : ℝ) ^ 2 + 32 * (α / m) * (H / m)) ≤
        C * ((F + 32 * H) / (m : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hC
      have hprod := mul_le_mul_of_nonneg_right hα1 (show 0 ≤ 32 * H by positivity)
      apply (le_div_iff₀ (sq_pos_of_pos hmpos)).2
      field_simp
      nlinarith only [hprod]
    calc
      _ ≤ (m : ℝ) * (Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * (K * s) +
          (2 * (C * (H / m)) + 4 * (d - 1 : ℕ) * m *
            (C * ((F + 32 * H) / (m : ℝ) ^ 2) + 2 * (m : ℝ)⁻¹ * (C * (H / m)))) +
          2 * m * ((d * C * H + V + (1 + 5 * d) * α * N) / (m : ℝ) ^ 2) +
          Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
            (m : ℝ) ^ (d + 2)) * ((6 * d * K + Q) / (m : ℝ) ^ 2 * s) + α / m * N) := by
              gcongr
      _ = _ := by rw [ht₀ _ (by positivity), ht₂ _ (by positivity)]; field_simp; ring

/-- Scale cancellation in both physical mixed heat rows. The source value and holonomy
curl have weights one and two. The solution energies have weights zero and one; the
remaining perturbation is proportional to the common bound `N`. This is a local reduction
for (52.14), used by `exists_mixed_adjointColour_bounds_explicit_of_plaquette`. -/
theorem norm_and_mul_norm_torusDiffMatrix_le_of_scaled_adjointColour
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    (Ω : ℕ → Finset (ι → ZMod n)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (hu : multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u =
      (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)))
    (x : ι → ZMod n) {α N H F V K Q : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / m)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ α / (m : ℝ) ^ 2)
    (hv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField u z‖ ≤ N)
    (hDv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) → ∀ μ,
      ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (z, μ)‖ ≤ N / m)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ α / m)
    (hY : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) + 1 →
      ‖(Y (l.site, l.dir) : A)‖ ≤ H / m)
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤ F / (m : ℝ) ^ 2)
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ) →
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤ V / (m : ℝ) ^ 2)
    (hE₀ : Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField u z‖ ^ 2) ≤ K * Real.sqrt ((m : ℝ) ^ Fintype.card ι))
    (hE₁ : Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ^ 2) ≤ K / m * Real.sqrt ((m : ℝ) ^ Fintype.card ι))
    (hEₕ : ∑ μ, Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * (m : ℝ)),
        ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ^ 2) ≤
      Q / m * Real.sqrt ((m : ℝ) ^ Fintype.card ι)) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let d := Fintype.card ι
    let S := d * C * H + V + (1 + 5 * d) * α * N
    let J := 6 * d * K + Q
    ‖euclideanField u x‖ ≤ Real.sqrt (5 ^ d) * K + 4 * d * C * H + S +
        Real.sqrt (d.factorial * 160 ^ d) * J ∧
      ∀ μ, (m : ℝ) * ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤
        Real.sqrt (15 * 20 ^ d) * K +
          (2 * C * H + 4 * (d - 1 : ℕ) * C * (F + 34 * H)) + 2 * S +
          Real.sqrt (444 * (d + 2).factorial * 320 ^ d) * J + α * N := by
  exact norm_and_mul_norm_torusDiffMatrix_le_of_scaled_adjointColour_of_local_eq
    Ω hm hmn b τ hτ hb U g M W u Y x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)
    hα hα1 hN hK hH hF hV hU hdiv hv hDv hUg hY hcY hmass hE₀ hE₁ hEₕ

/-- The weighted adjoint patch estimate from an equation on its cutoff support.
This is a reduction step for rs17 O-7; the full source Dirichlet endpoint remains owed. -/
theorem norm_and_mul_norm_adjointColour_le_of_weighted_patch_of_local_eq
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist z y)
    (hϱ : 2 * (4 * Fintype.card ι + 5) * L ≤ ϱ)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (w : (ι → ZMod n) → ℝ)
    (hw : ∀ y z, |w y - w z| ≤ layerDist
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)
    (x : ι → ZMod n)
    (hu : ∀ z, torusCutoff (L ^ layer k Ω x) (3 * L ^ layer k Ω x) x z ≠ 0 →
      euclideanField (multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u) z =
      euclideanField ((torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ))) z) {t α N H K : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / layerScale L k Ω x)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ α / layerScale L k Ω x ^ 2)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ α / layerScale L k Ω x)
    (hY : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      ∀ μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z)))
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      torusDist x p.site ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      layerScale L k Ω p.site ^ 2 *
        ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
          H * Real.exp (-(t * w p.site)))
    (hbound : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      ‖euclideanField u z‖ ≤ N * Real.exp (-(t * w z)) ∧
      ∀ μ, layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ≤ N * Real.exp (-(t * w z)))
    (hmass : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      layerScale L k Ω z ^ 2 *
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤
          K * H * Real.exp (-(t * w z)))
    (hE₀ : Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x),
        ‖euclideanField u z‖ ^ 2) ≤
      K * H * Real.exp (-(t * w x)) * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι))
    (hE₁ : Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x),
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ^ 2) ≤ K * H * Real.exp (-(t * w x)) / layerScale L k Ω x *
            Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) :
    let d := Fintype.card ι
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let E := Real.exp (t * ((4 * d + 5) * L))
    let T := Real.sqrt (Real.exp 1 * 4 ^ d * (4 * d + 5 : ℝ) ^ d)
    let J := 6 * d * K + d * C * L * E * T
    let S := d * C * L * E + K * (L : ℝ) ^ 2 * E
    let c₀ := Real.sqrt (5 ^ d) * K + 4 * d * C * L * E + S +
      Real.sqrt (d.factorial * 160 ^ d) * J
    let c₁ := Real.sqrt (15 * 20 ^ d) * K +
      (2 * C * L * E + 4 * (d - 1 : ℕ) * C * ((L : ℝ) ^ 2 + 34 * L) * E) +
      2 * S + Real.sqrt (444 * (d + 2).factorial * 320 ^ d) * J
    Real.exp (t * w x) * ‖euclideanField u x‖ ≤
        c₀ * H + (1 + 5 * d) * L * E * α * N ∧
      ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (x, μ)‖ ≤ c₁ * H + (3 + 10 * d) * L * E * α * N := by
  classical
  let d := Fintype.card ι
  let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
  let r : ℝ := 4 * d + 5
  let E := Real.exp (t * (r * L))
  let e := Real.exp (-(t * w x))
  let T := Real.sqrt (Real.exp 1 * 4 ^ d * r ^ d)
  let m := L ^ layer k Ω x
  have hm : 0 < m := pow_pos hgeom.one_le _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hscale : (m : ℝ) = layerScale L k Ω x := by simp only [m, layerScale, Nat.cast_pow]
  have hmn : m ≤ n := Nat.le_of_dvd (NeZero.pos n)
    ((pow_dvd_pow L (layer_le k Ω x)).trans hgeom.pow_dvd)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hlocal (p : ℕ) (f : (ι → ZMod n) → ℝ) (hf0 : ∀ z, 0 ≤ f z)
      {B : ℝ} (hB : 0 ≤ B) {z : ι → ZMod n}
      (hz : torusDist x z ≤ r * (m : ℝ))
      (hf : layerScale L k Ω z ^ p * f z ≤ B * Real.exp (-(t * w z))) :
      (m : ℝ) ^ p * f z ≤ (L : ℝ) ^ p * B * E * e := by
    have hh := layerScale_pow_mul_norm_le_of_weighted hgeom hsep hr hϱ ht hB w hw p f
      (by rwa [← hscale]) (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 z)] using hf)
    simpa only [← hscale, Real.norm_eq_abs, abs_of_nonneg (hf0 z)] using hh
  have hnear {z : ι → ZMod n}
      (hz : torusDist x z ≤ (4 * d + 4) * (m : ℝ)) : torusDist x z ≤ r * (m : ℝ) := by
    dsimp only [r]
    linarith only [hz, hmpos]
  have hv (z) (hz : torusDist x z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField u z‖ ≤ L * N * E * e := by
    have h := hlocal 0 (fun z ↦ ‖euclideanField u z‖) (fun _ ↦ norm_nonneg _)
      hN (hnear hz) (by
        simpa only [pow_zero, one_mul] using
          (hbound z (by simpa only [← hscale] using hnear hz)).1)
    simp only [pow_zero, one_mul] at h
    exact h.trans (by
      have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
      nlinarith only [mul_le_mul_of_nonneg_right hL1
        (show 0 ≤ N * E * e by positivity)])
  have hDv (z) (hz : torusDist x z ≤ (4 * d + 4) * (m : ℝ)) (μ) :
      ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (z, μ)‖ ≤ (L * N * E * e) / m := by
    apply (le_div_iff₀ hmpos).2
    have h := hlocal 1
      (fun z ↦ ‖euclideanField
        (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u) (z, μ)‖)
      (fun _ ↦ norm_nonneg _) hN (hnear hz) (by
        simpa only [pow_one] using
          (hbound z (by simpa only [← hscale] using hnear hz)).2 μ)
    simpa only [pow_one, mul_comm, mul_left_comm, mul_assoc] using h
  have hval (z) (μ) (hz : torusDist x z ≤ r * (m : ℝ)) :
      ‖(Y (z, μ) : A)‖ ≤ (L * H * E * e) / m := by
    apply (le_div_iff₀ hmpos).2
    have h := hlocal 1 (fun z ↦ ‖(Y (z, μ) : A)‖) (fun _ ↦ norm_nonneg _) hH hz
      (by simpa only [pow_one] using hY z (by simpa only [← hscale] using hz) μ)
    simpa only [pow_one, mul_comm, mul_left_comm, mul_assoc] using h
  have hcurl (p : LatticePlaquette (ι → ZMod n) ι)
      (hp : torusDist x p.site ≤ (4 * d + 4) * (m : ℝ)) :
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
        ((L : ℝ) ^ 2 * H * E * e) / (m : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hmpos)).2
    have h := hlocal 2 (fun z ↦ ‖covariantCurlC (Pi.single · 1) U
      (fun l ↦ (Y (l.site, l.dir) : A)) ⟨z, p.dir1, p.dir2, p.dir1_lt_dir2⟩‖)
      (fun _ ↦ norm_nonneg _) hH (hnear hp) (hcY p (by simpa only [← hscale] using hnear hp))
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  let vMass : (ι → ZMod n) → ℝ := fun z ↦
    ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
      diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖
  have hvMass : ∀ z, torusDist x z ≤ r * (m : ℝ) → layerScale L k Ω z ^ 2 * vMass z ≤
      K * H * Real.exp (-(t * w z)) := fun z hz ↦ hmass z (by simpa only [← hscale] using hz)
  have hvMass0 : ∀ z, 0 ≤ vMass z := fun _ ↦ norm_nonneg _
  have hmass' (z) (hz : torusDist x z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤
        (K * (L : ℝ) ^ 2 * H * E * e) / (m : ℝ) ^ 2 := by
    change vMass z ≤ _
    apply (le_div_iff₀ (sq_pos_of_pos hmpos)).2
    have h := hlocal 2 vMass hvMass0 (mul_nonneg hK hH) (hnear hz) (hvMass z (hnear hz))
    calc
      vMass z * (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * vMass z := mul_comm _ _
      _ ≤ (L : ℝ) ^ 2 * (K * H) * E * e := h
      _ = K * (L : ℝ) ^ 2 * H * E * e := by ring
  let P := univ.filter (fun z : ι → ZMod n ↦ torusDist x z ≤ (4 * d + 4) * (m : ℝ))
  have hcard : (#P : ℝ) ≤ (Real.exp 1 * 4 ^ d * r ^ d) * (m : ℝ) ^ d := by
    have hh := card_filter_torusDist_le_pow x
      (show 1 ≤ (4 * d + 4 : ℝ) * m by
        have hd : (0 : ℝ) ≤ d := by positivity
        nlinarith only [hd, hm1])
    change (#P : ℝ) ≤ _ at hh
    refine hh.trans ?_
    calc
      _ ≤ Real.exp 1 * 4 ^ d * (r * (m : ℝ)) ^ d := by
        change Real.exp 1 * 4 ^ d * ((4 * d + 4) * (m : ℝ)) ^ d ≤ _
        gcongr
        dsimp only [r]
        linarith
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨f, hfnorm, -, hfrepr⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b hb
  have hcoords (z) (μ) :
      ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ≤ C * ‖(Y (z, μ) : A)‖ := by
    change ‖WithLp.toLp 2 (fun i ↦ (b.repr (Y (z, μ)) i : ℂ))‖ ≤ _
    rw [← hfrepr]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hfnorm (norm_nonneg _))
  have hsourceE : ∑ μ, Real.sqrt (∑ z ∈ P,
      ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ^ 2) ≤
        (d * C * L * H * E * T * e) / m * Real.sqrt ((m : ℝ) ^ d) := by
    have hsingle (μ) : Real.sqrt (∑ z ∈ P,
        ‖euclideanField (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)) (z, μ)‖ ^ 2) ≤
          (C * L * H * E * e / m) * (T * Real.sqrt ((m : ℝ) ^ d)) := by
      calc
        _ ≤ Real.sqrt (∑ _ ∈ P, (C * L * H * E * e / m) ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine sum_le_sum fun z hz ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact (hcoords z μ).trans (by
            have hh := hval z μ (hnear (mem_filter.1 hz).2)
            calc
              _ ≤ C * (L * H * E * e / m) := mul_le_mul_of_nonneg_left hh hC
              _ = _ := by ring)
        _ ≤ Real.sqrt (((Real.exp 1 * 4 ^ d * r ^ d) * (m : ℝ) ^ d) *
            (C * L * H * E * e / m) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
        _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity)]
          dsimp only [T]
          ring
    have hh := sum_le_sum fun μ (_ : μ ∈ univ) ↦ hsingle μ
    rw [sum_const, card_univ, nsmul_eq_mul] at hh
    exact hh.trans_eq (by ring)
  obtain ⟨h₀, h₁⟩ := norm_and_mul_norm_torusDiffMatrix_le_of_scaled_adjointColour_of_local_eq
    Ω hm hmn b τ hτ hb U g M W u Y x hu hα hα1
    (show 0 ≤ L * N * E * e by positivity)
    (show 0 ≤ K * H * e by positivity)
    (show 0 ≤ L * H * E * e by positivity)
    (show 0 ≤ (L : ℝ) ^ 2 * H * E * e by positivity)
    (show 0 ≤ K * (L : ℝ) ^ 2 * H * E * e by positivity)
    (fun z hz μ ↦ by simpa only [hscale] using hU z (by rwa [hscale] at hz) μ)
    (fun z hz ↦ by simpa only [hscale] using hdiv z (by rwa [hscale] at hz))
    hv hDv (fun l hl ↦ by
      rw [hscale]
      exact hUg l (by
        rw [← hscale]
        nlinarith only [hl, hm1]))
    (fun l hl ↦ hval l.site l.dir (by
      dsimp only [r]
      nlinarith only [hl, hm1])) hcurl hmass'
    (by simpa only [hscale] using hE₀)
    (by simpa only [hscale] using hE₁) hsourceE
  dsimp only at h₀ h₁ ⊢
  have he : Real.exp (t * w x) * e = 1 := by
    dsimp only [e]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · have hh := mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (t * w x)).le
    refine hh.trans_eq ?_
    have hfactor : Real.sqrt (5 ^ d) * (K * H * e) +
        4 * d * C * (L * H * E * e) +
        (d * C * (L * H * E * e) + K * (L : ℝ) ^ 2 * H * E * e +
          (1 + 5 * d) * α * (L * N * E * e)) +
        Real.sqrt (d.factorial * 160 ^ d) *
          (6 * d * (K * H * e) + d * C * L * H * E * T * e) =
        ((Real.sqrt (5 ^ d) * K + 4 * d * C * L * E +
            (d * C * L * E + K * (L : ℝ) ^ 2 * E) +
            Real.sqrt (d.factorial * 160 ^ d) * (6 * d * K + d * C * L * E * T)) * H +
          (1 + 5 * d) * L * E * α * N) * e := by ring
    change Real.exp (t * w x) * _ = _
    rw [hfactor, mul_left_comm, mul_assoc, he, mul_one]
  · intro μ
    have hh := mul_le_mul_of_nonneg_left (h₁ μ) (Real.exp_pos (t * w x)).le
    rw [hscale, ← mul_assoc] at hh
    refine hh.trans_eq ?_
    have hfactor : Real.sqrt (15 * 20 ^ d) * (K * H * e) +
        (2 * C * (L * H * E * e) + 4 * (d - 1 : ℕ) * C *
          ((L : ℝ) ^ 2 * H * E * e + 34 * (L * H * E * e))) +
        2 * (d * C * (L * H * E * e) + K * (L : ℝ) ^ 2 * H * E * e +
          (1 + 5 * d) * α * (L * N * E * e)) +
        Real.sqrt (444 * (d + 2).factorial * 320 ^ d) *
          (6 * d * (K * H * e) + d * C * L * H * E * T * e) + α * (L * N * E * e) =
        ((Real.sqrt (15 * 20 ^ d) * K +
            (2 * C * L * E + 4 * (d - 1 : ℕ) * C * ((L : ℝ) ^ 2 + 34 * L) * E) +
            2 * (d * C * L * E + K * (L : ℝ) ^ 2 * E) +
            Real.sqrt (444 * (d + 2).factorial * 320 ^ d) *
              (6 * d * K + d * C * L * E * T)) * H +
          (3 + 10 * d) * L * E * α * N) * e := by ring
    rw [hfactor, mul_left_comm, mul_assoc, he, mul_one]

/-- The weighted physical mixed step on one patch. The two solution bounds share `N`,
which is invariant under the point-dependent local gauges. Source values, the full
holonomy curl, the two patch energies and the cell mass supply the nonperturbative terms.
The uniform theorem below constructs these inputs and absorbs the common solution bound;
`exists_mixed_adjointColour_bounds_explicit_of_plaquette` supplies the printed bound. -/
theorem norm_and_mul_norm_adjointColour_le_of_weighted_patch
    {ι κ A : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [CStarAlgebra A] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist z y)
    (hϱ : 2 * (4 * Fintype.card ι + 5) * L ≤ ϱ)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (g : (ι → ZMod n) → unitary A)
    (M : (ι → ZMod n) → (ι → ZMod n) →
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (W : (ι → ZMod n) → ℝ) (u : (ι → ZMod n) × κ → ℂ)
    (Y : ((ι → ZMod n) × ι) → selfAdjoint A)
    (hu : multiscaleOperatorW (selfAdjoint.adjointColour b τ hτ hb ∘ U)
        (cellKernelMatrix L k Ω M) W *ᵥ u =
      (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U))ᴴ *ᵥ
        (fun p ↦ (b.repr (Y p.1) p.2 : ℂ)))
    (w : (ι → ZMod n) → ℝ)
    (hw : ∀ y z, |w y - w z| ≤ layerDist
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)
    (x : ι → ZMod n) {t α N H K : ℝ}
    (ht : 0 ≤ t) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hN : 0 ≤ N) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hU : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x → ∀ μ,
      ‖(gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U) ⟨z, μ⟩ :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ α / layerScale L k Ω x)
    (hdiv : ∀ z, torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x →
      ‖linkDivergence (gaugeLink (selfAdjoint.adjointColour b τ hτ hb ∘ g)
        (selfAdjoint.adjointColour b τ hτ hb ∘ U)) z‖ ≤ α / layerScale L k Ω x ^ 2)
    (hUg : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x l.site ≤ (4 * Fintype.card ι + 5) * layerScale L k Ω x →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
        unitary A) : A) - 1‖ ≤ α / layerScale L k Ω x)
    (hY : ∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z)))
    (hcY : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      layerScale L k Ω p.site ^ 2 *
        ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
          H * Real.exp (-(t * w p.site)))
    (hbound : ∀ z, ‖euclideanField u z‖ ≤ N * Real.exp (-(t * w z)) ∧
      ∀ μ, layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ≤ N * Real.exp (-(t * w z)))
    (hmass : ∀ z, layerScale L k Ω z ^ 2 *
      ‖euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun p ↦ (W p.1 : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ u) z‖ ≤
          K * H * Real.exp (-(t * w z)))
    (hE₀ : Real.sqrt (∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x),
        ‖euclideanField u z‖ ^ 2) ≤
      K * H * Real.exp (-(t * w x)) * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι))
    (hE₁ : Real.sqrt (∑ μ, ∑ z ∈ univ.filter
        (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω x),
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (z, μ)‖ ^ 2) ≤ K * H * Real.exp (-(t * w x)) / layerScale L k Ω x *
            Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) :
    let d := Fintype.card ι
    let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
    let E := Real.exp (t * ((4 * d + 5) * L))
    let T := Real.sqrt (Real.exp 1 * 4 ^ d * (4 * d + 5 : ℝ) ^ d)
    let J := 6 * d * K + d * C * L * E * T
    let S := d * C * L * E + K * (L : ℝ) ^ 2 * E
    let c₀ := Real.sqrt (5 ^ d) * K + 4 * d * C * L * E + S +
      Real.sqrt (d.factorial * 160 ^ d) * J
    let c₁ := Real.sqrt (15 * 20 ^ d) * K +
      (2 * C * L * E + 4 * (d - 1 : ℕ) * C * ((L : ℝ) ^ 2 + 34 * L) * E) +
      2 * S + Real.sqrt (444 * (d + 2).factorial * 320 ^ d) * J
    Real.exp (t * w x) * ‖euclideanField u x‖ ≤
        c₀ * H + (1 + 5 * d) * L * E * α * N ∧
      ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
          (x, μ)‖ ≤ c₁ * H + (3 + 10 * d) * L * E * α * N := by
  exact norm_and_mul_norm_adjointColour_le_of_weighted_patch_of_local_eq
    hgeom hsep hϱ b τ hτ hb U g M W u Y w hw x
    (fun z _ ↦ congrArg (fun v ↦ euclideanField v z) hu)
    ht hα hα1 hN hH hK hU hdiv hUg (fun z _ μ ↦ hY z μ)
    (fun p _ ↦ hcY p) (fun z _ ↦ hbound z) (fun z _ ↦ hmass z) hE₀ hE₁

/-- The squared heat coefficients fit the explicit constant of rs17 (30.2).
The factorial gain uses all the factors between `(d+2)!` and `(2d+4)!`. -/
theorem mixed_heat_const_sq_le (d : ℕ) (hd : 1 ≤ d) :
    444 * (d + 2).factorial * 320 ^ d ≤
      2 ^ (2 * (d + 2 + 6)) * ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * d ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial)) := by
  have hf : (d + 2).factorial * 4 ^ d ≤ (2 * (d + 2)).factorial := by
    calc
      _ ≤ (d + 2).factorial * (d + 3) ^ (d + 2) := by
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : 4 ≤ d + 3) d).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ _ := by simpa [two_mul] using
        (Nat.factorial_mul_pow_le_factorial (m := d + 2) (n := d + 2))
  have hp : 1 ≤ d ^ (2 * (d + 2) + 2) := Nat.one_le_pow _ _ hd
  calc
    _ ≤ 2 ^ 28 * (768 : ℕ) ^ d * (d + 2).factorial := by
      rw [mul_right_comm 444]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_left (by norm_num : 320 ≤ 768) _))
    _ = 2 ^ (2 * (d + 2 + 6)) * (3 ^ d *
        (2 ^ (4 * (d + 2) + 4) * ((d + 2).factorial * 4 ^ d))) := by
      have he : 2 ^ (2 * (d + 2 + 6)) * 2 ^ (4 * (d + 2) + 4) =
          2 ^ 28 * (64 : ℕ) ^ d := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      calc
        _ = 2 ^ 28 * (64 ^ d * 3 ^ d * 4 ^ d) * (d + 2).factorial := by
          rw [← mul_pow, ← mul_pow]
          norm_num
        _ = (2 ^ 28 * 64 ^ d) * (3 ^ d * 4 ^ d * (d + 2).factorial) := by ring
        _ = _ := by rw [← he]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (by omega : 3 ^ d ≤ 1 + 4 * 3 ^ d)
      ((Nat.mul_le_mul_left _ hf).trans (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ (by omega)))))

/-- The largest annular heat coefficient is bounded by the literal `H_d` of (30.2). -/
theorem sqrt_mixed_heat_const_le (d : ℕ) (hd : 1 ≤ d) :
    Real.sqrt (444 * (d + 2).factorial * (320 : ℝ) ^ d) ≤
      2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d := by
  have hn : (444 * (d + 2).factorial * (320 : ℝ) ^ d) ≤
      2 ^ (2 * (d + 2 + 6)) * ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial)) := by exact_mod_cast mixed_heat_const_sq_le d hd
  have he : 1 ≤ Real.exp (2 : ℝ) := Real.one_le_exp (by norm_num)
  have hh := Real.sqrt_le_sqrt (hn.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) he)
      (by positivity)) (by positivity)))
  have heq : 2 ^ (2 * (d + 2 + 6)) = ((2 : ℝ) ^ (d + 2 + 6)) ^ 2 := by
    rw [mul_comm 2, pow_mul]
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hh
  exact hh.trans (le_add_of_nonneg_right (by positivity))

/-- All four heat coefficients in the local mixed rows fit the same printed `H_d`.
No dimension factor is transferred to the patch-energy constant. -/
theorem mixed_heat_consts_le (d : ℕ) (hd : 1 ≤ d) :
    let H := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
      (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
        (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
    Real.sqrt ((5 : ℝ) ^ d) ≤ H ∧ Real.sqrt (15 * (20 : ℝ) ^ d) ≤ H ∧
      Real.sqrt (d.factorial * (160 : ℝ) ^ d) ≤ H ∧
        Real.sqrt (444 * (d + 2).factorial * (320 : ℝ) ^ d) ≤ H := by
  have hf : (1 : ℝ) ≤ (d + 2).factorial := by exact_mod_cast Nat.factorial_pos (d + 2)
  have hf' : (d.factorial : ℝ) ≤ (d + 2).factorial := by
    exact_mod_cast Nat.factorial_le (by omega : d ≤ d + 2)
  have hh := sqrt_mixed_heat_const_le d hd
  refine ⟨(Real.sqrt_le_sqrt ?_).trans hh, (Real.sqrt_le_sqrt ?_).trans hh,
    (Real.sqrt_le_sqrt ?_).trans hh, hh⟩
  · calc
      _ = 1 * 1 * (5 : ℝ) ^ d := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · calc
      _ = 15 * 1 * (20 : ℝ) ^ d := by ring
      _ ≤ _ := by gcongr <;> norm_num
  · apply mul_le_mul _ (by gcongr; norm_num) (by positivity) (by positivity)
    exact hf'.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- The explicit local coefficients fit the printed `C₀` of rs17 (52.13).
`K` controls both the patch energies and the fixed coordinate/counting factors `C`, `C T`.
The proof bounds the sum by `168 (d+1)² (L+1)² (1+Q) (1+K) E` first. -/
theorem mixed_local_constants_le (d : ℕ) {L a E C T K Q H₀ H₁ H₂ H₃ : ℝ}
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hE : 1 ≤ E) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hCK : C ≤ K) (hCTK : C * T ≤ K)
    (h₀ : H₀ ≤ Q) (h₁ : H₁ ≤ Q) (h₂ : H₂ ≤ Q) (h₃ : H₃ ≤ Q) :
    let J := 6 * d * K + d * C * L * E * T
    let S := d * C * L * E + K * L ^ 2 * E
    (H₀ * K + 4 * d * C * L * E + S + H₂ * J) +
      (H₁ * K + (2 * C * L * E + 4 * (d - 1 : ℕ) * C * (L ^ 2 + 34 * L) * E) +
        2 * S + H₃ * J) ≤
      2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1) ^ (d + 4) * (1 + a) *
        (1 + Q) * (1 + K) * E := by
  dsimp only
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd' : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hD : (1 : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith only [hd]
  have hdD : (d : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith only [hd]
  have hLL : L ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  have hLsq : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  have hL1 : 1 ≤ (L + 1) ^ 2 := by nlinarith only [hL]
  let B := (d + 1 : ℝ) ^ 2 * (L + 1) ^ 2 * (1 + Q) * (1 + K) * E
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hqk : Q * K ≤ B := by
    calc
      _ = 1 * 1 * Q * K * 1 := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hK]
  have hdcl : (d : ℝ) * C * L * E ≤ B := by
    calc
      _ = (d : ℝ) * L * 1 * C * E := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hCK]
  have hcl : C * L * E ≤ B := by
    calc
      _ = 1 * L * 1 * C * E := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hCK]
  have hkl : K * L ^ 2 * E ≤ B := by
    calc
      _ = 1 * L ^ 2 * 1 * K * E := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hK]
  have hbig : ((d - 1 : ℕ) : ℝ) * C * (L ^ 2 + 34 * L) * E ≤ 35 * B := by
    calc
      _ ≤ (d : ℝ) * C * (35 * (L + 1) ^ 2) * E := by
        gcongr
        nlinarith only [hL]
      _ = 35 * ((d : ℝ) * (L + 1) ^ 2 * 1 * C * E) := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hCK]
  have hqdk : Q * (d : ℝ) * K ≤ B := by
    calc
      _ = (d : ℝ) * 1 * Q * K * 1 := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hK]
  have hqdct : Q * (d : ℝ) * C * L * E * T ≤ B := by
    calc
      _ = (d : ℝ) * L * Q * (C * T) * E := by ring
      _ ≤ _ := by dsimp only [B]; gcongr <;> linarith only [hQ, hCTK]
  have hJ : 0 ≤ 6 * (d : ℝ) * K + d * C * L * E * T := by positivity
  have hsum :
      (H₀ * K + 4 * d * C * L * E + (d * C * L * E + K * L ^ 2 * E) +
        H₂ * (6 * d * K + d * C * L * E * T)) +
      (H₁ * K + (2 * C * L * E + 4 * (d - 1 : ℕ) * C * (L ^ 2 + 34 * L) * E) +
        2 * (d * C * L * E + K * L ^ 2 * E) +
        H₃ * (6 * d * K + d * C * L * E * T)) ≤ 168 * B := by
    have h₂' := mul_le_mul_of_nonneg_right h₂ hJ
    have h₃' := mul_le_mul_of_nonneg_right h₃ hJ
    have h₀' := mul_le_mul_of_nonneg_right h₀ hK
    have h₁' := mul_le_mul_of_nonneg_right h₁ hK
    nlinarith only [h₂', h₃', h₀', h₁', hqk, hdcl, hcl, hkl, hbig, hqdk, hqdct]
  refine hsum.trans ?_
  have hp : (L + 1) ^ 2 ≤ (L + 1) ^ (d + 4) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ ≤ 2 ^ 20 * B := mul_le_mul_of_nonneg_right (by norm_num) hB
    _ = 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1) ^ 2 * 1 *
        (1 + Q) * (1 + K) * E := by dsimp only [B]; ring
    _ ≤ _ := by gcongr; linarith only [ha]

/-- Uniform mixed bounds for the physical contour kernel on volumes large enough for the
local gauges. All constants precede volume, depth, domains and source. This is the
large-volume input to `exists_mixed_adjointColour_bounds_explicit_of_plaquette`.
The returned patch constant is `CE C + C + C T`: `CE` is the proved energy/mass constant,
`C` is the trace-coordinate norm bound and `T = √(e 4^d (4d+5)^d)` counts the source patch.
Each summand has that provenance; no endpoint constant is inserted into `K₂`.
The literal `H_d` is (30.2), and `E₀ = exp(t (4d+5) L)` is retained in `C₀`.
The plaquette threshold is chosen using the uniform upper bound `E₀ ≤ e`. -/
theorem
    exists_mixed_adjointColour_bounds_explicit_of_plaquette_of_le
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ ϱ ε₁ : ℝ, ∃ N₀ : ℕ, 0 < t₀ ∧ 0 ≤ K₂ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → N₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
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
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H := by
  classical
  let d := Fintype.card ι
  let r : ℝ := 4 * d + 5
  let C := ∑ i, ‖τ‖ * ‖(b i : A)‖
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  have hr : 0 < r := by dsimp only [r]; positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨tE, CE, ϱE, εE, htE, hCE, hεE, henergy⟩ :=
    exists_mixed_adjointColour_patch_bounds_of_plaquette ι κ b τ hτ hb hL ha
      (4 * d + 4) (by positivity)
  obtain ⟨εG, hεG, CG, hCG, DG, hDG, ϱG, νG, hgauge⟩ :=
    exists_local_adjoint_gauge_of_norm_plaquette_le (ι := ι) A b τ hτ hb
      (by omega : 1 ≤ L) r
  obtain ⟨γ, εQ, ϱQ, hγ, hεQ, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_adjointColour_of_plaquette ι κ b τ hτ hb hL ha
  let K₂ := CE * C
  let E := Real.exp 1
  let T := Real.sqrt (Real.exp 1 * 4 ^ d * r ^ d)
  let Kout := K₂ + C + C * T
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  let C₁ := 2 ^ 16 * (d + 1 : ℝ) * (L + 1 : ℝ) ^ 2 * E
  let G := CG + DG + 1
  let α := min 1 (1 / (2 * (C₁ + 1)))
  have hK₂ : 0 ≤ K₂ := mul_nonneg hCE hC
  have hKout : 0 ≤ Kout := by dsimp only [Kout, K₂, C, T]; positivity
  have hCT : 0 ≤ C * T := mul_nonneg hC (by dsimp only [T]; positivity)
  have hCK : C ≤ Kout := by dsimp only [Kout]; linarith only [hK₂, hCT]
  have hCTK : C * T ≤ Kout := by dsimp only [Kout]; linarith only [hK₂, hC]
  have hKK : K₂ ≤ Kout := by dsimp only [Kout]; linarith only [hC, hCT]
  obtain ⟨hh₀, hh₁, hh₂, hh₃⟩ := mixed_heat_consts_le d Fintype.card_pos
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁, E]; positivity
  have hG : 0 < G := by dsimp only [G]; linarith only [hCG, hDG]
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαC : C₁ * α ≤ 1 / 2 := by
    have hh : α * (2 * (C₁ + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2 * (C₁ + 1))).1 (min_le_right 1 _)
    dsimp only [α]
    nlinarith only [hh, hα.le]
  refine ⟨min tE (1 / (r * L)), Kout, max (max ϱE ϱQ) (max ϱG (2 * r * L)),
    min (min εE εQ) (min εG (α / G)), νG, by positivity, hKout, by positivity,
    fun N K _ k Ω hgeom hkK hN hsep o ho ho' F hF U ε hε hε₁ hU t ht ht₀ w hw
      Y H hH hY hcY x ↦ ?_⟩
  let Et := Real.exp (t * (r * L))
  let J := 6 * d * K₂ + d * C * L * Et * T
  let S := d * C * L * Et + K₂ * (L : ℝ) ^ 2 * Et
  let c₀ := Real.sqrt (5 ^ d) * K₂ + 4 * d * C * L * Et + S +
    Real.sqrt (d.factorial * 160 ^ d) * J
  let c₁ := Real.sqrt (15 * 20 ^ d) * K₂ +
    (2 * C * L * Et + 4 * (d - 1 : ℕ) * C * ((L : ℝ) ^ 2 + 34 * L) * Et) +
    2 * S + Real.sqrt (444 * (d + 2).factorial * 320 ^ d) * J
  let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + Kout) * Et
  have hcompare : c₀ + c₁ ≤ C₀ := by
    calc
      _ ≤ (Real.sqrt (5 ^ d) * Kout + 4 * d * C * L * Et +
          (d * C * L * Et + Kout * (L : ℝ) ^ 2 * Et) +
          Real.sqrt (d.factorial * 160 ^ d) *
            (6 * d * Kout + d * C * L * Et * T)) +
        (Real.sqrt (15 * 20 ^ d) * Kout +
          (2 * C * L * Et + 4 * (d - 1 : ℕ) * C * ((L : ℝ) ^ 2 + 34 * L) * Et) +
          2 * (d * C * L * Et + Kout * (L : ℝ) ^ 2 * Et) +
          Real.sqrt (444 * (d + 2).factorial * 320 ^ d) *
            (6 * d * Kout + d * C * L * Et * T)) := by
        dsimp only [c₀, c₁, J, S]
        gcongr
      _ ≤ _ := mixed_local_constants_le d (Q := H_d) (by exact_mod_cast (by omega : 1 ≤ L))
        ha.le (Real.one_le_exp (mul_nonneg ht (mul_nonneg hr.le hL0.le))) hC
        (by dsimp only [T]; positivity) hKout (by dsimp only [H_d]; positivity)
        hCK hCTK hh₀ hh₁ hh₂ hh₃
  let M := fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ
  let Q := cellKernelMatrix L k Ω M
  let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (b.repr (Y p.1) p.2 : ℂ)
  let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
    ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
  have hsep' {s : ℝ} (hs : s ≤ max (max ϱE ϱQ) (max ϱG (2 * r * L))) :=
    fun j hj hjk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
        (hsep j hj hjk z hz y hy)
  have hεE' := hε₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεQ' := hε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεG' := hε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : G * ε ≤ α := by
    have hh := hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_comm G ε).trans_le ((le_div_iff₀ hG).1 hh)
  have hCG' : CG * ε ≤ α :=
    (mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith only [hDG]) hε).trans hsmall
  have hDG' : DG * ε ≤ α :=
    (mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith only [hCG]) hε).trans hsmall
  have hQ := hcell N K k Ω hgeom hkK
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε hεQ' hU
  have hB := hQ.isUnit_multiscaleOperator hgeom ha.le hγ
  have hsol : multiscaleOperatorW (ρ ∘ U) Q (cellWeight L k Ω a) *ᵥ u =
      (torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h := by
    change multiscaleOperator L k Ω (ρ ∘ U) Q a *ᵥ u = _
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), one_mulVec]
  obtain ⟨f, hfnorm, -, hfrepr⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b hb
  have hcoords (z) (μ) : ‖euclideanField h (z, μ)‖ ≤ C * ‖(Y (z, μ) : A)‖ := by
    change ‖WithLp.toLp 2 (fun i ↦ (b.repr (Y (z, μ)) i : ℂ))‖ ≤ _
    rw [← hfrepr]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hfnorm (norm_nonneg _))
  have hsource (z) (μ) : layerScale L k Ω z * ‖euclideanField h (z, μ)‖ ≤
      (C * H) * Real.exp (-(t * w z)) := by
    calc
      _ ≤ layerScale L k Ω z * (C * ‖(Y (z, μ) : A)‖) :=
        mul_le_mul_of_nonneg_left (hcoords z μ) (layerScale_pos hgeom.one_le z).le
      _ = C * (layerScale L k Ω z * ‖(Y (z, μ) : A)‖) := by ring
      _ ≤ C * (H * Real.exp (-(t * w z))) := mul_le_mul_of_nonneg_left (hY z μ) hC
      _ = _ := by ring
  have hw' (y z) : w y ≤ layerDist
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z :=
    (sub_le_iff_le_add.1 ((le_abs_self _).trans (hw y z)))
  have henergy' := henergy N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε hεE' hU
    t ht (ht₀.trans (min_le_left _ _)) w hw' h (C * H) (mul_nonneg hC hH) hsource
  have hmass (z) : layerScale L k Ω z ^ 2 *
      ‖euclideanField ((Qᴴ * diagonal (fun p ↦ (cellWeight L k Ω a p.1 : ℂ)) * Q) *ᵥ u) z‖ ≤
        K₂ * H * Real.exp (-(t * w z)) := by
    have hv := (henergy' z).2.2
    change _ ≤ CE * (C * H) / layerScale L k Ω z ^ 2 * Real.exp (-(t * w z)) at hv
    have hm := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
    have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg (layerScale L k Ω z))
    refine hh.trans_eq ?_
    dsimp only [K₂]
    field_simp
  have hsums {Z : Type _} [Fintype Z] [DecidableEq Z] (v : Z × κ → ℂ) (P : Finset Z) :
      (∑ z ∈ P, ‖euclideanField v z‖ ^ 2) =
        ∑ p ∈ univ.filter (fun p : Z × κ ↦ p.1 ∈ P), ‖v p‖ ^ 2 := by
    have hh := sum_mul_norm_sq_eq_sum_euclideanField (fun z ↦ if z ∈ P then 1 else 0) v
    simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter] using hh.symm
  have hE (z) :
      Real.sqrt (∑ y ∈ univ.filter (fun y ↦
          torusDist z y ≤ (4 * d + 4) * layerScale L k Ω z), ‖euclideanField u y‖ ^ 2) ≤
        K₂ * H * Real.exp (-(t * w z)) * Real.sqrt (layerScale L k Ω z ^ d) ∧
      Real.sqrt (∑ μ, ∑ y ∈ univ.filter (fun y ↦
          torusDist z y ≤ (4 * d + 4) * layerScale L k Ω z),
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (y, μ)‖ ^ 2) ≤
        K₂ * H * Real.exp (-(t * w z)) / layerScale L k Ω z *
          Real.sqrt (layerScale L k Ω z ^ d) := by
    obtain ⟨he₀, he₁, -⟩ := henergy' z
    let P := univ.filter (fun y ↦ torusDist z y ≤ (4 * d + 4) * layerScale L k Ω z)
    have hsum₁ : (∑ μ, ∑ y ∈ P,
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (y, μ)‖ ^ 2) =
        ∑ p ∈ univ.filter (fun p : (((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ p.1.1 ∈ P),
          ‖(torusDiffMatrix (ρ ∘ U) *ᵥ u) p‖ ^ 2 := by
      have hh := hsums (torusDiffMatrix (ρ ∘ U) *ᵥ u)
        (univ.filter (fun p : (ι → ZMod (towerSize L N K)) × ι ↦ p.1 ∈ P))
      simp only [mem_filter, mem_univ, true_and] at hh
      rw [← hh]
      conv_rhs => rw [sum_filter, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun μ _ ↦ ?_
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter]
    constructor
    · rw [hsums u P]
      exact he₀.trans_eq (by dsimp only [K₂]; ring)
    · rw [hsum₁]
      have hm := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hm).2
      calc
        _ = layerScale L k Ω z * Real.sqrt (∑ p ∈ univ.filter
            (fun p : (((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ p.1.1 ∈ P),
            ‖(torusDiffMatrix (ρ ∘ U) *ᵥ u) p‖ ^ 2) := mul_comm _ _
        _ ≤ _ := he₁
        _ = _ := by dsimp only [K₂]; ring
  let v := fun p : (ι → ZMod (towerSize L N K)) × Option ι ↦ Real.exp (t * w p.1) *
    p.2.elim (‖euclideanField u p.1‖) (fun μ ↦ layerScale L k Ω p.1 *
      ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (p.1, μ)‖)
  obtain ⟨p, -, hmax⟩ := exists_max_image univ v univ_nonempty
  let B := v p
  have hB0 : 0 ≤ B := by
    dsimp only [B, v]
    cases p.2 with
    | none => exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    | some μ =>
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (layerScale_pos hgeom.one_le p.1).le (norm_nonneg _))
  have hback (z) {v₀ : ℝ} (hv : Real.exp (t * w z) * v₀ ≤ B) :
      v₀ ≤ B * Real.exp (-(t * w z)) := by
    have he : Real.exp (-(t * w z)) * Real.exp (t * w z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      v₀ = Real.exp (-(t * w z)) * (Real.exp (t * w z) * v₀) := by rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (-(t * w z)) * B :=
        mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have hbound (z) : ‖euclideanField u z‖ ≤ B * Real.exp (-(t * w z)) ∧
      ∀ μ, layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (z, μ)‖ ≤
          B * Real.exp (-(t * w z)) := by
    refine ⟨hback z (hmax (z, none) (mem_univ _)), fun μ ↦ ?_⟩
    exact hback z (hmax (z, some μ) (mem_univ _))
  have hn : νG * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < L) hkK) hN
  have hEt : Real.exp (t * (r * L)) ≤ E := by
    apply Real.exp_le_exp.2
    exact (le_div_iff₀ (mul_pos hr hL0)).1 (ht₀.trans (min_le_right _ _))
  have hstep (z) : Real.exp (t * w z) * ‖euclideanField u z‖ ≤
        C₀ * H + C₁ * α * B ∧
      ∀ μ, Real.exp (t * w z) * layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (z, μ)‖ ≤
          C₀ * H + C₁ * α * B := by
    obtain ⟨g, hg, -, hρg, hdivg⟩ := hgauge (towerSize L N K) k Ω hgeom.nested
      (hsep' ((le_max_left _ _).trans (le_max_right _ _))) hn U ε hε hεG' hU z
    have hgeomsep := hsep' ((le_max_right _ _).trans (le_max_right _ _))
    have hm : 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le z
    have hrad : (4 * (Fintype.card ι : ℝ) + 4) * layerScale L k Ω z ≤
        r * layerScale L k Ω z :=
      mul_le_mul_of_nonneg_right (by dsimp only [r, d]; linarith) hm.le
    have hrad' : r * layerScale L k Ω z ≤ (r + 1) * layerScale L k Ω z :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le
    have hlocal := norm_and_mul_norm_adjointColour_le_of_weighted_patch hgeom hgeomsep
      le_rfl b τ hτ hb U g M (cellWeight L k Ω a) u Y hsol w hw z ht hα.le hα1 hB0 hH hK₂
      (fun y hy μ ↦ (hρg ⟨y, μ⟩ (hy.trans hrad)).trans
        (div_le_div_of_nonneg_right hDG' hm.le))
      (fun y hy ↦ (hdivg y (hy.trans hrad)).trans
        (div_le_div_of_nonneg_right hDG' (sq_nonneg _)))
      (fun l hl ↦ (hg l (hl.trans hrad')).trans
        (div_le_div_of_nonneg_right hCG' hm.le))
      hY hcY hbound hmass (hE z).1 (hE z).2
    dsimp only at hlocal
    have hc₀ : c₀ ≤ C₀ := (le_add_of_nonneg_right (by
      dsimp only [c₁, J, S, Et, T]; positivity)).trans hcompare
    have hc₁ : c₁ ≤ C₀ := (le_add_of_nonneg_left (by
      dsimp only [c₀, J, S, Et, T]; positivity)).trans hcompare
    constructor
    · refine hlocal.1.trans (add_le_add ?_ ?_)
      · refine (mul_le_mul_of_nonneg_right ?_ hH).trans
          (mul_le_mul_of_nonneg_right hc₀ hH)
        dsimp only [c₀, J, S, Et, T, r]
        gcongr
      · dsimp only [C₁, E]
        gcongr <;> first | exact hEt | nlinarith only [Nat.cast_nonneg (α := ℝ) d]
    · intro μ
      refine (hlocal.2 μ).trans (add_le_add ?_ ?_)
      · refine (mul_le_mul_of_nonneg_right ?_ hH).trans
          (mul_le_mul_of_nonneg_right hc₁ hH)
        dsimp only [c₁, J, S, Et, T, r]
        gcongr
      · dsimp only [C₁]
        gcongr <;> first | exact hEt | nlinarith only [Nat.cast_nonneg (α := ℝ) d]
  have hmaxbound : B ≤ C₀ * H + C₁ * α * B := by
    obtain ⟨p₀, p₁⟩ := p
    cases p₁ with
    | none => exact (hstep p₀).1
    | some μ =>
      change v (p₀, some μ) ≤ _
      simpa only [v, Option.elim_some, ← mul_assoc] using (hstep p₀).2 μ
  have hBbound : B ≤ 2 * C₀ * H := by
    have hh := mul_le_mul_of_nonneg_right hαC hB0
    linarith only [hmaxbound, hh]
  change (Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H) ∧
    ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
      ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H
  refine ⟨(hmax (x, none) (mem_univ _)).trans hBbound, fun μ ↦ ?_⟩
  simpa only [v, Option.elim_some, ← mul_assoc] using
    (hmax (x, some μ) (mem_univ _)).trans hBbound

/-- The existential-constant large-volume bound follows from the printed coefficient bound. -/
theorem exists_norm_and_mul_norm_inv_gaugeAverage_conjTranspose_adjointColour_le_of_plaquette_of_le
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ C₀ ϱ ε₁ : ℝ, ∃ N₀ : ℕ, 0 < t₀ ∧ 0 ≤ C₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → N₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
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
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H := by
  obtain ⟨t₀, K₂, ϱ, ε₁, N₀, ht₀, hK₂, hε₁, hmain⟩ :=
    exists_mixed_adjointColour_bounds_explicit_of_plaquette_of_le
      ι κ b τ hτ hb hL ha
  let d := Fintype.card ι
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  have hden : 0 < (4 * d + 5 : ℝ) * L := by positivity
  refine ⟨min t₀ (1 / ((4 * d + 5) * L)),
    2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
      (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp 1,
    ϱ, ε₁, N₀, lt_min ht₀ (by positivity), by dsimp only [H_d]; positivity, hε₁,
    fun N K _ k Ω hgeom hkK hN hsep o ho ho' F hF U ε hε hε₁' hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  have hh := hmain N K k Ω hgeom hkK hN hsep o ho ho' F hF U ε hε hε₁' hU t ht
    (htt.trans (min_le_left _ _)) w hw Y H hH hY hcY x
  have hEt : Real.exp (t * ((4 * d + 5) * (L : ℝ))) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 ((le_div_iff₀ hden).1 (htt.trans (min_le_right _ _)))
  dsimp only at hh
  refine ⟨hh.1.trans ?_, fun μ ↦ (hh.2 μ).trans ?_⟩ <;> gcongr

/-- Both physical mixed bounds on every periodic volume. The full source, its holonomy
curl and an arbitrary base weight are pulled to a fixed finite cover. The solution and
its covariant gradient descend through the represented contour kernel. These are both
bounds of rs17 (52.14), with its printed `C₀`, the literal `H_d` of (30.2), and the actual
`E₀ = exp(t (4d+5) L)`. The constructed patch constant is described in
`exists_mixed_adjointColour_bounds_explicit_of_plaquette_of_le`. No cover multiplicity
enters either bound. `MultiscaleGaugeLandau` proves the actual Landau correction (52.20). -/
theorem exists_mixed_adjointColour_bounds_explicit_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ ϱ ε₁ : ℝ, 0 < t₀ ∧ 0 ≤ K₂ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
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
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  obtain ⟨t₀, K₂, ϱ₀, ε₀, N₀, ht₀, hK₂, hε₀, hlarge⟩ :=
    exists_mixed_adjointColour_bounds_explicit_of_plaquette_of_le
      ι κ b τ hτ hb hL ha
  obtain ⟨γ, εQ, ϱQ, hγ, hεQ, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_adjointColour_of_plaquette ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, max ϱ₀ ϱQ, min ε₀ εQ, ht₀, hK₂, lt_min hε₀ hεQ,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  let d := Fintype.card ι
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let P := (N₀ + 1) * N
  have : NeZero P := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos N))⟩
  have hd : N ∣ P := dvd_mul_left _ _
  have hK := towerSize_dvd_towerSize (L := L) hd K
  let π := torusReduce ι hK
  let Ω' := fun j ↦ univ.filter (π · ∈ Ω j)
  let U' := fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦ U ⟨π l.site, l.dir⟩
  let Y' := fun p : (ι → ZMod (towerSize L P K)) × ι ↦ Y (π p.1, p.2)
  let w' := w ∘ π
  have hgeom' := hgeom.filter_torusReduce hK
  have hsep' {s : ℝ} (hs : s ≤ max ϱ₀ ϱQ) :
      ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω' j, ∀ y ∈ Ω' (j + 1), s * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L P K)))).dist z y := by
    intro j hj hjk z hz y hy
    have hh := (mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk (π z) (by simpa only [Ω', mem_filter, mem_univ, true_and] using hz)
        (π y) (by simpa only [Ω', mem_filter, mem_univ, true_and] using hy))
    exact hh.trans_le (by exact_mod_cast dist_torusReduce_le hK z y)
  have hscale (z) : layerScale L k Ω' z = layerScale L k Ω (π z) := by
    simp only [Ω', π, layerScale, layer_filter_torusReduce]
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L P K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω' p.site ^ 2 := by
    intro p
    rw [hscale]
    exact (congrArg (fun v : unitary A ↦ ‖(v : A) - 1‖)
      (plaquetteHolonomy_comp_map π (torusReduce_single hK) U p)).trans_le (hU _)
  have hw' (y z) : |w' y - w' z| ≤ layerDist
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L P K)))) (L : ℝ) k Ω' y z :=
    (hw (π y) (π z)).trans (layerDist_torusReduce_le hK Ω y z)
  have hY' (z) (μ) : layerScale L k Ω' z * ‖(Y' (z, μ) : A)‖ ≤
      H * Real.exp (-(t * w' z)) := by rw [hscale]; exact hY (π z) μ
  have hcY' (p : LatticePlaquette (ι → ZMod (towerSize L P K)) ι) :
      layerScale L k Ω' p.site ^ 2 *
        ‖covariantCurlC (Pi.single · 1) U' (fun l ↦ (Y' (l.site, l.dir) : A)) p‖ ≤
          H * Real.exp (-(t * w' p.site)) := by
    have hc : covariantCurlC (Pi.single · 1) U' (fun l ↦ (Y' (l.site, l.dir) : A)) p =
        covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A))
          ⟨π p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
      rw [covariantCurlC_coe, covariantCurlC_coe]
      exact pathHolonomyDeriv_comp_map π (torusReduce_single hK) U
        (fun l ↦ Y (l.site, l.dir)) p.site (plaquetteWord p)
    rw [hc, hscale]
    exact hcY ⟨π p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  have hN : N₀ ≤ P :=
    (Nat.le_succ N₀).trans (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  have hbound := hlarge P K k Ω' hgeom' hkK hN (hsep' (le_max_left _ _)) o ho ho' F hF
    U' ε hε (hε₁.trans (min_le_left _ _)) hU' t ht htt w' hw' Y' H hH hY' hcY'
  let M := fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ
  let M' := fun c z ↦ gaugeAverageKernel L P K F k Ω' U' c z ρ
  let Q := cellKernelMatrix L k Ω M
  let Q' := cellKernelMatrix L k Ω' M'
  let B := multiscaleOperator L k Ω (ρ ∘ U) Q a
  let B' := multiscaleOperator L k Ω' (ρ ∘ U') Q' a
  let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (b.repr (Y p.1) p.2 : ℂ)
  let h' := fun p : ((ι → ZMod (towerSize L P K)) × ι) × κ ↦
    (b.repr (Y' p.1) p.2 : ℂ)
  let u := B⁻¹ *ᵥ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
  let u' := B'⁻¹ *ᵥ ((torusDiffMatrix (ρ ∘ U'))ᴴ *ᵥ h')
  have hkernel : M' = fun c z ↦ M (π c) (π z) :=
    gaugeAverageKernel_filter_torusReduce hd F hkK Ω U ρ
  have hcomm (v : (ι → ZMod (towerSize L N K)) × κ → ℂ) :
      B' *ᵥ (fun s ↦ v (π s.1, s.2)) = fun s ↦ (B *ᵥ v) (π s.1, s.2) := by
    have hh := multiscaleOperator_filter_torusReduce_mulVec hK (by omega : 0 < L)
      hgeom.pow_dvd Ω (ρ ∘ U) M a v
    exact (congrArg (fun M₁ : (ι → ZMod (towerSize L P K)) →
      (ι → ZMod (towerSize L P K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦
        multiscaleOperator L k Ω' (ρ ∘ U') (cellKernelMatrix L k Ω' M₁) a *ᵥ
          fun s ↦ v (π s.1, s.2)) hkernel).trans hh
  have hQ' := hcell P K k Ω' hgeom' hkK (hsep' (le_max_right _ _)) o ho ho' F hF
    U' ε hε (hε₁.trans (min_le_right _ _)) hU'
  have hBu' : IsUnit B' := hQ'.isUnit_multiscaleOperator hgeom' ha.le hγ
  have hsurj : Function.Surjective (fun s : (ι → ZMod (towerSize L P K)) × κ ↦
      (π s.1, s.2)) := by
    rintro ⟨z, i⟩
    obtain ⟨z', hz'⟩ := exists_torusReduce_eq hK z
    exact ⟨(z', i), Prod.ext hz' rfl⟩
  have hBu := Matrix.isUnit_of_mulVec_comp_surjective hsurj hcomm hBu'
  have hsource := conjTranspose_covariantDiffMatrix_comp_map_mulVec π
    (torusReduce_single hK) (ρ ∘ U) h
  have hu' : u' = fun s ↦ u (π s.1, s.2) :=
    (congrArg (fun v ↦ B'⁻¹ *ᵥ v) hsource).trans
      (Matrix.inv_mulVec_comp hcomm hBu' hBu _)
  have hgrad : torusDiffMatrix (ρ ∘ U') *ᵥ u' =
      fun p ↦ (torusDiffMatrix (ρ ∘ U) *ᵥ u) ((π p.1.1, p.1.2), p.2) :=
    (congrArg (fun v ↦ torusDiffMatrix (ρ ∘ U') *ᵥ v) hu').trans
      (covariantDiffMatrix_comp_map_mulVec π (torusReduce_single hK) (ρ ∘ U) u)
  obtain ⟨x', hx'⟩ := exists_torusReduce_eq hK x
  have hv : euclideanField u' x' = euclideanField u x := by
    rw [hu', euclideanField_comp π u, hx']
  have hdv (μ) : euclideanField (torusDiffMatrix (ρ ∘ U') *ᵥ u') (x', μ) =
      euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ) := by
    rw [hgrad]
    ext i
    change (torusDiffMatrix (ρ ∘ U) *ᵥ u) ((π x', μ), i) = _
    rw [hx']
    rfl
  have hh := hbound x'
  change Real.exp (t * w' x') * ‖euclideanField u' x'‖ ≤ 2 * C₀ * H ∧
    ∀ μ, Real.exp (t * w' x') * layerScale L k Ω' x' *
      ‖euclideanField (torusDiffMatrix (ρ ∘ U') *ᵥ u') (x', μ)‖ ≤ 2 * C₀ * H at hh
  rw [hv, hscale, hx'] at hh
  dsimp only [w', Function.comp_apply] at hh
  rw [hx'] at hh
  exact ⟨hh.1, fun μ ↦ (hdv μ) ▸ hh.2 μ⟩

/-- The uniform existential-constant bounds are corollaries of the printed bounds. -/
theorem exists_norm_and_mul_norm_inv_gaugeAverage_conjTranspose_adjointColour_le_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ C₀ ϱ ε₁ : ℝ, 0 < t₀ ∧ 0 ≤ C₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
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
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H := by
  obtain ⟨t₀, K₂, ϱ, ε₁, ht₀, hK₂, hε₁, hmain⟩ :=
    exists_mixed_adjointColour_bounds_explicit_of_plaquette ι κ b τ hτ hb hL ha
  let d := Fintype.card ι
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  have hden : 0 < (4 * d + 5 : ℝ) * L := by positivity
  refine ⟨min t₀ (1 / ((4 * d + 5) * L)),
    2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
      (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp 1,
    ϱ, ε₁, lt_min ht₀ (by positivity), by dsimp only [H_d]; positivity, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  have hh := hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht
    (htt.trans (min_le_left _ _)) w hw Y H hH hY hcY x
  have hEt : Real.exp (t * ((4 * d + 5) * (L : ℝ))) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 ((le_div_iff₀ hden).1 (htt.trans (min_le_right _ _)))
  dsimp only at hh
  refine ⟨hh.1.trans ?_, fun μ ↦ (hh.2 μ).trans ?_⟩ <;> gcongr

/-- Both bounds of rs17 (52.14) at their printed constant, with the source distance
from an arbitrary anchor. All constants are fixed before volume, depth and domains. -/
theorem exists_mixed_adjointColour_bounds_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ ϱ ε₁ : ℝ, 0 < t₀ ∧ 0 ≤ K₂ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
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
      let u := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ 2 * C₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ 2 * C₀ * H := by
  obtain ⟨t₀, K₂, ϱ, ε₁, ht₀, hK₂, hε₁, hmain⟩ :=
    exists_mixed_adjointColour_bounds_explicit_of_plaquette ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, ϱ, ε₁, ht₀, hK₂, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht htt v ↦ ?_⟩
  refine hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht htt
    (fun z ↦ layerDist _ (L : ℝ) k Ω z v) ?_
  intro y z
  have h₁ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) y z v
  have h₂ := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L) z y v
  rw [layerDist_comm (Nat.cast_nonneg L) z y] at h₂
  exact abs_le.2 ⟨by linarith only [h₂], by linarith only [h₁]⟩

end LatticeGauge.Multiscale
