/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacianBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobalRpow
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenGlobal

/-!
# The global weighted bound of the Laplacian of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, (3.47) (p. 398), its fourth inequality, for `γ` in every compact set
of real numbers, for `G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only: from the
cell-source bound `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le` by
`norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn` (p. 398: the global inequalities are
consequences of the local ones (3.42) and Lemma 2.1). The print sets `∇_U` in this entry; with the
norms (3.41) that form would be stronger than the second entry by the scale `L^j η`, and the
consequence of (3.42) and Lemma 2.1 is the `Δ_U` form stated here.

* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow`: (3.47), fourth inequality,
  for `|γ| ≤ γ₁`, for the Laplacian of the `1`-forms and for the covariant Laplacian of each
  component.
* `exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_hyperplane`: its hypotheses hold
  together at a box with a plaquette of holonomy `-1` outside it.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**The fourth inequality of (3.47) for the Green function of the `1`-forms of `Ω₀`, for `γ` in a
compact set** (p. 398, in the form that follows from the fourth inequality of (3.42) and Lemma 2.1
as p. 398 says, `|Δ_U G λ|_(γ) ≤ B₀ |λ|_(γ)`; the print sets `∇_U` in this entry): for every `γ₁`
there are `B₀ ≥ 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`,
`S`, `Q` and `γ`, such that for `G = T⁻¹` and every `γ` with `|γ| ≤ γ₁`, `‖λ(x, ν)‖ ≤ F ℓ(x)^γ` on
the bonds of `S` gives `‖(Δ₁(U) û)(x, ν)‖ ≤ B₀ F ℓ(x)^γ` and `‖(Δ_U û_ν)(x)‖ ≤ B₀ F ℓ(x)^γ`,
`û = G λ` and `λ` extended by `0`. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (γ₁ : ℝ) :
    ∃ B₀ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) →
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L k Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤ B₀ * F₀ * layerScale L k Ω x ^ γ ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤ B₀ * F₀ * layerScale L k Ω x ^ γ := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι) (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 2 / 2)
  have hc₀ : (0 : ℝ) < 1 + |γ₁| := by positivity
  refine ⟨C * (Real.exp (μ * Fintype.card ι) * Real.exp (μ * Fintype.card ι) *
      (L : ℝ) ^ (0 + 0) * (Real.exp (μ / 2 / 2 * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (μ / 2 / 2)) * Fintype.card ι) *
      Real.exp (2 * ((1 + |γ₁|) * Real.log L)),
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / μ), ε₁, ν₀,
    by positivity, hε₁, fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS
      hU Q hQ T hT γ hγ J F₀ hF₀ hJ x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L / μ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱm : 64 * (Fintype.card ι + (1 + |γ₁|)) * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hϱμ0 : 0 ≤ (ϱ - 1) * μ := mul_nonneg (by linarith only [hϱ2]) hμ.le
  have hγl : 0 ≤ |γ₁| * Real.log L := mul_nonneg (abs_nonneg _) hlog
  have hθ : (1 + |γ₁|) * (Real.log L / (ϱ - 1)) + 0 ≤ μ / 2 := by
    rw [add_zero, ← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ2])]
    linarith only [hϱm, hdlog, hlog, hγl, hϱμ0]
  have hq : ((0 + 0 : ℕ) : ℝ) * Real.log L ≤ μ / 2 / 2 * (ϱ - 1) := by
    rw [show ((0 + 0 : ℕ) : ℝ) = 0 by norm_num, zero_mul]
    linarith only [hϱμ0]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ μ / 2 / 2 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog, hγl]
  have hγ₀ : |((0 : ℕ) : ℝ) + γ| ≤ 1 + |γ₁| := by
    rw [Nat.cast_zero, zero_add]
    exact (hγ.trans (le_abs_self γ₁)).trans (by linarith only [abs_nonneg γ₁])
  obtain ⟨V, hV⟩ : ∃ V : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      V = Function.ExtendByZero.linearMap ℂ ℂ
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) ∘ₗ
        T⁻¹.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    ⟨_, rfl⟩
  obtain ⟨T₄, hT₄⟩ : ∃ T₄ : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      T₄ = euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ).mulVecLin ∘ₗ V := ⟨_, rfl⟩
  obtain ⟨T₅, hT₅⟩ : ∃ T₅ : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      T₅ = LinearMap.pi fun z : (ι → ZMod (towerSize L N K)) × ι ↦
        LinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod (towerSize L N K) ↦
          EuclideanSpace ℂ κ) z.1 ∘ₗ
        euclideanFieldLinearMap (ι → ZMod (towerSize L N K)) κ ∘ₗ
        ((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, z.2), s.2)) ∘ₗ
        V := ⟨_, rfl⟩
  have hVapp : ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      V f = Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (T⁻¹ *ᵥ fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) 0 := fun f ↦ by
    rw [hV]
    rfl
  have hT₄app : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), T₄ f z =
        euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) +
          torusDiffMatrix (𝒰 U) * (torusDiffMatrix (𝒰 U))ᴴ) *ᵥ V f) z := fun f z ↦ by
    rw [hT₄]
    rfl
  have hT₅app : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), T₅ f z =
        euclideanField (((torusDiffMatrix (𝒰 U))ᴴ * torusDiffMatrix (𝒰 U)) *ᵥ
          fun s ↦ V f ((s.1, z.2), s.2)) z.1 := fun f z ↦ by
    rw [hT₅]
    rfl
  have hpt : ∀ (f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) b,
      ‖Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) 0 b‖ ≤
          ‖f' ⟨b, Or.inl (mem_univ _)⟩‖ := by
    intro f' b
    by_cases hb : ∃ i : BondOn S κ, i.1 = b
    · obtain ⟨i, rfl⟩ := hb
      exact le_of_eq (congrArg norm (Subtype.val_injective.extend_apply _ _ i))
    · rw [Function.extend_apply' _ _ _ hb, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hcell : ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f' i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f' ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) →
      ∀ z, ‖T₄ f' z‖ ≤ C * layerScale L k Ω z.1 ^ 0 *
        Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M ∧
        ‖T₅ f' z‖ ≤ C * layerScale L k Ω z.1 ^ 0 *
        Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M := by
    intro c hc f' hf' M hM z
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS hU Q hQ
      T hT c hc (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) (fun i hi ↦ hf' _ hi) M
      (fun q ↦ (norm_euclideanField_le_of_forall_norm_le (hpt f') q).trans (hM q)) z.1 z.2
    rw [hT₄app, hT₅app, hVapp, pow_zero]
    exact ⟨h.1.trans_eq (by ring), h.2.trans_eq (by ring)⟩
  obtain ⟨f, hfdef⟩ : ∃ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      f = fun i ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0 i.1 := ⟨_, rfl⟩
  have hfJ : (fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) = J :=
    funext fun i ↦ by
      rw [hfdef]
      exact Subtype.val_injective.extend_apply J 0 i
  have hf0 : ∀ (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        F₀ * layerScale L k Ω x' ^ γ * Real.exp (-(0 * (fun _ ↦ (0 : ℝ)) x')) :=
    fun x' ν' ↦ by
      rw [hfdef]
      exact (hJ x' ν').trans_eq (by simp)
  have hw0 : ∀ y y' : ι → ZMod (towerSize L N K), (fun _ ↦ (0 : ℝ)) y ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y y' + (fun _ ↦ (0 : ℝ)) y' :=
    fun y y' ↦ by
      simp only [add_zero]
      exact layerDist_nonneg (Nat.cast_nonneg L) y y'
  have h1 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T₄
    Prod.fst (p := 0) hC hμ (fun c hc f' hf' M hM z ↦ (hcell c hc f' hf' M hM z).1) hc₀ hγ₀
    le_rfl (fun _ ↦ 0) hw0 hθ hq hsum f hF₀ hf0 (x, ν)
  have h2 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T₅
    Prod.fst (p := 0) hC hμ (fun c hc f' hf' M hM z ↦ (hcell c hc f' hf' M hM z).2) hc₀ hγ₀
    le_rfl (fun _ ↦ 0) hw0 hθ hq hsum f hF₀ hf0 (x, ν)
  rw [hT₄app, hVapp, hfJ] at h1
  rw [hT₅app, hVapp, hfJ] at h2
  exact ⟨h1.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Nat.cast_zero,
      zero_add]), h2.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one,
      Nat.cast_zero, zero_add])⟩

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which the fourth inequality of
(3.47) holds for `|γ| ≤ γ₁`**: with the constant `B₀` of
`exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow`,
for every half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`, `N ≥ n_v`, at the geometry of
depth `1` of the block of the origin, the box `S` of half-width `r` and the background `W = -1` on
the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `S ≠ univ`, a plaquette has holonomy `-1`,
the plaquettes of `S` have holonomy `1`, and the two global Laplacian bounds hold.
Exercises: (i) the hypotheses of the theorem jointly, at the print's averages; (iii) the holonomy
`-1` outside `S`, stated here. -/
theorem exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) (γ₁ : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∃ r₀ nv : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      nv ≤ N →
      2 * r + 3 * L ≤ L * N →
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      let S : Finset (ι → ZMod (towerSize L N 1)) :=
        univ.filter fun x ↦ ∀ μ, (x μ + (r : ZMod (towerSize L N 1))).val < 2 * r + 2 * L
      let x₀ : ι → ZMod (towerSize L N 1) :=
        Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1))
      let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A := fun l ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
      let P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :=
        univ.filter fun p ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      S ≠ univ ∧ (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧
      (∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1) ∧
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = (torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) W +
            (torusDiffMatrix (𝒰 W)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L 1 Ω (𝒰 W)
                (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) →
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L 1 Ω x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν : ι),
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W)) +
          torusDiffMatrix (𝒰 W) * (torusDiffMatrix (𝒰 W))ᴴ) *ᵥ
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (T⁻¹ *ᵥ J) 0) (x, ν)‖ ≤ B₀ * F₀ * layerScale L 1 Ω x ^ γ ∧
      ‖euclideanField (((torusDiffMatrix (𝒰 W))ᴴ * torusDiffMatrix (𝒰 W)) *ᵥ fun s ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
            (T⁻¹ *ᵥ J) 0 ((s.1, ν), s.2)) x‖ ≤ B₀ * F₀ * layerScale L 1 Ω x ^ γ := by
  obtain ⟨B₀, ϱ₀, ε₁, nv, hB₀, hε₁, H⟩ :=
    exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow b τ htr hb (ι := ι)
      (κ := κ) hL ha γ₁
  refine ⟨B₀, hB₀, ⌈ϱ₀⌉₊ + 1, nv, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hL0 : 0 < L := by omega
  have hn : 2 * r + 3 * L ≤ towerSize L N 1 := by
    change 2 * r + 3 * L ≤ L * N
    exact hNr
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    isMultiscaleGeometry_blockOfOrigin (by omega) (by change L ∣ L * N; exact dvd_mul_right L N)
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h1n : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hx₀ : x₀ μ₀ + 1 = ((r + 2 * L : ℕ) : ZMod (towerSize L N 1)) := by
    change (Pi.single μ₀ ((r + 2 * L - 1 : ℕ) : ZMod (towerSize L N 1)) :
      ι → ZMod (towerSize L N 1)) μ₀ + 1 = _
    rw [Pi.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, hx₀, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h'
    omega
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hyv := val_lt_of_blockCorner_one_eq_zero hL0 hy0 μ
    have hvr : ((r : ℕ) : ZMod (towerSize L N 1)).val = r := ZMod.val_natCast_of_lt (by omega)
    rw [ZMod.val_add, hvr, Nat.mod_eq_of_lt (by omega)]
    omega
  have hr0 : ϱ₀ < r := lt_of_le_of_lt (Nat.le_ceil ϱ₀)
    (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y : ℝ) := fun x hx y hy ↦ by
    have hy0 : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    have h := lt_torusDist_of_not_forall_val_add_lt hL0 hn
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) hy0
    rw [torusDist_eq_dist] at h
    exact hr0.trans h
  have hP1 : ∀ p ∈ P, plaquetteHolonomy (Pi.single · 1) W p = 1 := fun p hp ↦
    plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hp).2 l hl)
  have hplaq : ∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one h1n x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hSne : S ≠ univ := fun h ↦ hS (x₀ + Pi.single μ₀ 1) (by rw [h]; exact mem_univ _)
    (by simp)
  exact ⟨hSne, hplaq, hP1, H N 1 hN hN2 hNν 1 Ω (univ : Finset ι).toList le_rfl hgeom
    (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
    contourFamily isContourChoice_contourFamily W S hΩS hsepS
    (fun p hp ↦ by
      rw [hP1 p hp, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hε₁.le (sq_nonneg _)) Q hQ⟩

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_add_le_rpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_laplacian_extend_inv_torusHessianMatrixOn_rpow_hyperplane
