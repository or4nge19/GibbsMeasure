/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted

/-!
# The global weighted bound of the Green function of the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389, (3.47) (p. 398) at `γ = -3`, its first two inequalities, for
`G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only: `|G λ|_(-1)`,
`|∇_U G λ|_(-2) ≤ B₀ |λ|_(-3)`, from the cell-source bound
`exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le` by the local-to-global lemma
`norm_apply_le_of_forall_cell_bondOn` (p. 398: the global inequalities are
consequences of the local ones (3.42) and Lemma 2.1).

* `norm_euclideanField_le_of_forall_norm_le`: the colour vectors are monotone in the entries;
* `exists_norm_extend_inv_torusHessianMatrixOn_add_le_weighted`: (3.47), first two inequalities.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-- **The colour vectors are monotone in the entries**: `‖v b‖ ≤ ‖w b‖` for every index gives
`‖(v (x, i))_i‖ ≤ ‖(w (x, i))_i‖`. -/
theorem norm_euclideanField_le_of_forall_norm_le {X n : Type*} [Fintype n] {v w : X × n → ℂ}
    (h : ∀ b, ‖v b‖ ≤ ‖w b‖) (x : X) : ‖euclideanField v x‖ ≤ ‖euclideanField w x‖ := by
  simp only [EuclideanSpace.norm_eq, euclideanField]
  exact Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h (x, i)) 2)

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

**The first two inequalities of (3.47) at `γ = -3` for the Green function of the `1`-forms of
`Ω₀`** (p. 398): there are `B₀, B₁ ≥ 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`,
`o`, `ϱ`, `F`, `U`, `S`, `Q`, such that `‖(G λ)(x, ν)‖ ≤ B₀ F ℓ(x)⁻¹` and
`‖(∇_U (G λ)_ν)(x, μ')‖ ≤ B₁ F ℓ(x)⁻²` whenever `‖λ(x, ν)‖ ≤ F ℓ(x)⁻³` on the bonds of `S`, `G λ`
and `λ` extended by `0`. -/
theorem exists_norm_extend_inv_torusHessianMatrixOn_add_le_weighted [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ B₁ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < ε₁ ∧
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
      ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        B₀ * F₀ * (layerScale L k Ω x ^ 1)⁻¹ ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        B₁ * F₀ * (layerScale L k Ω x ^ 2)⁻¹ := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4 / 2)
  refine ⟨C * (Real.exp (μ / 4 * Fintype.card ι) * (L : ℝ) ^ (1 + 2) *
      (Real.exp (μ / 4 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (μ / 4 / 2)) *
        Fintype.card ι), C * (Real.exp (μ / 4 * Fintype.card ι) * (L : ℝ) ^ (2 + 1) *
      (Real.exp (μ / 4 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (μ / 4 / 2)) *
        Fintype.card ι), max (max ϱ₀ 2) (1 + 48 * Fintype.card ι * Real.log L / μ), ε₁, ν₀,
    by positivity, by positivity, hε₁, fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep
      F hF U S hS hsepS hU Q hQ J F₀ hF₀ hJ x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 48 * Fintype.card ι * Real.log L / μ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱm : 48 * Fintype.card ι * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hq : ((1 + 2 : ℕ) : ℝ) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) := by
    push_cast
    linarith only [hϱm, hdlog, hlog]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog]
  have hq₂ : ((2 + 1 : ℕ) : ℝ) * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) := by
    push_cast
    linarith only [hϱm, hdlog, hlog]
  obtain ⟨Ts, hTs⟩ : ∃ Ts : Matrix (BondOn S κ) (BondOn S κ) ℂ,
      Ts =
        ((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))
    := ⟨_, rfl⟩
  rw [← hTs]
  obtain ⟨V, hV⟩ : ∃ V : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      V = Function.ExtendByZero.linearMap ℂ ℂ
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) ∘ₗ
        Ts⁻¹.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) × ι → EuclideanSpace ℂ κ),
      T = euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ V := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × ι → EuclideanSpace ℂ κ),
      T₂ = LinearMap.pi fun z : ((ι → ZMod (towerSize L N K)) × ι) × ι ↦
        LinearMap.proj (R := ℂ) (φ := fun _ : (ι → ZMod (towerSize L N K)) × ι ↦
          EuclideanSpace ℂ κ) (z.1.1, z.2) ∘ₗ
        euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (𝒰 U)).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, z.1.2), s.2)) ∘ₗ
        V := ⟨_, rfl⟩
  have hVapp : ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      V f = Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Ts⁻¹ *ᵥ fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) 0 := fun f ↦ by
    rw [hV]
    rfl
  have hTapp : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : (ι → ZMod (towerSize L N K)) × ι), T f z = euclideanField (V f) z := fun f z ↦ by
    rw [hT]
    rfl
  have hT₂app : ∀ (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (z : ((ι → ZMod (towerSize L N K)) × ι) × ι), T₂ f z =
        euclideanField (torusDiffMatrix (𝒰 U) *ᵥ fun s ↦ V f ((s.1, z.1.2), s.2)) (z.1.1, z.2) :=
    fun f z ↦ by
      rw [hT₂]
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
      ∀ z, ‖T f' z‖ ≤ C * layerScale L k Ω z.1 ^ 2 *
        Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1) c)) * M := by
    intro c hc f' hf' M hM z
    have h := (H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS hU Q hQ
      c hc (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) (fun i hi ↦ hf' _ hi) M
      (fun q ↦ (norm_euclideanField_le_of_forall_norm_le (hpt f') q).trans (hM q)) z.1 z.2).1
    rw [← hTs] at h
    rw [hTapp, hVapp]
    exact h.trans_eq (by ring)
  have hcell₂ : ∀ c : ι → ZMod (towerSize L N K), layerCorner L k Ω c = c →
      ∀ f' : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f' i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f' ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) →
      ∀ z, ‖T₂ f' z‖ ≤ C * layerScale L k Ω z.1.1 ^ 1 *
        Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω z.1.1) c)) * M := by
    intro c hc f' hf' M hM z
    have h := (H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS hU Q hQ
      c hc (fun i : BondOn S κ ↦ f' ⟨i.1, Or.inl (mem_univ _)⟩) (fun i hi ↦ hf' _ hi) M
      (fun q ↦ (norm_euclideanField_le_of_forall_norm_le (hpt f') q).trans (hM q)) z.1.1
        z.1.2).2 z.2
    rw [← hTs] at h
    rw [hT₂app, hVapp, pow_one]
    exact h.trans_eq (by ring)
  obtain ⟨f, hfdef⟩ : ∃ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      f = fun i ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0 i.1 := ⟨_, rfl⟩
  have hfJ : (fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) = J :=
    funext fun i ↦ by
      rw [hfdef]
      exact Subtype.val_injective.extend_apply J 0 i
  have hf : ∀ (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        F₀ * (layerScale L k Ω x' ^ 3)⁻¹ := fun x' ν' ↦ by
    rw [hfdef]
    exact hJ x' ν'
  have hδ : (0 : ℝ) < μ / 4 := by positivity
  have h1 := norm_apply_le_of_forall_cell_bondOn hgeom hsep hϱ1 T Prod.fst (p := 2) hC hδ hcell 1
    hq hsum f hF₀ hf (x, ν)
  rw [hTapp, hVapp, hfJ] at h1
  refine ⟨h1, fun μ' ↦ ?_⟩
  have h2 := norm_apply_le_of_forall_cell_bondOn hgeom hsep hϱ1 T₂ (fun z ↦ z.1.1) (p := 1) hC hδ
    hcell₂ 2 hq₂ hsum f hF₀ hf ((x, ν), μ')
  rw [hT₂app, hVapp, hfJ] at h2
  exact h2

end Domain

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_forall_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_forall_norm_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_extend_inv_torusHessianMatrixOn_add_le_weighted'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_extend_inv_torusHessianMatrixOn_add_le_weighted

end LatticeGauge.Multiscale
