/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenCells

/-!
# The covariant gradient of the Green function of the `1`-forms of a domain between cell-weighted
sup norms

T. Bałaban, CMP 99 (1985), 389: the second inequality of (3.42) (p. 397) for `G = (Δ_a↾Ω₀)⁻¹`
under (3.35) on the plaquettes of `Ω₀` only, summed over the cells of a source weighted by
`ℓ^p e^{-r₁ D(·, c)}` (Lemma 2.1 of CMP 96 (1984), as p. 398 allows): the gradient twin of
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells`.

* `exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells`: from `ℓ^p e^{-r₁ D}`
  to `ℓ^{p+1} e^{-r₀ D}` for `∇_U G` at `|p| ≤ p₁` and `0 ≤ r₀ ≤ rmax`.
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
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99 (1985),
389, p. 396).

**The covariant gradient of the Green function of the `1`-forms of `Ω₀` between cell-weighted
sup norms** (the second inequality of (3.42), p. 397, summed over the cells by Lemma 2.1 of CMP 96
(1984) as p. 398 allows; the gradient twin of
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells`): for every `p₁` there are
`C ≥ 0`, `rmax > 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`,
`S`, `Q`, such that for `|p| ≤ p₁`, `0 ≤ r₀ ≤ rmax`, every site `c` and `T = (Δ_a↾Ω₀)⁻¹`, every `f`
with `‖f(z, ν)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}` at a rate `r₁ ≥ r₀` has
`‖(∇_U (T f)_ν)(x, μ')‖ ≤ C B ℓ(x)^{p+1} e^{-r₀ D(r(x), c)}`, `T f` extended by `0`, `r(z)` the
corner of the cell of `z`. The rate `rmax` is a sixteenth of the decay rate of the one-cell bound,
and `C`
depends on `p₁` (comparing `ℓ(z)^p` with `ℓ(x)^p` across the cells). -/
theorem exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (p₁ : ℕ) :
    ∃ C rmax : ℝ, 0 ≤ C ∧ 0 < rmax ∧ ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ p : ℤ, |p| ≤ p₁ → ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ rmax → ∀ c : ι → ZMod (towerSize L N K),
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ →
      ∀ (f : BondOn S κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0) (z, ν)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι), ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ
        fun s ↦ Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
          (T *ᵥ f) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * B * layerScale L k Ω x ^ (p + 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, ν₀, hε₁, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 16)
  refine ⟨C * (L : ℝ) ^ p₁ * layerSumConst (Fintype.card ι) L (μ / 16), μ / 16, by positivity,
    by positivity,
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + ((p₁ : ℝ) + 2)) * Real.log L / μ), ε₁, ν₀, hε₁,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ p hp r₀
      hr₀ hr₀μ c Gm hGm f B r₁ hr₁ hf x ν μ' ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 64 * (Fintype.card ι + ((p₁ : ℝ) + 2)) * Real.log L / μ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱm : 64 * (Fintype.card ι + ((p₁ : ℝ) + 2)) * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hϱμ0 : 0 ≤ (ϱ - 1) * μ := mul_nonneg (by linarith only [hϱ2]) hμ.le
  have hpl : 0 ≤ (p₁ : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg hlog (by linarith only [hϱ2])
  have hpn : p.natAbs ≤ p₁ := by
    have h : ((p.natAbs : ℕ) : ℤ) ≤ (p₁ : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hp
    exact_mod_cast h
  have hpθ : (p.natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ μ / 8 := by
    have h1 : (p.natAbs : ℝ) ≤ p₁ := by exact_mod_cast hpn
    have h2 : (p₁ : ℝ) * (Real.log L / (ϱ - 1)) ≤ μ / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ2])]
      linarith only [hϱm, hdlog, hlog, hpl, hϱμ0]
    exact (mul_le_mul_of_nonneg_right h1 hθ0).trans h2
  have hν16 : (0 : ℝ) < μ / 16 := by positivity
  have hνr : μ / 16 ≤ μ / 4 - p.natAbs * (Real.log L / (ϱ - 1)) - r₀ := by
    linarith only [hpθ, hr₀μ]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 16 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog, hpl]
  have hℓx := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) x
  have hB0 : 0 ≤ B := by
    have h0 := (norm_nonneg _).trans (hf x ν)
    have hX : 0 < layerScale L k Ω x ^ p *
        Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω x) c)) := by positivity
    exact (mul_nonneg_iff_of_pos_right hX).1 (by rw [← mul_assoc]; exact h0)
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
  rw [← hTs] at hGm
  subst hGm
  obtain ⟨V, hV⟩ : ∃ V : (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      V = Function.ExtendByZero.linearMap ℂ ℂ
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) ∘ₗ
        Ts⁻¹.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun i : BondOn S κ ↦
          (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    ⟨_, rfl⟩
  have hVapp : ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      V f = Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Ts⁻¹ *ᵥ fun i : BondOn S κ ↦ f ⟨i.1, Or.inl (mem_univ _)⟩) 0 := fun f ↦ by
    rw [hV]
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
  obtain ⟨A, hA⟩ : ∃ A : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
      (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      A = LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ
        (fun i : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ i.1) ∘ₗ V) := ⟨_, rfl⟩
  have hAapp : ∀ (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
      (b : ((ι → ZMod (towerSize L N K)) × ι) × κ), (A *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩ = V g b := by
    intro g b
    rw [hA, LinearMap.toMatrix'_mulVec]
    rfl
  have hcellA : ∀ c' : ι → ZMod (towerSize L N K), layerCorner L k Ω c' = c' →
      ∀ g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, g i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M₀ : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ g ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M₀) →
      ∀ (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ (A *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        C * M₀ * layerScale L k Ω x' ^ 2 *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x') c')) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U) *ᵥ
          fun s ↦ (A *ᵥ g) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x', μ')‖ ≤
        C * M₀ * layerScale L k Ω x' *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x') c')) := by
    intro c' hc' g hg M₀ hM₀ x' ν'
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS hU Q hQ
      c' hc' (fun i : BondOn S κ ↦ g ⟨i.1, Or.inl (mem_univ _)⟩) (fun i hi ↦ hg _ hi) M₀
      (fun q ↦ (norm_euclideanField_le_of_forall_norm_le (hpt g) q).trans (hM₀ q)) x' ν'
    rw [← hTs] at h
    simp only [hAapp, hVapp]
    exact h
  obtain ⟨fu, hfdef⟩ : ∃ fu : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      fu = fun i ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0 i.1 := ⟨_, rfl⟩
  have hfJ : (fun i : BondOn S κ ↦ fu ⟨i.1, Or.inl (mem_univ _)⟩) = f :=
    funext fun i ↦ by
      rw [hfdef]
      exact Subtype.val_injective.extend_apply f 0 i
  have hf' : ∀ (z : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ fu ⟨b, Or.inl (mem_univ _)⟩) (z, ν')‖ ≤
        B * layerScale L k Ω z ^ p *
          Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c)) := by
    intro z ν'
    rw [hfdef]
    exact hf z ν'
  have key := (norm_euclideanField_mulVec_le_of_cells_zpow hgeom hϱ1 hsep (𝒰 U) A hcellA p hr₀ hr₁
    (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep hν16 hνr hcond y) c fu hf' x ν).2 μ'
  simp only [hAapp, hVapp] at key
  rw [hfJ] at key
  have hLp : (L : ℝ) ^ p.natAbs ≤ (L : ℝ) ^ p₁ :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hpn
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hC) hκ) hB0)
    (zpow_nonneg hℓx.le _)) (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- **A domain with a plaquette of holonomy `-1` outside it, at which the cell-weighted bound of
the gradient of `G` holds**: with the constants `C`, `rmax` of
`exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells`,
for every half-width `r ≥ r₀` and torus of side `L N ≥ 2 r + 3 L`, `N ≥ n_v`, at the geometry of
depth `1` of the block of the origin, the box `S` of half-width `r` and the background `W = -1` on
the links transverse to `μ₀` based on `x μ₀ = r + 2 L`: `S ≠ univ`, a plaquette has holonomy `-1`,
the plaquettes of `S` have holonomy `1`, and `∇_U G` maps `ℓ^p e^{-r₁ D}` to `ℓ^{p+1} e^{-r₀ D}`.
Exercises: (i) the hypotheses of the theorem jointly, at the print's averages; (iii) the holonomy
`-1` outside `S`, stated here. -/
theorem exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) (p₁ : ℕ) :
    ∃ C rmax : ℝ, 0 ≤ C ∧ 0 < rmax ∧ ∃ h₀ nv : ℕ, ∀ r : ℕ, h₀ ≤ r → ∀ (N : ℕ) [NeZero N],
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
      ∀ p : ℤ, |p| ≤ p₁ → ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ rmax → ∀ c : ι → ZMod (towerSize L N 1),
      ∀ T : Matrix (BondOn S κ) (BondOn S κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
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
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ))⁻¹ →
      ∀ (f : BondOn S κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N 1)) (ν : ι), ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ) f 0) (z, ν)‖ ≤
          B * layerScale L 1 Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N 1)) (ν μ' : ι), ‖euclideanField (torusDiffMatrix (𝒰 W) *ᵥ
        fun s ↦ Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N 1)) × ι) × κ)
          (T *ᵥ f) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        C * B * layerScale L 1 Ω x ^ (p + 1) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))) (L : ℝ) 1 Ω
              (layerCorner L 1 Ω x) c)) := by
  obtain ⟨C, rmax, hC, hrmax, ϱ₀, ε₁, nv, hε₁, H⟩ :=
    exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells b τ htr hb (ι := ι)
      (κ := κ) hL ha p₁
  refine ⟨C, rmax, hC, hrmax, ⌈ϱ₀⌉₊ + 1, nv, fun r hr N _ hN hN2 hNν hNr ↦ ?_⟩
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
'LatticeGauge.Multiscale.exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_hyperplane
