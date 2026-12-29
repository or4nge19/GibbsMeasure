/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenBoundClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenCells
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenCellsGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenGlobalRpow

/-!
# The cell sums and the global bounds of the Green function of a domain for rows in the class

T. Bałaban, CMP 99 (1985), 389, (3.42) summed over the cells (p. 398, the remark after Lemma 2.1)
and (3.47), entries 1 and 2, for `G = (Δ_a↾Ω₀)⁻¹` under (3.35) on the plaquettes of `Ω₀` only
(p. 396), for every matrix of averages of the `1`-forms in `IsLevelBondRowsOn S`.

* `exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells_of_isLevelBondRowsOn`,
  `exists_norm_torusDiff_inv_torusHessianMatrixOn_mulVec_le_of_cells_of_isLevelBondRowsOn`: the
  value and gradient bounds on sources in the cell-weighted norms;
* `exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn`: (3.47).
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

**For rows in the class**:
`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells`, its
conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen
after `R` and `K_Q`. -/
theorem exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells_of_isLevelBondRowsOn
    [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (p₁ : ℕ)
    (R : ℕ) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C rmax : ℝ, 0 ≤ C ∧ 0 < rmax ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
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
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (T *ᵥ f) 0)
          (x, ν)‖ ≤
        C * B * layerScale L k Ω x ^ (p + 2) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr
      hb (ι := ι) (κ := κ) hL ha R hKQ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 16)
  refine ⟨C * (L : ℝ) ^ p₁ * layerSumConst (Fintype.card ι) L (μ / 16), μ / 16, by positivity,
    by positivity,
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + ((p₁ : ℝ) + 2)) * Real.log L / μ),
      ε₁, q₀, ν₀, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS
        hU Q q hqQ hQc p hp r₀
      hr₀ hr₀μ c Gm hGm f B r₁ hr₁ hf x ν ↦ ?_⟩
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
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS
        hU Q q hqQ hQc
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
    (fun y ↦ sum_exp_neg_layerDist_corner_le hgeom hϱ1 hsep hν16 hνr hcond y) c fu hf' x ν).1
  simp only [hAapp, hVapp] at key
  rw [hfJ] at key
  have hLp : (L : ℝ) ^ p.natAbs ≤ (L : ℝ) ^ p₁ :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hpn
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hC) hκ) hB0)
    (zpow_nonneg hℓx.le _)) (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**For rows in the class**:
`exists_norm_torusDiff_extend_inv_torusHessianMatrixOn_mulVec_le_of_cells`, its
conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen
after `R` and `K_Q`. -/
theorem exists_norm_torusDiff_inv_torusHessianMatrixOn_mulVec_le_of_cells_of_isLevelBondRowsOn
    [Nonempty ι]
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (p₁ : ℕ)
    (R : ℕ) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C rmax : ℝ, 0 ≤ C ∧ 0 < rmax ∧ ∃ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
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
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr
      hb (ι := ι) (κ := κ) hL ha R hKQ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 16)
  refine ⟨C * (L : ℝ) ^ p₁ * layerSumConst (Fintype.card ι) L (μ / 16), μ / 16, by positivity,
    by positivity,
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + ((p₁ : ℝ) + 2)) * Real.log L / μ),
      ε₁, q₀, ν₀, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS
        hU Q q hqQ hQc p hp r₀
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
    have h := H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS
        hU Q q hqQ hQc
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
/-- THE PRINT'S HYPOTHESIS: (3.35) on the plaquettes of `S = Ω₀` only (T. Bałaban, CMP 99
(1985), 389, p. 396).

**For rows in the class**:
`exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow`, its
conclusion for every `Q` in `IsLevelBondRowsOn S` at the print's averages of the gauge
functions, the radius `R`, the block constant `K_Q ≥ 0` and `|q| ≤ q₀`, the constants chosen
after `R` and `K_Q`. -/
theorem exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn
    [Nonempty ι] [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (γ₁ : ℝ)
    (R : ℕ) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ B₀ B₁ ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < ε₁ ∧ 0 < q₀ ∧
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
      ∀ q : ℝ, |q| ≤ q₀ →
      IsLevelBondRowsOn S L k Ω o (𝒰 U) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a R q KQ
        Q →
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L k Ω x ^ γ) →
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
        B₀ * F₀ * layerScale L k Ω x ^ (2 + γ) ∧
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
        B₁ * F₀ * layerScale L k Ω x ^ (1 + γ) := by
  obtain ⟨C, μ, hC, hμ, ϱ₀, ε₁, q₀, ν₀, hε₁, hq₀, H⟩ :=
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le_of_isLevelBondRowsOn b τ htr
      hb (ι := ι) (κ := κ) hL ha R hKQ
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hdlog : Real.log L ≤ Fintype.card ι * Real.log L := le_mul_of_one_le_left hlog hd1
  have hκ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4 / 2 / 2)
  have hc₀ : (0 : ℝ) < 2 + |γ₁| := by positivity
  refine ⟨C * (Real.exp (μ / 4 * Fintype.card ι) * Real.exp (μ / 4 * Fintype.card ι) *
      (L : ℝ) ^ (0 + 2) * (Real.exp (μ / 4 / 2 / 2 * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (μ / 4 / 2 / 2)) * Fintype.card ι) *
      Real.exp (2 * ((2 + |γ₁|) * Real.log L)),
    C * (Real.exp (μ / 4 * Fintype.card ι) * Real.exp (μ / 4 * Fintype.card ι) *
      (L : ℝ) ^ (0 + 1) * (Real.exp (μ / 4 / 2 / 2 * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (μ / 4 / 2 / 2)) * Fintype.card ι) *
      Real.exp (2 * ((2 + |γ₁|) * Real.log L)),
    max (max ϱ₀ 2) (1 + 64 * (Fintype.card ι + (2 + |γ₁|)) * Real.log L / μ), ε₁, q₀, ν₀,
    by positivity, by positivity, hε₁, hq₀,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep
      F hF U S hS hsepS hU Q q hqQ hQc γ hγ J F₀ hF₀ hJ x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ2 : (2 : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱμ : 1 + 64 * (Fintype.card ι + (2 + |γ₁|)) * Real.log L / μ ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hϱm : 64 * (Fintype.card ι + (2 + |γ₁|)) * Real.log L ≤ (ϱ - 1) * μ :=
    (div_le_iff₀ hμ).1 (by linarith only [hϱμ])
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2]
  have hϱμ0 : 0 ≤ (ϱ - 1) * μ := mul_nonneg (by linarith only [hϱ2]) hμ.le
  have hγl : 0 ≤ |γ₁| * Real.log L := mul_nonneg (abs_nonneg _) hlog
  have hθ : (2 + |γ₁|) * (Real.log L / (ϱ - 1)) ≤ μ / 4 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hϱ2])]
    linarith only [hϱm, hdlog, hlog, hγl, hϱμ0]
  have hq : ((0 + 2 : ℕ) : ℝ) * Real.log L ≤ μ / 4 / 2 / 2 * (ϱ - 1) := by
    push_cast
    linarith only [hϱm, hdlog, hlog, hγl]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 / 2 / 2 * (ϱ - 1) := by
    linarith only [hϱm, hdlog, hlog, hγl]
  have hq₂ : ((0 + 1 : ℕ) : ℝ) * Real.log L ≤ μ / 4 / 2 / 2 * (ϱ - 1) := by
    push_cast
    linarith only [hϱm, hdlog, hlog, hγl]
  obtain ⟨hg1, hg2⟩ := abs_le.1 hγ
  have hγ₂ : |((2 : ℕ) : ℝ) + γ| ≤ 2 + |γ₁| := by
    rw [abs_le]
    push_cast
    constructor <;> linarith only [hg1, hg2, le_abs_self γ₁, neg_abs_le γ₁]
  have hγ₃ : |((1 : ℕ) : ℝ) + γ| ≤ 2 + |γ₁| := by
    rw [abs_le]
    push_cast
    constructor <;> linarith only [hg1, hg2, le_abs_self γ₁, neg_abs_le γ₁]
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
    have h := (H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS
        hU Q q hqQ hQc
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
    have h := (H N K hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ₀ hsep F hF U S hS hsepS
        hU Q q hqQ hQc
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
        F₀ * layerScale L k Ω x' ^ γ := fun x' ν' ↦ by
    rw [hfdef]
    exact hJ x' ν'
  have hδ : (0 : ℝ) < μ / 4 := by positivity
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hf0 : ∀ (x' : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x', ν')‖ ≤
        F₀ * layerScale L k Ω x' ^ γ * Real.exp (-(0 * (fun _ ↦ (0 : ℝ)) x')) :=
    fun x' ν' ↦ (hf x' ν').trans_eq (by simp)
  have hw0 : ∀ y y' : ι → ZMod (towerSize L N K), (fun _ ↦ (0 : ℝ)) y ≤
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y y' + (fun _ ↦ (0 : ℝ)) y' :=
    fun y y' ↦ by
      simp only [add_zero]
      exact layerDist_nonneg hL0' y y'
  have h1 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T
    Prod.fst (p := 2) hC hδ hcell hc₀ hγ₂ le_rfl (fun _ ↦ 0) hw0 (by linarith only [hθ]) hq hsum f
    hF₀ hf0 (x, ν)
  rw [hTapp, hVapp, hfJ] at h1
  refine ⟨h1.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Nat.cast_ofNat]),
    fun μ' ↦ ?_⟩
  have h2 := norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn hgeom (by omega) hsep hϱ1 T₂
    (fun z ↦ z.1.1) (p := 1) hC hδ hcell₂ hc₀ hγ₃ le_rfl (fun _ ↦ 0) hw0 (by linarith only [hθ])
    hq₂ hsum f hF₀ hf0 ((x, ν), μ')
  rw [hT₂app, hVapp, hfJ] at h2
  exact h2.trans_eq (by simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Nat.cast_one])

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms
  exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_torusDiff_inv_torusHessianMatrixOn_mulVec_le_of_cells_of_isLevelBondRowsOn

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow_of_isLevelBondRowsOn

end LatticeGauge.Multiscale
