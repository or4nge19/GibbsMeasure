/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBondNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineMassRowsNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# The print's line sums on a domain are in the class

T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.19) and (3.115) on `Ω₀ = S`, under (3.35) on the
plaquettes of `Ω₀` only (p. 396): the rows of the print's averages (the carrier's tower block-sum
averages of the contour family over the block average (0.4) of CMP 109) on the bonds of the levels
meeting a domain `S` are in `IsLevelBondRowsOn S` at the cell kernel of the gauge averages, when the
plaquette bound holds only within `rP ℓ(y)` of the sites `y` of positive layer.

* `exists_isLevelBondRowsOn_towerLevelLineSum_of_near`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Instance

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- **The print's line sums on a domain are in the class, from the plaquettes near the positive
layers**: for `L ≥ 3` there is `K_Q ≥ 0` and for every `q > 0` there are `α₁ > 0`, `ϱ₂`, `r_Q` and
`ν₁`, bound before the volume, the depth, the geometry, the separation, the order of the
directions, the background and the domain, such that at every background `W` with
`‖W(∂p) - 1‖ ≤ α₁ ℓ(p)⁻²` on the plaquettes within `rP ℓ(y)` of a site `y` of positive layer,
`rP ≥ r_Q`, and every domain `S` containing exactly the sites whose corners it contains, the rows
of the print's averages on the bonds of the levels meeting `S` are in `IsLevelBondRowsOn S` at the
cell kernel of the gauge averages, at `R = 2 (d + 1) L`: `read` and `near` from
`exists_towerLevelLineSum_rows_of_near`, `entry` from
`exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near`, `ward` from
`exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_near` with `Q' G'² Q'*` invertible on `S`
(`exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near`). -/
theorem exists_isLevelBondRowsOn_towerLevelLineSum_of_near [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ : ℝ, 0 ≤ KQ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ rQ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (rP : ℝ), rQ ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
    ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsLevelBondRowsOn S L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
        a (2 * (Fintype.card ι + 1) * L) q KQ Q := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨rE, hrE, HE⟩ := exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near
    (ι := ι) (A := A) hL
  obtain ⟨rW, hrW, HW⟩ := exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_near
    (ι := ι) (κ := κ) (by omega : 2 ≤ L) b (τ := τᵣ) hτ hb
  obtain ⟨_γ, _CK, ϱ₆, ε₆, -, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  obtain ⟨χ, hχ, Hχ⟩ := exists_norm_sq_le_sum_repr_sq b
  have hnb : 0 ≤ ∑ a, ‖b a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Fintype.card κ * (χ * 4 * ∑ a, ‖b a‖), by positivity, fun q hq ↦ ?_⟩
  obtain ⟨α₂, ϱ₃, rQ', ν₂, hα₂, H213⟩ :=
    exists_towerLevelLineSum_rows_of_near b τ htr hb (ι := ι) (κ := κ) hL hq
  obtain ⟨ε₀, hε₀, h1, h2, h3, h4, -⟩ := exists_pos_rowCompare_smallness (ι := ι) A L
    (lt_min hrE hrW) (f := fun _ : ℝ ↦ (0 : ℝ)) continuous_const rfl (c := 1) one_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = stepBlockSumConst ι A L *
      (2 + (2 * Fintype.card ι * (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * π *
        (Fintype.card ι + 1) ^ 2))) * ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity))
      hε₀.le) (by positivity)
  have hdE : (Fintype.card ι : ℝ) * E ≤ 1 := by
    rw [hEdef]
    exact h4.le
  have hE1 : E ≤ 1 := le_trans (le_mul_of_one_le_left hE0 hd1) hdE
  have h13 : 1 + 3 * E ≤ 4 := by linarith only [hE1]
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = min (min α₂ ε₆) (ε₀ / (L : ℝ) ^ 2) := ⟨_, rfl⟩
  have hα : 0 < α := by
    rw [hαdef]
    exact lt_min (lt_min hα₂ hε₆) (div_pos hε₀ (pow_pos hL0 2))
  have hα2 : α ≤ α₂ := by rw [hαdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hα6 : α ≤ ε₆ := by rw [hαdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε : (L : ℝ) ^ 2 * α ≤ ε₀ := by
    rw [hαdef]
    exact (le_div_iff₀' (pow_pos hL0 2)).1 (min_le_right _ _)
  refine ⟨α, max (max ϱ₃ ϱ₆) ((((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1) * L),
    max (max rQ' (4 * ((Fintype.card ι : ℝ) + 1) * L)) (((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1),
    max ν₂ (2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1)), hα,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W rP hrP hW S hS' hSc Q hQ ↦ ?_⟩
  subst hQ
  have hNν : ν₂ ≤ N := (le_max_left _ _).trans hN
  have hNb : 2 * ((2 * Fintype.card ι + 3) * L + 1) + 2 * (8 * Fintype.card ι + 6 + 1) ≤ N :=
    (le_max_right _ _).trans hN
  have hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    (by omega : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ N).trans
      (Nat.le_mul_of_pos_left N (by omega))
  have hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N := by omega
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱQ : (((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) +
      1) * L ≤ ϱ := (le_max_right _ _).trans hϱ
  have hrQ : rQ' ≤ rP := ((le_max_left _ _).trans (le_max_left _ _)).trans hrP
  have hrP6 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hrP
  have hrPs : ((Fintype.card ι : ℝ) + 1) * (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) +
      1 ≤ rP := (le_max_right _ _).trans hrP
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hC' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hε (by positivity)).trans h1.le
  have hρ' : 2 * ((L : ℝ) ^ 2 * α) < stepCompareRadius ι A L := by linarith only [hε, h2]
  have hεr' : 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) < rE :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε (by positivity)) (h3.trans_le (min_le_left _ _))
  have hE' : stepBlockSumConst ι A L * (2 + (2 * Fintype.card ι *
      (((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
      ((L : ℝ) ^ 2 * α) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E := by
    rw [hEdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε
      (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity))) (by positivity)
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  have hR1 : (Fintype.card ι : ℝ) + 1 ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have hd : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by positivity
    rw [hRc]
    calc (Fintype.card ι : ℝ) + 1 = ((Fintype.card ι : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((Fintype.card ι : ℝ) + 1) * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL3]) hd
      _ = 2 * ((Fintype.card ι : ℝ) + 1) * L := by ring
  have h213 := H213 N K k Ω hgeom hkK hNν ϱ hϱ3 hsep o ho ho' W rP hrQ
    (fun p hp ↦ (hW p hp).trans (div_le_div_of_nonneg_right hα2 (sq_nonneg _))) _ rfl
  have hK := ((H6 N K k Ω hgeom hkK (hsepr hϱ6) o ho ho' contourFamily
    isContourChoice_contourFamily W α hα.le hα6 rP hrP6 hW).2 S hS').1
  have hsingle : ∀ (c' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (e : selfAdjoint A),
      (L : ℝ) ^ (Fintype.card ι * (c'.1.1.1 : ℕ)) *
        ‖(towerBlockSumAverageNormalized contourFamily W (K - (c'.1.1.1 : ℕ)) (Pi.single l e)
          ⟨towerIndex L N K (K - (c'.1.1.1 : ℕ)) c'.1.1.2, c'.1.2⟩ : A)‖ ≤ 4 * ‖e‖ := by
    intro c' l e
    have h := HE N K hN1 hkK Ω hgeom.nested hsep (s := 8 * Fintype.card ι + 6) (by omega) hN2
      hϱQ W hα.le hrPs hW hC' hρ' hεr' hE' hdE c' (Pi.single l e)
    have hpair : blockPairSum (towerIndex L N K (K - (c'.1.1.1 : ℕ)))
        (fun l' ↦ ‖(Pi.single l e : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
          l'‖) ⟨towerIndex L N K (K - (c'.1.1.1 : ℕ)) c'.1.1.2, c'.1.2⟩ ≤ ‖e‖ := by
      refine (blockPairSum_norm_single_le (towerIndex L N K (K - (c'.1.1.1 : ℕ))) l e _).trans ?_
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _
    have hP : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * (c'.1.1.1 : ℕ)) := by positivity
    have h2' := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair
      (inv_nonneg.2 hP.le)) (by linarith only [hE0]))
    refine (mul_le_mul_of_nonneg_left h2' hP.le).trans ((Eq.le ?_).trans
      (mul_le_mul_of_nonneg_right h13 (norm_nonneg _)))
    rw [mul_left_comm, mul_inv_cancel_left₀ hP.ne']
  refine ⟨fun c x hx ↦ towerLevelLineSum_block_eq_zero_of_lt_dist b hkK W rfl hR1
      ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩ x hx,
    fun c ↦ (h213.2 ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩).imp
      fun Wc hWc v ↦ ?_,
    fun c x ↦ norm_towerLevelLineSum_block_le_of_single b hχ.le (fun z ↦ (Hχ z).2) hkK W rfl
      ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩ (B := 4) (by norm_num)
      (hsingle ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩) x,
    HW N K hN1 hkK hgeom hsep W hα.le hε h1.le (h3.trans_le (min_le_right _ _))
      (s := 8 * Fintype.card ι + 6) (by omega) hϱQ hrPs hW hSc rfl a hK⟩
  have hv := hWc v
  simp only [levelLineSumMatrix_mulVec] at hv ⊢
  exact hv

end Instance

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_isLevelBondRowsOn_towerLevelLineSum_of_near

end LatticeGauge.Multiscale
