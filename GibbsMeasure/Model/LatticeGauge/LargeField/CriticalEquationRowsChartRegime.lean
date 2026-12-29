/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSecondOrder

/-!
# The transformation (47) at a solution of (128): the bounds (19)–(21)

T. Bałaban, CMP 102 (1985), 277, (19)–(21), (47), p. 299: applied to the critical configuration
`A₁′`, the transformation (47) gives `A₁′ - H D(A₁′) = (1 / iη) log U₁` with the bounds (19)–(21).
Here at the rows, from (136) at the scale `ε₁` of Proposition 6
(`exists_norm_covariantLaplacian_le_of_critical_of_scale`) and the chart regime
`exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette`.

## Main results

* `norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet`: the plaquette and current
  bounds of the class (14) with `D⋆ ∂U`.
* `exists_linearizingMap_sub_regime_of_critical_of_scale`: (19)–(21) for `A′ - H D(A′)` from (128),
  the Landau condition and the bounds of Proposition 6, with `|D⋆D A′|_{(-3)}` kept relative.
* `exists_norm_half_curl_le_covariantLaplacian_add_of_landau`: `|D⋆D A′|_{(-3)}` from
  `|Δ_{U₀} A′|_{(-3)}` and `‖A′‖` on the Landau gauge ((134)–(135), (140)).
* `exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer`: the rows of `Φ′(0)` are
  those of the averages `Qb` on the bonds of the levels.
* `exists_linearizingMap_sub_rows_of_landau`: on the Landau gauge, `A′ - H D(A′)` satisfies (20),
  (21), and (19) relative to `|Δ_{U₀} A′|_{(-3)}`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The class (14) with `D⋆ ∂U` gives the plaquette and current bounds** at `0 ≤ α ≤ 1`:
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and `‖π J(l)‖ ≤ (‖π‖ + 1) (1 + d) α ℓ(l)⁻³`, `J` the current
(`LargeField.domainRegularSet_plaquetteDivergence_subset_current`). -/
theorem norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet {A : Type*} [CStarAlgebra A]
    {L n K : ℕ} [NeZero L] [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
    {W : LatticeLink (ι → ZMod n) ι → unitary A} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (proj : A →L[ℂ] A)
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ) :
    (∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2) ∧
    ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (1 + Fintype.card ι) * α / layerScale L K Ω l.site ^ 3 := by
  have hL1 : 1 ≤ L := NeZero.one_le
  have hC0 : 0 < ‖proj‖ + 1 := by positivity
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) hα proj (C := ‖proj‖ + 1)
    (le_add_of_nonneg_right zero_le_one) hC0 hW
  have hc0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  refine ⟨norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW, fun l ↦ ?_⟩
  have h := norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
    (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
    (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hc0 (fun _ _ ↦ le_rfl) hWc l
  have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hα1
  have hle : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤
      (‖proj‖ + 1) * (1 + Fintype.card ι) * α := by
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤
          (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hα) hC0.le
      _ = (‖proj‖ + 1) * (1 + Fintype.card ι) * α := by ring
  exact h.trans (div_le_div_of_nonneg_right hle (pow_nonneg
    (layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site).le 3))

/-- For `ℓ > 0`, `a ≤ d + b + c`, `b ≤ C₂ (C_b Z) ℓ⁻³`, `c ≤ K₀ (K₁ α) (C_b Z) ℓ⁻³`,
`0 ≤ K₀ K₁`, `0 ≤ C_b Z` and `α ≤ 1`: `ℓ³ a ≤ ℓ³ d + (C₂ + K₀ K₁) C_b Z`. -/
theorem pow_three_mul_le_add_mul_of_le_add_add {ℓ a d b c C₂ K₀ K₁ Cb Zn α : ℝ} (hℓ : 0 < ℓ)
    (ha : a ≤ d + b + c) (hb : b ≤ C₂ * (Cb * Zn) * (ℓ ^ 3)⁻¹)
    (hc : c ≤ K₀ * (K₁ * α) * (Cb * Zn) * (ℓ ^ 3)⁻¹) (hK : 0 ≤ K₀ * K₁) (hV : 0 ≤ Cb * Zn)
    (hα1 : α ≤ 1) :
    ℓ ^ 3 * a ≤ ℓ ^ 3 * d + (C₂ + K₀ * K₁) * Cb * Zn := by
  have hℓ3 : 0 < ℓ ^ 3 := pow_pos hℓ 3
  have e1 : ℓ ^ 3 * (C₂ * (Cb * Zn) * (ℓ ^ 3)⁻¹) = C₂ * (Cb * Zn) := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hℓ3.ne', mul_one]
  have e2 : ℓ ^ 3 * (K₀ * (K₁ * α) * (Cb * Zn) * (ℓ ^ 3)⁻¹) = K₀ * (K₁ * α) * (Cb * Zn) := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hℓ3.ne', mul_one]
  have h4 : K₀ * (K₁ * α) ≤ K₀ * K₁ := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hα1 hK).trans_eq (mul_one _)
  calc ℓ ^ 3 * a ≤ ℓ ^ 3 * (d + b + c) := mul_le_mul_of_nonneg_left ha hℓ3.le
    _ = ℓ ^ 3 * d + ℓ ^ 3 * b + ℓ ^ 3 * c := by ring
    _ ≤ ℓ ^ 3 * d + C₂ * (Cb * Zn) + K₀ * K₁ * (Cb * Zn) :=
      add_le_add (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb hℓ3.le).trans_eq e1))
        (((mul_le_mul_of_nonneg_left hc hℓ3.le).trans_eq e2).trans
          (mul_le_mul_of_nonneg_right h4 hV))
    _ = ℓ ^ 3 * d + (C₂ + K₀ * K₁) * Cb * Zn := by ring

/-- **The rows of `Φ′(0)` are those of the averages on the bonds of the levels** (CMP 102 (1985),
277, (20), (75); CMP 99 (1985), 389, (3.15)–(3.16)): at a background with the layer bound, for the
chart `Φ` of the retained rows and the matrix `Q` of the line sums on the bonds of the levels,
`L^{d (K - j)} v(Φ′(0) B)` at the row `(j, b, a)` is `(Q v(B))` at `(retainedLevelBond j b, a)`,
`v(·)` the coordinates in `b.ofSelfAdjoint`. -/
theorem exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer {A : Type*}
    [CStarAlgebra A] [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A) (B : ScaledSup S)
        (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ),
      (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
          b.ofSelfAdjoint.repr (fderiv ℂ (fun Z : ScaledSup S ↦
            structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 B
              q.1.1 q.1.2) q.2 =
        (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun B ⟨r.1.1, r.1.2⟩) r.2)
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := by
  obtain ⟨α₀, hα₀, ν₁, ϱ₀, HF⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, ϱ₀, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb P _ S B q ↦ ?_⟩
  rw [HF N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW P S B]
  obtain ⟨⟨j, c⟩, i⟩ := q
  dsimp only
  -- the coordinates of a block-sum average of a field of level `K`
  have key : ∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A, ∀ i : κ,
      (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j x) (c.1, i) : ℝ) : ℂ) =
        ∑ c' : levelCoordIndex ι κ L N K, (LinearMap.toMatrix (levelBasis b K) (levelBasis b j)
          (towerBlockSumAverage contourFamily W j) (c.1, i) c' : ℂ) *
            (b.repr (x c'.1) c'.2 : ℂ) := by
    intro x i
    rw [← LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b j)]
    simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, levelBasis_repr_apply]
  have hrepr : b.ofSelfAdjoint.repr ((towerBlockSumAverage contourFamily W j
      (fun l ↦ realPart (ScaledSup.toFun B l)) c.1 : A) + Complex.I • (towerBlockSumAverage
        contourFamily W j (fun l ↦ imaginaryPart (ScaledSup.toFun B l)) c.1 : A)) i =
      (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j
          (fun l ↦ realPart (ScaledSup.toFun B l))) (c.1, i) : ℝ) : ℂ) +
        Complex.I * (((levelBasis b j).repr (towerBlockSumAverage contourFamily W j
          (fun l ↦ imaginaryPart (ScaledSup.toFun B l))) (c.1, i) : ℝ) : ℂ) := by
    rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.ofSelfAdjoint_repr_coe, Module.Basis.ofSelfAdjoint_repr_coe,
      levelBasis_repr_apply, levelBasis_repr_apply]
  rw [hrepr, key, key, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, mulVec,
    dotProduct, ← (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).sum_comp]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have h1 := pow_mul_retainedRowMatrix_apply hΩ b W Qb hQb (⟨j, c⟩, i) c'
  rw [retainedRowMatrix_apply] at h1
  dsimp only at h1
  change _ = Qb (retainedLevelBond hΩ j c, i) ((c'.1.site, c'.1.dir), c'.2) *
    b.ofSelfAdjoint.repr (ScaledSup.toFun B c'.1) c'.2
  rw [← h1, Module.Basis.ofSelfAdjoint_repr_apply]
  ring

/-- For nonnegative reals,
`3 B₀ C₁ B₃ ε + 2 d L B₀ C₁ ε ≤ (1 + 3 B₀ + 2 d L (B₀ + 1)) (1 + C₁ + C₁ B₃) ε`. -/
theorem mul_add_mul_le_mul_mul_mul_of_nonneg {B₀ C₁ B₃ ε d L : ℝ} (hB₀ : 0 ≤ B₀) (hC₁ : 0 ≤ C₁)
    (hB₃ : 0 ≤ B₃) (hε : 0 ≤ ε) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    3 * B₀ * C₁ * B₃ * ε + 2 * d * L * B₀ * C₁ * ε ≤
      (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε := by
  have key : (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε -
      (3 * B₀ * C₁ * B₃ * ε + 2 * d * L * B₀ * C₁ * ε) =
      ε * (1 + C₁ + C₁ * B₃ + 3 * B₀ + 3 * B₀ * C₁ + 2 * d * L * B₀ +
        2 * d * L * B₀ * C₁ * B₃ + 2 * d * L * (1 + C₁ + C₁ * B₃)) := by ring
  have h0 : 0 ≤ ε * (1 + C₁ + C₁ * B₃ + 3 * B₀ + 3 * B₀ * C₁ + 2 * d * L * B₀ +
      2 * d * L * B₀ * C₁ * B₃ + 2 * d * L * (1 + C₁ + C₁ * B₃)) := by positivity
  linarith only [key, h0]

/-- If `n₀ ≤ n + K n²` with `0 ≤ n ≤ r`, `n < X ≤ P Q ε`, `0 ≤ K` and `1 + K r ≤ E`, then
`n₀ < E P Q ε`. -/
theorem lt_mul_mul_mul_of_le_add_mul_sq {n₀ n r X Kv E P Q ε : ℝ} (h₀ : n₀ ≤ n + Kv * n ^ 2)
    (hn : 0 ≤ n) (hnr : n ≤ r) (hnX : n < X) (hXY : X ≤ P * Q * ε) (hKv : 0 ≤ Kv)
    (hE : 1 + Kv * r ≤ E) : n₀ < E * P * Q * ε := by
  have hpos : 0 < 1 + Kv * r := by
    have h := mul_nonneg hKv (hn.trans hnr)
    linarith only [h]
  have hY : 0 ≤ P * Q * ε := (hn.trans hnX.le).trans hXY
  have h1 : n + Kv * n ^ 2 ≤ n * (1 + Kv * r) := by
    calc n + Kv * n ^ 2 = n + Kv * n * n := by ring
      _ ≤ n + Kv * r * n :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hKv) hn)
      _ = n * (1 + Kv * r) := by ring
  calc n₀ ≤ n * (1 + Kv * r) := h₀.trans h1
    _ < X * (1 + Kv * r) := mul_lt_mul_of_pos_right hnX hpos
    _ ≤ P * Q * ε * (1 + Kv * r) := mul_le_mul_of_nonneg_right hXY hpos.le
    _ ≤ P * Q * ε * E := mul_le_mul_of_nonneg_left hE hY
    _ = E * P * Q * ε := by ring

/-- If `ℓ > 0`, `ℓ³ a ≤ ℓ³ d + C n + K n²`, `d ≤ C₃ P Q ε ℓ⁻³`, `0 ≤ n ≤ r`, `n ≤ P Q ε`,
`0 ≤ C`, `0 ≤ K` and `C₃ + C + K r ≤ E`, then `a ≤ E P Q ε ℓ⁻³`. -/
theorem le_mul_mul_mul_inv_pow_three_of_le_add_add {ℓ a d n r C₃ Ch Kc E P Q ε : ℝ}
    (hℓ : 0 < ℓ) (h₁ : ℓ ^ 3 * a ≤ ℓ ^ 3 * d + Ch * n + Kc * n ^ 2)
    (h₃ : d ≤ C₃ * P * Q * ε * (ℓ ^ 3)⁻¹) (hn : 0 ≤ n) (hnr : n ≤ r) (hnY : n ≤ P * Q * ε)
    (hCh : 0 ≤ Ch) (hKc : 0 ≤ Kc) (hE : C₃ + Ch + Kc * r ≤ E) :
    a ≤ E * P * Q * ε * (ℓ ^ 3)⁻¹ := by
  have hℓ3 : 0 < ℓ ^ 3 := pow_pos hℓ 3
  have hY : 0 ≤ P * Q * ε := hn.trans hnY
  have hd : ℓ ^ 3 * d ≤ C₃ * P * Q * ε := by
    calc ℓ ^ 3 * d ≤ ℓ ^ 3 * (C₃ * P * Q * ε * (ℓ ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h₃ hℓ3.le
      _ = C₃ * P * Q * ε := by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hℓ3.ne', mul_one]
  have hn2 : Kc * n ^ 2 ≤ Kc * r * n := by
    calc Kc * n ^ 2 = Kc * n * n := by ring
      _ ≤ Kc * r * n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnr hKc) hn
  have h4 : Ch * n + Kc * r * n ≤ (Ch + Kc * r) * (P * Q * ε) := by
    calc Ch * n + Kc * r * n = (Ch + Kc * r) * n := by ring
      _ ≤ (Ch + Kc * r) * (P * Q * ε) :=
        mul_le_mul_of_nonneg_left hnY (add_nonneg hCh (mul_nonneg hKc (hn.trans hnr)))
  have h5 : C₃ * P * Q * ε + (Ch + Kc * r) * (P * Q * ε) ≤ E * P * Q * ε := by
    calc C₃ * P * Q * ε + (Ch + Kc * r) * (P * Q * ε) = (C₃ + Ch + Kc * r) * (P * Q * ε) := by
          ring
      _ ≤ E * (P * Q * ε) := mul_le_mul_of_nonneg_right hE hY
      _ = E * P * Q * ε := by ring
  have hsum : ℓ ^ 3 * a ≤ E * P * Q * ε := by
    linarith only [h₁, hd, hn2, h4, h5]
  rw [← div_eq_mul_inv, le_div_iff₀ hℓ3, mul_comm]
  exact hsum

/-- If `ℓ > 0`, `ℓ³ a ≤ ℓ³ d + K n²`, `d ≤ C₃ P Q ε ℓ⁻³`, `0 ≤ n ≤ r`, `n ≤ P Q ε`, `0 ≤ K` and
`C₃ + K r ≤ E`, then `a ≤ E P Q ε ℓ⁻³`. -/
theorem le_mul_mul_mul_inv_pow_three_of_le_add {ℓ a d n r C₃ Kc E P Q ε : ℝ} (hℓ : 0 < ℓ)
    (h₁ : ℓ ^ 3 * a ≤ ℓ ^ 3 * d + Kc * n ^ 2) (h₃ : d ≤ C₃ * P * Q * ε * (ℓ ^ 3)⁻¹)
    (hn : 0 ≤ n) (hnr : n ≤ r) (hnY : n ≤ P * Q * ε) (hKc : 0 ≤ Kc) (hE : C₃ + Kc * r ≤ E) :
    a ≤ E * P * Q * ε * (ℓ ^ 3)⁻¹ :=
  le_mul_mul_mul_inv_pow_three_of_le_add_add (Ch := 0) hℓ (by rw [zero_mul, add_zero]; exact h₁)
    h₃ hn hnr hnY le_rfl hKc (by rw [add_zero]; exact hE)

section Regime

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

include htr hb in
/-- **The transformation (47) at a solution of (128): the bounds (19)–(21)** (T. Bałaban, CMP 102
(1985), 277, (19)–(21), (47), (128)–(136), p. 299): a REDUCTION to (128). In the setting of
`exists_norm_covariantLaplacian_le_of_critical_of_scale`, `A₀ = A′ - H D(A′)` has `Φ(A₀) = Φ′(0) A′`
((48)), `‖A₀‖ ≤ ‖A′‖ + K_v ‖A′‖²`, `ℓ³ |½ Cᴴ C v(A₀)|` at most that of `A′` plus `K_c ‖A′‖²`,
`ℓ³ |Δ_{U₀} v(A₀)| ≤ C₃ (1 + 3 B₀ + 2 d L (B₀ + 1)) (1 + C₁ + C₁ B₃) ε₁ + K_l ‖A′‖²` and
`R D⋆ v(A₀) = 0` (`exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette`). -/
theorem exists_linearizingMap_sub_regime_of_critical_of_scale [Nonempty ι]
    [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₃ Kv Kc Kl : ℝ, 0 ≤ C₃ ∧ 0 ≤ Kv ∧ 0 ≤ Kc ∧ 0 ≤ Kl ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ,
    0 < r₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A'
            (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
          (torusHessianMatrix b τᵣ W *ᵥ x) r
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
        ∀ B₀ C₁ B₃ ε₁ Bv : ℝ, 0 ≤ B₀ → 0 ≤ C₁ → 0 ≤ B₃ → α ≤ ε₁ →
        ‖A'‖ ≤ 3 * B₀ * C₁ * B₃ * ε₁ + 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ →
        (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
          (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv) →
        Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
        ∀ A₀ : ScaledSup S, A₀ = A' - H (Dl A') →
        Φ A₀ = fderiv ℂ Φ 0 A' ∧ ‖A₀‖ ≤ ‖A'‖ + Kv * ‖A'‖ ^ 2 ∧
        (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω y ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
          layerScale L K Ω y ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ x) (y, ν)‖ +
            Kc * ‖A'‖ ^ 2) ∧
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω z ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) z‖ ≤
            C₃ * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ +
              Kl * ‖A'‖ ^ 2) ∧
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  obtain ⟨C₉, hC₉, r₀, αs₁, ϱs₁, νs₁, hr₀, hαs₁, HU⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_scale b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  obtain ⟨Kv, Kc, Kl, r₃, εs, εJs, ϱs₂, νs₂, hKv, hKc, hKl, hr₃, hεs, hεJs, HC⟩ :=
    exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  have hCπ : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨C₉, Kv, Kc, Kl, hC₉, hKv, hKc, hKl, min r₀ r₃,
    min αs₁ (min εs (min 1 (εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι))))), max ϱs₁ ϱs₂,
    max νs₁ νs₂, lt_min hr₀ hr₃, lt_min hαs₁ (lt_min hεs (lt_min one_pos (div_pos hεJs hCπ))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' x f hLan hfx B₀ C₁ B₃ ε₁ Bv hB₀ hC₁ hB₃ hαε hA'ε hv hBv A₀ hA₀
  have hα1 : α ≤ αs₁ := hαα.trans (min_le_left _ _)
  have hαε' : α ≤ εs := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαone : α ≤ 1 :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαJ : α ≤ εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεJ : (‖proj‖ + 1) * (1 + Fintype.card ι) * α ≤ εJs := by
    rw [le_div_iff₀ hCπ, mul_comm] at hαJ
    exact hαJ
  have hWJ := norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hαone proj hW
  have hc := HC N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
    hαε' hWJ.1 ((‖proj‖ + 1) * (1 + Fintype.card ι) * α) (mul_nonneg hCπ.le hα) hεJ hWJ.2 Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' (mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _)))
    A₀ hA₀
  have hu := HU N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hα1
    hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' (hA'.trans_le (min_le_left _ _)) hLan hfx
    B₀ C₁ B₃ ε₁ Bv hB₀ hC₁ hB₃ hαε hA'ε hv hBv
  refine ⟨hc.1, hc.2.1, hc.2.2.1, fun z ν ↦ ?_, ?_⟩
  · have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) z
    have h2 := hu z ν
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 3)] at h2
    exact (hc.2.2.2.1 z ν).trans (add_le_add ((mul_comm _ _).trans_le h2) le_rfl)
  · rw [mulVec_mulVec, hc.2.2.2.2, ← mulVec_mulVec]
    exact hLan

include htr hb in
/-- **`|D⋆D A′|_{(-3)}` from `|Δ_{U₀} A′|_{(-3)}` on the Landau gauge** (T. Bałaban, CMP 102 (1985),
277, (134)–(135), (140), pp. 298–299, read for `A′` itself): with the constants chosen before the
volume, in the class (14) at `0 ≤ α ≤ α_*`, for `Z` in the space (43) with `R D⋆ v(Z) = 0`,
`ℓ³ |½ Cᴴ C v(Z)| ≤ ℓ³ |Δ_{U₀} v(Z)_ν| + C ‖Z‖`: by (135) and (140),
`D⋆D = Δ_{U₀} - D P D⋆ + 𝒦` on the Landau gauge, with `D P D⋆` from the gradients
(`exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad`) and the curvature term
`𝒦` from the values (`norm_euclideanField_curvatureTerm_adjointColour_le_of_inv`). -/
theorem exists_norm_half_curl_le_covariantLaplacian_add_of_landau [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ αs ϱs : ℝ, ∃ νs : ℕ, 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
      ∀ Z : ScaledSup S,
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2) = 0 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω y ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
          layerScale L K Ω y ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun Z ⟨s.1, ν⟩) s.2) y‖ + C * ‖Z‖ := by
  obtain ⟨C₂, lam₀, εs, ϱs, νs, hC₂, hlam₀, hεs, HP⟩ :=
    exists_norm_torusDiff_one_sub_landau_conjTranspose_mulVec_le_of_grad b τ htr hb
      (ι := ι) (κ := κ) (L := L) (by omega) ha (-2)
  have hK : 0 ≤ Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) *
      (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) := by positivity
  have hCb : 0 ≤ (Fintype.card κ : ℝ) *
      ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := by positivity
  refine ⟨(C₂ + Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
      ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) *
      (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)) * (Fintype.card κ *
        ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖),
    mul_nonneg (add_nonneg hC₂ hK) hCb, min εs 1, max ϱs 2, νs, lt_min hεs one_pos,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Q' hQ' D hD Rℓ hRℓ S hS Z hLan y ν ↦ ?_⟩
  subst hRℓ hD hQ'
  have hL1 : 1 ≤ L := by omega
  have hV : 0 ≤ (Fintype.card κ : ℝ) *
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) * ‖Z‖ :=
    mul_nonneg hCb (norm_nonneg _)
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hptv := norm_euclideanField_repr_toFun_le_of_covariantGradScaling b Ω W S hS Z
  have hptg := norm_euclideanField_torusDiffMatrix_repr_toFun_le b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb Ω W S hS Z
  have hid := conjTranspose_torusDiffMatrix_mul_mulVec_apply_eq_of_landau (L := L) (k := K)
    (Ω := Ω) (fun l ↦ 𝒜 (W l)) _ a hLan y ν
  have hP := HP N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ ((le_max_left _ _).trans hϱ)
    hΩ.separated_of_one_le W α hα (hαα.trans (min_le_left _ _)) hWp 0 le_rfl hlam₀.le y
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2) _ hV
    (fun y' ν' μ' ↦ by
      rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, _root_.zpow_ofNat]
      exact hptg y' ν' μ') y ν
  rw [show ((-2 : ℤ) - 1) = -3 by norm_num, zero_mul, neg_zero, Real.exp_zero, mul_one,
    _root_.zpow_neg, _root_.zpow_ofNat] at hP
  have hc := norm_euclideanField_curvatureTerm_adjointColour_le_of_inv b τ htr hb
    hΩ.isMultiscaleGeometry ((le_max_right _ _).trans hϱ) hΩ.separated_of_one_le W hα hWp hV
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2) (fun y' μ' ↦ hptv (y', μ')) y ν
  have key : ∀ {p q r s : EuclideanSpace ℂ κ}, s = p + q - r → ‖p‖ ≤ ‖s‖ + ‖q‖ + ‖r‖ := by
    intro p q r s h
    have h' : p = s - q + r := by
      rw [h]
      abel
    rw [h']
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hsplit := key hid
  exact pow_three_mul_le_add_mul_of_le_add_add
    (layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) y) hsplit hP hc hK hV
    ((hαα.trans (min_le_right _ _)))

include htr hb in
/-- **The transformation (47) on the Landau gauge: (20), (21), and (19) relative to
`|Δ_{U₀} A′|`** (T. Bałaban, CMP 102 (1985), 277, (19)–(21), (47), (134)–(140), p. 299, read for
every `A′` of the ball): with the constants chosen before the volume, in the class (14) at
`0 ≤ α ≤ α_*`, for `A′` in the space (43) with `‖A′‖ < r₀` and `R D⋆ v(A′) = 0`, the field
`A₀ = A′ - H D(A′)` has `‖A₀‖ ≤ ‖A′‖ + K_v ‖A′‖²`, `L^{d (K - j)} v(Φ(A₀)) = Qb v(A′)` on the
retained rows, `R D⋆ v(A₀) = 0`, `ℓ³ |½ Cᴴ C v(A₀)| ≤ ℓ³ |Δ_{U₀} v(A′)| + C ‖A′‖ + K_c ‖A′‖²` and
`ℓ³ |Δ_{U₀} v(A₀)| ≤ ℓ³ |Δ_{U₀} v(A′)| + K_l ‖A′‖²`. -/
theorem exists_linearizingMap_sub_rows_of_landau [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kv Ch Kc Kl : ℝ, 0 ≤ Kv ∧ 0 ≤ Ch ∧ 0 ≤ Kc ∧ 0 ≤ Kl ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ,
    0 < r₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        ∀ A₀ : ScaledSup S, A₀ = A' - H (Dl A') →
        ‖A₀‖ ≤ ‖A'‖ + Kv * ‖A'‖ ^ 2 ∧
        (∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) *
              b.ofSelfAdjoint.repr (Φ A₀ q.1.1 q.1.2) q.2 =
            (Qb *ᵥ x) (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) ∧
        Rℓ *ᵥ (Dᴴ *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) = 0 ∧
        (∀ (y : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω y ^ 3 * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨r.1.1, r.1.2⟩) r.2) (y, ν)‖ ≤
          layerScale L K Ω y ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A' ⟨s.1, ν⟩) s.2) y‖ + Ch * ‖A'‖ + Kc * ‖A'‖ ^ 2) ∧
        ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω z ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A₀ ⟨s.1, ν⟩) s.2) z‖ ≤
          layerScale L K Ω z ^ 3 * ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
            torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ b.ofSelfAdjoint.repr
              (ScaledSup.toFun A' ⟨s.1, ν⟩) s.2) z‖ + Kl * ‖A'‖ ^ 2 := by
  obtain ⟨Kv, Kc, Kl, r₃, εs, εJs, ϱs₂, νs₂, hKv, hKc, hKl, hr₃, hεs, hεJs, HC⟩ :=
    exists_retainedLift_linearizingMap_sub_regime_covariantGrad_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Ch, hCh, αs₃, ϱs₃, νs₃, hαs₃, HB⟩ :=
    exists_norm_half_curl_le_covariantLaplacian_add_of_landau b τ htr hb (ι := ι) (κ := κ) hL ha
  obtain ⟨α₀, hα₀, ν₁, ϱ₀, HR⟩ :=
    exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer (ι := ι) b (L := L)
      (by omega)
  have hCπ : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨Kv, Ch, Kc, Kl, hKv, hCh, hKc, hKl, r₃,
    min εs (min 1 (min αs₃ (min α₀ (εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)))))),
    max ϱs₂ (max ϱs₃ ϱ₀), max νs₂ (max νs₃ ν₁), hr₃,
    lt_min hεs (lt_min one_pos (lt_min hαs₃ (lt_min hα₀ (div_pos hεJs hCπ)))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl H A' hA' x hLan A₀ hA₀
  have hαε : α ≤ εs := hαα.trans (min_le_left _ _)
  have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ αs₃ :=
    hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα0 : α ≤ α₀ := hαα.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hαJ : α ≤ εJs / ((‖proj‖ + 1) * (1 + Fintype.card ι)) := hαα.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hεJ : (‖proj‖ + 1) * (1 + Fintype.card ι) * α ≤ εJs := by
    rw [le_div_iff₀ hCπ, mul_comm] at hαJ
    exact hαJ
  have hWJ := norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hαone proj hW
  have hc := HC N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    hαε hWJ.1 ((‖proj‖ + 1) * (1 + Fintype.card ι) * α) (mul_nonneg hCπ.le hα) hεJ hWJ.2 Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS A' (mem_ball_zero_iff.2 hA') A₀ hA₀
  have hΦ : Φ A₀ = fderiv ℂ Φ 0 A' := hc.1
  refine ⟨hc.2.1, fun q ↦ ?_, ?_, fun y ν ↦ ?_, fun z ν ↦ hc.2.2.2.1 z ν⟩
  · rw [hΦ]
    exact HR N K Mc (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
      (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) W α hα hα0 hWJ.1 Qb hQb S A' q
  · rw [mulVec_mulVec, hc.2.2.2.2, ← mulVec_mulVec]
    exact hLan
  · have h2 := HB N K Mc (((le_max_left _ _).trans (le_max_right _ _)).trans hN) ϱ Ω hΩ
      (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ) W α hα hα3 hW Q' hQ' D hD Rℓ hRℓ
      S hS A' hLan y ν
    exact (hc.2.2.1 y ν).trans (add_le_add h2 le_rfl)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_of_critical_of_scale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_linearizingMap_sub_regime_of_critical_of_scale

/-- info:
'LatticeGauge.Multiscale.pow_three_mul_le_add_mul_of_le_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pow_three_mul_le_add_mul_of_le_add_add

/-- info:
'LatticeGauge.Multiscale.exists_norm_half_curl_le_covariantLaplacian_add_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_half_curl_le_covariantLaplacian_add_of_landau

/-- info:
'LatticeGauge.Multiscale.exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer

/-- info:
'LatticeGauge.Multiscale.mul_add_mul_le_mul_mul_mul_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_mul_le_mul_mul_mul_of_nonneg

/-- info:
'LatticeGauge.Multiscale.lt_mul_mul_mul_of_le_add_mul_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.lt_mul_mul_mul_of_le_add_mul_sq

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_mul_inv_pow_three_of_le_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_mul_mul_mul_inv_pow_three_of_le_add_add

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_mul_inv_pow_three_of_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_mul_mul_mul_inv_pow_three_of_le_add

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_sub_rows_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_linearizingMap_sub_rows_of_landau
