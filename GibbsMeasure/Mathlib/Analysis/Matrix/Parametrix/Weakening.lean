/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.UniformLimit
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix

/-!
# Weakened random-walk expansions

Let the cubes `κ` (a finite type) carry parameters `s : κ → 𝕜`, and let each cube index `i` of a
walk weaken the finite set `X i ⊆ κ` (in the sources, the cubes `□ ⊂ □̃_i`). The **weight** of a
walk `ω = (ω₀, …, ωₙ)` is

`s_ω = ∏_{c ∈ X_ω} s c`,  `X_ω = ⋃_{k = 1}^n X ω_k` (the first cube is omitted),

(`Parametrix.walkWeight`, `Parametrix.walkSupport`), and the **weakened expansion** of a left
factor `D A⁻¹` of an inverse with walk expansion `A⁻¹ = ∑_ω G_ω` is `∑_ω s_ω D G_ω` (Dimock I
(102)–(104), Dimock II (139)–(140); the weakened walk propagators of the QED3 manuscript, §11).
It interpolates between the localized parametrix and the inverse: at `s = 1` it is `D A⁻¹`
(`Matrix.tsum_walkWeight_one_smul`), and at `s = 0`, when every `X i` is nonempty, only the walks
of length zero survive and it is `D ∑ P` (`Matrix.tsum_walkWeight_zero_smul`).

The expansion converges absolutely, with the same bounds, under any weights `σ ω` with
`‖σ ω‖ ≤ ρ^{|ω|}` and `ρ q < 1` (`Matrix.summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le`,
and the column form); `|s c| ≤ r` with `r ≥ 1` and `#X i ≤ K` gives `ρ = r^K`
(`Parametrix.norm_walkWeight_le`), and `|s c| ≤ 1` (in particular `s ∈ [0, 1]^κ`) gives `ρ = 1`
and the bound `C / (1 - q)` of the inverse itself. Over `ℂ` every entry of the weakened expansion
is **analytic in `s`** on the polydisc `‖s‖ < r` whenever `r^K q < 1`
(`Matrix.analyticOnNhd_tsum_walkWeight_smul_apply`): each walk term is a monomial in `s`, and the
shells are dominated by a geometric series. This is how the sources take `|s_□| ≤ M^{1/2}` and
pay with half the `M⁻¹` of each step.
-/

@[expose] public section

open scoped NNReal

namespace Parametrix

variable {ι κ 𝕜 : Type*} [DecidableEq κ]

/-- The cubes weakened along a walk, `X_ω = ⋃_{k = 1}^n X ω_k`; the first cube is omitted. -/
def walkSupport (X : ι → Finset κ) {n : ℕ} (ω : Fin (n + 1) → ι) : Finset κ :=
  Finset.univ.biUnion fun k : Fin n ↦ X (ω k.succ)

/-- The weight `s_ω = ∏_{c ∈ X_ω} s c` of a walk. -/
def walkWeight [CommMonoid 𝕜] (X : ι → Finset κ) (s : κ → 𝕜) {n : ℕ} (ω : Fin (n + 1) → ι) : 𝕜 :=
  ∏ c ∈ walkSupport X ω, s c

theorem card_walkSupport_le {X : ι → Finset κ} {K : ℕ} (hK : ∀ i, (X i).card ≤ K) {n : ℕ}
    (ω : Fin (n + 1) → ι) : (walkSupport X ω).card ≤ K * n :=
  Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun k _ ↦ hK (ω k.succ)).trans (by simp [mul_comm])

@[simp]
theorem walkWeight_one [CommMonoid 𝕜] (X : ι → Finset κ) {n : ℕ} (ω : Fin (n + 1) → ι) :
    walkWeight X (1 : κ → 𝕜) ω = 1 := by
  simp [walkWeight]

@[simp]
theorem walkWeight_of_length_zero [CommMonoid 𝕜] (X : ι → Finset κ) (s : κ → 𝕜)
    (ω : Fin 1 → ι) : walkWeight X s ω = 1 := by
  simp [walkWeight, walkSupport]

/-- At `s = 0` a walk of positive length has weight zero when every `X i` is nonempty. -/
theorem walkWeight_zero [CommMonoidWithZero 𝕜] {X : ι → Finset κ} (hX : ∀ i, (X i).Nonempty)
    {n : ℕ} (ω : Fin (n + 2) → ι) : walkWeight X (0 : κ → 𝕜) ω = 0 := by
  obtain ⟨c, hc⟩ := hX (ω (0 : Fin (n + 1)).succ)
  exact Finset.prod_eq_zero (Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, hc⟩) rfl

/-- `|s c| ≤ r` with `r ≥ 1` and `#X i ≤ K` give `|s_ω| ≤ r^{K |ω|}`. -/
theorem norm_walkWeight_le [NormedField 𝕜] {X : ι → Finset κ} {K : ℕ} (hK : ∀ i, (X i).card ≤ K)
    {s : κ → 𝕜} {r : ℝ} (hr : 1 ≤ r) (hs : ∀ c, ‖s c‖ ≤ r) {n : ℕ} (ω : Fin (n + 1) → ι) :
    ‖walkWeight X s ω‖ ≤ (r ^ K) ^ n := by
  rw [walkWeight, norm_prod, ← pow_mul]
  calc ∏ c ∈ walkSupport X ω, ‖s c‖ ≤ ∏ _c ∈ walkSupport X ω, r :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ hs c
    _ = r ^ (walkSupport X ω).card := Finset.prod_const r
    _ ≤ r ^ (K * n) := pow_le_pow_right₀ hr (card_walkSupport_le hK ω)

/-- `|s c| ≤ 1` (e.g. `s ∈ [0, 1]^κ`) gives `|s_ω| ≤ 1`. -/
theorem norm_walkWeight_le_one [NormedField 𝕜] (X : ι → Finset κ) {s : κ → 𝕜}
    (hs : ∀ c, ‖s c‖ ≤ 1) {n : ℕ} (ω : Fin (n + 1) → ι) : ‖walkWeight X s ω‖ ≤ 1 := by
  rw [walkWeight, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ hs c

end Parametrix

namespace Matrix

open Parametrix

variable {ι κ l m n X Y R 𝕜 : Type*}

theorem weightedRowNorm_sum_map_norm_smul_le [Fintype ι] [Fintype m] [Fintype n]
    [NormedField 𝕜] [SeminormedAddCommGroup R] [NormedSpace 𝕜 R] {w : m → n → ℝ≥0}
    {σ : ι → 𝕜} {ρ : ℝ≥0} (hσ : ∀ c, ‖σ c‖₊ ≤ ρ) (M : ι → Matrix m n R) :
    weightedRowNorm w (∑ c, (σ c • M c).map (‖·‖)) ≤
      ρ * weightedRowNorm w (∑ c, (M c).map (‖·‖)) := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  simp_rw [nnnorm_sum_map_norm_apply, Matrix.smul_apply]
  calc ∑ j, w i j * ∑ c, ‖σ c • M c i j‖₊ ≤ ∑ j, w i j * ∑ c, ρ * ‖M c i j‖₊ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (Finset.sum_le_sum fun c _ ↦
          (nnNorm_smul_le _ _).trans (mul_le_mul_left (hσ c) _)) _
    _ = ρ * ∑ j, w i j * ‖(∑ c, (M c).map (‖·‖)) i j‖₊ := by
        simp_rw [nnnorm_sum_map_norm_apply, ← Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ ρ * weightedRowNorm w (∑ c, (M c).map (‖·‖)) :=
        mul_le_mul_right (sum_le_weightedRowNorm i) _

theorem weightedColNorm_sum_map_norm_smul_le [Fintype ι] [Fintype m] [Fintype n]
    [NormedField 𝕜] [SeminormedAddCommGroup R] [NormedSpace 𝕜 R] {w : m → n → ℝ≥0}
    {σ : ι → 𝕜} {ρ : ℝ≥0} (hσ : ∀ c, ‖σ c‖₊ ≤ ρ) (M : ι → Matrix m n R) :
    weightedColNorm w (∑ c, (σ c • M c).map (‖·‖)) ≤
      ρ * weightedColNorm w (∑ c, (M c).map (‖·‖)) := by
  refine weightedColNorm_le_iff.2 fun j ↦ ?_
  simp_rw [nnnorm_sum_map_norm_apply, Matrix.smul_apply]
  calc ∑ i, w i j * ∑ c, ‖σ c • M c i j‖₊ ≤ ∑ i, w i j * ∑ c, ρ * ‖M c i j‖₊ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_right (Finset.sum_le_sum fun c _ ↦
          (nnNorm_smul_le _ _).trans (mul_le_mul_left (hσ c) _)) _
    _ = ρ * ∑ i, w i j * ‖(∑ c, (M c).map (‖·‖)) i j‖₊ := by
        simp_rw [nnnorm_sum_map_norm_apply, ← Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ ρ * weightedColNorm w (∑ c, (M c).map (‖·‖)) :=
        mul_le_mul_right (sum_le_weightedColNorm j) _

section Shell

variable [Fintype m] [Fintype n] [NormedField 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  [CompleteSpace R] {γ : ℕ → Type*} [∀ k, Fintype (γ k)] {w : m → n → ℝ≥0} {C q a ρ : ℝ≥0}

/-- **Weighted shell sums converge with the same bounds**: if the majorant of the `k`-th shell
of `f` has weighted row norm at most `C qᵏ` and the weights satisfy `‖σ ω‖ ≤ a ρ^{|ω|}` with
`ρ q < 1`, then `∑_ω σ ω f ω` converges absolutely and its weighted row norm is at most
`a C / (1 - ρ q)`. -/
theorem summable_and_weightedRowNorm_tsum_smul_le_of_shell (hw0 : ∀ i j, w i j ≠ 0)
    {f : (k : ℕ) × γ k → Matrix m n R}
    (hf : ∀ k, weightedRowNorm w (∑ c, (f ⟨k, c⟩).map (‖·‖)) ≤ C * q ^ k)
    {σ : (k : ℕ) × γ k → 𝕜} (hσ : ∀ ω, ‖σ ω‖₊ ≤ a * ρ ^ ω.1) (hρq : ρ * q < 1) :
    Summable (fun ω ↦ σ ω • f ω) ∧ weightedRowNorm w (∑' ω, σ ω • f ω) ≤ a * C / (1 - ρ * q) := by
  have hshell : ∀ k, weightedRowNorm w (∑ c, (σ ⟨k, c⟩ • f ⟨k, c⟩).map (‖·‖)) ≤
      a * C * (ρ * q) ^ k := fun k ↦
    (weightedRowNorm_sum_map_norm_smul_le (fun c ↦ hσ ⟨k, c⟩) _).trans (by
      calc a * ρ ^ k * weightedRowNorm w (∑ c, (f ⟨k, c⟩).map (‖·‖))
          ≤ a * ρ ^ k * (C * q ^ k) := mul_le_mul_of_nonneg_left (hf k) zero_le
        _ = a * C * (ρ * q) ^ k := by ring)
  have hs : Summable fun ω ↦ σ ω • f ω :=
    summable_sigma_of_sum_norm_apply_le (fun k i j ↦ ((a * C * (ρ * q) ^ k / w i j : ℝ≥0) : ℝ))
      (fun k i j ↦ by
        have h := (nnnorm_le_weightedRowNorm_div i j (hw0 i j)).trans
          (div_le_div_of_nonneg_right (hshell k) zero_le)
        rw [nnnorm_sum_map_norm_apply] at h
        have h' := NNReal.coe_le_coe.2 h
        push_cast at h'
        exact h')
      fun i j ↦ NNReal.summable_coe.2 (by
        simp_rw [div_eq_mul_inv]
        exact ((NNReal.summable_geometric hρq).mul_left _).mul_right _)
  exact ⟨hs, weightedRowNorm_le_of_hasSum_sigma hw0 hs.hasSum hρq hshell⟩

end Shell

section Weakened

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [NormedField 𝕜] [NormedRing R]
  [NormedSpace 𝕜 R] {w : X → X → ℝ≥0} {w' : Y → X → ℝ≥0} {C q ρ : ℝ≥0}

/-- The walks of length `k` of a weakened left factor contribute at most `C (ρ q)ᵏ` when
`‖σ‖ ≤ ρᵏ` on them, in the weighted row norm. -/
theorem weightedRowNorm_sum_map_norm_smul_mul_walkProd_le (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {k : ℕ} {σ : (Fin (k + 1) → ι) → 𝕜}
    (hσ : ∀ c, ‖σ c‖₊ ≤ ρ ^ k) :
    weightedRowNorm w' (∑ c : Fin (k + 1) → ι, (σ c • (D * walkProd P T c)).map (‖·‖)) ≤
      C * (ρ * q) ^ k := by
  refine (weightedRowNorm_sum_map_norm_smul_le hσ _).trans ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_right ((weightedRowNorm_sum_map_norm_mul_walkProd_le hw' D P T k).trans
    (mul_le_mul' hD (pow_le_pow_left₀ zero_le hT k))) _

/-- The walks of length `k` of a weakened left factor contribute at most `C (ρ q)ᵏ`, column form. -/
theorem weightedColNorm_sum_map_norm_smul_mul_walkProd_le (hw' : ∀ y x z, w' y z ≤ w' y x * w x z)
    (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedColNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedColNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {k : ℕ} {σ : (Fin (k + 1) → ι) → 𝕜}
    (hσ : ∀ c, ‖σ c‖₊ ≤ ρ ^ k) :
    weightedColNorm w' (∑ c : Fin (k + 1) → ι, (σ c • (D * walkProd P T c)).map (‖·‖)) ≤
      C * (ρ * q) ^ k := by
  refine (weightedColNorm_sum_map_norm_smul_le hσ _).trans ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_right ((weightedColNorm_sum_map_norm_mul_walkProd_le hw' D P T k).trans
    (mul_le_mul' hD (pow_le_pow_left₀ zero_le hT k))) _

/-- Entrywise, the walks of length `k` of a weakened left factor are at most
`C (ρ q)ᵏ / w' y x`. -/
theorem sum_norm_smul_mul_walkProd_apply_le (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) {k : ℕ} {σ : (Fin (k + 1) → ι) → 𝕜}
    (hσ : ∀ c, ‖σ c‖₊ ≤ ρ ^ k) (y : Y) (x : X) :
    ∑ c : Fin (k + 1) → ι, ‖(σ c • (D * walkProd P T c)) y x‖ ≤
      ((C * (ρ * q) ^ k / w' y x : ℝ≥0) : ℝ) := by
  have h := (nnnorm_le_weightedRowNorm_div y x (hw0' y x)).trans (div_le_div_of_nonneg_right
    (weightedRowNorm_sum_map_norm_smul_mul_walkProd_le hw' D P T hD hT hσ) zero_le)
  rw [nnnorm_sum_map_norm_apply] at h
  have h' := NNReal.coe_le_coe.2 h
  push_cast at h'
  exact h'

variable [CompleteSpace R]

/-- **The weakened walk expansion converges absolutely, with the same bounds** (Dimock I (103),
II (140)), row form. If `‖∑ |D P|‖_{w'} ≤ C`, `‖∑ |T|‖_w ≤ q` and the walk weights satisfy
`‖σ ω‖ ≤ ρ^{|ω|}` with `ρ q < 1`, then `∑_ω σ ω D G_ω` converges absolutely and its weighted
row norm is at most `C / (1 - ρ q)`. -/
theorem summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hρq : ρ * q < 1)
    {σ : (k : ℕ) × (Fin (k + 1) → ι) → 𝕜} (hσ : ∀ ω, ‖σ ω‖₊ ≤ ρ ^ ω.1) :
    Summable (fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦ σ ω • (D * walkProd P T ω.2)) ∧
      weightedRowNorm w' (∑' ω : (k : ℕ) × (Fin (k + 1) → ι), σ ω • (D * walkProd P T ω.2)) ≤
        C / (1 - ρ * q) := by
  have h := summable_and_weightedRowNorm_tsum_smul_le_of_shell hw0' (a := 1)
    (f := fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦ D * walkProd P T ω.2)
    (fun k ↦ (weightedRowNorm_sum_map_norm_mul_walkProd_le hw' D P T k).trans
      (mul_le_mul' hD (pow_le_pow_left₀ zero_le hT k))) (fun ω ↦ by rw [one_mul]; exact hσ ω) hρq
  rwa [one_mul] at h

/-- **The weakened walk expansion converges absolutely, with the same bounds**, column form. -/
theorem summable_and_weightedColNorm_tsum_smul_mul_walkProd_le (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedColNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedColNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hρq : ρ * q < 1)
    {σ : (k : ℕ) × (Fin (k + 1) → ι) → 𝕜} (hσ : ∀ ω, ‖σ ω‖₊ ≤ ρ ^ ω.1) :
    Summable (fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦ σ ω • (D * walkProd P T ω.2)) ∧
      weightedColNorm w' (∑' ω : (k : ℕ) × (Fin (k + 1) → ι), σ ω • (D * walkProd P T ω.2)) ≤
        C / (1 - ρ * q) := by
  have hentry : ∀ k y x, ∑ c : Fin (k + 1) → ι, ‖(σ ⟨k, c⟩ • (D * walkProd P T c)) y x‖ ≤
      ((C * (ρ * q) ^ k / w' y x : ℝ≥0) : ℝ) := fun k y x ↦ by
    have h := (nnnorm_le_weightedColNorm_div y x (hw0' y x)).trans (div_le_div_of_nonneg_right
      (weightedColNorm_sum_map_norm_smul_mul_walkProd_le hw' D P T hD hT
        fun c ↦ hσ ⟨k, c⟩) zero_le)
    rw [nnnorm_sum_map_norm_apply] at h
    have h' := NNReal.coe_le_coe.2 h
    push_cast at h'
    exact h'
  have hs : Summable (fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦ σ ω • (D * walkProd P T ω.2)) :=
    summable_sigma_of_sum_norm_apply_le (fun k y x ↦ ((C * (ρ * q) ^ k / w' y x : ℝ≥0) : ℝ))
      hentry fun y x ↦ NNReal.summable_coe.2 (by
        simp_rw [div_eq_mul_inv]
        exact ((NNReal.summable_geometric hρq).mul_left C).mul_right _)
  exact ⟨hs, weightedColNorm_le_of_hasSum_sigma hw0' hs.hasSum hρq fun k ↦
    weightedColNorm_sum_map_norm_smul_mul_walkProd_le hw' D P T hD hT fun c ↦ hσ ⟨k, c⟩⟩

variable [DecidableEq κ]

omit [Fintype ι] [Fintype Y] [CompleteSpace R] in
/-- **At `s = 1` the weakened expansion is the full expansion.** -/
theorem tsum_walkWeight_one_smul (X' : ι → Finset κ) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    {G : Matrix Y X R} (h : HasSum (fun ω : (k : ℕ) × (Fin (k + 1) → ι) ↦
      D * walkProd P T ω.2) G) :
    ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), walkWeight X' (1 : κ → 𝕜) ω.2 • (D * walkProd P T ω.2) =
      G := by
  simpa using h.tsum_eq

omit [Fintype Y] [CompleteSpace R] in
/-- **At `s = 0` the weakened expansion is the parametrix** (Dimock I (104)): when every `X i` is
nonempty only the walks of length zero survive, and `∑_ω 0_ω D G_ω = D ∑ P`. -/
theorem tsum_walkWeight_zero_smul {X' : ι → Finset κ} (hX : ∀ i, (X' i).Nonempty)
    (D : Matrix Y X R) (P T : ι → Matrix X X R) :
    ∑' ω : (k : ℕ) × (Fin (k + 1) → ι), walkWeight X' (0 : κ → 𝕜) ω.2 • (D * walkProd P T ω.2) =
      D * ∑ i, P i := by
  rw [tsum_eq_sum (s := Finset.univ.map ⟨Sigma.mk 0, sigma_mk_injective⟩)]
  · rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, walkWeight_of_length_zero, one_smul]
    rw [← Matrix.mul_sum, sum_walkProd, pow_zero, Matrix.mul_one]
  · rintro ⟨_ | k, ω⟩ hω
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ ω)) hω
    · change walkWeight X' (0 : κ → 𝕜) ω • (D * walkProd P T ω) = 0
      rw [walkWeight_zero hX ω, zero_smul]

end Weakened

section Analytic

variable [Fintype ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype κ] [DecidableEq κ]
  [NormedRing R] [NormedSpace ℂ R] [CompleteSpace R] {w : X → X → ℝ≥0} {w' : Y → X → ℝ≥0}
  {C q : ℝ≥0}

/-- **The weakened expansion is analytic in the weakening parameters** (Dimock I §2.5, II (B)).
If `‖∑ |D P|‖_{w'} ≤ C`, `‖∑ |T|‖_w ≤ q`, every `X i` has at most `K` cubes and `r^K q < 1` with
`r ≥ 1`, then every entry of `∑_ω s_ω D G_ω` is analytic in `s` on the polydisc `‖s‖ < r`. -/
theorem analyticOnNhd_tsum_walkWeight_smul_apply (hw0' : ∀ y x, w' y x ≠ 0)
    (hw' : ∀ y x z, w' y z ≤ w' y x * w x z) (D : Matrix Y X R) (P T : ι → Matrix X X R)
    (hD : weightedRowNorm w' (∑ i, (D * P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (X' : ι → Finset κ) {K : ℕ}
    (hK : ∀ i, (X' i).card ≤ K) {r : ℝ≥0} (hr : 1 ≤ r) (hrq : r ^ K * q < 1) (y : Y) (x : X) :
    AnalyticOnNhd ℂ (fun s : κ → ℂ ↦
      (∑' ω : (k : ℕ) × (Fin (k + 1) → ι), walkWeight X' s ω.2 • (D * walkProd P T ω.2)) y x)
      (Metric.ball 0 r) := by
  have hσ : ∀ s ∈ Metric.ball (0 : κ → ℂ) r, ∀ {k : ℕ} (c : Fin (k + 1) → ι),
      ‖walkWeight X' s c‖₊ ≤ (r ^ K) ^ k := fun s hs k c ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    push_cast
    refine norm_walkWeight_le hK (by exact_mod_cast hr) (fun i ↦ ?_) c
    exact (norm_le_pi_norm s i).trans (mem_ball_zero_iff.1 hs).le
  set F : ℕ → (κ → ℂ) → R := fun k s ↦
    (∑ c : Fin (k + 1) → ι, walkWeight X' s c • (D * walkProd P T c)) y x
  have hF : ∀ k, F k = fun s ↦
      ∑ c : Fin (k + 1) → ι, walkWeight X' s c • (D * walkProd P T c) y x :=
    fun k ↦ funext fun s ↦ by simp [F, Matrix.sum_apply]
  have hFan : ∀ k, AnalyticOnNhd ℂ (F k) (Metric.ball 0 r) := fun k ↦ by
    rw [hF]
    refine Finset.analyticOnNhd_fun_sum _ fun c _ z _ ↦ ?_
    exact (show AnalyticAt ℂ (fun s : κ → ℂ ↦ walkWeight X' s c) z from
      Finset.analyticAt_fun_prod _ fun i _ ↦
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) i).analyticAt z).smul
      analyticAt_const
  have hFb : ∀ k, ∀ s ∈ Metric.ball (0 : κ → ℂ) r,
      ‖F k s‖ ≤ ((C * (r ^ K * q) ^ k / w' y x : ℝ≥0) : ℝ) := fun k s hs ↦ by
    rw [hF]
    refine (norm_sum_le _ _).trans (le_of_eq_of_le ?_
      (sum_norm_smul_mul_walkProd_apply_le hw0' hw' D P T hD hT (hσ s hs) y x))
    simp [Matrix.smul_apply]
  have hb : Summable fun k ↦ ((C * (r ^ K * q) ^ k / w' y x : ℝ≥0) : ℝ) :=
    NNReal.summable_coe.2 (by
      simp_rw [div_eq_mul_inv]
      exact ((NNReal.summable_geometric hrq).mul_left C).mul_right _)
  refine (analyticOnNhd_tsum_of_summable Metric.isOpen_ball hFan hb hFb).congr
    Metric.isOpen_ball fun s hs ↦ ?_
  have hsum := (summable_and_weightedRowNorm_tsum_smul_mul_walkProd_le hw0' hw' D P T hD hT hrq
    (σ := fun ω ↦ walkWeight X' s ω.2) fun ω ↦ hσ s hs ω.2).1
  have : RegularSpace (Matrix Y X R) := inferInstanceAs (RegularSpace (Y → X → R))
  have hg := hsum.hasSum.sigma fun k ↦ hasSum_fintype fun c : Fin (k + 1) → ι ↦
    walkWeight X' s c • (D * walkProd P T c)
  exact (Pi.hasSum.1 (Pi.hasSum.1 hg y) x).tsum_eq

end Analytic

end Matrix
