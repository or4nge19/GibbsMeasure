/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCovariantGlue
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchBox

/-!
# The patches of layer `0` of the covariant multiscale slice

The cells of layer `0` are single sites and the line sums of level `0` are coordinates, so a patch
whose cube has layer `0` takes the local field `0`, with the per-patch bound of the slice and no
hypothesis on the background.

* `torusDist_le_mul_of_val_sub_lt`: the `ℓ¹` diameter of a cube;
* `sum_ite_div_norm_sq_le_sum_corner_of_level_zero`: the near bonds of a patch of level `0`
  against a bond term;
* `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_level_zero`,
  `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_layer_zero`: the patches of
  level `0`, and of level `1` whose cube has layer `0`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

omit [LinearOrder ι] in
/-- **The `ℓ¹` diameter of a cube**: two sites with offsets less than `R` from `p` are within
`d (R - 1)`. -/
theorem torusDist_le_mul_of_val_sub_lt {p x y : ι → ZMod n} {R : ℕ}
    (hx : ∀ μ, (x μ - p μ).val < R) (hy : ∀ μ, (y μ - p μ).val < R) :
    torusDist x y ≤ Fintype.card ι * ((R - 1 : ℕ) : ℝ) := by
  unfold torusDist
  calc ∑ ν, (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ) ≤ ∑ _ν : ι, ((R - 1 : ℕ) : ℝ) :=
        sum_le_sum fun ν _ ↦ Nat.cast_le.2 (by
          have h : (Int.cast (((x ν - p ν).val : ℤ) - ((y ν - p ν).val : ℤ)) : ZMod n) =
              x ν - y ν := by
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
            ring
          refine (natAbs_valMinAbs_le_of_intCast_eq h).trans ?_
          have h1 := hx ν
          have h2 := hy ν
          rcases Int.natAbs_eq (((x ν - p ν).val : ℤ) - ((y ν - p ν).val : ℤ)) with h3 | h3 <;>
            omega)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The near bonds of an admissible patch of level `0`** are bonds of level `0` of layer `0`,
whose line sums are their coordinates: `∑_{near} ℓ⁻² ‖v‖² ≤ ∑_{near c₀} ∑_μ G 0 c₀ μ` once
`2 ‖v(y, μ)‖² ≤ G 0 y μ` on the bonds of level `0`, `G ≥ 0`. -/
theorem sum_ite_div_norm_sq_le_sum_corner_of_level_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) {o : List ι} {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {c : ι → ZMod n} (hc : blockCorner L 0 c = c) (hadm : IsAdmissiblePatch L k Ω 0 c)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG0 : ∀ i y μ, 0 ≤ G i y μ)
    (hG : ∀ y μ, 2 * (if IsLevelBond univ L k Ω 0 y μ then
        levelBondWeight (Fintype.card ι) L 0 1 * ‖levelLineSum o L 0 U A y μ‖ ^ 2 else 0) ≤
      G 0 y μ) :
    ∑ μ, ∑ x, (if IsNearBlock L 0 c (blockCorner L 0 x) ∧
        IsNearBlock L 0 c (blockCorner L 0 (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) ≤
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L 0 c₀ = c₀),
        (if IsNearBlock L 0 c c₀ then ∑ μ, G 0 c₀ μ else 0) := by
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦ by
    funext ν
    simp [blockCorner]
  have hlay : ∀ x, IsNearBlock L 0 c (blockCorner L 0 x) → layer k Ω x = 0 := fun x hx ↦ by
    have h := (hadm x fun ν ↦ (val_sub_nearBase_lt_of_isNearBlock hgeom h3 (Nat.zero_le k) hc hx
      ν).trans_le (by norm_num)).1
    omega
  have hbt : ∀ (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (z : ι → ZMod n), blockTransport o L 0 V z = 1 := fun V z ↦ by
    have h0 : axialWord o (fun μ ↦ (((z μ - blockCorner L 0 z μ).val : ℕ) : ℤ)) = [] :=
      List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
    rw [blockTransport, h0, pathHolonomy_nil]
  have hline : ∀ y μ, levelLineSum o L 0 U A y μ = euclideanField A (y, μ) := fun y μ ↦ by
    simp [levelLineSum, hbc, hbt, lineTransport_zero, sum_filter]
  have hbond : ∀ x μ, IsNearBlock L 0 c (blockCorner L 0 x) →
      IsNearBlock L 0 c (blockCorner L 0 (x + Pi.single μ 1)) → IsLevelBond univ L k Ω 0 x μ := by
    intro x μ hx hx'
    have e1 : (L ^ 0) • (Pi.single μ 1 : ι → ZMod n) = Pi.single μ 1 := by
      rw [pow_zero, one_smul]
    refine ⟨hbc x, fun z hz ↦ ?_, fun z hz ↦ ?_, Or.inl (hlay x hx), Or.inl (mem_univ _)⟩
    · rw [hbc] at hz
      rw [hz, hlay x hx]
    · rw [hbc, e1] at hz
      rw [hz, hlay _ hx']
  have hterm : ∀ μ x, (if IsNearBlock L 0 c (blockCorner L 0 x) ∧
        IsNearBlock L 0 c (blockCorner L 0 (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) ≤
      if IsNearBlock L 0 c x then G 0 x μ else 0 := by
    intro μ x
    by_cases h : IsNearBlock L 0 c (blockCorner L 0 x) ∧
        IsNearBlock L 0 c (blockCorner L 0 (x + Pi.single μ 1))
    · have hx := h.1
      rw [hbc] at hx
      rw [ite_eq_left h, ite_eq_left hx]
      have hℓ : layerScale L k Ω x = 1 := by
        rw [layerScale, hlay x h.1, pow_zero]
      have h2 := hG x μ
      rw [ite_eq_left (hbond x μ h.1 h.2), hline] at h2
      simp only [levelBondWeight, pow_zero, one_pow, div_one, one_mul] at h2
      rw [hℓ, one_pow, inv_one, one_mul]
      nlinarith [sq_nonneg ‖euclideanField A (x, μ)‖]
    · rw [ite_eq_right h]
      split_ifs
      · exact hG0 0 x μ
      · exact le_rfl
  have hf : univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L 0 c₀ = c₀) = univ := by
    ext z
    simp [hbc]
  calc _ ≤ ∑ μ, ∑ x, (if IsNearBlock L 0 c x then G 0 x μ else 0) :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hterm μ x
    _ = ∑ x, (if IsNearBlock L 0 c x then ∑ μ, G 0 x μ else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        by_cases h : IsNearBlock L 0 c x <;> simp [h]
    _ = _ := by rw [hf]

/-- **The local field `0` of an admissible patch of level `0`**: with the conclusion of
`exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner`, no hypothesis on the background
(the cells of layer `0` are single sites; the near bonds are bonds of level `0`). -/
theorem exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_level_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} {j : ℕ} (hj0 : j = 0)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                  IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then ∑ μ, (G j c₀ μ + (if 1 ≤ j then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
                    G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (j - 1) c' = c' ∧
                    blockCorner L j c' = c₀), G (j - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) := by
  subst hj0
  have h3 : 3 * L ^ k < n := by
    have := Nat.one_le_pow k L hgeom.one_le
    omega
  have hG0 : ∀ i y μ, 0 ≤ G i y μ := fun i y μ ↦
    le_trans (by unfold levelBondWeight; positivity) (hG i y μ)
  have hb := sum_ite_div_norm_sq_le_sum_corner_of_level_zero (o := o) (U := U) hgeom h3 hc hadm A
    G hG0 fun y μ ↦ le_trans (le_add_of_nonneg_right (by positivity)) (hG 0 y μ)
  refine ⟨0, fun c₁ _ _ ↦ by simp, ?_⟩
  have h10 : ¬ (1 ≤ 0) := by omega
  simp only [ite_eq_right h10, add_zero, ite_self, sum_const_zero, Pi.zero_apply, map_zero,
    sub_zero]
  refine hb.trans ?_
  have hT0 : 0 ≤ ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L 0 c₀ = c₀),
      (if IsNearBlock L 0 c c₀ then ∑ μ, G 0 c₀ μ else 0) :=
    sum_nonneg fun c₀ _ ↦ by
      split_ifs
      · exact sum_nonneg fun μ _ ↦ hG0 0 c₀ μ
      · exact le_rfl
  have hK : 4 ≤ patchConst (Fintype.card ι) L := by
    have h1 : (0 : ℝ) ≤ 8 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ Fintype.card ι := by
      positivity
    have h2 := localConst_nonneg (Fintype.card ι)
    unfold patchConst
    nlinarith [mul_nonneg h1 h2]
  have hX : 1 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hgeom.one_le)
    nlinarith
  have key : ∀ a X C E T V b : ℝ, 1 ≤ a → 1 ≤ X → 0 ≤ C → 0 ≤ E → 0 ≤ T → 0 ≤ V → 0 ≤ b →
      T ≤ a * (X * (2 * C + E + T)) + b * V := by
    intro a X C E T V b ha hX hC hE hT hV hb
    have hY0 : 0 ≤ 2 * C + E + T := by linarith
    have h1 : 2 * C + E + T ≤ X * (2 * C + E + T) := le_mul_of_one_le_left hY0 hX
    have h2 : X * (2 * C + E + T) ≤ a * (X * (2 * C + E + T)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hY0) ha
    nlinarith [mul_nonneg hb hV]
  exact key _ _ _ _ _ _ _ (by nlinarith [sq_nonneg κ₀, (by positivity : (0 : ℝ) ≤
      64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
        (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)]) hX
    (by positivity) (by positivity) hT0 (by positivity) (by positivity)

/-- **The local field `0` of an admissible patch of level `1` whose cube has layer `0`**: with the
conclusion of `exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner`, no hypothesis on
the background (its near bonds are bonds of level `0`, read by the fine term). -/
theorem exists_sum_layerTransport_eq_zero_and_sum_ite_div_le_sum_corner_of_layer_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} {j : ℕ} (hj1 : j = 1)
    (hjk : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hz : ∀ y : ι → ZMod n, (∀ ν, (y ν - nearBase L j c ν).val < 4 * L ^ j) → layer k Ω y = 0)
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (G : ℕ → (ι → ZMod n) → ι → ℝ)
    (hG : ∀ i y μ, 2 * (if IsLevelBond univ L k Ω i y μ then
        levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2 else 0) +
      2 * (4 * Fintype.card ι * (Fintype.card ι + 1) * (L : ℝ) ^ 2 * κ₀) ^ 2 *
        (if IsLevelBond univ L k Ω i y μ then (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 else 0) ≤
        G i y μ) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
          ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                  IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
              ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
                  euclideanField A (x, ν)) -
                ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
                  euclideanField A (x, μ))‖ ^ 2 else 0) +
              8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
                  ‖euclideanField A (y, ν)‖ ^ 2 else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then ∑ μ, (G j c₀ μ + (if 1 ≤ j then
                  ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
                    blockCorner L (j - 1) y' = y' ∧ blockCorner L j y' = c₀),
                    G (j - 1) (y' + (s * L ^ (j - 1)) • (Pi.single μ 1 : ι → ZMod n)) μ
                  else 0)) else 0) +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L j c₀ = c₀),
                (if IsNearBlock L j c c₀ then (if 1 ≤ j then ∑ μ, ∑ c' ∈ univ.filter
                  (fun c' : ι → ZMod n ↦ blockCorner L (j - 1) c' = c' ∧
                    blockCorner L j c' = c₀), G (j - 1) c' μ else 0) else 0))) +
        2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) := by
  subst hj1
  have hL : 0 < L := hgeom.one_le
  have h3 : 3 * L ^ k < n := by
    have := Nat.one_le_pow k L hL
    omega
  have hG0 : ∀ i y μ, 0 ≤ G i y μ := fun i y μ ↦
    le_trans (by unfold levelBondWeight; positivity) (hG i y μ)
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦ by
    funext ν
    simp [blockCorner]
  have hnear : ∀ x, IsNearBlock L 1 c (blockCorner L 1 x) → layer k Ω x = 0 := fun x hx ↦
    hz x fun ν ↦ (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hjk hc hx ν).trans_le
      (Nat.mul_le_mul_right _ (by norm_num))
  have hbt : ∀ (V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (z : ι → ZMod n), blockTransport o L 0 V z = 1 := fun V z ↦ by
    have h0 : axialWord o (fun μ ↦ (((z μ - blockCorner L 0 z μ).val : ℕ) : ℤ)) = [] :=
      List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
    rw [blockTransport, h0, pathHolonomy_nil]
  have hline : ∀ y μ, levelLineSum o L 0 U A y μ = euclideanField A (y, μ) := fun y μ ↦ by
    simp [levelLineSum, hbc, hbt, lineTransport_zero, sum_filter]
  have hterm : ∀ μ x, (if IsNearBlock L 1 c (blockCorner L 1 x) ∧
        IsNearBlock L 1 c (blockCorner L 1 (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖euclideanField A (x, μ)‖ ^ 2 else 0) ≤
      if IsNearBlock L 1 c (blockCorner L 1 x) then G 0 x μ else 0 := by
    intro μ x
    by_cases h : IsNearBlock L 1 c (blockCorner L 1 x) ∧
        IsNearBlock L 1 c (blockCorner L 1 (x + Pi.single μ 1))
    · rw [ite_eq_left h, ite_eq_left h.1]
      have e1 : (L ^ 0) • (Pi.single μ 1 : ι → ZMod n) = Pi.single μ 1 := by
        rw [pow_zero, one_smul]
      have hb : IsLevelBond univ L k Ω 0 x μ := by
        refine ⟨hbc x, fun z hz ↦ ?_, fun z hz ↦ ?_, Or.inl (hnear x h.1), Or.inl (mem_univ _)⟩
        · rw [hbc] at hz
          rw [hz, hnear x h.1]
        · rw [hbc, e1] at hz
          rw [hz, hnear _ h.2]
      have h2 : 2 * (if IsLevelBond univ L k Ω 0 x μ then levelBondWeight (Fintype.card ι) L 0 1 *
          ‖levelLineSum o L 0 U A x μ‖ ^ 2 else 0) ≤ G 0 x μ :=
        le_trans (le_add_of_nonneg_right (by positivity)) (hG 0 x μ)
      rw [ite_eq_left hb, hline] at h2
      simp only [levelBondWeight, pow_zero, one_pow, div_one, one_mul] at h2
      rw [layerScale, hnear x h.1, pow_zero, one_pow, inv_one, one_mul]
      nlinarith [sq_nonneg ‖euclideanField A (x, μ)‖]
    · rw [ite_eq_right h]
      split_ifs
      · exact hG0 0 x μ
      · exact le_rfl
  have key : ∀ a X C E H T V b Y : ℝ, 1 ≤ a → 1 ≤ X → 0 ≤ C → 0 ≤ E → 0 ≤ H → 0 ≤ T →
      0 ≤ V → 0 ≤ b → Y ≤ T → Y ≤ a * (X * (2 * C + E + H + T)) + b * V := by
    intro a X C E H T V b Y ha hX hC hE hH hT hV hb hY
    have hY0 : 0 ≤ 2 * C + E + H + T := by linarith
    have h1 : 2 * C + E + H + T ≤ X * (2 * C + E + H + T) := le_mul_of_one_le_left hY0 hX
    have h2 : X * (2 * C + E + H + T) ≤ a * (X * (2 * C + E + H + T)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hY0) ha
    nlinarith [mul_nonneg hb hV]
  have hK : 4 ≤ patchConst (Fintype.card ι) L := by
    have h1 : (0 : ℝ) ≤ 8 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ Fintype.card ι := by
      positivity
    have h2 := localConst_nonneg (Fintype.card ι)
    unfold patchConst
    nlinarith [mul_nonneg h1 h2]
  have hX : 1 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hgeom.one_le)
    nlinarith
  refine ⟨0, fun c₁ _ _ ↦ by simp, key _ _ _ _ _ _ _ _ _ (by nlinarith [(by positivity :
      (0 : ℝ) ≤ 64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
        (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)]) hX
    (by positivity) (by positivity) ?_ ?_ (by positivity) (by positivity) ?_⟩
  · exact sum_nonneg fun c₀ _ ↦ ite_nonneg (sum_nonneg fun μ _ ↦ add_nonneg (hG0 _ _ _)
      (ite_nonneg (mul_nonneg (by positivity) (sum_nonneg fun s _ ↦ sum_nonneg fun y' _ ↦
        hG0 _ _ _)) le_rfl)) le_rfl
  · exact sum_nonneg fun c₀ _ ↦ ite_nonneg (ite_nonneg (sum_nonneg fun μ _ ↦ sum_nonneg
      fun c' _ ↦ hG0 _ _ _) le_rfl) le_rfl
  have e0 : ∀ x μ, euclideanField A (x, μ) - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
      ((0 : (ι → ZMod n) → 𝔼) (x + Pi.single μ 1)) - (0 : (ι → ZMod n) → 𝔼) x) =
      euclideanField A (x, μ) := fun x μ ↦ by simp
  simp only [e0]
  have hfil : ∀ c₀ : ι → ZMod n, univ.filter (fun c' : ι → ZMod n ↦
      blockCorner L (1 - 1) c' = c' ∧ blockCorner L 1 c' = c₀) =
      univ.filter (fun x ↦ blockCorner L 1 x = c₀) := fun c₀ ↦ by
    ext z
    simp [hbc]
  calc _ ≤ ∑ μ, ∑ x, (if IsNearBlock L 1 c (blockCorner L 1 x) then G 0 x μ else 0) :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hterm μ x
    _ = _ := by
        rw [sum_comm, ← sum_fiberwise_of_maps_to (s := univ)
          (t := univ.filter fun c₀ : ι → ZMod n ↦ blockCorner L 1 c₀ = c₀)
          (g := blockCorner L 1)
          (fun y _ ↦ mem_filter.2 ⟨mem_univ _, blockCorner_blockCorner hL _ y⟩)]
        refine sum_congr rfl fun c₀ _ ↦ ?_
        rw [ite_eq_left (le_refl 1), hfil c₀, Nat.sub_self]
        by_cases hn : IsNearBlock L 1 c c₀
        · rw [ite_eq_left hn, sum_comm]
          refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun x hx ↦ ?_
          rw [(mem_filter.1 hx).2, ite_eq_left hn]
        · rw [ite_eq_right hn]
          exact sum_eq_zero fun x hx ↦ sum_eq_zero fun μ _ ↦ by
            rw [(mem_filter.1 hx).2, ite_eq_right hn]

end LatticeGauge.Multiscale
