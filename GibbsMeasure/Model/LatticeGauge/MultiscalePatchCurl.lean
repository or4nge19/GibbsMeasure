/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchTransport

/-!
# The flat curl in the local gauge of a patch against the covariant curl

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); the slice `hP` at `U`
is not yet proved. The local field of an admissible patch `(j, c)` is the flat one of the one-form
`g v` read in a gauge `g` whose links on the cube of the patch are within `η` of `1`
(`exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch`). Its error is bounded by the FLAT
curl of `g v`; this file compares it with the covariant curl
`C_U v (μ, ν, x) = (U(x, μ) v_ν(x + e_μ) - v_ν(x)) - (U(x, ν) v_μ(x + e_ν) - v_μ(x))` of `v`:

* `norm_torusCurl_gaugeField_le`: `‖curl (g v)‖ ≤ ‖C_U v‖ + η (‖v_ν(x + e_μ)‖ + ‖v_μ(x + e_ν)‖)`,
  from `U^g(x, μ) g(x + e_μ) = g(x) U(x, μ)`;
* `nearCurl_gaugeField_le`: on the near plaquettes of the patch,
  `nearCurl (g v) ≤ 2 ∑_{near} ‖C_U v‖² + 8 d η² ∑_{near} ‖v‖²`;
* the counting twins of `sum_patch_ite_nearCurl_le` for every nonnegative function of the
  plaquettes (`sum_patch_ite_sum_ite_nearPlaquette_le`) and of the sites, weighted by the scales
  (`sum_patch_ite_inv_sq_sum_ite_isNearBlock_le`).

Every constant depends on `d` only (colour-uniform). The hypothesis on the background of the
consumers has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one` (a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-! ### Counting the near plaquettes and the near sites of the admissible patches -/

/-- **The near plaquettes of the admissible patches count each plaquette at most `2 · 3^d`
times**, for every nonnegative function of the plaquettes (the twin of
`sum_patch_ite_nearCurl_le`). -/
theorem sum_patch_ite_sum_ite_nearPlaquette_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) (F : ι → ι → (ι → ZMod n) → ℝ) (hF : ∀ μ ν x, 0 ≤ F μ ν x) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L p.1 p.2 (blockCorner L p.1 x) ∧
        (IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single μ 1)) ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 (x + Pi.single ν 1))) then F μ ν x else 0)
      else 0) ≤
      2 * 3 ^ Fintype.card ι * ∑ μ, ∑ ν, ∑ x, F μ ν x := by
  classical
  calc _ ≤ ∑ p : Fin (k + 1) × (ι → ZMod n), ∑ μ, ∑ ν, ∑ x,
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then F μ ν x else 0) := by
        refine sum_le_sum fun p _ ↦ ?_
        split_ifs with hp
        · refine sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd ⟨hp.1, hp.2, h1.1⟩ h2
          · exact hF μ ν x
          · exact le_rfl
        · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
            split_ifs
            · exact hF _ _ _
            · exact le_rfl
    _ = ∑ μ, ∑ ν, ∑ x, ∑ p : Fin (k + 1) × (ι → ZMod n),
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 x) then F μ ν x else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ μ, ∑ ν, ∑ x, 2 * 3 ^ Fintype.card ι * F μ ν x := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hF μ ν x)
        exact_mod_cast card_filter_isAdmissiblePatch_le hgeom h3 x
    _ = _ := by simp only [mul_sum]

/-- **The near sites of the admissible patches, weighted by the level**: every site is in the near
blocks of at most `2 · 3^d` admissible patches, and its scale is at most the scale `L^j` of each:
`∑_p (L^j)⁻² ∑_{near} G ≤ 2 · 3^d ∑ ℓ⁻² G` for every `G ≥ 0`. -/
theorem sum_patch_ite_inv_sq_sum_ite_isNearBlock_le
    (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n) (G : ι → (ι → ZMod n) → ℝ)
    (hG : ∀ ν y, 0 ≤ G ν y) :
    ∑ p : Fin (k + 1) × (ι → ZMod n), (if blockCorner L p.1 p.2 = p.2 ∧
        IsAdmissiblePatch L k Ω p.1 p.2 then
      (((L : ℝ) ^ (p.1 : ℕ)) ^ 2)⁻¹ * ∑ ν, ∑ y,
        (if IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then G ν y else 0) else 0) ≤
      2 * 3 ^ Fintype.card ι * ∑ ν, ∑ y, (layerScale L k Ω y ^ 2)⁻¹ * G ν y := by
  classical
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc _ ≤ ∑ p : Fin (k + 1) × (ι → ZMod n), ∑ ν, ∑ y,
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
            (layerScale L k Ω y ^ 2)⁻¹ * G ν y else 0) := by
        refine sum_le_sum fun p _ ↦ ?_
        split_ifs with hp
        · rw [mul_sum]
          refine sum_le_sum fun ν _ ↦ ?_
          rw [mul_sum]
          refine sum_le_sum fun y _ ↦ ?_
          split_ifs with h1 h2
          · have hlay := layer_le_of_isNearBlock hgeom h3 hp.1 hp.2 h1
            have hℓ : layerScale L k Ω y ≤ (L : ℝ) ^ (p.1 : ℕ) := pow_le_pow_right₀ hL1 hlay
            have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hL y
            have hinv : (((L : ℝ) ^ (p.1 : ℕ)) ^ 2)⁻¹ ≤ (layerScale L k Ω y ^ 2)⁻¹ :=
              inv_anti₀ (pow_pos hℓ0 2) (pow_le_pow_left₀ hℓ0.le hℓ 2)
            exact mul_le_mul_of_nonneg_right hinv (hG ν y)
          · exact absurd ⟨hp.1, hp.2, h1⟩ h2
          · rw [mul_zero]
            exact mul_nonneg (by positivity) (hG ν y)
          · simp
        · exact sum_nonneg fun ν _ ↦ sum_nonneg fun y _ ↦ by
            split_ifs
            · exact mul_nonneg (by positivity) (hG ν y)
            · exact le_rfl
    _ = ∑ ν, ∑ y, ∑ p : Fin (k + 1) × (ι → ZMod n),
        (if blockCorner L p.1 p.2 = p.2 ∧ IsAdmissiblePatch L k Ω p.1 p.2 ∧
          IsNearBlock L p.1 p.2 (blockCorner L p.1 y) then
            (layerScale L k Ω y ^ 2)⁻¹ * G ν y else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ ν, ∑ y, 2 * 3 ^ Fintype.card ι * ((layerScale L k Ω y ^ 2)⁻¹ * G ν y) := by
        refine sum_le_sum fun ν _ ↦ sum_le_sum fun y _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hG ν y))
        exact_mod_cast card_filter_isAdmissiblePatch_le hgeom h3 y
    _ = _ := by simp only [mul_sum]

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The flat curl in a local gauge -/

omit [Fintype ι] [NeZero n] in
/-- **The flat curl of a one-form read in a gauge against the covariant curl**: if the links
`(x, μ)`, `(x, ν)` of `U^g` are within `η` of `1`, then
`‖curl (g v)(μ, ν, x)‖ ≤ ‖C_U v (μ, ν, x)‖ + η (‖v_ν(x + e_μ)‖ + ‖v_μ(x + e_ν)‖)`,
`C_U v (μ, ν, x) = (U(x, μ) v_ν(x + e_μ) - v_ν(x)) - (U(x, ν) v_μ(x + e_ν) - v_μ(x))`: since
`U^g(x, μ) g(x + e_μ) = g(x) U(x, μ)`, `curl (g v) = g(x) C_U v - (U^g(x, μ) - 1) g v_ν(x + e_μ) +
(U^g(x, ν) - 1) g v_μ(x + e_ν)`, and `g(x)` is unitary. -/
theorem norm_torusCurl_gaugeField_le {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} (v : ι → (ι → ZMod n) → 𝔼) (μ ν : ι)
    (x : ι → ZMod n)
    (hμ : ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    (hν : ‖((gaugeLink g U ⟨x, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η) :
    ‖torusCurl (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) μ ν x‖ ≤
      ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ +
        η * (‖v ν (x + Pi.single μ 1)‖ + ‖v μ (x + Pi.single ν 1)‖) := by
  simp only [torusCurl]
  set a := v ν (x + Pi.single μ 1) with ha
  set b := v μ (x + Pi.single ν 1) with hb
  set wa := ((g (x + Pi.single μ 1) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) a with hwa
  set wb := ((g (x + Pi.single ν 1) : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) b with hwb
  set G : 𝔼 →L[ℂ] 𝔼 := ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hG
  set Vμ : 𝔼 →L[ℂ] 𝔼 := ((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hVμ
  set Vν : 𝔼 →L[ℂ] 𝔼 := ((gaugeLink g U ⟨x, ν⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hVν
  have ea : Vμ wa = G ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) a) := by
    have e : Vμ wa = G ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) wa)) := rfl
    rw [e, hwa, coe_unitary_inv_apply_apply]
  have eb : Vν wb = G ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) b) := by
    have e : Vν wb = G ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single ν 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) wb)) := rfl
    rw [e, hwb, coe_unitary_inv_apply_apply]
  have key : (wa - G (v ν x)) - (wb - G (v μ x)) =
      G (((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) a - v ν x) - ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) b - v μ x)) -
        (Vμ wa - wa) + (Vν wb - wb) := by
    rw [map_sub, map_sub, map_sub, ← ea, ← eb]
    abel
  have hopa : ‖Vμ wa - wa‖ ≤ η * ‖a‖ := by
    have h := (Vμ - 1).le_opNorm wa
    have e : (Vμ - 1) wa = Vμ wa - wa := by simp
    have hn : ‖wa‖ = ‖a‖ := by rw [hwa, Unitary.norm_map]
    rw [e, hn] at h
    exact h.trans (mul_le_mul_of_nonneg_right hμ (norm_nonneg _))
  have hopb : ‖Vν wb - wb‖ ≤ η * ‖b‖ := by
    have h := (Vν - 1).le_opNorm wb
    have e : (Vν - 1) wb = Vν wb - wb := by simp
    have hn : ‖wb‖ = ‖b‖ := by rw [hwb, Unitary.norm_map]
    rw [e, hn] at h
    exact h.trans (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
  rw [key]
  calc _ ≤ ‖G (((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) a - v ν x) - ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) b - v μ x)) -
        (Vμ wa - wa)‖ + ‖Vν wb - wb‖ := norm_add_le _ _
    _ ≤ ‖G (((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) a - v ν x) - ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) b - v μ x))‖ +
        ‖Vμ wa - wa‖ + ‖Vν wb - wb‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [hG, Unitary.norm_map]
        nlinarith [hopa, hopb]

/-- **The near curl energy of a one-form read in the local gauge of a patch**: on a geometry with
`4 L^k ≤ n`, if every link of the cube `nearBase + [0, 4 L^j)^d` of the patch `(j, c)` is within
`η` of `1` in the gauge `g`, then on the near plaquettes
`nearCurl (g v) ≤ 2 ∑_{near} ‖C_U v‖² + 8 d η² ∑_{near} ‖v‖²` (`norm_torusCurl_gaugeField_le`; the
corners of a near plaquette lie at offsets less than `3 L^j`). -/
theorem nearCurl_gaugeField_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h4 : 4 * L ^ k ≤ n) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    (v : ι → (ι → ZMod n) → 𝔼) :
    nearCurl L j (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) c ≤
      2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
        ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
      8 * Fintype.card ι * η ^ 2 * ∑ ν, ∑ y,
        (if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hLj : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h4j : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 hLj) h4
  have h3j : 3 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) h4j
  obtain ⟨F, hF⟩ : ∃ F : ι → (ι → ZMod n) → ℝ, F = fun ν y ↦
      if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hFdef : ∀ ν y, F ν y =
      if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0 := fun ν y ↦ by
    rw [hF]
  have hF0 : ∀ ν y, 0 ≤ F ν y := fun ν y ↦ by
    rw [hFdef]
    split_ifs
    · positivity
    · exact le_rfl
  have hlink : ∀ (x : ι → ZMod n) (μ : ι), IsNearBlock L j c (blockCorner L j x) →
      ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η :=
    fun x μ hx ↦ by
      have hoff := (isNearBlock_blockCorner_iff hL hLn h3j hc x).1 hx
      exact hg x μ (fun ν ↦ (hoff ν).trans_le (Nat.mul_le_mul_right _ (by norm_num)))
        (by have := hoff μ; omega)
  have hpt : ∀ (μ ν : ι) (x : ι → ZMod n), (if IsNearBlock L j c (blockCorner L j x) ∧
      (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
        IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
      ‖torusCurl (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) μ ν x‖ ^ 2
        else 0) ≤
      2 * (if IsNearBlock L j c (blockCorner L j x) ∧
        (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
        ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
        (4 * η ^ 2 * F ν (x + Pi.single μ 1) + 4 * η ^ 2 * F μ (x + Pi.single ν 1)) := by
    intro μ ν x
    split_ifs with h
    · have h1 := norm_torusCurl_gaugeField_le v μ ν x (hlink x μ h.1) (hlink x ν h.1)
      rw [hFdef, hFdef, ite_eq_left h.2.1, ite_eq_left h.2.2]
      set t := ‖torusCurl (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) μ ν x‖
        with ht
      set a := ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ with ha
      set b := ‖v ν (x + Pi.single μ 1)‖ with hb
      set b' := ‖v μ (x + Pi.single ν 1)‖ with hb'
      have ht0 : 0 ≤ t := norm_nonneg _
      have h2 : t ^ 2 ≤ (a + η * (b + b')) ^ 2 := pow_le_pow_left₀ ht0 h1 2
      nlinarith [sq_nonneg (a - η * (b + b')), sq_nonneg (η * b - η * b')]
    · rw [mul_zero, zero_add]
      exact add_nonneg (mul_nonneg (by positivity) (hF0 _ _))
        (mul_nonneg (by positivity) (hF0 _ _))
  have hshift : ∀ (μ : ι) (f : (ι → ZMod n) → ℝ),
      ∑ x : ι → ZMod n, f (x + Pi.single μ 1) = ∑ y, f y := fun μ f ↦
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : ι → ZMod n)) f
  have h2 : ∑ μ : ι, ∑ ν : ι, ∑ x : ι → ZMod n, F ν (x + Pi.single μ 1) =
      Fintype.card ι * ∑ ν, ∑ y, F ν y := by
    have e : ∀ μ : ι, ∑ ν : ι, ∑ x : ι → ZMod n, F ν (x + Pi.single μ 1) =
        ∑ ν, ∑ y, F ν y := fun μ ↦ sum_congr rfl fun ν _ ↦ hshift μ (F ν)
    rw [sum_congr rfl fun μ _ ↦ e μ, sum_const, card_univ, nsmul_eq_mul]
  have h3 : ∑ μ : ι, ∑ ν : ι, ∑ x : ι → ZMod n, F μ (x + Pi.single ν 1) =
      Fintype.card ι * ∑ ν, ∑ y, F ν y := by
    rw [mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_congr rfl fun ν _ ↦ hshift ν (F μ), sum_const, card_univ, nsmul_eq_mul]
  calc nearCurl L j (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) c
      ≤ ∑ μ, ∑ ν, ∑ x, (2 * (if IsNearBlock L j c (blockCorner L j x) ∧
        (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
        ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
        (4 * η ^ 2 * F ν (x + Pi.single μ 1) + 4 * η ^ 2 * F μ (x + Pi.single ν 1))) :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ hpt μ ν x
    _ = 2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
          ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
            ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
        (4 * η ^ 2 * ∑ μ : ι, ∑ ν : ι, ∑ x : ι → ZMod n, F ν (x + Pi.single μ 1) +
          4 * η ^ 2 * ∑ μ : ι, ∑ ν : ι, ∑ x : ι → ZMod n, F μ (x + Pi.single ν 1)) := by
        simp only [sum_add_distrib, mul_sum]
    _ = _ := by
        have hS : ∑ ν, ∑ y, F ν y = ∑ ν, ∑ y,
            (if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0) := by
          simp only [hFdef]
        rw [h2, h3, hS]
        ring

end LatticeGauge.Multiscale
