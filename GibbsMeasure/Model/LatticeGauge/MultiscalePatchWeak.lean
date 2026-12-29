/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchLine

/-!
# The local field of an admissible patch at a regular background, against the covariant curl

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); the slice `hP` at `U`
is not yet proved. On a geometry with `4 L^k ≤ n` separated by `ϱ ≥ 4 d L` whose layers jump by at
most one along a bond, at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and
`2 d⁴ L⁴ κ₀² ≤ 1/2`, every admissible patch `(j, c)` has
(`exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch`) a gauge `g` whose links on
the cube `nearBase + [0, 4 L^j)^d` are within `η = 4 d L² κ₀ / L^j` of `1`, and a field `λ` with
vanishing covariant cell sums on the cells of the near blocks and, on the near bonds,

  `∑ ℓ⁻² ‖v - D_U λ‖² ≤ (4 + 2 c₁ κ₀²) L² K (2 ∑_{near} ‖C_U v‖² + 8 d η² ∑_{near} ‖v‖² +
    W_j nearLine (g v) + L^{-2j} patchFine (g v)) + 2 c₁ κ₀² ∑_{near} ℓ⁻² ‖v‖²`,

`c₁ = 64 d⁴ L⁶ (1 + 6 d² 36^d)`, `K = patchConst d L`, `W_j = (L^j)^{-d-4}`: the flat local field
of `g v` (`exists_patchField`) transported to `U`
(`exists_layerTransport_patchField_of_isAdmissiblePatch`), its weighted error
(`sum_ite_div_le_patchConst`), and the flat curl of `g v` against the covariant curl
(`nearCurl_gaugeField_le`). The flat line sums of `g v` that remain are compared with the
covariant ones bond by bond (`levelBondWeight_mul_norm_blockLineSum_gaugeField_sq_le`) when the
patches are summed. Every constant depends on `d` and `L` only. The hypothesis on the background
has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one` (a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The gradient of the flat local field on the near bonds**: for every one-form `v`, gauge `g`
and field `λ`, `∑_{near} ℓ⁻² ‖∇ λ‖² ≤ 2 ∑_{near} ℓ⁻² ‖g v - ∇ λ‖² + 2 ∑_{near} ℓ⁻² ‖v‖²`
(`g` unitary). -/
theorem sum_ite_div_norm_grad_sq_le (j : ℕ) (c : ι → ZMod n)
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (v : ι → (ι → ZMod n) → 𝔼)
    (lamF : (ι → ZMod n) → 𝔼) :
    ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
        IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖lamF (x + Pi.single μ 1) - lamF x‖ ^ 2 else 0) ≤
      2 * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
          (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2 else 0) +
      2 * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x‖ ^ 2 else 0) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  split_ifs with h
  · set a := ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) with ha
    set b := lamF (x + Pi.single μ 1) - lamF x with hb
    have hn : ‖a‖ = ‖v μ x‖ := Unitary.norm_map _ _
    have h1 : ‖b‖ ≤ ‖a - b‖ + ‖v μ x‖ := by
      rw [← hn]
      have := norm_sub_le a (a - b)
      rw [sub_sub_cancel] at this
      linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : ‖b‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖v μ x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a - b‖ - ‖v μ x‖)]
    have hℓ : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ := by positivity
    calc (layerScale L k Ω x ^ 2)⁻¹ * ‖b‖ ^ 2
        ≤ (layerScale L k Ω x ^ 2)⁻¹ * (2 * ‖a - b‖ ^ 2 + 2 * ‖v μ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hℓ
      _ = 2 * ((layerScale L k Ω x ^ 2)⁻¹ * ‖a - b‖ ^ 2) +
          2 * ((layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x‖ ^ 2) := by ring
  · simp

/-- `exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch` from the plaquettes within
`rP ℓ(y)` of a site `y` of positive layer, `rP ≥ 2 d`, and those of the corner box of the patch. -/
theorem exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch_of_near
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : 2 * (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (hUb : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox (nearBase L j c) (4 * L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2) :
    ∃ g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
        (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
          ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ∧
      ∀ v : ι → (ι → ZMod n) → 𝔼, ∃ lam : (ι → ZMod n) → 𝔼,
        (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
            ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
        ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ *
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
          (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
            ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
              (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                  (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                    IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
                ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
                  ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
                8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                  ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0) +
                levelBondWeight (Fintype.card ι) L j 1 *
                  nearLine L j (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) c +
                (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω
                  (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) j c)) +
          2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
            ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
              (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have h3 : 3 * L ^ k < n := by
    have := Nat.one_le_pow k L hL
    omega
  obtain ⟨g, hg⟩ := exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch_of_inCornerBox
    (A := 𝔼 →L[ℂ] 𝔼) hgeom h4 ho ho' hκ₀ hj hadm hUb
  refine ⟨g, hg, fun v ↦ ?_⟩
  obtain ⟨lamF, hflat, herr⟩ := exists_patchField hgeom h3
    (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) hj hc hadm
  obtain ⟨lam, hlam0, hlamE⟩ := exists_layerTransport_patchField_of_isAdmissiblePatch_of_near hgeom
    h4 ho ho' hsep hϱ hκ₀ hrP hU hsmall hadj hj hc hadm hg v lamF hflat
  refine ⟨lam, hlam0, ?_⟩
  have hF := sum_ite_div_le_patchConst hgeom h3 hj hc hadm
    (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) lamF herr
  have hC := nearCurl_gaugeField_le hgeom h4 hj hc hg v
  have hG := sum_ite_div_norm_grad_sq_le (L := L) (k := k) (Ω := Ω) j c g v lamF
  have hK0 : 0 ≤ 64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
      (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2 := by positivity
  have hLP : 0 ≤ (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L :=
    mul_nonneg (by positivity) (patchConst_nonneg _ _)
  linarith [hlamE, mul_le_mul_of_nonneg_left hG hK0, hF, mul_le_mul_of_nonneg_left hF hK0,
    mul_le_mul_of_nonneg_left hC hLP,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hLP) hK0]

/-- **The local field of an admissible patch at a regular background, against the covariant
curl** (the covariant model of the averages, weaker than CMP 99 (3.19) in the object): on a
geometry with `4 L^k ≤ n` separated by `ϱ ≥ 4 d L` whose layers jump by at most one along a bond,
at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and `2 d⁴ L⁴ κ₀² ≤ 1/2`, an admissible patch
`(j, c)` has a gauge `g` with the links of its cube within `η = 4 d L² κ₀ / L^j` of `1` and, for
every one-form `v`, a field `λ` with vanishing covariant cell sums on the cells of the near blocks
and, on the near bonds,
`∑ ℓ⁻² ‖v - D_U λ‖² ≤ (4 + 2 c₁ κ₀²) (L² K (2 ∑_{near} ‖C_U v‖² + 8 d η² ∑_{near} ‖v‖² +
W_j nearLine (g v) + L^{-2j} patchFine (g v))) + 2 c₁ κ₀² ∑_{near} ℓ⁻² ‖v‖²`,
`c₁ = 64 d⁴ L⁶ (1 + 6 d² 36^d)`, `K = patchConst d L`. The hypothesis on the background has the
compiled non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 4 * (Fintype.card ι : ℝ) * L ≤ ϱ) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c) :
    ∃ g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
        (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
          ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ∧
      ∀ v : ι → (ι → ZMod n) → 𝔼, ∃ lam : (ι → ZMod n) → 𝔼,
        (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
            ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
        ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ *
            ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
          (4 + 2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2)) *
            ((L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
              (2 * ∑ μ, ∑ ν, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                  (IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) ∧
                    IsNearBlock L j c (blockCorner L j (x + Pi.single ν 1))) then
                ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (v ν (x + Pi.single μ 1)) - v ν x) -
                  ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (v μ (x + Pi.single ν 1)) - v μ x)‖ ^ 2 else 0) +
                8 * Fintype.card ι * (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) ^ 2 *
                  ∑ ν, ∑ y, (if IsNearBlock L j c (blockCorner L j y) then ‖v ν y‖ ^ 2 else 0) +
                levelBondWeight (Fintype.card ι) L j 1 *
                  nearLine L j (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) c +
                (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * patchFine L Ω
                  (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x)) j c)) +
          2 * (64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2) *
            ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
                IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
              (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x‖ ^ 2 else 0) :=
  exists_gauge_and_layerTransport_patchField_le_of_isAdmissiblePatch_of_near hgeom h4 ho ho'
    hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) hsmall hadj hj hc hadm fun p _ ↦ hU p

end LatticeGauge.Multiscale
