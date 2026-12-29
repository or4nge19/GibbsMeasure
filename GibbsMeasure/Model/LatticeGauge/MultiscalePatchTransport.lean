/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchGauge

/-!
# The local field of an admissible patch transported to a regular background

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); the slice `hP` at `U`
is not yet proved. On the torus `(ℤ/n)^ι` with a multiscale geometry (`4 L^k ≤ n`, separated by
`ϱ ≥ 4 d L`, layers jumping by at most one along a bond) and a gauge field `U` with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, `2 d⁴ L⁴ κ₀² ≤ 1/2`, let `g` be a gauge in which the links of the cube
of an admissible patch `(j, c)` are within `η = 4 d L² κ₀ / L^j` of `1`
(`exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch`), and `λ♭` a field with vanishing
flat sums on the cells of the near blocks (the flat local field `exists_patchField` of the one-form
`g v` read in that gauge). Then
(`exists_sum_layerTransport_eq_zero_and_sum_ite_div_norm_sub_covariantGrad_le_of_isAdmissiblePatch`)
there is `λ` with vanishing covariant cell sums on the cells of the near blocks and

  `∑_{near bonds} ℓ⁻² ‖v - D_U λ‖² ≤ 4 ∑_{near bonds} ℓ⁻² ‖g v - ∇ λ♭‖² +
    64 d⁴ L⁶ (1 + 6 d² 36^d) κ₀² ∑_{near bonds} ℓ⁻² ‖∇ λ♭‖²`:

`λ` is `g⁻¹ λ♭` with its covariant cell sums restored
(`exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le`). The pieces:

* `isNearBlock_blockCorner_layerCorner_iff`: a site is in the near blocks iff the corner of its
  cell is;
* `sum_ite_div_norm_sq_le_of_isAdmissiblePatch`: the flat cell Poincaré inequality on the near
  blocks, `∑_{near} ℓ⁻⁴ ‖λ♭‖² ≤ d ∑_{near bonds} ℓ⁻² ‖∇ λ♭‖²`;
* `sum_ite_div_norm_sub_covariantGrad_gaugeInv_le`: the error of the read-back field, the links of
  the gauge being within `η` of `1`;
* `sum_filter_div_norm_sum_cell_layerTransport_gaugeInv_sq_le`: the covariant cell sums of the
  read-back field, `≤ 16 d⁴ L⁴ κ₀² ∑_{near} ℓ⁻⁴ ‖λ♭‖²` after weighting.

Every constant depends on `d` and `L` only. The hypothesis on the background has the compiled
non-flat instance `exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`
(`MultiscaleLevelLineDefectWitness`, a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [LinearOrder ι] in
/-- **A site is in the near blocks of an admissible patch iff the corner of its cell is** (on a
geometry with `4 L^k ≤ n`): the near blocks have layers at most `j`. -/
theorem isNearBlock_blockCorner_layerCorner_iff (hgeom : IsMultiscaleGeometry L k Ω)
    (h4 : 4 * L ^ k ≤ n) {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) (x : ι → ZMod n) :
    IsNearBlock L j c (blockCorner L j (layerCorner L k Ω x)) ↔
      IsNearBlock L j c (blockCorner L j x) := by
  have hL : 0 < L := hgeom.one_le
  have hLj : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h4j : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 hLj) h4
  have h3j : 3 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) h4j
  have hlay : ∀ z, IsNearBlock L j c (blockCorner L j z) → layer k Ω z ≤ j := fun z hz ↦
    (hadm z fun ν ↦ ((isNearBlock_blockCorner_iff hL hLn h3j hc z).1 hz ν).trans_le
      (Nat.mul_le_mul_right _ (by norm_num))).1
  constructor
  · intro h
    have h1 := hlay _ h
    rw [layer_layerCorner hL hgeom.nested hgeom.block] at h1
    rwa [blockCorner_layerCorner_of_layer_le hL h1] at h
  · intro h
    rwa [blockCorner_layerCorner_of_layer_le hL (hlay x h)]

/-- **The flat cell Poincaré inequality on the near blocks of an admissible patch**: a field with
vanishing sums on the cells of the near blocks has
`∑_{near} ℓ⁻⁴ ‖f‖² ≤ d ∑_{near bonds} ℓ⁻² ‖f(x + e_μ) - f(x)‖²`. -/
theorem sum_ite_div_norm_sq_le_of_isAdmissiblePatch {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {j : ℕ}
    (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) (f : (ι → ZMod n) → E)
    (hf : ∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), f x = 0) :
    ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
        (layerScale L k Ω y ^ 4)⁻¹ * ‖f y‖ ^ 2 else 0) ≤
      Fintype.card ι * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖f (x + Pi.single μ 1) - f x‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  have hiff := isNearBlock_blockCorner_layerCorner_iff hgeom h4 hj hc hadm
  have hcell := sum_ite_div_cellError_le hgeom (0 : ι → (ι → ZMod n) → E) f
    (fun c₁ ↦ IsNearBlock L j c (blockCorner L j c₁))
    (fun x μ ↦ IsNearBlock L j c (blockCorner L j x) ∧
      IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)))
    (fun c₁ x μ _ hcov hx hx' ↦ ⟨(hiff x).1 (by rw [hx]; exact hcov),
      (hiff _).1 (by rw [hx']; exact hcov)⟩)
  have hR : ∀ μ x, ‖(0 : ι → (ι → ZMod n) → E) μ x - (f (x + Pi.single μ 1) - f x)‖ =
      ‖f (x + Pi.single μ 1) - f x‖ := fun μ x ↦ by
    rw [Pi.zero_apply, Pi.zero_apply, zero_sub, norm_neg]
  simp only [hR] at hcell
  rw [← sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter (fun c₁ : ι → ZMod n ↦ layerCorner L k Ω c₁ = c₁)) (g := layerCorner L k Ω)
    (fun y _ ↦ mem_filter.2 ⟨mem_univ _, hcorner y⟩)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcell (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun c₁ hc₁ ↦ ?_
  have hc₁' := (mem_filter.1 hc₁).2
  by_cases hn : IsNearBlock L j c (blockCorner L j c₁)
  · rw [ite_eq_left hn]
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL c₁
    have h0 : cellError L k Ω (0 : ι → (ι → ZMod n) → E) c₁ 0 = 0 := by simp [cellError]
    calc ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c₁),
          (if IsNearBlock L j c (blockCorner L j y) then
            (layerScale L k Ω y ^ 4)⁻¹ * ‖f y‖ ^ 2 else 0)
        = (layerScale L k Ω c₁ ^ 4)⁻¹ *
            ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c₁),
              ‖f y - (0 : (ι → ZMod n) → E) y‖ ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun y hy ↦ ?_
          have hyc := (mem_filter.1 hy).2
          have hny : IsNearBlock L j c (blockCorner L j y) := (hiff y).1 (by rw [hyc]; exact hn)
          rw [ite_eq_left hny, ← layerScale_layerCorner hgeom y, hyc, Pi.zero_apply, sub_zero]
      _ ≤ (layerScale L k Ω c₁ ^ 4)⁻¹ * (Fintype.card ι * layerScale L k Ω c₁ ^ 2 *
            (cellError L k Ω 0 c₁ f + cellError L k Ω 0 c₁ 0)) :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_sq_le_cellError hgeom 0 hc₁' (hf c₁ hc₁' hn)
            (f' := 0) (by simp)) (by positivity)
      _ = Fintype.card ι * ((layerScale L k Ω c₁ ^ 2)⁻¹ * cellError L k Ω 0 c₁ f) := by
          rw [h0, add_zero]
          field_simp
  · rw [ite_eq_right hn, mul_zero]
    refine le_of_eq (sum_eq_zero fun y hy ↦ ite_eq_right fun hny ↦ hn ?_)
    have hyc := (mem_filter.1 hy).2
    rw [← hyc]
    exact (hiff y).2 hny

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The error of a field read back from the local gauge of an admissible patch**: on a geometry
with `4 L^k ≤ n`, if the links of the cube of an admissible patch `(j, c)` are within
`η = 4 d L² κ₀ / L^j` of `1` in the gauge `g`, then for every one-form `v` and field `λ`, on the
near bonds,
`∑ ℓ⁻² ‖v - D_U (g⁻¹ λ)‖² ≤ 2 ∑ ℓ⁻² ‖g v - ∇ λ‖² + 32 d² L⁶ κ₀² · d ∑_{near} ℓ⁻⁴ ‖λ‖²`:
`g (D_U (g⁻¹ λ)) = U^g λ(x + e_μ) - λ(x)` and `‖U^g - 1‖ ≤ η`. -/
theorem sum_ite_div_norm_sub_covariantGrad_gaugeInv_le (hgeom : IsMultiscaleGeometry L k Ω)
    (h4 : 4 * L ^ k ≤ n) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j)
    (v : ι → (ι → ZMod n) → 𝔼) (lamF : (ι → ZMod n) → 𝔼) :
    ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
        IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (lamF (x + Pi.single μ 1))) -
        (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 else 0) ≤
      2 * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
          (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2 else 0) +
      32 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 6 * κ₀ ^ 2 * (Fintype.card ι *
        ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
          (layerScale L k Ω y ^ 4)⁻¹ * ‖lamF y‖ ^ 2 else 0)) := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLj : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have h4j : 4 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_left 4 hLj) h4
  have h3j : 3 * L ^ j ≤ n := le_trans (Nat.mul_le_mul_right _ (by norm_num)) h4j
  have hb : 0 < L ^ j := pow_pos hL j
  have hP0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) j
  have hlay : ∀ z, IsNearBlock L j c (blockCorner L j z) →
      layerScale L k Ω z ≤ (L : ℝ) ^ j ∧ (L : ℝ) ^ j ≤ L * layerScale L k Ω z := fun z hz ↦ by
    have hoff := (isNearBlock_blockCorner_iff hL hLn h3j hc z).1 hz
    obtain ⟨h1, h2⟩ := hadm z fun ν ↦ (hoff ν).trans_le (Nat.mul_le_mul_right _ (by norm_num))
    refine ⟨pow_le_pow_right₀ hL1 h1, ?_⟩
    rw [layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 h2
  set C : ℝ := 32 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 6 * κ₀ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set G : (ι → ZMod n) → ℝ := fun y ↦ if IsNearBlock L j c (blockCorner L j y) then
    (layerScale L k Ω y ^ 4)⁻¹ * ‖lamF y‖ ^ 2 else 0 with hG
  have hpt : ∀ μ x, IsNearBlock L j c (blockCorner L j x) →
      IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) →
      (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (lamF (x + Pi.single μ 1))) -
        (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 ≤
      2 * ((layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
          (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2) +
        C * G (x + Pi.single μ 1) := by
    intro μ x hx hy
    have hoff := (isNearBlock_blockCorner_iff hL hLn h3j hc x).1 hx
    have hη := hg x μ (fun ν ↦ (hoff ν).trans_le (Nat.mul_le_mul_right _ (by norm_num)))
      (by have := hoff μ; omega)
    rw [hG]
    simp only [ite_eq_left hy]
    set V : 𝔼 →L[ℂ] 𝔼 := ((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hV
    set w := lamF (x + Pi.single μ 1) with hw
    set a := ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) - (w - lamF x) with ha
    have hrot : ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) w) -
        (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ = ‖a - (V w - w)‖ := by
      rw [← Unitary.norm_map (g x)]
      congr 1
      have e1 : ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) w)) = V w := rfl
      rw [map_sub, map_sub, e1, coe_unitary_apply_inv_apply, ha]
      abel
    have hop : ‖V w - w‖ ≤ 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j * ‖w‖ := by
      have h := (V - 1).le_opNorm w
      have e : (V - 1) w = V w - w := by simp
      rw [e] at h
      exact h.trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    obtain ⟨-, hx2⟩ := hlay x hx
    obtain ⟨hy1, -⟩ := hlay _ hy
    have hℓx := layerScale_pos (k := k) (Ω := Ω) hL x
    have hℓy := layerScale_pos (k := k) (Ω := Ω) hL (x + Pi.single μ 1)
    set ℓx := layerScale L k Ω x with hℓxdef
    set ℓy := layerScale L k Ω (x + Pi.single μ 1) with hℓydef
    set P : ℝ := (L : ℝ) ^ j with hPdef
    set Q : ℝ := 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ with hQdef
    have hQ0 : 0 ≤ Q := by positivity
    have h1 : ℓy * ℓy ≤ L * (P * ℓx) := by
      calc ℓy * ℓy ≤ P * ℓy := mul_le_mul_of_nonneg_right hy1 hℓy.le
        _ ≤ P * (L * ℓx) := mul_le_mul_of_nonneg_left (hy1.trans hx2) hP0.le
        _ = L * (P * ℓx) := by ring
    have h2 : ℓy ^ 4 ≤ (L : ℝ) ^ 2 * (P * ℓx) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      calc ℓy ^ 4 = (ℓy * ℓy) ^ 2 := by ring
        _ ≤ (L * (P * ℓx)) ^ 2 := this
        _ = _ := by ring
    have h3 : (ℓx ^ 2)⁻¹ * (Q / P) ^ 2 ≤ Q ^ 2 * (L : ℝ) ^ 2 * (ℓy ^ 4)⁻¹ := by
      have e : (ℓx ^ 2)⁻¹ * (Q / P) ^ 2 = Q ^ 2 * ((P * ℓx) ^ 2)⁻¹ := by ring
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Q)
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hQL : Q ^ 2 * (L : ℝ) ^ 2 * 2 = C := by rw [hQdef, hC]; ring
    rw [hrot]
    have hsq : ‖a - (V w - w)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ((Q / P) ^ 2 * ‖w‖ ^ 2) := by
      have t1 : ‖a - (V w - w)‖ ^ 2 ≤ (‖a‖ + ‖V w - w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have t2 : ‖V w - w‖ ^ 2 ≤ (Q / P * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      nlinarith [t1, t2, sq_nonneg (‖a‖ - ‖V w - w‖)]
    calc (ℓx ^ 2)⁻¹ * ‖a - (V w - w)‖ ^ 2
        ≤ (ℓx ^ 2)⁻¹ * (2 * ‖a‖ ^ 2 + 2 * ((Q / P) ^ 2 * ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * ((ℓx ^ 2)⁻¹ * ‖a‖ ^ 2) + 2 * ((ℓx ^ 2)⁻¹ * (Q / P) ^ 2) * ‖w‖ ^ 2 := by ring
      _ ≤ 2 * ((ℓx ^ 2)⁻¹ * ‖a‖ ^ 2) + 2 * (Q ^ 2 * (L : ℝ) ^ 2 * (ℓy ^ 4)⁻¹) * ‖w‖ ^ 2 := by
          gcongr
      _ = _ := by rw [← hQL]; ring
  have hsplit : ∀ μ x, (if IsNearBlock L j c (blockCorner L j x) ∧
      IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
        ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (lamF (x + Pi.single μ 1))) -
        (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 else 0) ≤
      2 * (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
          (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2 else 0) + C * G (x + Pi.single μ 1) := by
    intro μ x
    split_ifs with h
    · exact hpt μ x h.1 h.2
    · have : 0 ≤ G (x + Pi.single μ 1) := by simp only [hG]; positivity
      simp only [mul_zero, zero_add]
      exact mul_nonneg hC0 this
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hsplit μ x).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have hBB : ∑ μ : ι, ∑ x : ι → ZMod n, G (x + Pi.single μ 1) = Fintype.card ι * ∑ y, G y := by
    simp only [sum_comp_add_right, sum_const, card_univ, nsmul_eq_mul]
  rw [hBB]

/-- **The covariant cell sums of a field read back from the local gauge of an admissible patch,
weighted**: under the hypotheses of `sum_ite_div_norm_sub_covariantGrad_gaugeInv_le`, a field `λ`
with vanishing flat sums on the cells of the near blocks has
`∑_{near cells c} ℓ(c)^{-d-4} ‖∑_{cell c} T (g⁻¹ λ)‖² ≤ 16 d⁴ L⁴ κ₀² ∑_{near} ℓ⁻⁴ ‖λ‖²`
(`norm_sum_layerTransport_gaugeInv_le_of_isAdmissiblePatch` and Cauchy–Schwarz on a cell). -/
theorem sum_filter_div_norm_sum_cell_layerTransport_gaugeInv_sq_le
    (hgeom : IsMultiscaleGeometry L k Ω) (h4 : 4 * L ^ k ≤ n) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) {j : ℕ} (hj : j ≤ k)
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j)
    (lamF : (ι → ZMod n) → 𝔼)
    (hflat : ∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lamF x = 0) :
    ∑ c₁ ∈ univ.filter (fun c₁ : ι → ZMod n ↦
        layerCorner L k Ω c₁ = c₁ ∧ IsNearBlock L j c (blockCorner L j c₁)),
        (layerScale L k Ω c₁ ^ (Fintype.card ι + 4))⁻¹ *
          ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
            ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              ((((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 ≤
      16 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
        ∑ y, (if IsNearBlock L j c (blockCorner L j y) then
          (layerScale L k Ω y ^ 4)⁻¹ * ‖lamF y‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hcorner : ∀ x, layerCorner L k Ω (layerCorner L k Ω x) = layerCorner L k Ω x :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block
  have hiff := isNearBlock_blockCorner_layerCorner_iff hgeom h4 hj hc hadm
  have hP0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) j
  have hPne : (L : ℝ) ^ j ≠ 0 := hP0.ne'
  have hη0 : 0 ≤ 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j := by positivity
  rw [← filter_filter, sum_filter, ← sum_fiberwise_of_maps_to (s := univ)
    (t := univ.filter (fun c₁ : ι → ZMod n ↦ layerCorner L k Ω c₁ = c₁)) (g := layerCorner L k Ω)
    (fun y _ ↦ mem_filter.2 ⟨mem_univ _, hcorner y⟩), mul_sum]
  refine sum_le_sum fun c₁ hc₁ ↦ ?_
  have hc₁' := (mem_filter.1 hc₁).2
  by_cases hn : IsNearBlock L j c (blockCorner L j c₁)
  · rw [ite_eq_left hn]
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL c₁
    set F := univ.filter (fun x ↦ layerCorner L k Ω x = c₁) with hF
    have hR : ∑ y ∈ F, (if IsNearBlock L j c (blockCorner L j y) then
        (layerScale L k Ω y ^ 4)⁻¹ * ‖lamF y‖ ^ 2 else 0) =
        (layerScale L k Ω c₁ ^ 4)⁻¹ * ∑ y ∈ F, ‖lamF y‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy ↦ ?_
      have hyc := (mem_filter.1 hy).2
      rw [ite_eq_left ((hiff y).1 (by rw [hyc]; exact hn)), ← layerScale_layerCorner hgeom y,
        hyc]
    rw [hR]
    have hC2 := norm_sum_layerTransport_gaugeInv_le_of_isAdmissiblePatch hgeom h4 ho ho' hη0 hj
      hc hadm hg hn lamF (hflat c₁ hc₁' hn)
    have hdη : (Fintype.card ι : ℝ) * (L : ℝ) ^ j *
        (4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j) =
        4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * κ₀ := by
      field_simp
    rw [hdη] at hC2
    have hLn : L ^ layer k Ω c₁ ∣ n := (pow_dvd_pow L (layer_le k Ω c₁)).trans hgeom.pow_dvd
    have hcard : (F.card : ℝ) = layerScale L k Ω c₁ ^ Fintype.card ι := by
      rw [hF, filter_layerCorner_eq hgeom hc₁']
      have h := card_filter_blockCorner_eq (ι := ι) hL hLn c₁
      rw [show blockCorner L (layer k Ω c₁) c₁ = c₁ from hc₁'] at h
      rw [h, layerScale]
      push_cast
      ring
    have hCS : (∑ y ∈ F, ‖lamF y‖) ^ 2 ≤ layerScale L k Ω c₁ ^ Fintype.card ι *
        ∑ y ∈ F, ‖lamF y‖ ^ 2 := by
      rw [← hcard]
      exact sq_sum_le_card_mul_sum_sq
    have hsq : ‖∑ x ∈ F, ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        ((((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 ≤
        (4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2 *
          (layerScale L k Ω c₁ ^ Fintype.card ι * ∑ y ∈ F, ‖lamF y‖ ^ 2) := by
      calc _ ≤ (4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * κ₀ * ∑ y ∈ F, ‖lamF y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hC2 2
        _ = (4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2 * (∑ y ∈ F, ‖lamF y‖) ^ 2 := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    calc (layerScale L k Ω c₁ ^ (Fintype.card ι + 4))⁻¹ * ‖∑ x ∈ F,
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            ((((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2
        ≤ (layerScale L k Ω c₁ ^ (Fintype.card ι + 4))⁻¹ *
          ((4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * κ₀) ^ 2 *
            (layerScale L k Ω c₁ ^ Fintype.card ι * ∑ y ∈ F, ‖lamF y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 16 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 *
          ((layerScale L k Ω c₁ ^ 4)⁻¹ * ∑ y ∈ F, ‖lamF y‖ ^ 2) := by
          rw [pow_add]
          field_simp
          ring
  · rw [ite_eq_right hn]
    positivity

/-- The arithmetic of the transported patch field: `64 d⁴ L⁶ (1 + 6 d² 36^d)`. -/
theorem le_patchTransportConst_mul {d L : ℕ} {κ₀ W Z S X Y : ℝ} (hL : 1 ≤ L)
    (hsmall : 2 * (d : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2) (hZ : Z ≤ d * S)
    (hX : X ≤ 2 * W + 32 * (d : ℝ) ^ 2 * (L : ℝ) ^ 6 * κ₀ ^ 2 * (d * Z))
    (hY : Y ≤ 4 * d * 36 ^ d * (2 * (L : ℝ) ^ 2 + (d * (L : ℝ) ^ 2 * κ₀) ^ 2) *
      (16 * (d : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 * Z)) (hZ0 : 0 ≤ Z) :
    2 * X + 2 * Y ≤
      4 * W + 64 * (d : ℝ) ^ 4 * (L : ℝ) ^ 6 * (1 + 6 * (d : ℝ) ^ 2 * 36 ^ d) * κ₀ ^ 2 * S := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk : (d * (L : ℝ) ^ 2 * κ₀) ^ 2 ≤ (L : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      have h24 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by norm_num)
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
      have hLκ : 0 ≤ (L : ℝ) ^ 4 * κ₀ ^ 2 := by positivity
      have e : (d * (L : ℝ) ^ 2 * κ₀) ^ 2 = (d : ℝ) ^ 2 * ((L : ℝ) ^ 4 * κ₀ ^ 2) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right h24 hLκ]
  have hY' : Y ≤ 4 * d * 36 ^ d * (3 * (L : ℝ) ^ 2) *
      (16 * (d : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 * Z) :=
    hY.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity))
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg d))
    (by positivity : (0 : ℝ) ≤ 64 * (d : ℝ) ^ 2 * (L : ℝ) ^ 6 * κ₀ ^ 2)
  have t2 := mul_le_mul_of_nonneg_left hZ
    (by positivity : (0 : ℝ) ≤ 2 * (4 * d * 36 ^ d * (3 * (L : ℝ) ^ 2)) *
      (16 * (d : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2))
  nlinarith [hX, hY', t1, t2]

/-- `exists_layerTransport_patchField_of_isAdmissiblePatch` from the plaquettes within `rP ℓ(y)` of
a site `y` of positive layer, `rP ≥ 2 d`. -/
theorem exists_layerTransport_patchField_of_isAdmissiblePatch_of_near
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
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)}
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j)
    (v : ι → (ι → ZMod n) → 𝔼) (lamF : (ι → ZMod n) → 𝔼)
    (hflat : ∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lamF x = 0) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ *
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        4 * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
            (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2 else 0) +
        64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
          (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2 *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖lamF (x + Pi.single μ 1) - lamF x‖ ^ 2 else 0) := by
  have hL : 0 < L := hgeom.one_le
  have hn : L ^ k < n := by
    have := Nat.one_le_pow k L hL
    omega
  obtain ⟨lam, hlam0, hlamE⟩ :=
    exists_sum_layerTransport_eq_zero_and_sum_div_norm_covariantGrad_sub_le_of_near hgeom hn ho ho'
      hsep hϱ hκ₀ hrP hU hadj (fun c₁ ↦ IsNearBlock L j c (blockCorner L j c₁))
      (fun x ↦ (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))
  refine ⟨lam, hlam0, ?_⟩
  have hread := sum_ite_div_norm_sub_covariantGrad_gaugeInv_le hgeom h4 hκ₀ hj hc hadm hg v lamF
  have hcells := sum_filter_div_norm_sum_cell_layerTransport_gaugeInv_sq_le hgeom h4 ho ho' hκ₀
    hj hc hadm hg lamF hflat
  have hZ := sum_ite_div_norm_sq_le_of_isAdmissiblePatch hgeom h4 hj hc hadm lamF hflat
  have hY := hlamE.trans (mul_le_mul_of_nonneg_left hcells (by positivity))
  have hpt : ∀ μ x, (if IsNearBlock L j c (blockCorner L j x) ∧
      IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
      (layerScale L k Ω x ^ 2)⁻¹ *
        ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
      2 * (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ * ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (lamF (x + Pi.single μ 1))) -
          (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2 else 0) +
      2 * ((layerScale L k Ω x ^ 2)⁻¹ *
        ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (lamF (x + Pi.single μ 1))) -
          (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖ ^ 2) := by
    intro μ x
    have hw0 : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ := by
      have := layerScale_pos (k := k) (Ω := Ω) hL x
      positivity
    split_ifs with h
    · set a := v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (lamF (x + Pi.single μ 1))) -
          (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x)) with ha
      set b := ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x) -
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (lamF (x + Pi.single μ 1))) -
          (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x)) with hb
      have e : v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x) = a - b := by
        rw [ha, hb]
        abel
      have t := norm_add_sq_le_two_mul a (-b)
      rw [← sub_eq_add_neg, norm_neg] at t
      rw [e]
      calc (layerScale L k Ω x ^ 2)⁻¹ * ‖a - b‖ ^ 2
          ≤ (layerScale L k Ω x ^ 2)⁻¹ * (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) :=
            mul_le_mul_of_nonneg_left t hw0
        _ = _ := by ring
    · have := mul_nonneg hw0 (sq_nonneg ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) -
          lam x) - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((((g (x + Pi.single μ 1))⁻¹ :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF (x + Pi.single μ 1))) -
          (((g x)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lamF x))‖)
      linarith
  refine (sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hpt μ x).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  exact le_patchTransportConst_mul hL hsmall hZ hread hY (by positivity)

/-- **The local field of an admissible patch transported to a regular background** (the covariant
model of the averages, weaker than CMP 99 (3.19) in the object): on a geometry with `4 L^k ≤ n`
separated by `ϱ ≥ 4 d L` whose layers jump by at most one along a bond, at a gauge field with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and `2 d⁴ L⁴ κ₀² ≤ 1/2`, let the links of the cube of an admissible
patch `(j, c)` be within `4 d L² κ₀ / L^j` of `1` in the gauge `g`
(`exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch`). For every one-form `v` and every
field `λ♭` with vanishing flat sums on the cells of the near blocks, there is `λ` with vanishing
covariant cell sums there and, on the near bonds,
`∑ ℓ⁻² ‖v - D_U λ‖² ≤ 4 ∑ ℓ⁻² ‖g v - ∇ λ♭‖² + 64 d⁴ L⁶ (1 + 6 d² 36^d) κ₀² ∑ ℓ⁻² ‖∇ λ♭‖²`.
The hypothesis on the background has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one`. -/
theorem exists_layerTransport_patchField_of_isAdmissiblePatch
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
    {c : ι → ZMod n} (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c)
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)}
    (hg : ∀ (x : ι → ZMod n) (μ : ι), (∀ ν, (x ν - nearBase L j c ν).val < 4 * L ^ j) →
      (x μ - nearBase L j c μ).val + 1 < 4 * L ^ j →
        ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ / (L : ℝ) ^ j)
    (v : ι → (ι → ZMod n) → 𝔼) (lamF : (ι → ZMod n) → 𝔼)
    (hflat : ∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lamF x = 0) :
    ∃ lam : (ι → ZMod n) → 𝔼,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁),
          ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (lam x) = 0) ∧
      ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
          IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
        (layerScale L k Ω x ^ 2)⁻¹ *
          ‖v μ x - ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (lam (x + Pi.single μ 1)) - lam x)‖ ^ 2 else 0) ≤
        4 * ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
            IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (v μ x) -
            (lamF (x + Pi.single μ 1) - lamF x)‖ ^ 2 else 0) +
        64 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
          (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι) * κ₀ ^ 2 *
          ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
              IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
            (layerScale L k Ω x ^ 2)⁻¹ * ‖lamF (x + Pi.single μ 1) - lamF x‖ ^ 2 else 0) :=
  exists_layerTransport_patchField_of_isAdmissiblePatch_of_near hgeom h4 ho ho' hsep hϱ hκ₀
    le_rfl (fun p _ ↦ hU p) hsmall hadj hj hc hadm hg v lamF hflat

end LatticeGauge.Multiscale
