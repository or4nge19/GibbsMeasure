/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseGreen
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Model.LatticeGauge.TorusCutoff
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventGradient

/-!
# The gradient-Hölder endpoint of the flat `1`-form Green operator (rs17 (27.11))

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, the Green operator
`G = T⁻¹` of the flat `1`-form operator `T = Δ₁ - P + M` (rs17 (25.10)) has, besides the value,
first-difference and Laplacian endpoints (27.9)–(27.10), an interior gradient-Hölder endpoint on
every cell, rs17 (27.11): the local cutoff argument of rs17 §15 with the cutoff of §26.

* `SimpleGraph.Walk.exists_list_eq_add_sum`: a walk of length `ℓ` in a Cayley graph of a
  commutative group is a list of `ℓ` steps `± h ν`.
* `euclideanField_half_curl_add_diff_one_mulVec`: at `U = 1`, `Δ₁ = ½ C* C + D D*` is the
  componentwise lattice Laplacian `LatticeResolvent.latticeLaplacianCLM` at spacing `1`.
* `natAbs_valMinAbs_add_sub_layerCorner_le`: a site and its unit shifts are within `ℓ(x)` of
  their corner in every coordinate (the reads of the cutoff, where `torusCutoff` is `1`).
* `layerScale_le_and_layerDist_layerCorner_le` (rs17 (26.3)): within `ℓ¹` distance `3 d ℓ(y)` of
  `y`, if `6 d L ≤ ϱ`, the scales are at most `L ℓ(y)` and the corners are at layer distance at
  most `3 d L + d ≤ R_* + 2 d` from `y`, `R_* = 20 d L`.
* `norm_sub_sub_le_of_layerCorner_eq` (reduction of rs17 (27.11) to (27.9) and (27.10)): the
  local Hölder lemma (15.8) (`norm_latticeDerivCLM_apply_sub_le_of_cutoff`) with the cutoff
  `torusCutoff ℓ (2 ℓ - 1)` of the corner (`|D χ| ≤ 1/ℓ ≤ 2/ℓ`, `|Δ χ| ≤ 2 d/ℓ² ≤ 6 d/ℓ²`).
* `exists_norm_euclideanField_inv_multiscaleOneFormOperator_holder_le` (**rs17 (27.11)**, every
  `L ≥ 2`): uniformly, `‖∇_{μ'} (G f)(x') - ∇_{μ'} (G f)(x)‖ ≤ C_{G,α} ℓ(x)^{1-α} |x - x'|^α
  e^{-δ_G D(y, c)} M` on every cell, `C_{G,α} = 32 e^{δ_G (R_* + 2 d)} / (1 - α)
  [(1 + 6 d) C_G L² + 4 d C_G L + F₀]`, with the constants of (27.9)–(27.10) (colour-free); with a
  further cutoff `ζ` the bound `C_{G,α} (ℓ(x)^α [ζ]_α + ‖ζ‖_∞)` (`norm_smul_sub_smul_le_of_holder`).

## References

* rs17 `solution-r7.md`, §15.3, (15.7)–(15.8); §26, (26.2)–(26.3); §27.2, (27.9)–(27.11).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Walks of a Cayley graph as lists of steps -/

/-- **A walk of a Cayley graph of a commutative group is a list of steps**: a walk of length `ℓ`
from `x` to `z` in `addCayley (range h)` gives `ℓ` steps `± h ν` with `z = x + ∑ steps`. -/
theorem _root_.SimpleGraph.Walk.exists_list_eq_add_sum {M ι : Type*} [AddCommGroup M]
    {h : ι → M} {x z : M} (p : (SimpleGraph.addCayley (Set.range h)).Walk x z) :
    ∃ l : List M, (∀ v ∈ l, ∃ ν, v = h ν ∨ v = -h ν) ∧ l.length = p.length ∧ z = x + l.sum := by
  induction p with
  | nil => exact ⟨[], by simp, rfl, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨l, hl, hlen, rfl⟩ := ih
    rw [SimpleGraph.addCayley_adj] at hab
    obtain ⟨-, ⟨μ, hμ⟩ | ⟨μ, hμ⟩⟩ := hab
    · refine ⟨h μ :: l, fun v hv ↦ ?_, by simp [hlen], ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨μ, Or.inl rfl⟩
        · exact hl v hv
      · rw [List.sum_cons, hμ]
        abel
    · refine ⟨-h μ :: l, fun v hv ↦ ?_, by simp [hlen], ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨μ, Or.inr rfl⟩
        · exact hl v hv
      · rw [List.sum_cons, hμ]
        abel

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley
  (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The flat `1`-form Laplacian -/

/-- **The flat `1`-form Laplacian is the componentwise lattice Laplacian** (the operator `Δ₁` of
rs17 (27.10)–(27.11)): at `U = 1` on the torus, the colour vector of `Δ₁ w = (½ C* C + D D*) w`
on the bond `(x, ν)` is `Δ_1` at spacing `1` of the colour field `y ↦ w (y, ν)`. -/
theorem euclideanField_half_curl_add_diff_one_mulVec (w : ((ι → ZMod n) × ι) × κ → ℂ)
    (x : ι → ZMod n) (ν : ι) :
    euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ w)
        (x, ν) =
      LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1) 1
        (fun y ↦ euclideanField w (y, ν)) x := by
  have h1 : ∀ (M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (i : κ),
      ((of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
        M (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ w) ((x, ν), i) =
        (M *ᵥ fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) (x, i) := fun M i ↦ by
    rw [← sum_ite_component_mul]
    simp only [mulVec, dotProduct, of_apply, @eq_comm _ ν]
  rw [half_curl_add_diff_one]
  trans euclideanField (((covariantDiffMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
    (fun _ _ ↦ True) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
      covariantDiffMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (fun _ _ ↦ True) 1) *ᵥ
        fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) x
  · ext i
    exact h1 _ i
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
    LatticeResolvent.latticeLaplacianCLM_apply]
  simp only [Pi.one_apply, OneMemClass.coe_one, one_apply_eq_self, star_one, one_pow, inv_one,
    one_smul, two_smul, sub_eq_add_neg]
  rfl


/-! ### The patch of a cell (rs17 (26.3)) -/

section Patch

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [LinearOrder ι] in
/-- **A site and its unit shifts are in the cutoff window of its corner**: for `b ν ∈ {0, 1}`,
each coordinate of `x + b - x̄`, `x̄` the corner of `x`, has periodic size at most `ℓ(x)`. -/
theorem natAbs_valMinAbs_add_sub_layerCorner_le (hL : 0 < L) (x : ι → ZMod n)
    (ν : ι) {b : ℕ} (hb : b ≤ 1) :
    (x ν + b - layerCorner L k Ω x ν).valMinAbs.natAbs ≤ L ^ layer k Ω x := by
  have hm : 0 < L ^ layer k Ω x := pow_pos hL _
  have hc : layerCorner L k Ω x ν =
      (((x ν).val / L ^ layer k Ω x * L ^ layer k Ω x : ℕ) : ZMod n) := rfl
  have hsplit : (((x ν).val / L ^ layer k Ω x * L ^ layer k Ω x : ℕ) : ZMod n) +
      (((x ν).val % L ^ layer k Ω x : ℕ) : ZMod n) = x ν := by
    rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have e : x ν + b - layerCorner L k Ω x ν =
      (((((x ν).val % L ^ layer k Ω x + b : ℕ)) : ℤ) : ZMod n) := by
    calc x ν + b - layerCorner L k Ω x ν =
        (((x ν).val / L ^ layer k Ω x * L ^ layer k Ω x : ℕ) : ZMod n) +
          (((x ν).val % L ^ layer k Ω x : ℕ) : ZMod n) + b -
          (((x ν).val / L ^ layer k Ω x * L ^ layer k Ω x : ℕ) : ZMod n) := by rw [hsplit, hc]
      _ = _ := by rw [Int.cast_natCast, Nat.cast_add]; ring
  refine (natAbs_valMinAbs_le_of_intCast_eq e.symm).trans ?_
  rw [Int.natAbs_natCast]
  have := Nat.mod_lt (x ν).val hm
  omega

omit [LinearOrder ι] in
/-- **The patch of a cell** (rs17 (26.3)): if `6 d L ≤ ϱ`, every site `w` within `ℓ¹` distance
`3 d ℓ(y)` of a site `y` has scale `ℓ(w) ≤ L ℓ(y)`, and the corner of `w` is at layer distance at
most `3 d L + d` from `y`. -/
theorem layerScale_le_and_layerDist_layerCorner_le [DecidableEq ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 6 * Fintype.card ι * L ≤ ϱ) {y w : ι → ZMod n}
    (hw : torusDist y w ≤ 3 * Fintype.card ι * layerScale L k Ω y) :
    layerScale L k Ω w ≤ L * layerScale L k Ω y ∧
      layerDist 𝕋 (L : ℝ) k Ω y (layerCorner L k Ω w) ≤
        3 * Fintype.card ι * L + Fintype.card ι := by
  have hL := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hys : layerScale L k Ω y = (L : ℝ) ^ layer k Ω y := rfl
  set j := layer k Ω y with hj
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 _
  have hLj1 : (0 : ℝ) < (L : ℝ) ^ (j - 1) := pow_pos hL0 _
  have hpow : (L : ℝ) ^ j ≤ L * (L : ℝ) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      simpa using hL1
    · rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hdL : 0 ≤ (Fintype.card ι : ℝ) * L := by positivity
  have hϱ3 : 3 * (Fintype.card ι : ℝ) ≤ ϱ := by nlinarith
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hr : 2 * (3 * Fintype.card ι * (L : ℝ) ^ j) ≤ ϱ * (L : ℝ) ^ (j - 1) :=
    calc 2 * (3 * Fintype.card ι * (L : ℝ) ^ j) = 6 * Fintype.card ι * (L : ℝ) ^ j := by ring
      _ ≤ 6 * Fintype.card ι * (L * (L : ℝ) ^ (j - 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 6 * Fintype.card ι * L * (L : ℝ) ^ (j - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_right hϱ hLj1.le
  rw [hys] at hw
  constructor
  · refine layerScale_le_mul hL (layer_le_add_one_of_torusDist_le hgeom.nested hsep ?_)
    rw [← hj, pow_succ]
    calc torusDist y w ≤ 3 * Fintype.card ι * (L : ℝ) ^ j := hw
      _ ≤ ϱ * (L : ℝ) ^ j := mul_le_mul_of_nonneg_right hϱ3 hLj.le
      _ ≤ ϱ * ((L : ℝ) ^ j * L) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hLj.le hL1) hϱ0
  · have h1 := layerDist_le_of_torusDist_le hL hgeom.nested hsep (x := y) (y := w) hw
      (by rw [← hj]; exact hr)
    have h2 := layerDist_layerCorner_le hL hgeom.nested hgeom.block w
    have h3 := layerDist_triangle (G := 𝕋) (k := k) (Ω := Ω) torus_connected hL0.le y w
      (layerCorner L k Ω w)
    rw [layerDist_comm hL0.le w] at h3
    have h5 : (L : ℝ) ^ j * (L : ℝ)⁻¹ ^ (j - 1) ≤ L := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hLj1]
      exact hpow
    have h4 : 3 * Fintype.card ι * (L : ℝ) ^ j * (L : ℝ)⁻¹ ^ (j - 1) ≤
        3 * Fintype.card ι * L :=
      calc 3 * Fintype.card ι * (L : ℝ) ^ j * (L : ℝ)⁻¹ ^ (j - 1) =
          3 * Fintype.card ι * ((L : ℝ) ^ j * (L : ℝ)⁻¹ ^ (j - 1)) := by ring
        _ ≤ 3 * Fintype.card ι * L := mul_le_mul_of_nonneg_left h5 (by positivity)
    rw [← hj] at h1
    linarith

end Patch

/-! ### The local Hölder estimate (rs17 §15.3 with the cutoff of §26) -/

section Holder

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- **Reduction of rs17 (27.11) to (27.9) and (27.10)** (the local cutoff argument of §15 with the
cutoff of §26): let `u` be a field on the torus with, at every site `w` (`w̄` its corner),
`‖u(w)‖ ≤ K₀ ℓ(w)² e^{-δ D(w̄, c)} M`, `‖u(w + e_μ) - u(w)‖ ≤ K₁ ℓ(w) e^{-δ D(w̄, c)} M` and
`‖Δ u(w)‖ ≤ K₂ e^{-δ D(w̄, c)} M`. If `6 d L ≤ ϱ`, then for two sites `x, x'` of one cell, every
direction `μ` and `0 ≤ α < 1`,
`‖∇_μ u(x') - ∇_μ u(x)‖ ≤ 32 e^{δ (R_* + 2 d)} / (1 - α) ((1 + 6 d) K₀ L² + 4 d K₁ L + K₂)
ℓ(x)^{1-α} |x - x'|^α e^{-δ D(x̄, c)} M`, `R_* = 20 d L`, `|x - x'|` the graph distance. -/
theorem norm_sub_sub_le_of_layerCorner_eq [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 6 * Fintype.card ι * L ≤ ϱ) {δ K₀ K₁ K₂ α M : ℝ} (hδ : 0 ≤ δ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) (c : ι → ZMod n) (u : (ι → ZMod n) → E)
    (hu : ∀ w, ‖u w‖ ≤ K₀ * layerScale L k Ω w ^ 2 *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω w) c)) * M)
    (hDu : ∀ w μ, ‖u (w + Pi.single μ 1) - u w‖ ≤ K₁ * layerScale L k Ω w *
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω w) c)) * M)
    (hΔu : ∀ w, ‖LatticeResolvent.latticeLaplacianCLM E (Pi.single · 1) 1 u w‖ ≤
      K₂ * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω w) c)) * M)
    {x x' : ι → ZMod n} (hx : layerCorner L k Ω x' = layerCorner L k Ω x) (μ : ι) :
    ‖u (x' + Pi.single μ 1) - u x' - (u (x + Pi.single μ 1) - u x)‖ ≤
      32 * Real.exp (δ * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
        ((1 + 6 * Fintype.card ι) * K₀ * L ^ 2 + 4 * Fintype.card ι * K₁ * L + K₂) *
        layerScale L k Ω x ^ (1 - α) * ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  have hL := hgeom.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set y := layerCorner L k Ω x with hy
  set m : ℕ := L ^ layer k Ω x with hm
  have hm0 : 0 < m := pow_pos hL _
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hsx : layerScale L k Ω x = m := by simp [layerScale, hm]
  have hsy : layerScale L k Ω y = m := by rw [hy, layerScale_layerCorner hgeom, hsx]
  set χ := torusCutoff m (2 * m - 1) y with hχdef
  set E' := Real.exp (δ * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) *
    Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c)) with hE'
  -- the patch: scales and weights (rs17 (26.3))
  have hpatch : ∀ z, torusDist y z ≤ 3 * Fintype.card ι * m →
      layerScale L k Ω z ≤ L * m ∧
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤ E' := by
    intro z hz
    obtain ⟨h1, h2⟩ := layerScale_le_and_layerDist_layerCorner_le hgeom hsep hϱ
      (y := y) (w := z) (by rw [hsy]; exact hz)
    refine ⟨by rw [← hsy]; exact h1, ?_⟩
    rw [hE', ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := layerDist_triangle (G := 𝕋) (k := k) (Ω := Ω) torus_connected hL0.le y
      (layerCorner L k Ω z) c
    have h4 := mul_le_mul_of_nonneg_left h3 hδ
    have h5 := mul_le_mul_of_nonneg_left h2 hδ
    have h6 : 0 ≤ δ * (Fintype.card ι * L) := by positivity
    have h7 : 0 ≤ δ * Fintype.card ι := by positivity
    nlinarith
  -- the support of the cutoff, and its neighbours
  have hsupp : ∀ z, χ z ≠ 0 → torusDist y z + 1 ≤ 3 * Fintype.card ι * m := by
    intro z h0
    have h1 := torusDist_le_of_torusCutoff_ne_zero h0
    have hc : ((2 * m - 1 + (m - 1) : ℕ) : ℝ) + 2 = 3 * m := by
      have : 2 * m - 1 + (m - 1) + 2 = 3 * m := by omega
      exact_mod_cast this
    nlinarith
  have hnb : ∀ z z', torusDist z' z ≤ 1 → χ z' ≠ 0 → torusDist y z ≤ 3 * Fintype.card ι * m :=
    fun z z' hzz h0 ↦ by
      have := torusDist_triangle y z' z
      linarith [hsupp z' h0]
  have hplus : ∀ (z : ι → ZMod n) (ν : ι), torusDist (z + Pi.single ν 1) z ≤ 1 := fun z ν ↦ by
    rw [torusDist_comm]; exact torusDist_add_single_le z ν
  have hminus : ∀ (z : ι → ZMod n) (ν : ι), torusDist (z + -Pi.single ν 1) z ≤ 1 := fun z ν ↦ by
    have h := torusDist_add_single_le (z + -Pi.single ν 1) ν
    rwa [neg_add_cancel_right] at h
  have hself : ∀ z : ι → ZMod n, torusDist z z ≤ 1 := fun z ↦ by
    rw [torusDist_self]; exact zero_le_one
  -- the reads of the product rule lie in the patch
  have hΔχ0 : ∀ z, χ z ≠ 0 ∨ LatticeResolvent.latticeLaplacianCLM ℝ (Pi.single · 1) 1 χ z ≠ 0 →
      torusDist y z ≤ 3 * Fintype.card ι * m := by
    intro z hz
    by_contra hfar
    have h0 : ∀ z', torusDist z' z ≤ 1 → χ z' = 0 := fun z' hz' ↦ by
      by_contra h
      exact hfar (hnb z z' hz' h)
    rcases hz with hz | hz
    · exact hz (h0 z (hself z))
    · refine hz ?_
      simp only [LatticeResolvent.latticeLaplacianCLM_apply, one_pow, inv_one, one_smul]
      refine sum_eq_zero fun ν _ ↦ ?_
      rw [h0 z (hself z), h0 _ (hplus z ν), h0 _ (hminus z ν)]
      simp
  have hDχ0 : ∀ ν z, LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1 ν χ z ≠ 0 →
      torusDist y z ≤ 3 * Fintype.card ι * m := by
    intro ν z hz
    by_contra hfar
    have h0 : ∀ z', torusDist z' z ≤ 1 → χ z' = 0 := fun z' hz' ↦ by
      by_contra h
      exact hfar (hnb z z' hz' h)
    refine hz ?_
    simp only [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
    rw [h0 z (hself z), h0 _ (hplus z ν), sub_zero]
  -- the constants are nonnegative
  have hs0 : ∀ w, 0 < layerScale L k Ω w := layerScale_pos hL
  have hK₀ : 0 ≤ K₀ * M := by
    have h := (norm_nonneg _).trans (hu 0)
    have hp : 0 < layerScale L k Ω 0 ^ 2 *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω 0) c)) :=
      mul_pos (pow_pos (hs0 0) 2) (Real.exp_pos _)
    nlinarith
  have hK₁ : 0 ≤ K₁ * M := by
    have h := (norm_nonneg _).trans (hDu 0 (Classical.arbitrary ι))
    have hp : 0 < layerScale L k Ω 0 *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω 0) c)) :=
      mul_pos (hs0 0) (Real.exp_pos _)
    nlinarith
  have hK₂ : 0 ≤ K₂ * M := by
    have h := (norm_nonneg _).trans (hΔu 0)
    have hp := Real.exp_pos (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω 0) c))
    nlinarith
  have hE'0 : 0 < E' := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  -- the bounds of the local Hölder lemma on the patch
  have hu' : ∀ z, χ z ≠ 0 ∨ LatticeResolvent.latticeLaplacianCLM ℝ (Pi.single · 1) 1 χ z ≠ 0 →
      ‖u z‖ ≤ K₀ * M * L ^ 2 * m ^ 2 * E' := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hpatch z (hΔχ0 z hz)
    refine (hu z).trans ?_
    calc K₀ * layerScale L k Ω z ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M
        = K₀ * M * layerScale L k Ω z ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by ring
      _ ≤ K₀ * M * (L * m) ^ 2 * E' :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs0 z).le h1 2) hK₀) h2
            (Real.exp_pos _).le (mul_nonneg hK₀ (by positivity))
      _ = K₀ * M * L ^ 2 * m ^ 2 * E' := by ring
  have hDu' : ∀ ν z, LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1 ν χ z ≠ 0 →
      ‖LatticeResolvent.latticeDerivCLM E (Pi.single · 1) 1 ν u z‖ ≤ K₁ * M * L * m * E' :=
    fun ν z hz ↦ by
      obtain ⟨h1, h2⟩ := hpatch z (hDχ0 ν z hz)
      simp only [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
      refine (hDu z ν).trans ?_
      calc K₁ * layerScale L k Ω z *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) * M
          = K₁ * M * layerScale L k Ω z *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by ring
        _ ≤ K₁ * M * (L * m) * E' :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hK₁) h2 (Real.exp_pos _).le
              (mul_nonneg hK₁ (by positivity))
        _ = K₁ * M * L * m * E' := by ring
  have hΔu' : ∀ z, χ z ≠ 0 →
      ‖LatticeResolvent.latticeLaplacianCLM E (Pi.single · 1) 1 u z‖ ≤ K₂ * M * E' :=
    fun z hz ↦ (hΔu z).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_left (hpatch z (hΔχ0 z (Or.inl hz))).2 hK₂))
  -- the cutoff of rs17 §26: `|χ| ≤ 1`, `|D χ| ≤ 2 / m`, `|Δ χ| ≤ 6 d / m²`
  have hχ : ∀ z, |χ z| ≤ 1 := fun z ↦
    abs_le.2 ⟨by linarith [torusCutoff_nonneg m (2 * m - 1) y z], torusCutoff_le_one hm0 _ _ _⟩
  have hDχ : ∀ ν z, |LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1) 1 ν χ z| ≤ 2 / m :=
    fun ν z ↦ by
      simp only [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
      refine (abs_torusCutoff_add_single_sub_le hm0 _ y z ν).trans ?_
      rw [div_eq_mul_inv]
      linarith [inv_nonneg.2 hmR.le]
  have hΔχ : ∀ z, |LatticeResolvent.latticeLaplacianCLM ℝ (Pi.single · 1) 1 χ z| ≤
      6 * Fintype.card ι / m ^ 2 := fun z ↦ by
    simp only [LatticeResolvent.latticeLaplacianCLM_apply, one_pow, inv_one, one_smul]
    have heq : ∑ ν, ((2 : ℝ) • χ z - χ (z + Pi.single ν 1) - χ (z + -Pi.single ν 1)) =
        -(∑ ν, (χ (z + Pi.single ν 1) + χ (z + Pi.single ν (-1)) - 2 * χ z)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [← Pi.single_neg, smul_eq_mul]
      ring
    rw [heq, abs_neg]
    refine (abs_sum_torusCutoff_second_le hm0 _ y z).trans ?_
    rw [div_eq_mul_inv]
    have := inv_nonneg.2 (pow_pos hmR 2).le
    nlinarith
  -- `χ = 1` at the four reads
  have hone : ∀ z, layerCorner L k Ω z = y → layer k Ω z = layer k Ω x → ∀ t : ℕ, t ≤ 1 →
      χ (z + Pi.single μ (t : ZMod n)) = 1 := by
    intro z hz hl t ht
    rw [hχdef]
    unfold torusCutoff
    refine prod_eq_one fun ν _ ↦ smoothWindow_eq_one hm0 ?_
    have hb : (Pi.single μ (t : ZMod n) : ι → ZMod n) ν =
        ((if ν = μ then t else 0 : ℕ) : ZMod n) := by
      rw [Pi.single_apply]
      split_ifs <;> simp
    have := natAbs_valMinAbs_add_sub_layerCorner_le (k := k) (Ω := Ω) hL z ν
      (b := if ν = μ then t else 0) (by split_ifs <;> omega)
    rw [hz, hl, ← hm] at this
    rw [Pi.add_apply, hb]
    omega
  have hlay : ∀ z, layer k Ω (layerCorner L k Ω z) = layer k Ω z :=
    layer_layerCorner hL hgeom.nested hgeom.block
  have hlx' : layer k Ω x' = layer k Ω x := by rw [← hlay x', hx, hlay x]
  have hχ₁ : χ x = 1 := by simpa using hone x rfl rfl 0 (by norm_num)
  have hχ₂ : χ (x + Pi.single μ 1) = 1 := by simpa using hone x rfl rfl 1 le_rfl
  have hχ₃ : χ x' = 1 := by simpa using hone x' hx hlx' 0 (by norm_num)
  have hχ₄ : χ (x' + Pi.single μ 1) = 1 := by simpa using hone x' hx hlx' 1 le_rfl
  -- a shortest path from `x` to `x'`
  obtain ⟨p, hp⟩ := (torus_connected (ι := ι) (n := n)).exists_walk_length_eq_dist x x'
  obtain ⟨l, hl, hlen, hx'⟩ := p.exists_list_eq_add_sum
  rw [hx'] at hχ₃ hχ₄
  have H := LatticeResolvent.norm_latticeDerivCLM_apply_sub_le_of_cutoff (E := E)
    (Pi.single · 1 : ι → ι → ZMod n) (h := 1) (s := m) (α := α) (A₁ := 2)
    (A₂ := 6 * Fintype.card ι) one_pos hmR hα0 hα1 χ u hχ hDχ hΔχ
    (mul_nonneg (mul_nonneg (mul_nonneg hK₀ (by positivity)) (by positivity)) hE'0.le)
    (mul_nonneg (mul_nonneg (mul_nonneg hK₁ (by positivity)) (by positivity)) hE'0.le)
    (mul_nonneg hK₂ hE'0.le) hu' hDu' hΔu' μ x hl hχ₁ hχ₂ hχ₃ hχ₄
  simp only [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul, ← hx'] at H
  refine H.trans (le_of_eq ?_)
  rw [hlen, hp, hsx, one_mul, hE']
  have hα : (1 : ℝ) - α ≠ 0 := by linarith
  field_simp
  ring

/-- **The constant of the gradient-Hölder endpoint dominates the gradient constant**:
`K₁ ≤ 32 e^E / (1 - α) ((1 + 6 d) K₀ L² + 4 d K₁ L + K₂)` for `K₀, K₁, K₂, d, E ≥ 0`,
`4 d L ≥ 1` and `0 ≤ α < 1` (rs17 §27.2 after (27.11): "the displayed factor `32/(1-α)` already
dominates"). -/
theorem le_holderConst {K₀ K₁ K₂ d L E α : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hd : 0 ≤ d) (hdL : 1 ≤ 4 * d * L) (hE : 0 ≤ E) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    K₁ ≤ 32 * Real.exp E / (1 - α) * ((1 + 6 * d) * K₀ * L ^ 2 + 4 * d * K₁ * L + K₂) := by
  have hP : 1 ≤ 32 * Real.exp E / (1 - α) := by
    rw [le_div_iff₀ (sub_pos.2 hα1), one_mul]
    have := Real.one_le_exp hE
    linarith
  have h1 : K₁ ≤ 4 * d * K₁ * L := by nlinarith
  have h0 : 0 ≤ (1 + 6 * d) * K₀ * L ^ 2 := by positivity
  have hb : K₁ ≤ (1 + 6 * d) * K₀ * L ^ 2 + 4 * d * K₁ * L + K₂ := by linarith
  exact hb.trans (le_mul_of_one_le_left (hK₁.trans hb) hP)

/-- **A further cutoff on a Hölder difference** (rs17 §27.2 after (27.11), "the global product
inequality"): if `‖v' - v‖ ≤ C ℓ^{1-α} r^α e M`, `‖v‖ ≤ K ℓ e M`, `K ≤ C`, `|s'| ≤ Z` and
`|s' - s| ≤ H r^α`, then `‖s' v' - s v‖ ≤ C (ℓ^α H + Z) ℓ^{1-α} r^α e M`, from
`s' v' - s v = s' (v' - v) + (s' - s) v`. -/
theorem norm_smul_sub_smul_le_of_holder {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {v v' : F} {s s' C K Z H ℓ r α e M : ℝ} (hℓ : 0 < ℓ) (he : 0 ≤ e) (hM : 0 ≤ M) (hKC : K ≤ C)
    (hZ : |s'| ≤ Z) (hH : |s' - s| ≤ H * r ^ α)
    (h1 : ‖v' - v‖ ≤ C * ℓ ^ (1 - α) * r ^ α * e * M) (h2 : ‖v‖ ≤ K * ℓ * e * M) :
    ‖s' • v' - s • v‖ ≤ C * (ℓ ^ α * H + Z) * ℓ ^ (1 - α) * r ^ α * e * M := by
  have hsplit : s' • v' - s • v = s' • (v' - v) + (s' - s) • v := by
    rw [smul_sub, sub_smul]; abel
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  have hHr : 0 ≤ H * r ^ α := (abs_nonneg _).trans hH
  have hℓα : ℓ ^ α * ℓ ^ (1 - α) = ℓ := by
    rw [← Real.rpow_add hℓ, add_sub_cancel, Real.rpow_one]
  have h2' : ‖v‖ ≤ C * ℓ * e * M := h2.trans (by gcongr)
  calc ‖s' • v' - s • v‖ ≤ |s'| * ‖v' - v‖ + |s' - s| * ‖v‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ Z * (C * ℓ ^ (1 - α) * r ^ α * e * M) + H * r ^ α * (C * ℓ * e * M) :=
        add_le_add (mul_le_mul hZ h1 (norm_nonneg _) hZ0) (mul_le_mul hH h2' (norm_nonneg _) hHr)
    _ = C * (ℓ ^ α * H + Z) * ℓ ^ (1 - α) * r ^ α * e * M := by
        rw [show C * ℓ * e * M = C * (ℓ ^ α * ℓ ^ (1 - α)) * e * M by rw [hℓα]]
        ring

end Holder

/-! ### The uniform statement -/

section Uniform

universe u

variable (ι) in
/-- **rs17 (27.11)**: the interior gradient-Hölder endpoint of the
flat `1`-form Green operator `G = T⁻¹`, `T = Δ₁ - P + M` (rs17 (25.10)), uniformly in the volume,
the depth and the domains, with the constants of (27.9)–(27.10)
(`exists_norm_euclideanField_inv_multiscaleOneFormOperator_le`). Under the hypotheses of that
theorem with the separation `6 d L ≤ ϱ` (rs17 §26 takes `ϱ > 100 d L²`), for `0 ≤ α < 1`, every
source `f` supported on the bonds based in the cell of a corner `c` with colour vectors of norm at
most `M`, two sites `x, x'` of one cell (`y` their corner) and directions `μ', ν'`,

  `‖∇_{μ'} (G f)(x', ν') - ∇_{μ'} (G f)(x, ν')‖ ≤ C_{G,α} ℓ(x)^{1-α} |x - x'|^α e^{-δ_G D(y, c)} M`,

`∇_{μ'} u(x) = u(x + e_{μ'}) - u(x)`, `|x - x'|` the graph distance of the torus,
`C_{G,α} = 32 e^{δ_G (R_* + 2 d)} / (1 - α) [(1 + 6 d) C_G L² + 4 d C_G L + F₀]`, `R_* = 20 d L`,
`δ_G = μ/8`, `C_G = c_p F₀ κ_{μ/8}` and `F₀` of (27.6): `ℓ(y)^{α-1} [∇ G f]_α` on the cell of `y`
is at most `C_{G,α} e^{-δ_G D(y, c)} M`. For a further real cutoff `ζ` with `|ζ| ≤ Z` and
`|ζ(w') - ζ(w)| ≤ H |w - w'|^α` on the cell (rs17's remark after (27.11)),

  `‖ζ(x') ∇_{μ'} (G f)(x', ν') - ζ(x) ∇_{μ'} (G f)(x, ν')‖ ≤
    C_{G,α} (ℓ(x)^α H + Z) ℓ(x)^{1-α} |x - x'|^α e^{-δ_G D(y, c)} M`,

i.e. `ℓ(y)^{α-1} [ζ ∇ G f]_α ≤ C_{G,α} (ℓ(y)^α [ζ]_α + ‖ζ‖_∞) e^{-δ_G D(y, c)} M`, by the product
inequality (`norm_smul_sub_smul_le_of_holder`; `C_G ≤ C_{G,α}`, `le_holderConst`). Proof: (27.9)
and (27.10), with `Δ₁` the componentwise lattice Laplacian
(`euclideanField_half_curl_add_diff_one_mulVec`), in the local Hölder lemma
(15.8) with the cutoff of the cell (`norm_sub_sub_le_of_layerCorner_eq`). The constants are those
of (27.9)–(27.10), independent of the colour type. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_holder_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 1 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      μ ≤ t → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) → 6 * Fintype.card ι * L ≤ ϱ →
      t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
    ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
    ∀ M : ℝ, (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) →
    ∀ α : ℝ, 0 ≤ α → α < 1 →
    ∀ x x' : ι → ZMod n, layerCorner L k Ω x' = layerCorner L k Ω x → ∀ μ' ν' : ι,
      ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
          (x' + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
          (x', ν') -
        (euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
          (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν'))‖ ≤
        32 * Real.exp (μ / 8 * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * (c_p * (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
            layerSumConst (Fintype.card ι) L (μ / 8)) * L ^ 2 +
          4 * Fintype.card ι * (c_p * (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
            layerSumConst (Fintype.card ι) L (μ / 8)) * L +
          (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) *
          layerScale L k Ω x ^ (1 - α) * ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))).dist x x' : ℝ) ^ α *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M ∧
      ∀ (ζ : (ι → ZMod n) → ℝ) (Z Hζ : ℝ), (∀ w, |ζ w| ≤ Z) →
      (∀ w w', layerCorner L k Ω w = layerCorner L k Ω x →
        layerCorner L k Ω w' = layerCorner L k Ω x →
        |ζ w' - ζ w| ≤ Hζ * ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist w w' : ℝ) ^ α) →
      ‖ζ x' • (euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
           (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
           (x' + Pi.single μ' 1, ν') -
         euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
           (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
           (x', ν')) -
        ζ x • (euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
            (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x, ν'))‖ ≤
        32 * Real.exp (μ / 8 * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * (c_p * (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
            layerSumConst (Fintype.card ι) L (μ / 8)) * L ^ 2 +
          4 * Fintype.card ι * (c_p * (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
            layerSumConst (Fintype.card ι) L (μ / 8)) * L +
          (1 + √(Fintype.card ι) *
            (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
            (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
              layerSumConst (Fintype.card ι) L μ ^ 2 +
              8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) *
          (layerScale L k Ω x ^ α * Hζ + Z) *
          layerScale L k Ω x ^ (1 - α) * ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))).dist x x' : ℝ) ^ α *
          Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) * M := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_le ι hL ha
  refine ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀, ?_⟩
  intro ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθ hθp hθq hcν hcμ h6 ht1 htν htγ hte n _ k Ω o
    hgeom ho hall hn hsep κ _ _ Q' γ' hγ' hQ' hU hker c hc f hf M hM α hα0 hα1 x x' hx μ' ν'
  have hdL : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
  have H' := H ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθ hθp hθq hcν hcμ (by linarith) ht1 htν
    htγ hte n k Ω o hgeom ho hall hsep κ Q' γ' hγ' hQ' hU hker c hc f hf M hM
  have hhol := norm_sub_sub_le_of_layerCorner_eq hgeom hsep h6 (by positivity) hα0 hα1 c
    (fun w ↦ euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (w, ν'))
    (fun w ↦ (H' w ν').1) (fun w μ'' ↦ (H' w ν').2.1 μ'') (fun w ↦ by
      have h := (H' w ν').2.2
      rwa [euclideanField_half_curl_add_diff_one_mulVec] at h) hx μ'
  refine ⟨hhol, fun ζ Z Hζ hZ hHζ ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (x, ν'))
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hdL : 1 ≤ 4 * (Fintype.card ι : ℝ) * L := by nlinarith
  have hcp0 : 0 < c_p := zero_lt_one.trans_le hcp
  have hκ₁ := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκ₂ := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκ₈ := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  refine norm_smul_sub_smul_le_of_holder (F := EuclideanSpace ℂ κ)
    (layerScale_pos (NeZero.pos L) x) (Real.exp_pos _).le hM0
    (le_holderConst (by positivity) (by positivity) (by positivity) (by positivity) hdL
      (by positivity) hα0 hα1) (hZ x') (hHζ x x' rfl hx) hhol ?_
  exact (H' x ν').2.1 μ'

end Uniform

end LatticeGauge.Multiscale
