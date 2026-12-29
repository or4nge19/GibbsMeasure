/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The chamber determinant: a non-vanishing point and charge conjugation

As a function of the `U(1)` link field, the chamber determinant `det 𝒟` of `Model/ChamberDirac`
is a Laurent polynomial in the link variables. This file proves, in every dimension and for every
real mass parameter, that it is not identically zero — the input that makes the finite-volume
law of `Model/AbelianGauge/ChamberLaw` normalizable — and that it is invariant under charge
conjugation `u ↦ u⁻¹` (`A ↦ -A`).

## The formulas transcribed

From *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions* ([Q] §§2.2–2.4)
and its manuscript ([M] §3); [Q]'s coordinates `x₁, x₂, x₃` are Lean's `x 0, x 1, x 2`.

* [M] Lemma 3.2: order the six values of `y_μ(x)` as `-v₁, -v₂, -v₃, v₃, v₂, v₁`; each layer has
  `8V` sites; each site has a unique neighbour `x↑` in the next layer and a unique `x↓` in the
  preceding one, the other two staying in its layer; the upward map is a bijection with inverse
  the downward map; its bond types in layers `1, …, 6` are (2.20) `(2, 1, 0, 1, 2, 3)`; its phase
  is `1` in layers `1, …, 5` and `u_b`, `b = (π(x), μ)`, in layer `6`.
* [Q] (2.19)–(2.21), [M] Proposition 3.3: the coefficient of `∏_{b ∥ e_μ} u_b^{32}` in `det 𝒟` is
  `C_*^V`, `C_* = (w₀/2)^32 (w₁/2)^64 (w₂/2)^64 (w₃/2)^32 (1 - ρ²)^96 > 0`, independent of `M`,
  with `det w(x, x↑) = (w_{i_k}/2)⁴ (1 - ρ²)²`; in particular `det 𝒟` is not identically zero.
* [Q] §2.4: `C = σ₂ ⊕ σ₂`, `C γ_vᵀ C⁻¹ = -γ_v`, and with the reversal of the oriented bond
  `C (𝒟_A)ᵀ C⁻¹ = 𝒟_{-A}`: the determinant is unchanged by `A ↦ -A`.

## The proof here

* **Layers.** With `η = (2 (n - j) + 1)_j` (`layerVector`; `(5, 3, 1)` in three dimensions) every
  wall reflection satisfies `sᵢ • η = η - 2 nᵢ - 4 (n + 1) tᵢ`, `tᵢ` its translation part
  (`wallReflection_right_smul_layerVector`). The layer height of a chamber site `(k, r)` along
  `μ` is `(r • η) μ` (`±5, ±3, ±1` are [M]'s six layers), and a bond of type `i` changes it,
  together with `4 (n + 1)` times the photon step, by `-2 v`, `v = (r • nᵢ) μ ∈ {-1, 0, 1}` its
  layer sign (`mul_wallReflection_right_smul_layerVector_apply`, `smul_wallNormal_apply_mem`).
* **The up and down maps.** Each coordinate has exactly one wall normal with entry `1` and one
  with entry `-1` (`existsUnique_wallNormal_apply_eq`: the affine Dynkin diagram of the walls is a
  cycle), so each site has exactly one bond of each layer sign (`layerBond`), and the downward and
  upward maps are inverse bijections (`layerNeighbor_neg_layerNeighbor`,
  `bijective_layerNeighbor`): [M] Lemma 3.2.
* **The pencil.** In the link field `ε^{4 (n + 1)}` along `μ` (`ε ∈ U(1)`), conjugation by the
  site-diagonal `ε^{∓(r • η) μ}` puts `ε^{-2v}` on every bond (`bondPhase_ite_linkEquiv_symm`);
  times `ε²` this is the value at `ε` of a polynomial matrix (`chamberLayerPencil`,
  `map_eval_chamberLayerPencil_coe_circle`) whose value at `0` is minus the downward hopping
  (`map_eval_zero_chamberLayerPencil`), invertible because its blocks are:
  `(ρ - γ_d) (ρ + γ_d) = ρ² - 1` (`isUnit_det_bondHopping`, `Matrix.isUnit_det_hoppingMatrix`).
  A polynomial matrix invertible at one point is invertible off a finite set
  (`Matrix.finite_setOf_det_map_eval_eq_zero`), and `U(1)` is infinite.

The extreme coefficient (2.21) itself, and with it the explicit lower bound
`r_q^{3V} e^{-6 r_q² V} C_*^V ≤ Z_𝕋[1]` of (2.22), are not proved here; the non-vanishing is.

## Main results

* `exists_det_chamberDirac_ne_zero` ([Q] Proposition 2.2, last assertion): for a Clifford family,
  `ρ² ≠ 1` and non-zero weights, `det 𝒟 ≠ 0` at a link field equal to some `t ∈ U(1)` along one
  direction and to `1` elsewhere, for every mass parameter, on every quotient of `ℤ^{n+1}`.
* `continuous_chamberDirac`, `bondPhase_mul`, `bondPhase_inv`: the chamber Dirac matrix is
  continuous in the link field, and the bond phases are multiplicative in it.
* `det_chamberDirac_inv`, `det_chamberDirac_pauli_inv` ([Q] §2.4): `det 𝒟_{u⁻¹} = det 𝒟_u` for
  Hermitian spin matrices carried to their negatives by complex conjugation and a similarity
  `V γ̄_μ V⁻¹ = -γ_μ` (`V = σ₂` for the Pauli matrices,
  `Matrix.pauli_one_mul_map_star_mul_pauli_one`);
  `map_star_chamberDirac`, `hoppingMatrix_id_mul_chamberDirac_mul`: complex conjugation and spin
  conjugation of the chamber Dirac matrix.

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §§2.2–2.4.
* [M] its manuscript, Lemma 3.2 and Proposition 3.3.
-/

@[expose] public section

open Equiv Finset Function Matrix SemidirectProduct CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### The wall normals coordinatewise -/

/-- **The wall normals coordinatewise**: `n_i = e_{n - i} - e_{n + 1 - i}`, where `e_{-1}` and
`e_{n + 1}` are read as `0`. -/
theorem wallNormal_apply (i : Fin (n + 2)) (j : Fin (n + 1)) :
    wallNormal i j =
      (if (j : ℕ) + i = n then 1 else 0) - if (j : ℕ) + i = n + 1 then 1 else 0 := by
  induction i using wall_induction with
  | zero =>
    simp only [wallNormal_zero, Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero,
      add_zero]
    split_ifs <;> omega
  | mid c =>
    simp only [wallNormal_succ_castSucc, Pi.add_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
    split_ifs <;> omega
  | last =>
    simp only [wallNormal_last, Pi.single_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    split_ifs <;> omega

theorem wallNormal_apply_eq_one_iff {i : Fin (n + 2)} {j : Fin (n + 1)} :
    wallNormal i j = 1 ↔ (j : ℕ) + i = n := by
  rw [wallNormal_apply]
  split_ifs <;> omega

theorem wallNormal_apply_eq_neg_one_iff {i : Fin (n + 2)} {j : Fin (n + 1)} :
    wallNormal i j = -1 ↔ (j : ℕ) + i = n + 1 := by
  rw [wallNormal_apply]
  split_ifs <;> omega

theorem wallNormal_apply_mem (i : Fin (n + 2)) (j : Fin (n + 1)) :
    wallNormal i j = -1 ∨ wallNormal i j = 0 ∨ wallNormal i j = 1 := by
  rw [wallNormal_apply]
  split_ifs <;> omega

/-- **Each coordinate has exactly one wall normal of each sign**: `n_i(j) = 1` only at
`i = n - j`, and `n_i(j) = -1` only at `i = n + 1 - j` (the affine Dynkin diagram of the walls is a
cycle). -/
theorem existsUnique_wallNormal_apply_eq (j : Fin (n + 1)) (s : ℤˣ) :
    ∃! i : Fin (n + 2), wallNormal i j = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨⟨n - j, by omega⟩, wallNormal_apply_eq_one_iff.2 (by simp only; omega),
      fun i hi ↦ Fin.ext ?_⟩
    have := wallNormal_apply_eq_one_iff.1 (by simpa using hi)
    simp only
    omega
  · refine ⟨⟨n + 1 - j, by omega⟩, ?_, fun i hi ↦ Fin.ext ?_⟩
    · simp only [Units.val_neg, Units.val_one]
      exact wallNormal_apply_eq_neg_one_iff.2 (by simp only; omega)
    · have := wallNormal_apply_eq_neg_one_iff.1 (by simpa using hi)
      simp only
      omega

/-- The integer form of `wallReflection_right_smul_wallNormal`: the reflection in a wall reverses
its normal. -/
theorem wallReflection_right_smul_wallNormal_int (i : Fin (n + 2)) :
    (wallReflection i).right • wallNormal i = -wallNormal i := by
  funext j
  have h := congrFun (wallReflection_right_smul_wallNormal i) j
  simp only [SignedPerm.smul_apply, Pi.neg_apply, Units.smul_def, zsmul_eq_mul] at h ⊢
  exact_mod_cast h

/-! ### The layers along a direction -/

variable (n) in
/-- The **layer vector** `η = (2 (n - j) + 1)_j`, `(5, 3, 1)` in three dimensions: each wall
reflection moves it by twice its normal, up to the photon step
(`wallReflection_right_smul_layerVector`). The heights `(r • η) μ = ±η_j` of the chamber sites
along `μ` are the layers of [M] Lemma 3.2 (`y_μ = ±v_{j+1}`). -/
def layerVector : Fin (n + 1) → ℤ :=
  fun j ↦ 2 * ((n : ℤ) - j) + 1

/-- **Every wall reflection moves the layer vector by twice its normal**:
`sᵢ • η = η - 2 nᵢ - 4 (n + 1) tᵢ`, `tᵢ` the translation part of `sᵢ`. -/
theorem wallReflection_right_smul_layerVector (i : Fin (n + 2)) :
    (wallReflection i).right • layerVector n =
      layerVector n - (2 : ℤ) • wallNormal i -
        (4 * ((n : ℤ) + 1)) • translationPart (wallReflection i) := by
  rw [translationPart_wallReflection]
  funext j
  induction i using wall_induction with
  | zero =>
    have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
    have hr : (wallReflection (0 : Fin (n + 2))).right =
        inl (Pi.mulSingle (Fin.last n) (-1 : ℤˣ)) := by
      rw [wallReflection_zero, right_inr]
    rw [ite_eq_right h0, hr, SignedPerm.inl_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero, wallNormal_zero,
      smul_eq_mul, layerVector, Pi.mulSingle_apply, Pi.single_apply]
    split_ifs with hj
    · subst hj
      simp
    · simp
  | mid c =>
    have hc : c.castSucc.succ ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]; omega
    have hr : (wallReflection c.castSucc.succ).right =
        inr (Equiv.swap c.rev.castSucc c.rev.succ) := by
      rw [wallReflection_succ_castSucc, right_inr]
    rw [ite_eq_right hc, hr, SignedPerm.inr_smul, Equiv.swap_inv]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_zero, sub_zero,
      wallNormal_succ_castSucc, Pi.add_apply, smul_eq_mul, layerVector]
    have h1 : (c.rev.castSucc : ℕ) + 1 = c.rev.succ := by simp
    rcases eq_or_ne j c.rev.castSucc with rfl | hj1
    · rw [swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne (castSucc_rev_ne_succ_rev c)]
      push_cast [← h1]
      ring
    · rcases eq_or_ne j c.rev.succ with rfl | hj2
      · rw [swap_apply_right, Pi.single_eq_same,
          Pi.single_eq_of_ne (castSucc_rev_ne_succ_rev c).symm]
        push_cast [← h1]
        ring
      · rw [swap_apply_of_ne_of_ne hj1 hj2, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2]
        ring
  | last =>
    have hr : (wallReflection (Fin.last (n + 1))).right =
        inl (Pi.mulSingle (0 : Fin (n + 1)) (-1 : ℤˣ)) := by
      rw [wallReflection_last]
    rw [ite_eq_left rfl, hr, SignedPerm.inl_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, wallNormal_last, smul_eq_mul, layerVector,
      Pi.mulSingle_apply, Pi.single_apply]
    split_ifs with hj
    · subst hj
      simp
      ring
    · simp

/-- **The layer sign of a bond** `(r • nᵢ) μ` is `s` iff `nᵢ` is `r.left μ · s` at the coordinate
`r.right⁻¹ μ` that `r` carries to `μ`. -/
theorem smul_wallNormal_apply_eq_iff (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
    (μ : Fin (n + 1)) (s : ℤˣ) :
    (r • wallNormal i) μ = s ↔ wallNormal i (r.right⁻¹ μ) = (r.left μ * s : ℤˣ) := by
  rw [SignedPerm.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mul]
  rcases Int.units_eq_one_or (r.left μ) with h | h <;> rw [h]
  · simp
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul]
    omega

/-- Each chamber site has exactly one bond of each layer sign `s = ±1` along `μ`. -/
theorem existsUnique_smul_wallNormal_apply_eq (r : SignedPerm (Fin (n + 1))) (μ : Fin (n + 1))
    (s : ℤˣ) : ∃! i : Fin (n + 2), (r • wallNormal i) μ = s := by
  simp only [smul_wallNormal_apply_eq_iff]
  exact existsUnique_wallNormal_apply_eq _ _

theorem smul_wallNormal_apply_mem (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2))
    (μ : Fin (n + 1)) :
    (r • wallNormal i) μ = -1 ∨ (r • wallNormal i) μ = 0 ∨ (r • wallNormal i) μ = 1 := by
  rw [SignedPerm.smul_apply, Units.smul_def, smul_eq_mul]
  rcases Int.units_eq_one_or (r.left μ) with h | h <;> rw [h] <;>
    rcases wallNormal_apply_mem i (r.right⁻¹ μ) with h' | h' | h' <;> rw [h'] <;> norm_num

/-- **Reversing a bond reverses its layer sign.** -/
theorem mul_wallReflection_right_smul_wallNormal (r : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    (r * (wallReflection i).right) • wallNormal i = -(r • wallNormal i) := by
  rw [mul_smul, wallReflection_right_smul_wallNormal_int, smul_neg]

/-- **The layer height of a chamber site changes along a bond by twice the layer sign, corrected
by the photon step**: with `h(r) = (r • η) μ`,
`h(r sᵢ) = h(r) - 2 (r • nᵢ) μ - 4 (n + 1) (r • tᵢ) μ`. -/
theorem mul_wallReflection_right_smul_layerVector_apply (r : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) (μ : Fin (n + 1)) :
    ((r * (wallReflection i).right) • layerVector n) μ =
      (r • layerVector n) μ - 2 * (r • wallNormal i) μ -
        4 * ((n : ℤ) + 1) * (r • translationPart (wallReflection i)) μ := by
  rw [mul_smul, wallReflection_right_smul_layerVector, smul_sub, smul_sub, smul_comm r (2 : ℤ),
    smul_comm r (4 * ((n : ℤ) + 1))]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-! ### A non-vanishing point of the chamber determinant -/

section Nonvanishing

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The bond phases of a link field along one direction**: in the field equal to `t` on the
links in direction `μ` and to `1` elsewhere, the bond of type `i` at `(k, r)` has the phase
`t ^ (r • tᵢ) μ`, `tᵢ` the translation part of the wall reflection `sᵢ`. -/
theorem bondPhase_ite_linkEquiv_symm (μ : Fin (n + 1)) (t : Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (fun b ↦ if (linkEquiv.symm b).2 = μ then t else 1) x i =
      t ^ (x.2 • translationPart (wallReflection i)) μ := by
  rw [translationPart_wallReflection]
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    simp only [bondPhase, ite_true, SignedPerm.smul_single, Equiv.symm_apply_apply,
      Units.smul_def, smul_eq_mul, mul_one, Pi.single_apply]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h] <;>
      rcases eq_or_ne (x.2.right 0) μ with h' | h'
    · simp [h']
    · simp [h', Ne.symm h']
    · simp [h', show (-1 : ℤˣ) ≠ 1 by decide]
    · simp [h', Ne.symm h', show (-1 : ℤˣ) ≠ 1 by decide]
  · simp [bondPhase, hi]

/-- The bond type of the unique bond of layer sign `s` along `μ` at the linear part `r`
(`existsUnique_smul_wallNormal_apply_eq`): one layer up for `s = -1`, one layer down for
`s = 1`. -/
noncomputable def layerBond (μ : Fin (n + 1)) (s : ℤˣ) (r : SignedPerm (Fin (n + 1))) :
    Fin (n + 2) :=
  (existsUnique_smul_wallNormal_apply_eq r μ s).exists.choose

theorem smul_wallNormal_layerBond_apply (μ : Fin (n + 1)) (s : ℤˣ)
    (r : SignedPerm (Fin (n + 1))) : (r • wallNormal (layerBond μ s r)) μ = s :=
  (existsUnique_smul_wallNormal_apply_eq r μ s).exists.choose_spec

theorem eq_layerBond {μ : Fin (n + 1)} {s : ℤˣ} {r : SignedPerm (Fin (n + 1))}
    {i : Fin (n + 2)} (h : (r • wallNormal i) μ = s) : i = layerBond μ s r :=
  (existsUnique_smul_wallNormal_apply_eq r μ s).unique h (smul_wallNormal_layerBond_apply μ s r)

/-- The **layer neighbour** of sign `s` along `μ`: the neighbour across the bond of layer
sign `s`, one layer up for `s = -1` and one layer down for `s = 1` ([M] Lemma 3.2). -/
noncomputable def layerNeighbor (μ : Fin (n + 1)) (s : ℤˣ) (x : X × SignedPerm (Fin (n + 1))) :
    X × SignedPerm (Fin (n + 1)) :=
  chamberNeighbor p x (layerBond μ s x.2)

/-- **The upward and downward maps are inverse** ([M] Lemma 3.2). -/
theorem layerNeighbor_neg_layerNeighbor (μ : Fin (n + 1)) (s : ℤˣ)
    (x : X × SignedPerm (Fin (n + 1))) : layerNeighbor p μ (-s) (layerNeighbor p μ s x) = x := by
  have h : ((layerNeighbor p μ s x).2 • wallNormal (layerBond μ s x.2)) μ = -s := by
    rw [layerNeighbor, chamberNeighbor_snd, mul_wallReflection_right_smul_wallNormal, Pi.neg_apply,
      smul_wallNormal_layerBond_apply]
  rw [layerNeighbor, ← eq_layerBond h, layerNeighbor, chamberNeighbor_chamberNeighbor]

theorem bijective_layerNeighbor (μ : Fin (n + 1)) (s : ℤˣ) :
    Bijective (layerNeighbor p μ s (X := X)) :=
  bijective_iff_has_inverse.2 ⟨layerNeighbor p μ (-s), layerNeighbor_neg_layerNeighbor p μ s,
    fun x ↦ by simpa using layerNeighbor_neg_layerNeighbor p μ (-s) x⟩

variable {s : Type*} [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **A hopping block is invertible** for a Clifford family, `ρ² ≠ 1` and `wᵢ ≠ 0`:
`(ρ - γ_d) (ρ + γ_d) = ρ² - 1`, since `γ_d² = 1` for the unit bond direction `d`. -/
theorem isUnit_det_bondHopping [Fintype s]
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) {i : Fin (n + 2)} (hw : w i ≠ 0) (r : SignedPerm (Fin (n + 1))) :
    IsUnit (bondHopping γ w ρ r i).det := by
  set G := ∑ μ, (bondDirection r i μ : ℂ) • γ μ with hG
  have hGG : G * G = 1 := by
    rw [hG, sum_smul_mul_sum_smul_of_anticomm hγ]
    have h' : ∑ μ, (bondDirection r i μ : ℂ) * (bondDirection r i μ : ℂ) = 1 := by
      exact_mod_cast bondDirection_dotProduct_self r i
    rw [h', one_smul]
  have key : ((ρ : ℂ) • (1 : Matrix s s ℂ) - G) * ((ρ : ℂ) • 1 + G) =
      ((ρ ^ 2 - 1 : ℝ) : ℂ) • 1 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hGG]
    push_cast
    module
  have hρ' : ρ ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hρ
  refine isUnit_det_of_right_inverse
    (B := ((2 / w i / (ρ ^ 2 - 1) : ℝ) : ℂ) • ((ρ : ℂ) • 1 + G)) ?_
  rw [bondHopping, ← hG, smul_mul_smul_comm, key, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  convert one_smul ℂ (1 : Matrix s s ℂ)
  norm_cast
  field_simp

variable [DecidableEq X] (γ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The chamber Dirac matrix along the layers of `μ`**, a polynomial matrix in a layer variable
`ε`: the mass term carries `ε²`, and a bond of layer sign `v = (r • nᵢ) μ` carries
`ε^{2 (1 - v)}`. At `ε ∈ U(1)` it is `ε²` times the chamber Dirac matrix in the link field
`ε^{4 (n + 1)}` along `μ` conjugated by the layer heights
(`map_eval_chamberLayerPencil_coe_circle`); at `ε = 0` only the downward bonds survive
(`map_eval_zero_chamberLayerPencil`). -/
noncomputable def chamberLayerPencil (μ : Fin (n + 1)) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s)
      (Polynomial ℂ) :=
  of fun a b ↦ (if a = b then Polynomial.C (M : ℂ) * Polynomial.X ^ 2 else 0) -
    ∑ i, if chamberNeighbor p a.1 i = b.1 then
      Polynomial.X ^ (2 * (1 - (a.1.2 • wallNormal i) μ).toNat) *
        Polynomial.C (bondHopping γ w ρ a.1.2 i a.2 b.2) else 0

theorem map_eval_chamberLayerPencil (μ : Fin (n + 1)) (z : ℂ) :
    (chamberLayerPencil p γ w ρ M μ).map (Polynomial.eval z) =
      of fun a b ↦ (if a = b then (M : ℂ) * z ^ 2 else 0) -
        ∑ i, if chamberNeighbor p a.1 i = b.1 then
          z ^ (2 * (1 - (a.1.2 • wallNormal i) μ).toNat) * bondHopping γ w ρ a.1.2 i a.2 b.2
        else 0 := by
  ext a b
  simp only [chamberLayerPencil, map_apply, of_apply, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, apply_ite (Polynomial.eval z), Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]

/-- **At `ε = 0` the layer pencil is minus the downward hopping.** -/
theorem map_eval_zero_chamberLayerPencil (μ : Fin (n + 1)) :
    (chamberLayerPencil p γ w ρ M μ).map (Polynomial.eval 0) =
      -hoppingMatrix (layerNeighbor p μ 1) fun x ↦ bondHopping γ w ρ x.2 (layerBond μ 1 x.2) := by
  rw [map_eval_chamberLayerPencil]
  ext a b
  simp only [of_apply, Matrix.neg_apply, hoppingMatrix_apply, layerNeighbor, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, ite_self, zero_sub, neg_inj]
  rw [Finset.sum_eq_single (layerBond μ 1 a.1.2)]
  · rw [smul_wallNormal_layerBond_apply, Units.val_one, sub_self, Int.toNat_zero, mul_zero,
      pow_zero, one_mul]
    by_cases h : chamberNeighbor p a.1 (layerBond μ 1 a.1.2) = b.1 <;> simp [h]
  · intro i _ hi
    have hv : (a.1.2 • wallNormal i) μ ≠ 1 := fun h ↦ hi (eq_layerBond (s := 1) (by simpa))
    have h0 : 2 * (1 - (a.1.2 • wallNormal i) μ).toNat ≠ 0 := by
      rcases smul_wallNormal_apply_mem a.1.2 i μ with h | h | h <;> rw [h] <;> simp_all
    simp [zero_pow h0]
  · simp

/-- **On `U(1)` the layer pencil is the conjugated chamber Dirac matrix**: with the layer heights
`h(r) = (r • η) μ`, `ε^{-h}` and `ε^{h}` on the two sides, and the link field `ε^{4 (n + 1)}`
along `μ`, every bond of layer sign `v` carries `ε^{-2v}` (`bondPhase_ite_linkEquiv_symm`,
`mul_wallReflection_right_smul_layerVector_apply`). -/
theorem map_eval_chamberLayerPencil_coe_circle [Fintype X] [Fintype s] (μ : Fin (n + 1))
    (ε : Circle) :
    (chamberLayerPencil p γ w ρ M μ).map (Polynomial.eval (ε : ℂ)) =
      ((ε : ℂ) ^ 2) • (diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          ((ε ^ (-(a.1.2 • layerVector n) μ) : Circle) : ℂ)) *
        chamberDirac p γ w ρ M
          (fun b ↦ if (linkEquiv.symm b).2 = μ then ε ^ (4 * ((n : ℤ) + 1)) else 1) *
        diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          ((ε ^ ((a.1.2 • layerVector n) μ) : Circle) : ℂ))) := by
  rw [map_eval_chamberLayerPencil]
  ext a b
  simp only [of_apply, Matrix.smul_apply, mul_diagonal, diagonal_mul, chamberDirac_apply,
    smul_eq_mul, bondPhase_ite_linkEquiv_symm, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs with hab
    · subst hab
      have h1 : ((ε ^ (-(a.1.2 • layerVector n) μ) : Circle) : ℂ) *
          ((ε ^ ((a.1.2 • layerVector n) μ) : Circle) : ℂ) = 1 := by
        rw [← Circle.coe_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one]
      linear_combination -((ε : ℂ) ^ 2 * (M : ℂ)) * h1
    · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hN
    · have hb : b.1.2 = a.1.2 * (wallReflection i).right := by
        rw [← hN, chamberNeighbor_snd]
      have hv := smul_wallNormal_apply_mem a.1.2 i μ
      have hexp : (ε : ℂ) ^ (2 * (1 - (a.1.2 • wallNormal i) μ).toNat) =
          (ε : ℂ) ^ 2 * ((ε ^ (-(a.1.2 • layerVector n) μ) : Circle) : ℂ) *
            (((ε ^ (4 * ((n : ℤ) + 1))) ^ (a.1.2 • translationPart (wallReflection i)) μ :
              Circle) : ℂ) * ((ε ^ ((b.1.2 • layerVector n) μ) : Circle) : ℂ) := by
        rw [← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, ← Circle.coe_mul,
          ← Circle.coe_mul, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
          ← _root_.zpow_add, ← _root_.zpow_add, ← _root_.zpow_add, hb,
          mul_wallReflection_right_smul_layerVector_apply]
        congr 2
        have h0 : (0 : ℤ) ≤ 1 - (a.1.2 • wallNormal i) μ := by omega
        push_cast [Int.toNat_of_nonneg h0]
        ring
      rw [hexp]
      ring
    · simp

end Nonvanishing

/-- **The chamber determinant is not identically zero** ([Q] Proposition 2.2, last assertion;
[M] Proposition 3.3), for every mass parameter `M`: for a Clifford family `γ`, `ρ² ≠ 1` and
non-zero weights there is a `U(1)` link field, equal to some `t` on the links of one direction `μ`
and to `1` on the others, at which `det 𝒟 ≠ 0`.

The layer pencil (`chamberLayerPencil`) is a polynomial matrix whose value at `0` is minus the
downward hopping, a hopping matrix along a bijection (`bijective_layerNeighbor`) with invertible
blocks (`isUnit_det_bondHopping`); so its determinant vanishes at finitely many points only, and
at a point `ε` of `U(1)` outside them it is `ε^{2N} det 𝒟` with `t = ε^{4 (n + 1)}`. -/
theorem exists_det_chamberDirac_ne_zero {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ)
    (μ : Fin (n + 1)) :
    ∃ t : Circle,
      det (chamberDirac p γ w ρ M fun b ↦ if (linkEquiv.symm b).2 = μ then t else 1) ≠ 0 := by
  have h0 : ((chamberLayerPencil p γ w ρ M μ).map (Polynomial.eval 0)).det ≠ 0 := by
    rw [map_eval_zero_chamberLayerPencil, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (isUnit_det_hoppingMatrix (bijective_layerNeighbor p μ 1)
        fun x ↦ isUnit_det_bondHopping hγ hρ (hw _) x.2).ne_zero
  have hinf : ((fun θ ↦ (Circle.exp θ : ℂ)) '' Set.Ico 0 (2 * Real.pi)).Infinite :=
    (Set.Ico_infinite Real.two_pi_pos).image fun x hx y hy h ↦
      Circle.exp_injOn_Ico (by simp) hx hy (Circle.coe_injective h)
  obtain ⟨_, ⟨θ, -, rfl⟩, hθ⟩ := (hinf.sdiff (finite_setOf_det_map_eval_eq_zero h0)).nonempty
  refine ⟨Circle.exp θ ^ (4 * ((n : ℤ) + 1)), fun hdet ↦ hθ ?_⟩
  rw [Set.mem_ofPred_eq, map_eval_chamberLayerPencil_coe_circle, det_smul, det_mul, det_mul,
    hdet, mul_zero, zero_mul, mul_zero]

/-! ### The chamber Dirac matrix as a function of the link field -/

section LinkField

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The bond phases are multiplicative in the link field. -/
theorem bondPhase_mul (u v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (u * v) x i = bondPhase p u x i * bondPhase p v x i := by
  unfold bondPhase
  split_ifs <;> simp [mul_comm]

/-- The bond phases of the inverse link field are the inverse bond phases. -/
theorem bondPhase_inv (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p u⁻¹ x i = (bondPhase p u x i)⁻¹ := by
  unfold bondPhase
  split_ifs <;> simp

theorem continuous_bondPhase (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦ (bondPhase p u x i : ℂ) := by
  unfold bondPhase
  split_ifs
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_subtype_val.comp (continuous_apply _).inv
  · exact continuous_const

/-- **The chamber Dirac matrix depends continuously on the link field.** -/
theorem continuous_chamberDirac [DecidableEq X] {s : Type*} [DecidableEq s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) :
    Continuous fun u : CubicalCell X (Fin (n + 1)) 1 → Circle ↦ chamberDirac p γ w ρ M u := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [chamberDirac_apply]
  refine continuous_const.sub (continuous_finsetSum _ fun i _ ↦ ?_)
  by_cases h : chamberNeighbor p a.1 i = b.1
  · simp only [h, ite_true]
    exact (continuous_bondPhase p a.1 i).mul continuous_const
  · simp only [h, ite_false]
    exact continuous_const

end LinkField

/-! ### Charge conjugation -/

section ChargeConjugation

variable {X : Type*} [AddCommGroup X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
  {s : Type*} [DecidableEq s] (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Complex conjugation of the chamber Dirac matrix** conjugates the spin matrices and inverts
the link field: `𝒟̄_γ(u) = 𝒟_γ̄(u⁻¹)`. -/
theorem map_star_chamberDirac (γ : Fin (n + 1) → Matrix s s ℂ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (chamberDirac p γ w ρ M u).map star =
      chamberDirac p (fun μ ↦ (γ μ).map star) w ρ M u⁻¹ := by
  ext a b
  simp only [map_apply, chamberDirac_apply, bondPhase_inv, Circle.coe_inv_eq_conj,
    Complex.star_def, Complex.conj_ofReal, bondHopping, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.sum_apply, smul_eq_mul, map_mul, map_sub, map_sum, Matrix.one_apply,
    apply_ite (starRingEnd ℂ), map_one, map_zero]

/-- **Conjugating the spins**: for `V V' = 1`, the spin-diagonal conjugation
`(1 ⊗ V) 𝒟_γ (1 ⊗ V')` is the chamber Dirac matrix with spin matrices `V γ_μ V'`. -/
theorem hoppingMatrix_id_mul_chamberDirac_mul [Fintype X] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) :
    hoppingMatrix id (fun _ ↦ V) * chamberDirac p γ w ρ M u * hoppingMatrix id (fun _ ↦ V') =
      chamberDirac p (fun μ ↦ V * γ μ * V') w ρ M u := by
  rw [chamberDirac, chamberDirac, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [mul_smul_comm, mul_one, smul_mul_assoc, hoppingMatrix_mul_hoppingMatrix]
    simp only [Function.comp_id, hV, hoppingMatrix_id_one]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hoppingMatrix_mul_hoppingMatrix, hoppingMatrix_mul_hoppingMatrix]
    simp only [Function.comp_id, Function.id_comp, id_eq]
    congr 1
    funext x
    simp only [bondHopping, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, Finset.mul_sum,
      Finset.sum_mul, mul_one, hV]

/-- **Charge conjugation** ([Q] §2.4: `C 𝒟_Aᵀ C⁻¹ = 𝒟_{-A}`): if a spin matrix `V` with right
inverse `V'` carries the complex conjugate spin matrices to their negatives, `V γ̄_μ V' = -γ_μ`,
then for Hermitian `γ` the chamber determinant is unchanged by inverting the link field,
`det 𝒟_{u⁻¹} = det 𝒟_u`, i.e. `det 𝒟_{-A} = det 𝒟_A`. For the Pauli matrices `V = V' = σ₂`
(`det_chamberDirac_pauli_inv`). -/
theorem det_chamberDirac_inv [Fintype X] [Fintype s] {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) {V V' : Matrix s s ℂ} (hV : V * V' = 1)
    (hC : ∀ μ, V * (γ μ).map star * V' = -γ μ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    det (chamberDirac p γ w ρ M u⁻¹) = det (chamberDirac p γ w ρ M u) := by
  have hstar : ∀ A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ, det (A.map star) = star (det A) := fun A ↦ by
    rw [← det_conjTranspose, conjTranspose, transpose_map, det_transpose]
  have hVV : det (hoppingMatrix id fun _ : X × SignedPerm (Fin (n + 1)) ↦ V) *
      det (hoppingMatrix id fun _ : X × SignedPerm (Fin (n + 1)) ↦ V') = 1 := by
    rw [← det_mul, hoppingMatrix_mul_hoppingMatrix]
    simp only [Function.comp_id, hV, hoppingMatrix_id_one, det_one]
  have hC' : -γ = fun μ ↦ V * (γ μ).map star * V' := funext fun μ ↦ (hC μ).symm
  have h : det (chamberDirac p (fun μ ↦ (γ μ).map star) w ρ M u⁻¹) =
      det (chamberDirac p (-γ) w ρ M u⁻¹) := by
    rw [hC', ← hoppingMatrix_id_mul_chamberDirac_mul p w ρ M _ _ hV, det_mul, det_mul]
    linear_combination -det (chamberDirac p (fun μ ↦ (γ μ).map star) w ρ M u⁻¹) * hVV
  refine star_injective ?_
  rw [← det_conjTranspose, conjTranspose_chamberDirac p w ρ M _ hγ, ← h,
    ← map_star_chamberDirac, hstar]

end ChargeConjugation

/-- **Charge conjugation in three dimensions**: with the Pauli matrices, `det 𝒟̄_{u⁻¹} = det 𝒟̄_u`
for every `U(1)` link field on every quotient of `ℤ³`, all real weights, Wilson parameter and
mass (`V = V' = σ₂`). -/
theorem det_chamberDirac_pauli_inv {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin 3) 1 → Circle) :
    det (chamberDirac p pauli w ρ M u⁻¹) = det (chamberDirac p pauli w ρ M u) :=
  det_chamberDirac_inv p w ρ M isHermitian_pauli pauli_one_mul_pauli_one
    pauli_one_mul_map_star_mul_pauli_one u

end AffineSignedPerm
