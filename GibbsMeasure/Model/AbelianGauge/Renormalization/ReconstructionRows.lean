/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reconstruction
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.LoopCurvature
public import GibbsMeasure.Mathlib.Analysis.Complex.TrigonometricBounds
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# Uniform row bounds of the local reconstruction rows

[RN1, Proposition 7.1] bounds the coefficient row sums of the local reconstruction rows
`T_Y^{(1)}`, `T_Y^{(2)}` and `T_k` (`Reconstruction`) at complex connections, with FBM1's averaging
phases (the nested contour sums), by `C_T = 2 e^{3/2} [1 + b₀⁻¹ (54 L e^6 + 12 e + 1)]`, uniformly
in the level `k`, the volume and `Y`. This file proves these bounds.

* **Rows before the geometry at complex connections**: the entries of the first row with complex
  phases `ψ` and a complex link field `z` (`blockAverageUnits_mul_stencilInC_apply`), their site
  bound (`sum_norm_blockAverageUnits_mul_stencilInC_apply_le`) and the row bounds
  `sum_norm_reconstructionInC_le`, `sum_norm_reconstructionOutC_le` in terms of the phase defects
  `phaseDefectC`, a bound `Φ` of the phase moduli and a bound `U` of the bond-phase moduli; `T_k`
  is the first row over the whole lattice (`reconstructionInC_univ`).
* **The torus** `(ℤ/L^k N')^{n+1}` with its blocks of side `L^k` (`EuclideanSpace.torusCoarse`),
  lifted to `ℤ^{n+1}` by `ZMod.torusLift`: the lift is a section of the quotient map
  (`map_torusLift`) and does not wrap inside a block when `N' ≥ 2` (`torusLift_add_single`); a link
  leaves a block of side `L^i` only from its last layer (`val_mod_eq_of_blockIndex_add_single_ne`),
  and a residue class modulo `L^i` has at most `(L^k)^n L^{k-i}` sites in a block
  (`card_filter_torusCoarse_val_mod_pow_le`).
* **The nested phases** `nestedPhase` (FBM1's `e^{i q τ_k A}`, `expPhaseC_nestedPhaseMap_eq`) and
  **the phase defect** ([RN1, eq:rg-reconstruction-phase-defect]): the defect of a last bond is
  `φ(c) (e^{± i q D} - 1)` with `D` the loop sum `nestedLoopC` through the nested centres
  (`norm_phaseDefectC_nestedPhase_le`), and `|q D| ≤ d (d - 1) / 2 · L^{2(j-k)} q_d` at every
  common block scale `j` of the ends of the link (`norm_mul_nestedLoopC_le`), `d = n + 1`.
* **The first-common-block count** ([RN1, eq:rg-first-common-block-count],
  `card_filter_blockIndex_ne_le`) and the summed defect (`sum_norm_phaseDefectC_nestedPhase_le`):
  over a block, `∑ |δ| ≤ e^{d𝔦/2} e^{M₀} M₀ |SignedPerm| (L^k)^n L² / (L - 1)`,
  `M₀ = d (d - 1) / 2 · q_d`.
* **The row bounds** in every dimension (`sum_norm_reconstructionInC_nestedPhase_le`,
  `sum_norm_reconstructionC_nestedPhase_le`, `sum_norm_reconstructionOutC_nestedPhase_le`):
  `e^{d𝔦/2} (|1 + μ/b| + |b|⁻¹ K (2 + e^𝔦 + M₀ e^{M₀} L² / (L - 1)))` for `T_Y^{(1)}` and `T_k`,
  `e^{d𝔦/2} |b|⁻¹ |h| K` for `T_Y^{(2)}`, `K` a bound of the row sums of the last hopping block.
* **`C_T` in three dimensions** (`reconstructionRowConstant`): for a Hermitian Clifford family of
  at most four-dimensional spin matrices, `|w₃| ≤ 6` and `|ρ| ≤ 1` (so `K = 24`,
  `sum_norm_bondHopping_last_le`), `𝔦, q_d ≤ 1`, `0 ≤ μ ≤ 1`, `b ≥ b₀ > 0` and `|h| ≤ 1`, the
  coefficient row sums of `T_Y^{(1)}`, `T_Y^{(2)}`, `T_k` and of their barred versions
  `C⁻¹ T(-A) C` (`barRow`, `sum_norm_barRow_apply_le`, spin matrices with row sums at most `1`)
  are at most `C_T` ([RN1, eq:rg-reconstruction-coefficient-bound]):
  `sum_norm_reconstructionInC_nestedPhase_le_constant`,
  `sum_norm_reconstructionOutC_nestedPhase_le_constant`,
  `sum_norm_reconstructionC_nestedPhase_le_constant` and the `barRow` versions.

The curvature estimate gives `3 L^{2(j-k)} q_d` where [RN1] has `6 L^{2(j-k)} q_d`, and the summed
defect `3 q_d e^{3 q_d} L² / (L - 1)` where [RN1] has `9 L q_d e^{6 q_d}`; this leaves room for the
row sum `K = 24` of the hopping block (four times its operator norm) in place of [RN1]'s `2 · 6`.

The Euclidean spinor supremum-norm form of eq:rg-reconstruction-sup-estimate is not used: the
coefficient row sums are bounded directly, which implies it. The passage from the connection domain
`R̃_k + 𝔛_k` to the hypotheses `𝔦, q_d ≤ 1` (eq:rg-total-imaginary-curvature-bounds) is
`sum_norm_reconstructionC_le_constant_of_mem_connectionDomain` (TotalConnectionBounds) and
`domainCharge_le`, `weightedCoeffNorm_reconstructionSubstitution_le_of_mem_connectionDomain`
(DomainSubstitution).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §7: Theorem B (`thm:reconstruction`), Proposition 7.1
  (`prop:rg-reconstruction-estimate`).
* FBM1: *Chamber fermion locality and local integration*, §1 (the averaging phases), §4.2
  (eq:coarse-phase-bounds).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

section AverageC

variable {V B s : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype s] [DecidableEq s]

/-- **The entries of `Q diag(d) H`** for the block average `Q` with complex phases `ψ`, a
diagonal weight `d` and a hopping matrix `H` along an involution `N`. -/
theorem blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply (β : V → B) (ψ : V → ℂˣ)
    (d : V → ℂ) {N : V → V} (hN : Involutive N) (Bm : V → Matrix s s ℂ) (a : B × s)
    (b : V × s) :
    (blockAverageUnits (s := s) β ψ * diagonal (fun v : V × s ↦ d v.1) * hoppingMatrix N Bm) a b =
      if β (N b.1) = a.1 then (ψ (N b.1) : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ *
        d (N b.1) * Bm (N b.1) a.2 b.2 else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (N b.1)]
  · rw [Finset.sum_eq_single a.2]
    · rw [blockAverageUnits_apply, diagonal_mul, hoppingMatrix_apply, ite_eq_left (hN b.1)]
      by_cases h : β (N b.1) = a.1
      · rw [ite_eq_left ⟨h, rfl⟩, ite_eq_left h]
        ring
      · rw [ite_eq_right fun h' ↦ h h'.1, ite_eq_right h, zero_mul]
    · intro α _ hα
      rw [blockAverageUnits_apply, ite_eq_right fun h ↦ hα h.2, zero_mul]
    · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [diagonal_mul, hoppingMatrix_apply, ite_eq_right fun h ↦ hv (by rw [← h, hN]), mul_zero,
      mul_zero]
  · simp

/-- **The entries of `Q H`** for the block average with complex phases. -/
theorem blockAverageUnits_mul_hoppingMatrix_apply (β : V → B) (ψ : V → ℂˣ) {N : V → V}
    (hN : Involutive N) (Bm : V → Matrix s s ℂ) (a : B × s) (b : V × s) :
    (blockAverageUnits (s := s) β ψ * hoppingMatrix N Bm) a b =
      if β (N b.1) = a.1 then (ψ (N b.1) : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ *
        Bm (N b.1) a.2 b.2 else 0 := by
  have h := blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply β ψ (fun _ ↦ 1) hN Bm a b
  rw [diagonal_one, Matrix.mul_one] at h
  rw [h]
  simp only [mul_one]

omit [DecidableEq V] in
/-- **The rows of the block average with complex phases** have total mass at most `Φ` when every
phase has modulus at most `Φ`. -/
theorem sum_norm_blockAverageUnits_le (β : V → B) (ψ : V → ℂˣ) {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ Φ) (a : B × s) :
    ∑ c, ‖blockAverageUnits (s := s) β ψ a c‖ ≤ Φ := by
  rw [Fintype.sum_prod_type]
  set N := ((#{v | β v = a.1} : ℕ) : ℝ)
  have h (x : V) : ∑ β', ‖blockAverageUnits (s := s) β ψ a (x, β')‖ =
      if β x = a.1 then ‖(ψ x : ℂ)‖ * N⁻¹ else 0 := by
    rw [Finset.sum_eq_single a.2]
    · rw [blockAverageUnits_apply]
      split_ifs with h1 h2 h2
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, rfl⟩ h1
      · rw [norm_zero]
    · intro β' _ hβ'
      rw [blockAverageUnits_apply, ite_eq_right fun h ↦ hβ' h.2, norm_zero]
    · simp
  rw [Finset.sum_congr rfl fun x _ ↦ h x, ← Finset.sum_filter]
  calc ∑ x ∈ {x | β x = a.1}, ‖(ψ x : ℂ)‖ * N⁻¹ ≤ ∑ _x ∈ {x | β x = a.1}, Φ * N⁻¹ :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hψ x) (by positivity)
    _ = N * (Φ * N⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Φ := by
        by_cases hN : N = 0
        · rw [hN, zero_mul]
          exact hΦ
        · rw [mul_left_comm, mul_inv_cancel₀ hN, mul_one]

end AverageC

section StencilC

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) {B : Type*}
  [DecidableEq B] (β : X → B) (ψ : X → ℂˣ)

/-- **The entries of `Q Δᵢ`** at a complex connection with complex phases. -/
theorem blockAverageUnits_mul_bondDifferenceC_apply (i : Fin (n + 2))
    (a : B × s) (b : (X × SignedPerm (Fin (n + 1))) × s) :
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      bondDifferenceC p γ w ρ z i) a b =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        ((if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) * bondHopping γ w ρ b.1.2 i a.2 b.2 else 0) -
          (if β (chamberNeighbor p b.1 i).1 = a.1 then (ψ (chamberNeighbor p b.1 i).1 : ℂ) *
            bondPhaseC p z (chamberNeighbor p b.1 i) i *
              bondHopping γ w ρ (chamberNeighbor p b.1 i).2 i a.2 b.2 else 0)) := by
  rw [bondDifferenceC, Matrix.mul_sub, Matrix.sub_apply,
    blockAverageUnits_mul_hoppingMatrix_apply _ _
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _)),
    blockAverageUnits_mul_hoppingMatrix_apply _ _ (chamberNeighbor_involutive p i)]
  simp only [id, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The cancellation of the stencil under the average at a complex connection**: for balanced
weights only the last bond survives,
`(Q ∑ᵢ Δᵢ)(e, x) = |E_e|⁻¹ ([x ∈ E_e] ψ(x) - [x^{(l)} ∈ E_e] ψ(x^{(l)}) z(x^{(l)}, x))
w(x^{(l)}, x)`. -/
theorem blockAverageUnits_mul_sum_bondDifferenceC_apply
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (a : B × s) (b : (X × SignedPerm (Fin (n + 1))) × s) :
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      ∑ i, bondDifferenceC p γ w ρ z i) a b =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        ((if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) else 0) -
          (if β (chamberNeighbor p b.1 (Fin.last (n + 1))).1 = a.1 then
            (ψ (chamberNeighbor p b.1 (Fin.last (n + 1))).1 : ℂ) *
              bondPhaseC p z (chamberNeighbor p b.1 (Fin.last (n + 1))) (Fin.last (n + 1))
            else 0)) *
        bondHopping γ w ρ (chamberNeighbor p b.1 (Fin.last (n + 1))).2 (Fin.last (n + 1))
          a.2 b.2 := by
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹
  rw [Matrix.mul_sum, Matrix.sum_apply]
  simp only [blockAverageUnits_mul_bondDifferenceC_apply]
  rw [Fin.sum_univ_castSucc]
  have hcs (j : Fin (n + 1)) :
      N * ((if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) * bondHopping γ w ρ b.1.2 j.castSucc a.2 b.2
          else 0) -
        (if β (chamberNeighbor p b.1 j.castSucc).1 = a.1 then
          (ψ (chamberNeighbor p b.1 j.castSucc).1 : ℂ) *
            bondPhaseC p z (chamberNeighbor p b.1 j.castSucc) j.castSucc *
              bondHopping γ w ρ (chamberNeighbor p b.1 j.castSucc).2 j.castSucc a.2 b.2
          else 0)) =
      N * (if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) * (bondHopping γ w ρ b.1.2 j.castSucc -
        bondHopping γ w ρ (b.1.2 * (wallReflection j.castSucc).right) j.castSucc) a.2 b.2
        else 0) := by
    have hj := Fin.castSucc_ne_last j
    rw [chamberNeighbor_fst_of_ne p b.1 hj, chamberNeighbor_snd]
    have hU : bondPhaseC p z (chamberNeighbor p b.1 j.castSucc) j.castSucc = 1 := by
      simp [bondPhaseC, hj]
    rw [hU]
    split_ifs
    · rw [Matrix.sub_apply]
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ ↦ hcs j, ← Finset.mul_sum]
  have hsum : (∑ j : Fin (n + 1), if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) *
      (bondHopping γ w ρ b.1.2 j.castSucc -
        bondHopping γ w ρ (b.1.2 * (wallReflection j.castSucc).right) j.castSucc) a.2 b.2
        else 0) =
      if β b.1.1 = a.1 then (ψ b.1.1 : ℂ) * (bondHopping γ w ρ
        (b.1.2 * (wallReflection (Fin.last (n + 1))).right) (Fin.last (n + 1)) -
          bondHopping γ w ρ b.1.2 (Fin.last (n + 1))) a.2 b.2 else 0 := by
    split_ifs
    · rw [← Finset.mul_sum, ← sum_castSucc_bondHopping_sub γ w ρ hw b.1.2, Matrix.sum_apply]
    · simp
  rw [hsum, chamberNeighbor_snd]
  split_ifs
  · rw [Matrix.sub_apply]
    ring
  · rw [Matrix.sub_apply]
    ring
  · ring
  · ring

variable (Y : Set X) [DecidablePred (· ∈ Y)]

/-- **The entries of `Q (∑ᵢ Δᵢ - 1_{out} Δ_l)` at a complex connection**, the stencil part of
`T_Y^{(1)}`. -/
theorem blockAverageUnits_mul_stencilInC_apply (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (a : B × s) (x : X × SignedPerm (Fin (n + 1))) (β' : s) :
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
      (∑ i, bondDifferenceC p γ w ρ z i -
        outDiag (s := s) p Y * bondDifferenceC p γ w ρ z (Fin.last (n + 1))) :
      Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) a (x, β') =
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹ *
        (((if β x.1 = a.1 then (ψ x.1 : ℂ) else 0) -
          (if β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 ∧ x.1 ∈ Y then
            (ψ (chamberNeighbor p x (Fin.last (n + 1))).1 : ℂ) *
              bondPhaseC p z (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1))
            else 0)) *
          bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2 (Fin.last (n + 1))
            a.2 β' -
        (if β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y then (ψ x.1 : ℂ)
          else 0) * bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β') := by
  rw [Matrix.mul_sub, Matrix.sub_apply,
    blockAverageUnits_mul_sum_bondDifferenceC_apply p γ w ρ z β ψ hw, ← Matrix.mul_assoc,
    bondDifferenceC, Matrix.mul_sub, Matrix.sub_apply, outDiag,
    blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _)),
    blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (chamberNeighbor_involutive p (Fin.last (n + 1)))]
  simp only [id, chamberNeighbor_chamberNeighbor, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : β x.1 = a.1 <;> by_cases h2 : β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 <;>
    by_cases h3 : x.1 ∈ Y <;> by_cases h4 : (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y <;>
    simp [h1, h2, h3, h4] <;> ring

/-- **The phase defect** of the last bond at `v` at a complex connection:
`ψ(c₃) z(c₃, c) - ψ(c)`. -/
def phaseDefectC (v : X × SignedPerm (Fin (n + 1))) : ℂ :=
  (ψ (chamberNeighbor p v (Fin.last (n + 1))).1 : ℂ) *
    bondPhaseC p z (chamberNeighbor p v (Fin.last (n + 1))) (Fin.last (n + 1)) - ψ v.1

variable {Y} in
/-- **The site bound of the first row at a complex connection**: with phases of modulus at most
`Φ` and last-bond phases of modulus at most `U`, the column of a site `x` contributes at most
`|E|⁻¹ K` times the phase defect (both ends in the block), `2 Φ` (`x` exits), or `Φ U`
(`x` enters). -/
theorem sum_norm_blockAverageUnits_mul_stencilInC_apply_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    {Φ U : ℝ} (hψ : ∀ c, ‖(ψ c : ℂ)‖ ≤ Φ)
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ U)
    (a : B × s) (hEY : ∀ c, β c = a.1 → c ∈ Y) (x : X × SignedPerm (Fin (n + 1))) :
    ∑ β', ‖(blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * (∑ i, bondDifferenceC p γ w ρ z i -
          outDiag (s := s) p Y * bondDifferenceC p γ w ρ z (Fin.last (n + 1))) :
        Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) a (x, β')‖ ≤
      ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K *
        ((if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then
            ‖phaseDefectC p z ψ x‖ else 0) +
          (if β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1 then 2 * Φ
            else 0) +
          (if β x.1 ≠ a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1 then Φ * U
            else 0)) := by
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK x.2 a.2)
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hψ x.1)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hz x)
  simp only [blockAverageUnits_mul_stencilInC_apply p γ w ρ z β ψ Y hw]
  set x₃ := chamberNeighbor p x (Fin.last (n + 1))
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℂ)⁻¹
  set A := (if β x.1 = a.1 then (ψ x.1 : ℂ) else 0) -
    (if β x₃.1 = a.1 ∧ x.1 ∈ Y then (ψ x₃.1 : ℂ) * bondPhaseC p z x₃ (Fin.last (n + 1)) else 0)
  set C := if β x.1 = a.1 ∧ x₃.1 ∉ Y then (ψ x.1 : ℂ) else 0
  have hN : ‖N‖ = ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hAC : ‖A‖ + ‖C‖ ≤
      (if β x.1 = a.1 ∧ β x₃.1 = a.1 then ‖phaseDefectC p z ψ x‖ else 0) +
        (if β x.1 = a.1 ∧ β x₃.1 ≠ a.1 then 2 * Φ else 0) +
        (if β x.1 ≠ a.1 ∧ β x₃.1 = a.1 then Φ * U else 0) := by
    by_cases h1 : β x.1 = a.1 <;> by_cases h2 : β x₃.1 = a.1
    · have hx := hEY _ h1
      have hx' := hEY _ h2
      have hA : A = -phaseDefectC p z ψ x := by
        simp only [A, phaseDefectC, h1, h2, hx, and_self, ite_true]
        ring
      have hC : C = 0 := by simp [C, hx']
      rw [hA, hC, norm_neg, norm_zero]
      simp [h1, h2]
    · have hA : A = ψ x.1 := by simp [A, h1, h2]
      have hC : ‖C‖ ≤ Φ := by
        simp only [C]
        split_ifs
        · exact hψ x.1
        · simpa using hΦ0
      rw [hA]
      simp only [h1, h2, and_self, ite_true, not_false_eq_true, ne_eq, ite_false,
        not_true_eq_false, and_false, zero_add, add_zero]
      linarith [hψ x.1]
    · have hA : ‖A‖ ≤ Φ * U := by
        simp only [A, h1, ite_false, zero_sub, norm_neg]
        split_ifs
        · rw [norm_mul]
          exact mul_le_mul (hψ _) (hz _) (norm_nonneg _) hΦ0
        · simpa using mul_nonneg hΦ0 hU0
      have hC : C = 0 := by simp [C, h1]
      rw [hC, norm_zero]
      simp only [h1, h2, false_and, ite_false, ne_eq, not_false_eq_true, and_self, ite_true,
        zero_add, add_zero]
      linarith
    · have hA : A = 0 := by simp [A, h1, h2]
      have hC : C = 0 := by simp [C, h1]
      rw [hA, hC, norm_zero, add_zero,
        ite_eq_right (fun h : β x.1 = a.1 ∧ _ ↦ h1 h.1),
        ite_eq_right (fun h : β x.1 = a.1 ∧ _ ↦ h1 h.1),
        ite_eq_right (fun h : _ ∧ β x₃.1 = a.1 ↦ h2 h.2)]
      norm_num
  calc ∑ β', ‖N * (A * bondHopping γ w ρ x₃.2 (Fin.last (n + 1)) a.2 β' -
          C * bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β')‖
      ≤ ∑ β', ‖N‖ * (‖A‖ * ‖bondHopping γ w ρ x₃.2 (Fin.last (n + 1)) a.2 β'‖ +
          ‖C‖ * ‖bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β'‖) :=
        Finset.sum_le_sum fun β' _ ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
          rw [norm_mul, norm_mul]
    _ = ‖N‖ * (‖A‖ * ∑ β', ‖bondHopping γ w ρ x₃.2 (Fin.last (n + 1)) a.2 β'‖ +
          ‖C‖ * ∑ β', ‖bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β'‖) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ‖N‖ * (‖A‖ * K + ‖C‖ * K) := by
        gcongr
        · exact hK _ _
        · exact hK _ _
    _ = ‖N‖ * K * (‖A‖ + ‖C‖) := by ring
    _ ≤ _ := by
        rw [hN]
        exact mul_le_mul_of_nonneg_left hAC (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hK0)

variable (η b μ h : ℝ)

/-- **The first row bound at a complex connection** ([RN1, prop:rg-reconstruction-estimate],
before the geometry): with phases of modulus at most `Φ` and last-bond phases of modulus at most
`U`, the row sum of `T_Y^{(1)}` at a block `E ⊆ Y` is at most
`|1 + μ/b| Φ + |b η|⁻¹ |E|⁻¹ K (∑_{both ends in E} |δ| + (2 + U) Φ #{last bonds leaving E})`. -/
theorem sum_norm_reconstructionInC_le (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    {Φ U : ℝ} (hΦ0 : 0 ≤ Φ) (hψ : ∀ c, ‖(ψ c : ℂ)‖ ≤ Φ)
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ U)
    (a : B × s) (hEY : ∀ c, β c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionInC p γ w ρ β Y η b μ z ψ a c‖ ≤ ‖1 + (μ : ℂ) / b‖ * Φ +
      ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ *
        (((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K *
          (∑ x ∈ {x : X × SignedPerm (Fin (n + 1)) |
              β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1},
            ‖phaseDefectC p z ψ x‖ +
          (2 + U) * Φ * #{x : X × SignedPerm (Fin (n + 1)) |
            β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1})) := by
  set Q := blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1)
  set S : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
    ∑ i, bondDifferenceC p γ w ρ z i -
      outDiag (s := s) p Y * bondDifferenceC p γ w ρ z (Fin.last (n + 1))
  have hT : reconstructionInC p γ w ρ β Y η b μ z ψ =
      ((b : ℂ)⁻¹ * (η : ℂ)⁻¹) • (Q * S) + (1 + (μ : ℂ) / b) • Q := by
    rw [reconstructionInC, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
  have hsite (x : X × SignedPerm (Fin (n + 1))) :=
    sum_norm_blockAverageUnits_mul_stencilInC_apply_le p γ w ρ z β ψ hw hK hψ hz a hEY x
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹
  have hQS : ∑ c, ‖(Q * S) a c‖ ≤ N * K *
      (∑ x ∈ {x : X × SignedPerm (Fin (n + 1)) |
          β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1},
        ‖phaseDefectC p z ψ x‖ +
      (2 + U) * Φ * #{x : X × SignedPerm (Fin (n + 1)) |
        β x.1 = a.1 ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1}) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun x _ ↦ hsite x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
      Finset.sum_const_zero, add_zero, add_zero, add_zero, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_enter_eq_card_exit p β a.1]
    ring
  calc ∑ c, ‖reconstructionInC p γ w ρ β Y η b μ z ψ a c‖
      ≤ ∑ c, (‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ * ‖(Q * S) a c‖ + ‖1 + (μ : ℂ) / b‖ * ‖Q a c‖) :=
        Finset.sum_le_sum fun c _ ↦ by
          rw [hT, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
            smul_eq_mul]
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
    _ = ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹‖ * ∑ c, ‖(Q * S) a c‖ +
          ‖1 + (μ : ℂ) / b‖ * ∑ c, ‖Q a c‖ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        rw [add_comm]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hQS (norm_nonneg _))
        exact mul_le_mul_of_nonneg_left
          (sum_norm_blockAverageUnits_le _ _ hΦ0
            (fun v : X × SignedPerm (Fin (n + 1)) ↦ hψ v.1) a) (norm_nonneg _)

/-- **The second row bound at a complex connection**: the row sum of `T_Y^{(2)}` at a block is at
most `|b⁻¹ η⁻¹ h| |E|⁻¹ K Φ #{sites of E whose last bond leaves Y}`. -/
theorem sum_norm_reconstructionOutC_le {K : ℝ}
    (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K) {Φ : ℝ}
    (hψ : ∀ c, ‖(ψ c : ℂ)‖ ≤ Φ) (a : B × s) :
    ∑ c, ‖reconstructionOutC p γ w ρ β Y η b h ψ a c‖ ≤ ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h‖ *
      (((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹ * K * Φ *
        #{x : X × SignedPerm (Fin (n + 1)) |
          β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y}) := by
  set N := ((#{v : X × SignedPerm (Fin (n + 1)) | β v.1 = a.1} : ℕ) : ℝ)⁻¹
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK 1 a.2)
  have hentry (x : X × SignedPerm (Fin (n + 1))) (β' : s) :
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * outDiag (s := s) p Y * hoppingMatrix id
          fun x : X × SignedPerm (Fin (n + 1)) ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)))
          a (x, β') =
        if β x.1 = a.1 then (ψ x.1 : ℂ) * ((N : ℝ) : ℂ) *
          (if (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y then 0 else 1) *
            bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β' else 0 := by
    rw [outDiag, blockAverageUnits_mul_diagonal_mul_hoppingMatrix_apply _ _
      (fun v ↦ if (chamberNeighbor p v (Fin.last (n + 1))).1 ∈ Y then (0 : ℂ) else 1)
      (fun _ ↦ rfl : Involutive (id : X × SignedPerm (Fin (n + 1)) → _))]
    simp only [id, N]
    push_cast
    rfl
  have hsite (x : X × SignedPerm (Fin (n + 1))) :
      ∑ β', ‖reconstructionOutC p γ w ρ β Y η b h ψ a (x, β')‖ ≤
        ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h‖ * (N * K * Φ *
          (if β x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y then 1 else 0)) := by
    have hsplit (β' : s) : ‖reconstructionOutC p γ w ρ β Y η b h ψ a (x, β')‖ =
        ‖(b : ℂ)⁻¹ * (η : ℂ)⁻¹ * h‖ *
          ‖(if β x.1 = a.1 then (ψ x.1 : ℂ) * ((N : ℝ) : ℂ) *
            (if (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y then 0 else 1) *
              bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β' else 0)‖ := by
      rw [reconstructionOutC, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, hentry]
    simp only [hsplit]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases h1 : β x.1 = a.1 <;> by_cases h2 : (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ Y
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, norm_mul, mul_one,
        not_false_eq_true, and_self, Complex.norm_real, Real.norm_eq_abs]
      rw [← Finset.mul_sum, abs_of_nonneg (by positivity)]
      calc ‖(ψ x.1 : ℂ)‖ * N * ∑ β', ‖bondHopping γ w ρ x.2 (Fin.last (n + 1)) a.2 β'‖
          ≤ Φ * N * K :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hψ x.1) (by positivity)) (hK _ _)
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg ((norm_nonneg _).trans (hψ x.1)) (by positivity))
        _ = N * K * Φ := by ring
    · simp [h1]
    · simp [h1]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun x _ ↦ hsite x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

omit [Fintype X] [Fintype s] in
/-- No last bond leaves the whole lattice. -/
theorem outDiag_univ : outDiag (s := s) p (Set.univ : Set X) = 0 := by
  ext a c
  simp [outDiag]

/-- **The first row over the whole lattice is the reconstruction map** `T_k`. -/
theorem reconstructionInC_univ :
    reconstructionInC p γ w ρ β (Set.univ : Set X) η b μ z ψ =
      reconstructionC p γ w ρ β η b μ z ψ := by
  rw [reconstructionInC, reconstructionC, outDiag_univ, Matrix.zero_mul, sub_zero]

end StencilC

/-! ### The blocks of the torus and their lift to `ℤ^{n+1}` -/

section Torus

open EuclideanSpace LatticeGauge ZMod

variable {n L k N' : ℕ} [NeZero L] [NeZero N']

/-- The quotient map sends the lift of a site back to the site. -/
theorem map_torusLift (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N')))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (c : Fin (n + 1) → ZMod (L ^ k * N')) :
    p (torusLift c) = c := by
  have hm (m : Fin (n + 1) → ℤ) : p m = fun ν ↦ (m ν : ZMod (L ^ k * N')) := by
    have h : m = ∑ ν, m ν • (Pi.single ν (1 : ℤ) : Fin (n + 1) → ℤ) := by
      rw [sum_zsmul_single_one]
      rfl
    conv_lhs => rw [h]
    rw [map_sum]
    simp only [map_zsmul, hp]
    exact sum_zsmul_single_one m
  rw [hm]
  funext ν
  simp [torusLift_apply]

omit [NeZero L] [NeZero N'] in
/-- On the coordinates `< L^k N'`, the blocks of the torus are those of `ℤ^{n+1}`. -/
theorem div_eq_of_natCast_div_eq {a b : ℕ} (ha : a < L ^ k * N') (hb : b < L ^ k * N')
    (h : ((a / L ^ k : ℕ) : ZMod N') = ((b / L ^ k : ℕ) : ZMod N')) :
    a / L ^ k = b / L ^ k := by
  have ha' : a / L ^ k < N' := Nat.div_lt_of_lt_mul ha
  have hb' : b / L ^ k < N' := Nat.div_lt_of_lt_mul hb
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this

/-- **Equal blocks of side `L^k` of the torus have equal blocks of their lifts.** -/
theorem blockIndex_torusLift_eq {c c' : Fin (n + 1) → ZMod (L ^ k * N')}
    (h : torusCoarse (L ^ k) N' c = torusCoarse (L ^ k) N' c') :
    blockIndex (L ^ k) (torusLift c) = blockIndex (L ^ k) (torusLift c') := by
  funext ν
  have hν := congrFun h ν
  simp only [torusCoarse] at hν
  simp only [blockIndex, torusLift_apply]
  rw [← Int.natCast_div, ← Int.natCast_div,
    div_eq_of_natCast_div_eq (ZMod.val_lt _) (ZMod.val_lt _) hν]

/-- **No wrapping inside a block**: if `c` and `c + e_μ` lie in the same block of side `L^k` of a
torus of at least two blocks per side, the lift of `c + e_μ` is the lift of `c` plus `e_μ`. -/
theorem torusLift_add_single (hN' : 1 < N') {c : Fin (n + 1) → ZMod (L ^ k * N')}
    {μ : Fin (n + 1)}
    (h : torusCoarse (L ^ k) N' (c + Pi.single μ 1) = torusCoarse (L ^ k) N' c) :
    torusLift (c + Pi.single μ 1) = torusLift c + Pi.single μ 1 := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [torusLift_apply, Pi.add_apply, Pi.single_eq_same]
    have hP : 0 < L ^ k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k
    have hM : 1 < L ^ k * N' := by nlinarith
    have hv := ZMod.val_lt (c ν)
    have hval : (c ν + 1).val = ((c ν).val + 1) % (L ^ k * N') := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hM]
    have hdiv := congrFun h ν
    simp only [torusCoarse, Pi.add_apply, Pi.single_eq_same] at hdiv
    have hdiv' := div_eq_of_natCast_div_eq (ZMod.val_lt _) hv hdiv
    rcases Nat.lt_or_ge ((c ν).val + 1) (L ^ k * N') with hlt | hge
    · rw [hval, Nat.mod_eq_of_lt hlt]
      push_cast
      ring
    · exfalso
      have heq : (c ν).val + 1 = L ^ k * N' := le_antisymm (by omega) hge
      rw [hval, heq, Nat.mod_self, Nat.zero_div] at hdiv'
      have hlt : (c ν).val < L ^ k := (Nat.div_eq_zero_iff_lt hP).1 hdiv'.symm
      have : L ^ k * N' ≤ L ^ k * 1 := by omega
      have := Nat.le_of_mul_le_mul_left this hP
      omega
  · simp [torusLift_apply, Pi.single_eq_of_ne hν]

omit [NeZero N'] in
/-- **A step leaves a block of side `L^i` only from its last layer**: if the lifts of `b` and
`b + e_μ` lie in different blocks of side `L^i`, then `b_μ ≡ L^i - 1 (mod L^i)`. -/
theorem val_mod_eq_of_blockIndex_add_single_ne {b : Fin (n + 1) → ZMod (L ^ k * N')}
    {μ : Fin (n + 1)} {i : ℕ}
    (h : blockIndex (L ^ i) (torusLift b + Pi.single μ 1) ≠ blockIndex (L ^ i) (torusLift b)) :
    (b μ).val % L ^ i = L ^ i - 1 := by
  have hP : 0 < L ^ i := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) i
  by_contra hne
  apply h
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have hnd : ¬ L ^ i ∣ (b ν).val + 1 := fun hd ↦
      hne (mod_eq_sub_one_of_succ_mod_eq_zero hP (Nat.mod_eq_zero_of_dvd hd))
    simp only [blockIndex, Pi.add_apply, Pi.single_eq_same, torusLift_apply]
    rw [show ((b ν).val : ℤ) + 1 = (((b ν).val + 1 : ℕ) : ℤ) by push_cast; ring,
      ← Int.natCast_div, ← Int.natCast_div, Nat.succ_div, ite_eq_right hnd, add_zero]
  · simp [blockIndex, Pi.single_eq_of_ne hν]

/-- **The sites of a block of side `L^k` in one residue class modulo `L^i`**, `i ≤ k`: at most
`(L^k)^n L^{k-i}` of them (`L^{k-i}` layers of `(L^k)^n` sites). -/
theorem card_filter_torusCoarse_val_mod_pow_le {i : ℕ} (hik : i ≤ k)
    (e : Fin (n + 1) → ZMod N') (μ : Fin (n + 1)) (ρ : ℕ) :
    #{b : Fin (n + 1) → ZMod (L ^ k * N') |
        torusCoarse (L ^ k) N' b = e ∧ (b μ).val % L ^ i = ρ} ≤ (L ^ k) ^ n * L ^ (k - i) := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hP : 0 < L ^ k := pow_pos hL0 k
  have hdvd : L ^ i ∣ L ^ k := pow_dvd_pow L hik
  set T := (range (L ^ k)).filter (· % L ^ i = ρ)
  have hsub : ({b : Fin (n + 1) → ZMod (L ^ k * N') |
      torusCoarse (L ^ k) N' b = e ∧ (b μ).val % L ^ i = ρ} : Finset _) ⊆
      T.biUnion fun t ↦ ({b : Fin (n + 1) → ZMod (L ^ k * N') |
        torusCoarse (L ^ k) N' b = e ∧ (b μ).val % L ^ k = t} : Finset _) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    simp only [mem_biUnion, mem_filter, mem_range, mem_univ, true_and, T]
    exact ⟨(b μ).val % L ^ k, ⟨Nat.mod_lt _ hP, by rw [Nat.mod_mod_of_dvd _ hdvd]; exact hb.2⟩,
      hb.1, rfl⟩
  have hT : #T ≤ L ^ (k - i) := by
    rw [← Nat.pow_div hik hL0, ← card_range (L ^ k / L ^ i)]
    refine card_le_card_of_injOn (· / L ^ i) (fun t ht ↦ ?_) (fun t ht t' ht' htt ↦ ?_)
    · simp only [coe_filter, mem_range, T, Set.mem_ofPred_eq] at ht
      simp only [coe_range, Set.mem_Iio]
      exact Nat.div_lt_div_of_lt_of_dvd hdvd ht.1
    · simp only [coe_filter, mem_range, T, Set.mem_ofPred_eq] at ht ht'
      simp only at htt
      rw [← Nat.div_add_mod t (L ^ i), ← Nat.div_add_mod t' (L ^ i), htt, ht.2, ht'.2]
  have hpiece (t : ℕ) : #({b : Fin (n + 1) → ZMod (L ^ k * N') |
      torusCoarse (L ^ k) N' b = e ∧ (b μ).val % L ^ k = t} : Finset _) ≤ (L ^ k) ^ n := by
    have h := card_filter_torusCoarse_val_mod_eq_le (L := L ^ k) e μ t
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using h
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ t ∈ T, #({b : Fin (n + 1) → ZMod (L ^ k * N') |
          torusCoarse (L ^ k) N' b = e ∧ (b μ).val % L ^ k = t} : Finset _) := card_biUnion_le
    _ ≤ ∑ _t ∈ T, (L ^ k) ^ n := sum_le_sum fun t _ ↦ hpiece t
    _ = #T * (L ^ k) ^ n := by rw [sum_const, smul_eq_mul]
    _ ≤ L ^ (k - i) * (L ^ k) ^ n := Nat.mul_le_mul_right _ hT
    _ = _ := Nat.mul_comm _ _

end Torus

/-! ### The nested phases and their loop sums -/

section NestedLoop

open LatticeGauge LatticeGauge.Abelian

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ)

/-- **The loop sum through the nested centres** at a complex connection,
`τ_k A (y + e_μ) - τ_k A (y) - A(y, y + e_μ)`: the phase defect of the averaging phases along the
link from `y` along `μ`, divided by `i q` ([RN1, eq:rg-reconstruction-phase-defect]). -/
def nestedLoopC (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) (y : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) : ℂ :=
  (nestedContourSumₗ p L k (y + Pi.single μ 1)).complexExtend (latticeLinkField A) -
    (nestedContourSumₗ p L k y).complexExtend (latticeLinkField A) -
      latticeLinkField A ⟨p y, μ⟩

/-- **The phase defect is curvature times area** ([RN1, eq:rg-reconstruction-phase-defect]):
if `y` and `y + e_μ` lie in one block of odd side `L^j`, `j ≤ k`, and
`|q dA| ≤ q_d / L^{2k}` on every plaquette, then `|q (τ_k A (y + e_μ) - A - τ_k A (y))| ≤
d (d - 1) / 2 · L^{2(j - k)} q_d` (`d = n + 1`; for `d = 3` this is `3 L^{2(j-k)} q_d`). -/
theorem norm_mul_nestedLoopC_le {L : ℕ} (hL : Odd L) {j k : ℕ} (hjk : j ≤ k)
    (y : Fin (n + 1) → ℤ) (μ : Fin (n + 1))
    (hy : blockIndex (L ^ j) (y + Pi.single μ 1) = blockIndex (L ^ j) y)
    {A : CubicalCell X (Fin (n + 1)) 1 → ℂ} {q qd : ℝ} (hqd : 0 ≤ qd)
    (hA : ∀ P : CubicalCell X (Fin (n + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k)) :
    ‖(q : ℂ) * nestedLoopC p L k A y μ‖ ≤
      (n + 1) * n / 2 * (L : ℝ) ^ (2 * j) * (qd / (L : ℝ) ^ (2 * k)) := by
  set F : LatticeLink X (Fin (n + 1)) → ℂ := fun l ↦ (q : ℂ) * latticeLinkField A l
  have hF : F = (q : ℂ) • latticeLinkField A := rfl
  have hκ : 0 ≤ qd / (L : ℝ) ^ (2 * k) := div_nonneg hqd (pow_nonneg (by positivity) _)
  have hcurl : ∀ P : LatticePlaquette X (Fin (n + 1)), ‖F ⟨P.site, P.dir1⟩ +
      F ⟨P.site + p (Pi.single P.dir1 1), P.dir2⟩ - F ⟨P.site + p (Pi.single P.dir2 1), P.dir1⟩ -
        F ⟨P.site, P.dir2⟩‖ ≤ qd / (L : ℝ) ^ (2 * k) := fun P ↦ by
    have h := hA (CubicalCell.plaquetteEquiv (P.site, ⟨(P.dir1, P.dir2), P.dir1_lt_dir2⟩))
    rw [CubicalCochain.coboundary_one_apply] at h
    convert h using 2
    simp only [F, latticeLinkField]
    ring
  have h := norm_complexExtend_nestedContourSumₗ_add_single_sub_le p hL hjk y μ hy hκ hcurl
  have hlin (T : (LatticeLink X (Fin (n + 1)) → ℝ) →ₗ[ℝ] ℝ) :
      T.complexExtend F = (q : ℂ) * T.complexExtend (latticeLinkField A) := by
    rw [hF, map_smul, smul_eq_mul]
  rw [hlin, hlin] at h
  have heq : (q : ℂ) * nestedLoopC p L k A y μ =
      (q : ℂ) * (nestedContourSumₗ p L k (y + Pi.single μ 1)).complexExtend
          (latticeLinkField A) -
        (q : ℂ) * (nestedContourSumₗ p L k y).complexExtend (latticeLinkField A) -
          F ⟨p y, μ⟩ := by
    simp only [nestedLoopC, F]
    ring
  rw [heq]
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  push_cast
  ring

end NestedLoop

/-! ### The nested phases on the torus -/

section NestedTorus

open EuclideanSpace LatticeGauge LatticeGauge.Abelian ZMod

variable {n L k N' : ℕ} [NeZero L] [NeZero N']
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N')))

/-- **FBM1's averaging phases on the photon sites of the torus**,
`φ_A(c) = e^{i q τ_k A (c)}`: the phases `expPhaseC q (nestedPhaseMap p L k torusLift) A` of the
chamber sites, which depend on the photon site only. -/
def nestedPhase (q : ℝ) (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ)
    (c : Fin (n + 1) → ZMod (L ^ k * N')) : ℂˣ :=
  expPhaseC q (nestedPhaseMap p L k torusLift) A (c, 1)

omit [NeZero L] [NeZero N'] in
theorem expPhaseC_nestedPhaseMap_eq (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ) :
    expPhaseC q (nestedPhaseMap p L k torusLift) A = fun v ↦ nestedPhase p q A v.1 :=
  rfl

omit [NeZero L] [NeZero N'] in
theorem coe_nestedPhase (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ)
    (c : Fin (n + 1) → ZMod (L ^ k * N')) :
    (nestedPhase p q A c : ℂ) = Complex.exp (Complex.I * q *
      (nestedContourSumₗ p L k (torusLift c)).complexExtend (latticeLinkField A)) :=
  rfl

/-- **The base of the last bond**: the end of the photon link under the last bond of `x` from
which the link points along `+e_μ`, `μ = x.2.right 0`: the photon site of `x` if the bond points
forward, of its neighbour otherwise. -/
def lastBondBase (x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) :
    Fin (n + 1) → ZMod (L ^ k * N') :=
  if x.2.left (x.2.right 0) = 1 then x.1 else (chamberNeighbor p x (Fin.last (n + 1))).1

variable {p}

omit [NeZero L] [NeZero N'] in
theorem chamberNeighbor_last_fst_eq_add_smul_single (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 =
      x.1 + ((x.2.left (x.2.right 0) : ℤ) • Pi.single (x.2.right 0) 1) := by
  rw [chamberNeighbor_last_fst, hp]

omit [NeZero L] [NeZero N'] in
/-- The last bond of `x` lies over the photon link from `lastBondBase p x` along `e_μ`: its two
ends are the photon sites of `x` and of its neighbour. -/
theorem lastBondBase_spec (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) :
    (x.2.left (x.2.right 0) = 1 → lastBondBase p x = x.1 ∧
        lastBondBase p x + Pi.single (x.2.right 0) 1 = (chamberNeighbor p x (Fin.last (n + 1))).1) ∧
      (x.2.left (x.2.right 0) ≠ 1 → lastBondBase p x = (chamberNeighbor p x (Fin.last (n + 1))).1 ∧
        lastBondBase p x + Pi.single (x.2.right 0) 1 = x.1) := by
  rw [chamberNeighbor_last_fst_eq_add_smul_single hp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [lastBondBase, h]
  · have hs : x.2.left (x.2.right 0) = -1 := (Int.units_eq_one_or _).resolve_left h
    rw [lastBondBase, ite_eq_right h, chamberNeighbor_last_fst_eq_add_smul_single hp, hs]
    refine ⟨rfl, ?_⟩
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    abel

omit [NeZero L] [NeZero N'] in
/-- Both ends of the photon link under the last bond of `x` lie in the block of `x` if `x` and its
neighbour do. -/
theorem torusCoarse_lastBondBase_add_single (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))}
    (hx : torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 =
      torusCoarse (L ^ k) N' x.1) :
    torusCoarse (L ^ k) N' (lastBondBase p x + Pi.single (x.2.right 0) 1) =
        torusCoarse (L ^ k) N' x.1 ∧
      torusCoarse (L ^ k) N' (lastBondBase p x) = torusCoarse (L ^ k) N' x.1 := by
  by_cases h : x.2.left (x.2.right 0) = 1
  · obtain ⟨h1, h2⟩ := (lastBondBase_spec hp x).1 h
    rw [h2, h1]
    exact ⟨hx, rfl⟩
  · obtain ⟨h1, h2⟩ := (lastBondBase_spec hp x).2 h
    rw [h2, h1]
    exact ⟨rfl, hx⟩

/-- **The phase defect of the nested phases is the exponential of the loop sum**
([RN1, eq:rg-reconstruction-phase-defect]): at a chamber site `x` whose last bond stays in its
block of side `L^k`, `|φ(c₃) z(c₃, c) - φ(c)| ≤ |φ(c)| G e^G` with
`G = |q (τ_k A (y + e_μ) - A(y, y + e_μ) - τ_k A (y))|`, `y` the lift of the base of the link. -/
theorem norm_phaseDefectC_nestedPhase_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hN' : 1 < N') (q : ℝ)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ)
    {x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))}
    (hx : torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 =
      torusCoarse (L ^ k) N' x.1) :
    ‖phaseDefectC p (expLinkC q A) (nestedPhase p q A) x‖ ≤
      ‖(nestedPhase p q A x.1 : ℂ)‖ *
        (‖(q : ℂ) * nestedLoopC p L k A (torusLift (lastBondBase p x)) (x.2.right 0)‖ *
          Real.exp
            ‖(q : ℂ) * nestedLoopC p L k A (torusLift (lastBondBase p x)) (x.2.right 0)‖) := by
  set μ := x.2.right 0
  set b := lastBondBase p x
  set y := torusLift b
  set G := ‖(q : ℂ) * nestedLoopC p L k A y μ‖
  set τ : (Fin (n + 1) → ℤ) → ℂ := fun y ↦
    (nestedContourSumₗ p L k y).complexExtend (latticeLinkField A)
  set a := A (linkEquiv (b, μ))
  have hb := torusCoarse_lastBondBase_add_single hp hx
  have hy : torusLift (b + Pi.single μ 1) = y + Pi.single μ 1 :=
    torusLift_add_single hN' (hb.1.trans hb.2.symm)
  have hpy : p y = b := map_torusLift p hp b
  have hD : nestedLoopC p L k A y μ = τ (y + Pi.single μ 1) - τ y - a := by
    simp only [nestedLoopC, latticeLinkField, hpy, τ, a]
  have hψ (c : Fin (n + 1) → ZMod (L ^ k * N')) :
      (nestedPhase p q A c : ℂ) = Complex.exp (Complex.I * q * τ (torusLift c)) := rfl
  have hz3 : bondPhaseC p (expLinkC q A) (chamberNeighbor p x (Fin.last (n + 1)))
      (Fin.last (n + 1)) = (bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)))⁻¹ :=
    bondPhaseC_chamberNeighbor p _ x _
  obtain ⟨w, hw, hδ⟩ : ∃ w : ℂ, ‖w‖ = G ∧ phaseDefectC p (expLinkC q A) (nestedPhase p q A) x =
      (nestedPhase p q A x.1 : ℂ) * (Complex.exp w - 1) := by
    by_cases h : x.2.left μ = 1
    · obtain ⟨h1, h2⟩ := (lastBondBase_spec hp x).1 h
      have hz : bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)) =
          Complex.exp (Complex.I * q * a) := by
        rw [bondPhaseC, ite_eq_left rfl, ite_eq_left h, expLinkC]
        simp only [a, ← h1]
        rfl
      refine ⟨Complex.I * q * nestedLoopC p L k A y μ, ?_, ?_⟩
      · rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
      · rw [phaseDefectC, hz3, hz, ← h2, hψ, hψ, hy, ← h1, hD, ← Complex.exp_neg, mul_sub,
          mul_one, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        ring
    · obtain ⟨h1, h2⟩ := (lastBondBase_spec hp x).2 h
      have hsub : x.1 - Pi.single μ 1 = b := by rw [← h2]; abel
      have hz : bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)) =
          (Complex.exp (Complex.I * q * a))⁻¹ := by
        rw [bondPhaseC, ite_eq_left rfl, ite_eq_right h, expLinkC, hp, hsub]
      refine ⟨-(Complex.I * q * nestedLoopC p L k A y μ), ?_, ?_⟩
      · rw [norm_neg, mul_assoc, norm_mul, Complex.norm_I, one_mul]
      · rw [phaseDefectC, hz3, hz, inv_inv, ← h1, hψ, hψ, ← h2, hy, hD, mul_sub, mul_one,
          ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        ring
  rw [hδ, norm_mul, ← hw]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le_mul_exp w) (norm_nonneg _)

/-- **The first-common-block count** ([RN1, eq:rg-first-common-block-count]): the chamber sites
of a block of side `L^k` whose last bond stays in the block but whose link leaves its block of
side `L^i`, `i ≤ k`, number at most `|SignedPerm| (L^k)^n L^{k-i}`: the base of the link lies
on the last layer of a block of side `L^i`. -/
theorem card_filter_blockIndex_ne_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {i : ℕ} (hik : i ≤ k) (e : Fin (n + 1) → ZMod N') :
    #{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
        (torusCoarse (L ^ k) N' x.1 = e ∧
          torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 = e) ∧
        ¬ blockIndex (L ^ i) (torusLift (lastBondBase p x) + Pi.single (x.2.right 0) 1) =
          blockIndex (L ^ i) (torusLift (lastBondBase p x))} ≤
      Fintype.card (SignedPerm (Fin (n + 1))) * ((L ^ k) ^ n * L ^ (k - i)) := by
  set T := ({z : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
    torusCoarse (L ^ k) N' z.1 = e ∧ (z.1 (z.2.right 0)).val % L ^ i = L ^ i - 1} : Finset _)
  have hT : #T ≤ Fintype.card (SignedPerm (Fin (n + 1))) * ((L ^ k) ^ n * L ^ (k - i)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ ((L ^ k) ^ n * L ^ (k - i)) fun r _ ↦ ?_).trans
      (by rw [Finset.card_univ, smul_eq_mul])
    rw [← Finset.card_filter]
    exact card_filter_torusCoarse_val_mod_pow_le hik e (r.right 0) (L ^ i - 1)
  refine (card_le_card_of_injOn (fun x ↦ (lastBondBase p x, x.2)) (fun x hx ↦ ?_)
    (fun x hx x' hx' hxx ↦ ?_)).trans hT
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    have hb := torusCoarse_lastBondBase_add_single hp (hx.1.2.trans hx.1.1.symm)
    simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hb.2.trans hx.1.1, val_mod_eq_of_blockIndex_add_single_ne hx.2⟩
  · simp only [Prod.mk.injEq] at hxx
    obtain ⟨hb, hr⟩ := hxx
    refine Prod.ext ?_ hr
    simp only [lastBondBase, hr] at hb
    split_ifs at hb with h
    · exact hb
    · rw [chamberNeighbor_last_fst_eq_add_smul_single hp,
        chamberNeighbor_last_fst_eq_add_smul_single hp, hr] at hb
      exact add_right_cancel hb

/-- **The phase defects of a block, summed** ([RN1, prop:rg-reconstruction-estimate], the curvature
estimate): for odd `L > 1`, a torus of at least two blocks of side `L^k` per side,
`|q Im A| ≤ 𝔦 / L^k` on the links and `|q dA| ≤ q_d / L^{2k}` on the plaquettes, the phase
defects of the nested phases over the chamber sites of a block whose last bond stays in it sum to
at most `e^{d 𝔦/2} e^{M₀} M₀ |SignedPerm| (L^k)^n L² / (L - 1)`, `M₀ = d (d - 1) / 2 · q_d`,
`d = n + 1`. Each defect is bounded at the first common block scale `j` of the two ends of its link
by `e^{d𝔦/2} M₀ L^{2(j-k)} e^{M₀}` (`norm_mul_nestedLoopC_le`), and the links whose ends separate
at scale `j - 1` are counted by `card_filter_blockIndex_ne_le`. -/
theorem sum_norm_phaseDefectC_nestedPhase_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    {A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦 : 0 ≤ 𝔦) (hqd : 0 ≤ qd) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (e : Fin (n + 1) → ZMod N') :
    ∑ x ∈ {x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
        torusCoarse (L ^ k) N' x.1 = e ∧
          torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 = e},
      ‖phaseDefectC p (expLinkC q A) (nestedPhase p q A) x‖ ≤
      Real.exp ((n + 1) / 2 * 𝔦) * Real.exp ((n + 1) * n / 2 * qd) *
        ((n + 1) * n / 2 * qd * (Fintype.card (SignedPerm (Fin (n + 1))) * ((L : ℝ) ^ k) ^ n *
          ((L : ℝ) ^ 2 / (L - 1)))) := by
  classical
  set S := ({x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
    torusCoarse (L ^ k) N' x.1 = e ∧
      torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 = e} : Finset _)
  set Φ := Real.exp ((n + 1) / 2 * 𝔦)
  set M₀ : ℝ := (n + 1) * n / 2 * qd
  set c₀ : ℝ := (n + 1) * n / 2 * (qd / (L : ℝ) ^ (2 * k))
  set P : ℕ → (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) → Prop := fun i x ↦
    blockIndex (L ^ i) (torusLift (lastBondBase p x) + Pi.single (x.2.right 0) 1) =
      blockIndex (L ^ i) (torusLift (lastBondBase p x))
  set G : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) → ℝ := fun x ↦
    ‖(q : ℂ) * nestedLoopC p L k A (torusLift (lastBondBase p x)) (x.2.right 0)‖
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hc₀ : 0 ≤ c₀ := by positivity
  have hψ (c : Fin (n + 1) → ZMod (L ^ k * N')) : ‖(nestedPhase p q A c : ℂ)‖ ≤ Φ := by
    exact (norm_expPhaseC_nestedPhaseMap_le p L k torusLift hL h𝔦 A hIm (c, 1)).1
  -- the defect at a site whose link stays in its block of side `L^j`
  have hGj (x) (hx : x ∈ S) {j : ℕ} (hjk : j ≤ k) (hj : P j x) : G x ≤ c₀ * (L : ℝ) ^ (2 * j) := by
    have h := norm_mul_nestedLoopC_le p hL hjk _ _ hj hqd hA
    refine h.trans (le_of_eq ?_)
    simp only [c₀]
    ring
  have hPk (x) (hx : x ∈ S) : P k x := by
    simp only [S, mem_filter, mem_univ, true_and] at hx
    have hb := torusCoarse_lastBondBase_add_single hp (hx.2.trans hx.1.symm)
    have h := blockIndex_torusLift_eq (hb.1.trans hb.2.symm)
    rwa [torusLift_add_single hN' (hb.1.trans hb.2.symm)] at h
  have hGM (x) (hx : x ∈ S) : G x ≤ M₀ := by
    refine (hGj x hx le_rfl (hPk x hx)).trans (le_of_eq ?_)
    simp only [c₀, M₀]
    field_simp
  -- the first common scale
  have hGsum (x) (hx : x ∈ S) :
      G x ≤ ∑ i ∈ range k, if ¬ P i x then c₀ * (L : ℝ) ^ (2 * (i + 1)) else 0 := by
    have hex : ∃ j, P j x := ⟨k, hPk x hx⟩
    set j := Nat.find hex
    have hjk : j ≤ k := Nat.find_min' hex (hPk x hx)
    have hj0 : j ≠ 0 := by
      intro h0
      have h := Nat.find_spec hex
      rw [show Nat.find hex = 0 from h0] at h
      have := congrFun h (x.2.right 0)
      simp [blockIndex] at this
    obtain ⟨i₀, hi₀⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hnot : ¬ P i₀ x := Nat.find_min hex (by omega)
    have hG := hGj x hx hjk (Nat.find_spec hex)
    rw [show j = i₀ + 1 from hi₀] at hG
    refine hG.trans ?_
    have hmem : i₀ ∈ range k := mem_range.2 (by omega)
    refine le_trans (le_of_eq (ite_eq_left hnot).symm) (single_le_sum (f := fun i ↦
      if ¬ P i x then c₀ * (L : ℝ) ^ (2 * (i + 1)) else 0) (fun i _ ↦ ?_) hmem)
    split_ifs <;> positivity
  -- the counts
  have hcount (i : ℕ) (hi : i ∈ range k) :
      ((#{x ∈ S | ¬ P i x} : ℕ) : ℝ) ≤
        Fintype.card (SignedPerm (Fin (n + 1))) * (((L : ℝ) ^ k) ^ n * (L : ℝ) ^ (k - i)) := by
    have h := card_filter_blockIndex_ne_le hp (mem_range.1 hi).le e (L := L) (N' := N')
    rw [filter_filter]
    exact_mod_cast h
  have hgeom : (∑ i ∈ range k, (L : ℝ) ^ i) ≤ (L : ℝ) ^ k / (L - 1) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul]
    linarith
  calc ∑ x ∈ S, ‖phaseDefectC p (expLinkC q A) (nestedPhase p q A) x‖
      ≤ ∑ x ∈ S, Φ * Real.exp M₀ * G x := sum_le_sum fun x hx ↦ by
        have hx' : torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 =
            torusCoarse (L ^ k) N' x.1 := by
          simp only [S, mem_filter, mem_univ, true_and] at hx
          exact hx.2.trans hx.1.symm
        refine (norm_phaseDefectC_nestedPhase_le hp hN' q A hx').trans ?_
        have hG0 : 0 ≤ G x := norm_nonneg _
        calc ‖(nestedPhase p q A x.1 : ℂ)‖ * (G x * Real.exp (G x))
            ≤ Φ * (G x * Real.exp M₀) := by
              gcongr
              · exact hψ x.1
              · exact hGM x hx
          _ = Φ * Real.exp M₀ * G x := by ring
    _ = Φ * Real.exp M₀ * ∑ x ∈ S, G x := by rw [mul_sum]
    _ ≤ Φ * Real.exp M₀ * ∑ x ∈ S, ∑ i ∈ range k,
          (if ¬ P i x then c₀ * (L : ℝ) ^ (2 * (i + 1)) else 0) := by
        gcongr with x hx
        exact hGsum x hx
    _ = Φ * Real.exp M₀ * ∑ i ∈ range k, c₀ * (L : ℝ) ^ (2 * (i + 1)) *
          ((#{x ∈ S | ¬ P i x} : ℕ) : ℝ) := by
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        ring
    _ ≤ Φ * Real.exp M₀ * ∑ i ∈ range k, c₀ * (L : ℝ) ^ (2 * (i + 1)) *
          (Fintype.card (SignedPerm (Fin (n + 1))) * (((L : ℝ) ^ k) ^ n * (L : ℝ) ^ (k - i))) := by
        gcongr with i hi
        exact hcount i hi
    _ = Φ * Real.exp M₀ * (c₀ * Fintype.card (SignedPerm (Fin (n + 1))) * ((L : ℝ) ^ k) ^ n *
          (L : ℝ) ^ (k + 2) * ∑ i ∈ range k, (L : ℝ) ^ i) := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := (mem_range.1 hi).le
        have hpow : (L : ℝ) ^ (2 * (i + 1)) * (L : ℝ) ^ (k - i) =
            (L : ℝ) ^ (k + 2) * (L : ℝ) ^ i := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        calc c₀ * (L : ℝ) ^ (2 * (i + 1)) *
              (Fintype.card (SignedPerm (Fin (n + 1))) * (((L : ℝ) ^ k) ^ n * (L : ℝ) ^ (k - i)))
            = c₀ * Fintype.card (SignedPerm (Fin (n + 1))) * ((L : ℝ) ^ k) ^ n *
                ((L : ℝ) ^ (2 * (i + 1)) * (L : ℝ) ^ (k - i)) := by ring
          _ = _ := by rw [hpow]; ring
    _ ≤ Φ * Real.exp M₀ * (c₀ * Fintype.card (SignedPerm (Fin (n + 1))) * ((L : ℝ) ^ k) ^ n *
          (L : ℝ) ^ (k + 2) * ((L : ℝ) ^ k / (L - 1))) := by
        gcongr
    _ = _ := by
        simp only [c₀, M₀]
        field_simp
        ring

end NestedTorus

/-! ### The row bounds at the nested phases -/

section Moduli

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- **The bond phases of a complex connection** `z = e^{i q A}` have modulus at most `e^𝔦` when
`|q Im A| ≤ 𝔦` ([RN1, eq:rg-reconstruction-phase-moduli]). -/
theorem norm_bondPhaseC_expLinkC_le (p : (Fin (n + 1) → ℤ) →+ X) (q : ℝ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℂ) {𝔦 : ℝ} (h𝔦 : 0 ≤ 𝔦)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondPhaseC p (expLinkC q A) x i‖ ≤ Real.exp 𝔦 := by
  have hre (l) : (Complex.I * q * A l).re = -(q * (A l).im) := by
    simp [Complex.mul_re]
  have h1 (l) : ‖Complex.exp (Complex.I * q * A l)‖ ≤ Real.exp 𝔦 := by
    rw [Complex.norm_exp, hre, Real.exp_le_exp]
    have := hIm l
    rw [Real.norm_eq_abs] at this
    exact (neg_le_abs _).trans this
  have h2 (l) : ‖(Complex.exp (Complex.I * q * A l))⁻¹‖ ≤ Real.exp 𝔦 := by
    rw [norm_inv, Complex.norm_exp, hre, ← Real.exp_neg, neg_neg, Real.exp_le_exp]
    have := hIm l
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  unfold bondPhaseC expLinkC
  split_ifs
  · exact h1 _
  · exact h2 _
  · rw [norm_one]
    exact Real.one_le_exp h𝔦

end Moduli

section Barred

open scoped Kronecker

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] {B : Type*} [DecidableEq B] [Fintype B]

omit [AddCommGroup X] in
/-- Row sums of a product are at most the row sum of the first factor times a bound on the row
sums of the second over the support of that row. -/
theorem sum_norm_mul_apply_le {R S T : Type*} [Fintype S] [Fintype T] (P : Matrix R S ℂ)
    (Q : Matrix S T ℂ) {M : ℝ} (a : R) (hQ : ∀ d, P a d ≠ 0 → ∑ c, ‖Q d c‖ ≤ M) :
    ∑ c, ‖(P * Q) a c‖ ≤ (∑ d, ‖P a d‖) * M := by
  calc ∑ c, ‖(P * Q) a c‖ ≤ ∑ c, ∑ d, ‖P a d‖ * ‖Q d c‖ := sum_le_sum fun c _ ↦ by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ = ∑ d, ‖P a d‖ * ∑ c, ‖Q d c‖ := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ d, ‖P a d‖ * M := sum_le_sum fun d _ ↦ by
        by_cases hd : P a d = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (hQ d hd) (norm_nonneg _)
    _ = _ := by rw [sum_mul]

omit [AddCommGroup X] [DecidableEq s] in
/-- **The barred rows** `C⁻¹ T C` ([RN1, thm:reconstruction (ii)], the barred bounds): if the
spin matrices `C'` and `C` have row sums at most `R₁` and `R₂` (both `1` for a monomial
charge-conjugation matrix with unimodular entries), the row sums of `barRow C C' T` over the block
of `a` are at most `R₁ R₂` times a bound on the row sums of `T` over that block. -/
theorem sum_norm_barRow_apply_le (C C' : Matrix s s ℂ) {R₁ R₂ M : ℝ}
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ R₁) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ R₂)
    (T : Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) (hM : 0 ≤ M) (a : B × s)
    (hT : ∀ α, ∑ c, ‖T (a.1, α) c‖ ≤ M) :
    ∑ c, ‖barRow C C' T a c‖ ≤ R₁ * R₂ * M := by
  have hR₂ : ∀ d : (X × SignedPerm (Fin (n + 1))) × s,
      ∑ c, ‖((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ C)
        d c‖ ≤ R₂ := fun d ↦ by
    rw [Fintype.sum_prod_type, sum_eq_single d.1]
    · simpa [kroneckerMap_apply] using hC d.2
    · intro x _ hx
      simp [kroneckerMap_apply, one_apply_ne' hx]
    · simp
  have hR₁ : ∑ e, ‖((1 : Matrix B B ℂ) ⊗ₖ C') a e‖ ≤ R₁ := by
    rw [Fintype.sum_prod_type, sum_eq_single a.1]
    · simpa [kroneckerMap_apply] using hC' a.2
    · intro x _ hx
      simp [kroneckerMap_apply, one_apply_ne hx.symm]
    · simp
  have hX : ∑ c, ‖(((1 : Matrix B B ℂ) ⊗ₖ C') * T) a c‖ ≤ R₁ * M := by
    refine (sum_norm_mul_apply_le _ T a fun e he ↦ ?_).trans (mul_le_mul_of_nonneg_right hR₁ hM)
    have he1 : e.1 = a.1 := by
      by_contra h
      exact he (by simp [kroneckerMap_apply, one_apply_ne (Ne.symm h)])
    have := hT e.2
    rwa [← he1] at this
  calc ∑ c, ‖barRow C C' T a c‖
      ≤ (∑ d, ‖(((1 : Matrix B B ℂ) ⊗ₖ C') * T) a d‖) * R₂ :=
        sum_norm_mul_apply_le _ _ a fun d _ ↦ hR₂ d
    _ ≤ (R₁ * M) * R₂ :=
        mul_le_mul_of_nonneg_right hX ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hC a.2))
    _ = R₁ * R₂ * M := by ring

end Barred

section RowsTorus

open EuclideanSpace LatticeGauge ZMod

variable {n L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * N'))} {γ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ}

/-- **The first row bound at the nested phases** ([RN1, thm:reconstruction (ii)],
eq:rg-reconstruction-sup-estimate in row-sum form, `d = n + 1`): on the torus of side `L^k N'`,
`N' ≥ 2`, with blocks of side `L^k` (`L > 1` odd), mesh `η = L^{-k}`, the nested phases of `A` and
the link field `e^{i q A}`, if `|q Im A| ≤ 𝔦 / L^k` and `|q dA| ≤ q_d / L^{2k}`, the row of a block
contained in `Y` has coefficient sum at most
`e^{d𝔦/2} (|1 + μ/b| + |b|⁻¹ K (2 + e^𝔦 + M₀ e^{M₀} L² / (L - 1)))`, `M₀ = d (d - 1) / 2 · q_d`,
`K` a bound on the row sums of the last hopping block. It is uniform in `k`, `N'` and `Y`. -/
theorem sum_norm_reconstructionInC_nestedPhase_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N') (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    {A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦 : 0 ≤ 𝔦) (hqd : 0 ≤ qd) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (Y : Set (Fin (n + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ : ℝ)
    (a : (Fin (n + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q A) (nestedPhase p q A) a c‖ ≤
      Real.exp ((n + 1) / 2 * 𝔦) * (‖1 + (μ : ℂ) / b‖ + |b|⁻¹ * K *
        (2 + Real.exp 𝔦 + (n + 1) * n / 2 * qd * Real.exp ((n + 1) * n / 2 * qd) *
          ((L : ℝ) ^ 2 / (L - 1)))) := by
  set Φ := Real.exp ((n + 1) / 2 * 𝔦)
  set M₀ : ℝ := (n + 1) * n / 2 * qd
  set SP : ℝ := ((Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)
  set P : ℝ := (L : ℝ) ^ k
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hL.pos)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hSP : 0 < SP := by
    simp only [SP]
    exact_mod_cast Fintype.card_pos (α := SignedPerm (Fin (n + 1)))
  have hK0 : 0 ≤ K := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK 1 a.2)
  have hIm' : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 := fun l ↦ (hIm l).trans (div_le_self h𝔦 hP)
  have hψ (c : Fin (n + 1) → ZMod (L ^ k * N')) : ‖(nestedPhase p q A c : ℂ)‖ ≤ Φ := by
    exact (norm_expPhaseC_nestedPhaseMap_le p L k torusLift hL h𝔦 A hIm (c, 1)).1
  have hz : ∀ x, ‖bondPhaseC p (expLinkC q A) x (Fin.last (n + 1))‖ ≤ Real.exp 𝔦 :=
    fun x ↦ norm_bondPhaseC_expLinkC_le p q A h𝔦 hIm' x _
  have h := sum_norm_reconstructionInC_le p γ w ρ (expLinkC q A) (torusCoarse (L ^ k) N')
    (nestedPhase p q A) Y ((L : ℝ) ^ k)⁻¹ b μ hw hK (Real.exp_pos _).le hψ hz a hEY
  have hN : ((#{v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' v.1 = a.1} : ℕ) : ℝ) = SP * (P ^ n * P) := by
    rw [card_filter_torusCoarse_fst_eq (L := L ^ k) a.1]
    push_cast
    rw [pow_succ]
  have hexit : ((#{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' x.1 = a.1 ∧
        torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1} : ℕ) : ℝ) ≤
      SP * P ^ n := by
    have := card_filter_torusCoarse_chamberNeighbor_ne_le (L := L ^ k) p hp a.1
    simp only [SP, P]
    exact_mod_cast this
  have hδ := sum_norm_phaseDefectC_nestedPhase_le hp hL hL1 hN' h𝔦 hqd hIm hA a.1
  have hbη : ‖(b : ℂ)⁻¹ * ((((L : ℝ) ^ k)⁻¹ : ℝ) : ℂ)⁻¹‖ = |b|⁻¹ * P := by
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_inv, inv_inv, abs_of_pos hP0]
  rw [hbη, hN] at h
  refine h.trans ?_
  set X := ∑ x ∈ {x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' x.1 = a.1 ∧
        torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 = a.1},
      ‖phaseDefectC p (expLinkC q A) (nestedPhase p q A) x‖
  set E := ((#{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' x.1 = a.1 ∧
        torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1} : ℕ) : ℝ)
  have hΦ0 : 0 ≤ Φ := (Real.exp_pos _).le
  have hU0 : 0 ≤ Real.exp 𝔦 := (Real.exp_pos _).le
  have key : P * ((SP * (P ^ n * P))⁻¹ * K * (X + (2 + Real.exp 𝔦) * Φ * E)) ≤
      K * Φ * (2 + Real.exp 𝔦 + M₀ * Real.exp M₀ * ((L : ℝ) ^ 2 / (L - 1))) := by
    have hpos : 0 < SP * P ^ n := by positivity
    have heq : P * ((SP * (P ^ n * P))⁻¹ * K * (X + (2 + Real.exp 𝔦) * Φ * E)) =
        K * (X + (2 + Real.exp 𝔦) * Φ * E) / (SP * P ^ n) := by
      field_simp
    rw [heq, div_le_iff₀ hpos]
    calc K * (X + (2 + Real.exp 𝔦) * Φ * E)
        ≤ K * (Φ * Real.exp M₀ * (M₀ * (SP * P ^ n * ((L : ℝ) ^ 2 / (L - 1)))) +
            (2 + Real.exp 𝔦) * Φ * (SP * P ^ n)) := by
          gcongr
      _ = _ := by ring
  calc ‖1 + (μ : ℂ) / b‖ * Φ + |b|⁻¹ * P * ((SP * (P ^ n * P))⁻¹ * K *
        (X + (2 + Real.exp 𝔦) * Φ * E))
      = ‖1 + (μ : ℂ) / b‖ * Φ + |b|⁻¹ * (P * ((SP * (P ^ n * P))⁻¹ * K *
        (X + (2 + Real.exp 𝔦) * Φ * E))) := by ring
    _ ≤ ‖1 + (μ : ℂ) / b‖ * Φ + |b|⁻¹ *
        (K * Φ * (2 + Real.exp 𝔦 + M₀ * Real.exp M₀ * ((L : ℝ) ^ 2 / (L - 1)))) := by
        gcongr
    _ = _ := by ring

/-- **The second row bound at the nested phases** ([RN1, thm:reconstruction (ii)],
eq:rg-reconstruction-sup-estimate in row-sum form): the row of a block contained in `Y` of the
Hölder row `T_Y^{(2)}` with Hölder scale `h` has coefficient sum at most `e^{d𝔦/2} |b|⁻¹ |h| K`. -/
theorem sum_norm_reconstructionOutC_nestedPhase_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hL : Odd L) {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    {A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ} {q 𝔦 : ℝ}
    (h𝔦 : 0 ≤ 𝔦) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (Y : Set (Fin (n + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b h : ℝ)
    (a : (Fin (n + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
        (nestedPhase p q A) a c‖ ≤
      Real.exp ((n + 1) / 2 * 𝔦) * (|b|⁻¹ * |h| * K) := by
  set Φ := Real.exp ((n + 1) / 2 * 𝔦)
  set SP : ℝ := ((Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)
  set P : ℝ := (L : ℝ) ^ k
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hL.pos)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hSP : 0 < SP := by
    simp only [SP]
    exact_mod_cast Fintype.card_pos (α := SignedPerm (Fin (n + 1)))
  have hK0 : 0 ≤ K := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hK 1 a.2)
  have hψ (c : Fin (n + 1) → ZMod (L ^ k * N')) : ‖(nestedPhase p q A c : ℂ)‖ ≤ Φ := by
    exact (norm_expPhaseC_nestedPhaseMap_le p L k torusLift hL h𝔦 A hIm (c, 1)).1
  have hrow := sum_norm_reconstructionOutC_le p γ w ρ (torusCoarse (L ^ k) N')
    (nestedPhase p q A) Y ((L : ℝ) ^ k)⁻¹ b h hK hψ a
  have hN : ((#{v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' v.1 = a.1} : ℕ) : ℝ) = SP * (P ^ n * P) := by
    rw [card_filter_torusCoarse_fst_eq (L := L ^ k) a.1]
    push_cast
    rw [pow_succ]
  have hout : ((#{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k) N' x.1 = a.1 ∧
        (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y} : ℕ) : ℝ) ≤ SP * P ^ n := by
    have h1 := card_filter_torusCoarse_chamberNeighbor_ne_le (L := L ^ k) p hp a.1
    have h2 : #{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
        torusCoarse (L ^ k) N' x.1 = a.1 ∧ (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y} ≤
        #{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
          torusCoarse (L ^ k) N' x.1 = a.1 ∧
            torusCoarse (L ^ k) N' (chamberNeighbor p x (Fin.last (n + 1))).1 ≠ a.1} := by
      refine card_le_card fun x hx ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, fun h ↦ hx.2 (hEY _ h)⟩
    simp only [SP, P]
    exact_mod_cast h2.trans h1
  have hbη : ‖(b : ℂ)⁻¹ * ((((L : ℝ) ^ k)⁻¹ : ℝ) : ℂ)⁻¹ * (h : ℂ)‖ = |b|⁻¹ * P * |h| := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, inv_inv,
      abs_of_pos hP0]
  rw [hbη, hN] at hrow
  refine hrow.trans ?_
  have hpos : 0 < SP * (P ^ n * P) := by positivity
  calc |b|⁻¹ * P * |h| * ((SP * (P ^ n * P))⁻¹ * K * Φ *
        ((#{x : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1)) |
          torusCoarse (L ^ k) N' x.1 = a.1 ∧
            (chamberNeighbor p x (Fin.last (n + 1))).1 ∉ Y} : ℕ) : ℝ))
      ≤ |b|⁻¹ * P * |h| * ((SP * (P ^ n * P))⁻¹ * K * Φ * (SP * P ^ n)) := by
        gcongr
    _ = Φ * (|b|⁻¹ * |h| * K) := by
        field_simp

/-- **The reconstruction row bound at the nested phases** ([RN1, thm:reconstruction (ii)], `T_k`):
the bound of `sum_norm_reconstructionInC_nestedPhase_le` with `Y` the whole torus. -/
theorem sum_norm_reconstructionC_nestedPhase_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N') (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {K : ℝ} (hK : ∀ r α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K)
    {A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦 : 0 ≤ 𝔦) (hqd : 0 ≤ qd) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (b μ : ℝ) (a : (Fin (n + 1) → ZMod N') × s) :
    ∑ c, ‖reconstructionC p γ w ρ (torusCoarse (L ^ k) N') ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q A) (nestedPhase p q A) a c‖ ≤
      Real.exp ((n + 1) / 2 * 𝔦) * (‖1 + (μ : ℂ) / b‖ + |b|⁻¹ * K *
        (2 + Real.exp 𝔦 + (n + 1) * n / 2 * qd * Real.exp ((n + 1) * n / 2 * qd) *
          ((L : ℝ) ^ 2 / (L - 1)))) := by
  rw [← reconstructionInC_univ]
  exact sum_norm_reconstructionInC_nestedPhase_le hp hL hL1 hN' hw hK h𝔦 hqd hIm hA Set.univ b μ a
    fun _ _ ↦ Set.mem_univ _

end RowsTorus

/-! ### The constant `C_T` in three dimensions -/

section Constant

/-- **The reconstruction constant** `C_T = 2 e^{3/2} [1 + b₀⁻¹ (54 L e^6 + 12 e + 1)]`
([RN1, thm:reconstruction (ii)]). -/
def reconstructionRowConstant (L : ℕ) (b₀ : ℝ) : ℝ :=
  2 * Real.exp (3 / 2) * (1 + b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1))

/-- The three-dimensional row bound of `sum_norm_reconstructionInC_nestedPhase_le` is at most
`C_T` when `𝔦, q_d ≤ 1`, `0 ≤ μ ≤ 1`, `b ≥ b₀ > 0`, `L ≥ 2` and the last hopping block has row
sums at most `24`. -/
theorem le_reconstructionRowConstant {L : ℕ} (hL : 2 ≤ L) {𝔦 qd μ b b₀ K : ℝ}
    (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hb₀ : 0 < b₀)
    (hb : b₀ ≤ b) (hK0 : 0 ≤ K) (hK : K ≤ 24) :
    Real.exp (3 / 2 * 𝔦) * (‖1 + (μ : ℂ) / b‖ + |b|⁻¹ * K *
      (2 + Real.exp 𝔦 + 3 * qd * Real.exp (3 * qd) * ((L : ℝ) ^ 2 / (L - 1)))) ≤
      reconstructionRowConstant L b₀ := by
  have hb0 : 0 < b := lt_of_lt_of_le hb₀ hb
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set E := Real.exp 1
  have hE : 2 ≤ E := by
    have := Real.add_one_le_exp (1 : ℝ)
    simp only [E]
    linarith
  have hE3 : Real.exp 3 = E ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hE6 : Real.exp 6 = E ^ 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  have hΦ : Real.exp (3 / 2 * 𝔦) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
  have hU : Real.exp 𝔦 ≤ E := Real.exp_le_exp.2 h𝔦1
  have hM : 3 * qd * Real.exp (3 * qd) ≤ 3 * E ^ 3 := by
    rw [← hE3]
    have := Real.exp_le_exp.2 (by linarith : 3 * qd ≤ 3)
    have := Real.exp_pos (3 * qd)
    nlinarith
  have hLL : (L : ℝ) ^ 2 / (L - 1) ≤ 2 * L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hnorm : ‖1 + (μ : ℂ) / b‖ ≤ 1 + b₀⁻¹ := by
    have h1 : (1 : ℂ) + (μ : ℂ) / b = ((1 + μ / b : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : μ / b ≤ b₀⁻¹ := by
      rw [div_le_iff₀ hb0]
      calc μ ≤ 1 := hμ1
        _ = b₀⁻¹ * b₀ := (inv_mul_cancel₀ hb₀.ne').symm
        _ ≤ b₀⁻¹ * b := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hb₀.le)
    linarith
  have hbinv : |b|⁻¹ ≤ b₀⁻¹ := by
    rw [abs_of_pos hb0]
    exact inv_anti₀ hb₀ hb
  have hinner : 2 + Real.exp 𝔦 + 3 * qd * Real.exp (3 * qd) * ((L : ℝ) ^ 2 / (L - 1)) ≤
      2 + E + 3 * E ^ 3 * (2 * L) := by
    have h0 : 0 ≤ (L : ℝ) ^ 2 / (L - 1) := div_nonneg (by positivity) (by linarith)
    have h1 : 0 ≤ 3 * qd * Real.exp (3 * qd) := by positivity
    have := mul_le_mul hM hLL h0 (by positivity)
    linarith
  have hI : ‖1 + (μ : ℂ) / b‖ + |b|⁻¹ * K *
      (2 + Real.exp 𝔦 + 3 * qd * Real.exp (3 * qd) * ((L : ℝ) ^ 2 / (L - 1))) ≤
      1 + b₀⁻¹ + b₀⁻¹ * 24 * (2 + E + 3 * E ^ 3 * (2 * L)) := by
    have h2 : 0 ≤ 2 + Real.exp 𝔦 + 3 * qd * Real.exp (3 * qd) * ((L : ℝ) ^ 2 / (L - 1)) := by
      have : 0 ≤ (L : ℝ) ^ 2 / (L - 1) := div_nonneg (by positivity) (by linarith)
      positivity
    have h3 : |b|⁻¹ * K ≤ b₀⁻¹ * 24 :=
      mul_le_mul hbinv hK hK0 (inv_nonneg.2 hb₀.le)
    have := mul_le_mul h3 hinner h2 (by positivity)
    linarith
  have hI0 : 0 ≤ ‖1 + (μ : ℂ) / b‖ + |b|⁻¹ * K *
      (2 + Real.exp 𝔦 + 3 * qd * Real.exp (3 * qd) * ((L : ℝ) ^ 2 / (L - 1))) := by
    have : 0 ≤ (L : ℝ) ^ 2 / (L - 1) := div_nonneg (by positivity) (by linarith)
    positivity
  have hfinal : 1 + b₀⁻¹ + b₀⁻¹ * 24 * (2 + E + 3 * E ^ 3 * (2 * L)) ≤
      2 * (1 + b₀⁻¹ * (54 * L * E ^ 6 + 12 * E + 1)) := by
    have hbi : 0 < b₀⁻¹ := inv_pos.2 hb₀
    have hkey : 49 + 24 * E + 144 * E ^ 3 * L ≤ 2 + 24 * E + 108 * L * E ^ 6 := by
      have hE3' : 8 ≤ E ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hE 3
        norm_num at this
        linarith
      have h1 : 8 * E ^ 3 ≤ E ^ 6 := by
        rw [show E ^ 6 = E ^ 3 * E ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hE3' (by positivity)
      have h2 : (L : ℝ) * (8 * E ^ 3) ≤ L * E ^ 6 := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (16 : ℝ) ≤ L * E ^ 3 := by nlinarith
      linarith
    nlinarith
  unfold reconstructionRowConstant
  rw [hE6]
  calc _ ≤ Real.exp (3 / 2) * (1 + b₀⁻¹ + b₀⁻¹ * 24 * (2 + E + 3 * E ^ 3 * (2 * L))) :=
        mul_le_mul hΦ hI hI0 (Real.exp_pos _).le
    _ ≤ Real.exp (3 / 2) * (2 * (1 + b₀⁻¹ * (54 * L * E ^ 6 + 12 * E + 1))) :=
        mul_le_mul_of_nonneg_left hfinal (Real.exp_pos _).le
    _ = _ := by ring

/-- The three-dimensional bound of `sum_norm_reconstructionOutC_nestedPhase_le` is at most `C_T`
when `𝔦 ≤ 1`, `|h| ≤ 1`, `b ≥ b₀ > 0` and the last hopping block has row sums at most `24`. -/
theorem le_reconstructionRowConstant_of_out {L : ℕ} (hL : 1 ≤ L) {𝔦 b b₀ h K : ℝ}
    (h𝔦1 : 𝔦 ≤ 1) (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hh : |h| ≤ 1) (hK0 : 0 ≤ K) (hK : K ≤ 24) :
    Real.exp (3 / 2 * 𝔦) * (|b|⁻¹ * |h| * K) ≤ reconstructionRowConstant L b₀ := by
  have hb0 : 0 < b := lt_of_lt_of_le hb₀ hb
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hbinv : |b|⁻¹ ≤ b₀⁻¹ := by
    rw [abs_of_pos hb0]
    exact inv_anti₀ hb₀ hb
  have hΦ : Real.exp (3 / 2 * 𝔦) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
  have h6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have h1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hbi : 0 < b₀⁻¹ := inv_pos.2 hb₀
  have hI : |b|⁻¹ * |h| * K ≤ b₀⁻¹ * 1 * 24 :=
    mul_le_mul (mul_le_mul hbinv hh (abs_nonneg _) hbi.le) hK hK0 (by positivity)
  have hI' : b₀⁻¹ * 1 * 24 ≤ 2 * (1 + b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1)) := by
    have : 24 ≤ 2 * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1) := by nlinarith
    nlinarith
  unfold reconstructionRowConstant
  calc _ ≤ Real.exp (3 / 2) * (b₀⁻¹ * 1 * 24) :=
        mul_le_mul hΦ hI (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (3 / 2) * (2 * (1 + b₀⁻¹ * (54 * L * Real.exp 6 + 12 * Real.exp 1 + 1))) :=
        mul_le_mul_of_nonneg_left hI' (Real.exp_pos _).le
    _ = _ := by ring

end Constant

/-! ### The row bounds `≤ C_T` in three dimensions -/

section ThreeDim

open EuclideanSpace LatticeGauge ZMod

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))}
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

/-- **The row sums of the last hopping block are at most `24`** for a Hermitian Clifford family of
at most four-dimensional spin matrices, `|w₃| ≤ 6` and `|ρ| ≤ 1` (in [RN1], `w₃ = 6`, `0 < ρ < 1`,
four-component spinors). -/
theorem sum_norm_bondHopping_last_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1) (r : SignedPerm (Fin (2 + 1))) (α : s) :
    ∑ β', ‖bondHopping γ w ρ r (Fin.last (2 + 1)) α β'‖ ≤ 24 := by
  refine (sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ α).trans ?_
  have hs' : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs
  have h1 : |w (Fin.last (2 + 1))| / 2 * (|ρ| + 1) ≤ 6 := by
    have := abs_nonneg ρ
    nlinarith [abs_nonneg (w (Fin.last (2 + 1)))]
  have h0 : 0 ≤ |w (Fin.last (2 + 1))| / 2 * (|ρ| + 1) := by positivity
  nlinarith

/-- **[RN1, thm:reconstruction (ii)], eq:rg-reconstruction-coefficient-bound for `T_Y^{(1)}`**: in
three dimensions, if `𝔦(A), q_d(A) ≤ 1`, `0 ≤ μ ≤ 1` and `b ≥ b₀ > 0`, the coefficient row sums
of the first row at the nested phases are at most
`C_T = 2 e^{3/2} [1 + b₀⁻¹ (54 L e^6 + 12 e + 1)]`, uniformly in `k`, `N'` and `Y`. -/
theorem sum_norm_reconstructionInC_nestedPhase_le_constant
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b μ b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q A) (nestedPhase p q A) a c‖ ≤ reconstructionRowConstant L b₀ := by
  have hK := sum_norm_bondHopping_last_le hγ hγγ hs hw3 hρ
  have h := sum_norm_reconstructionInC_nestedPhase_le hp hL hL1 hN' hw hK h𝔦0 hqd0 hIm hA Y b μ
    a hEY
  simp only [Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num, show ((2 : ℝ) + 1) * 2 / 2 = 3 by norm_num] at h
  exact h.trans (le_reconstructionRowConstant hL1 h𝔦1 hqd0 hqd1 hμ0 hμ1 hb₀ hb
    (by norm_num) le_rfl)

/-- **[RN1, thm:reconstruction (ii)], eq:rg-reconstruction-coefficient-bound for `T_Y^{(2)}`**:
with Hölder scale `|h| ≤ 1` (`h = η^α`), the coefficient row sums of the second row are at most
`C_T`. -/
theorem sum_norm_reconstructionOutC_nestedPhase_le_constant
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b h b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hh : |h| ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
        (nestedPhase p q A) a c‖ ≤ reconstructionRowConstant L b₀ := by
  have hK := sum_norm_bondHopping_last_le hγ hγγ hs hw3 hρ
  have h' := sum_norm_reconstructionOutC_nestedPhase_le hp hL hK h𝔦0 hIm Y b h a hEY
  simp only [Nat.cast_ofNat] at h'
  rw [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num] at h'
  exact h'.trans (le_reconstructionRowConstant_of_out hL.pos h𝔦1 hb₀ hb hh (by norm_num) le_rfl)

/-- **[RN1, thm:reconstruction (ii)], eq:rg-reconstruction-coefficient-bound for `T_k`**: the
coefficient row sums of the reconstruction map at the nested phases are at most `C_T`. -/
theorem sum_norm_reconstructionC_nestedPhase_le_constant
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    {b μ b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) :
    ∑ c, ‖reconstructionC p γ w ρ (torusCoarse (L ^ k) N') ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q A) (nestedPhase p q A) a c‖ ≤ reconstructionRowConstant L b₀ := by
  rw [← reconstructionInC_univ]
  exact sum_norm_reconstructionInC_nestedPhase_le_constant hp hL hL1 hN' hw hγ hγγ hs hw3 hρ h𝔦0
    h𝔦1 hqd0 hqd1 hIm hA Set.univ hb₀ hb hμ0 hμ1 a fun _ _ ↦ Set.mem_univ _

/-- **[RN1, thm:reconstruction (ii)], the barred first row**: `T̄_Y^{(1)}(A) = C⁻¹ T_Y^{(1)}(-A) C`
(`barRow`) has coefficient row sums at most `C_T` for spin matrices `C`, `C'` with row sums at
most `1`; the hypotheses on `A` pass to `-A`. -/
theorem sum_norm_barRow_reconstructionInC_nestedPhase_le_constant (C C' : Matrix s s ℂ)
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ 1) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ 1)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b μ b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖barRow C C' (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q (-A)) (nestedPhase p q (-A))) a c‖ ≤ reconstructionRowConstant L b₀ := by
  have hIm' : ∀ l, ‖q * ((-A) l).im‖ ≤ 𝔦 / (L : ℝ) ^ k := fun l ↦ by
    simpa only [Pi.neg_apply, Complex.neg_im, mul_neg, norm_neg] using hIm l
  have hA' : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (-A) P‖ ≤
        qd / (L : ℝ) ^ (2 * k) := fun P ↦ by
    simpa only [map_neg, Pi.neg_apply, mul_neg, norm_neg] using hA P
  have hM : 0 ≤ reconstructionRowConstant L b₀ := by
    unfold reconstructionRowConstant
    have := (Real.exp_pos 6).le
    have := (Real.exp_pos 1).le
    have := (Real.exp_pos (3 / 2)).le
    have : 0 ≤ b₀⁻¹ := inv_nonneg.2 hb₀.le
    positivity
  have h := sum_norm_barRow_apply_le C C' hC' hC _ hM a fun α ↦
    sum_norm_reconstructionInC_nestedPhase_le_constant hp hL hL1 hN' hw hγ hγγ hs hw3 hρ h𝔦0 h𝔦1
      hqd0 hqd1 hIm' hA' Y hb₀ hb hμ0 hμ1 (a.1, α) hEY
  rwa [one_mul, one_mul] at h

/-- **[RN1, thm:reconstruction (ii)], the barred reconstruction map**:
`T̄_k(A) = C⁻¹ T_k(-A) C` has coefficient row sums at most `C_T`. -/
theorem sum_norm_barRow_reconstructionC_nestedPhase_le_constant (C C' : Matrix s s ℂ)
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ 1) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ 1)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    {b μ b₀ : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) :
    ∑ c, ‖barRow C C' (reconstructionC p γ w ρ (torusCoarse (L ^ k) N') ((L : ℝ) ^ k)⁻¹ b μ
        (expLinkC q (-A)) (nestedPhase p q (-A))) a c‖ ≤ reconstructionRowConstant L b₀ := by
  rw [← reconstructionInC_univ]
  exact sum_norm_barRow_reconstructionInC_nestedPhase_le_constant C C' hC' hC hp hL hL1 hN' hw
    hγ hγγ hs hw3 hρ h𝔦0 h𝔦1 hqd0 hqd1 hIm hA Set.univ hb₀ hb hμ0 hμ1 a fun _ _ ↦ Set.mem_univ _

/-- **[RN1, thm:reconstruction (ii)], the barred second row**: `T̄_Y^{(2)}(A) = C⁻¹ T_Y^{(2)}(-A) C`
has coefficient row sums at most `C_T` for `|h| ≤ 1`. -/
theorem sum_norm_barRow_reconstructionOutC_nestedPhase_le_constant (C C' : Matrix s s ℂ)
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ 1) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ 1)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b h b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hh : |h| ≤ 1)
    (a : (Fin (2 + 1) → ZMod N') × s) (hEY : ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y) :
    ∑ c, ‖barRow C C' (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
        (nestedPhase p q (-A))) a c‖ ≤ reconstructionRowConstant L b₀ := by
  have hIm' : ∀ l, ‖q * ((-A) l).im‖ ≤ 𝔦 / (L : ℝ) ^ k := fun l ↦ by
    simpa only [Pi.neg_apply, Complex.neg_im, mul_neg, norm_neg] using hIm l
  have hM : 0 ≤ reconstructionRowConstant L b₀ := by
    unfold reconstructionRowConstant
    have := (Real.exp_pos 6).le
    have := (Real.exp_pos 1).le
    have := (Real.exp_pos (3 / 2)).le
    have : 0 ≤ b₀⁻¹ := inv_nonneg.2 hb₀.le
    positivity
  have h' := sum_norm_barRow_apply_le C C' hC' hC _ hM a fun α ↦
    sum_norm_reconstructionOutC_nestedPhase_le_constant hp hL hγ hγγ hs hw3 hρ h𝔦0 h𝔦1 hIm' Y
      hb₀ hb hh (a.1, α) hEY
  rwa [one_mul, one_mul] at h'

end ThreeDim

end AffineSignedPerm
