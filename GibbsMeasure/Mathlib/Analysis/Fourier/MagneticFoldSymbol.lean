/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticFold
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAveragingRegulator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Folding symbols onto a coarse lattice

The fold `MagneticKernel.foldK` takes a reduced kernel of the fine lattice `ℤ^ι` to a reduced
kernel of the coarse lattice `L ℤ^ι`, with fibre `{0, …, L - 1}^ι × n`. This file owns the fold on
symbols, with the momenta `K_p = (K + 2πp)/L`, `p ∈ {0, …, L - 1}^ι` (`foldMomentum`):

* the **corner fold** `foldSym L s κ _{(r,i),(r',j)} = L^{-d} ∑_p e^{iκ_p·(r - r')} s(κ_p)_{ij}`,
  the symbol of the fold: `symb_foldK_apply` (Poisson summation over the cell, with the phase
  `e^{iΘ(r,r')}` and the shift `b_{rr'} = L Θ(·, r + r')`, `foldShift`) and `symb_foldK_zero`;
* the **fold in the actual positions**
  `foldSymPhys L s K _{(r,i),(r',j)} = L^{-d} ∑_p e^{2πi p·(r - r')/L} s(K_p)_{ij}`; the two differ
  by the conjugation `E(K) = diag e^{iK·r/L}` (`foldSym_eq_cornerPhase_mul`).

Main results on `foldSymPhys`:

* `foldSymPhys_eq_cellBasis_mul`: **the unitary block diagonalisation** `foldSymPhys L s K =
  U₀ D U₀ᴴ` with the constant unitary `U₀ = cellBasis L n` (`cellBasis_conjTranspose_mul`) and
  `D = fibreDiag (s(K_p))_p`, the block-diagonal matrix of the `s(K_p)`;
* `foldSymPhys_mul`, `foldSymPhys_one`, `foldSymPhys_conjTranspose`, `foldSymPhys_add`,
  `foldSymPhys_smul`, `foldSymPhys_sum`, `foldSymPhys_inv`: a unital `*`-homomorphism pointwise;
* `trace_foldSymPhys`, `traceNorm_foldSymPhys`: the trace and the trace norm are the sums over the
  blocks; `norm_foldSymPhys_le_iff`: the operator norm is the supremum over the blocks;
  `norm_foldSymPhys_sandwich_le_iff`: the same for `F(J)⁻¹ F(s) F(J)⁻¹`;
  `forall_mul_re_dotProduct_foldSymPhys_le_iff`: quadratic-form inequalities transfer blockwise;
* `pderiv_foldSymPhys`: `∂_a foldSymPhys L s = L⁻¹ foldSymPhys L (∂_a s)`, with no commutator;
* `foldJetPhys_star`: **the fold of jets is compatible with the truncated product**,
  `F(t) ⋆_{L²Θ} F(u) = F(t ⋆_Θ u)` for smooth jets; `foldJetPhys_starInv`: and with the
  `⋆`-inverse;
* `foldSymPhys_add_two_pi`: quasi-periodicity, `F(s)(K + 2πe_a) = V_a F(s)(K) V_aᴴ`;
* `integral_brillouinZone_sum_foldMomentum`: **the Brillouin-zone scaling**
  `∫_{BZ} ∑_p g(K_p) dK = L^d ∫_{BZ} g` for continuous `2π`-periodic `g`.

For block-diagonal matrices (`fibreDiag`) the file proves the norm bounds, the additivity of the
trace norm (from Ky Fan's duality, `exists_norm_le_one_trace_mul_eq_traceNorm`) and the transfer
of quadratic forms. Searched: Mathlib at the pin has `Matrix.blockDiagonal` (used here, up to the
order of the factors of the index) and no Bloch–Floquet fold or block-diagonal operator norms.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition 10.6:def-truncated-product (the Fourier
  form of the truncated product) and Definition 10.6:def-infrared-families.
-/

@[expose] public section

open Complex Finset
open scoped Matrix ContDiff

namespace MagneticKernel

/-! ### The pairing of momenta with lattice vectors -/

section DotInt

variable {ι : Type*} [Fintype ι]

theorem dotInt_add_right (κ : ι → ℝ) (u v : ι → ℤ) :
    dotInt κ (u + v) = dotInt κ u + dotInt κ v := by
  simp only [dotInt, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem dotInt_neg_right (κ : ι → ℝ) (u : ι → ℤ) : dotInt κ (-u) = -dotInt κ u := by
  simp only [dotInt, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem dotInt_sub_right (κ : ι → ℝ) (u v : ι → ℤ) :
    dotInt κ (u - v) = dotInt κ u - dotInt κ v := by
  simp only [dotInt, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem dotInt_nsmul_right (κ : ι → ℝ) (N : ℕ) (u : ι → ℤ) :
    dotInt κ (N • u) = N * dotInt κ u := by
  simp only [dotInt, Finset.mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

theorem dotInt_add_left (κ κ' : ι → ℝ) (u : ι → ℤ) :
    dotInt (κ + κ') u = dotInt κ u + dotInt κ' u := by
  simp only [dotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotInt_sub_left (κ κ' : ι → ℝ) (u : ι → ℤ) :
    dotInt (κ - κ') u = dotInt κ u - dotInt κ' u := by
  simp only [dotInt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dotInt_zero_right (κ : ι → ℝ) : dotInt κ 0 = 0 := by
  simp [dotInt]

end DotInt

/-! ### The characters of the cell -/

section CharacterSum

/-- `∑_{x < L} e^{2πi x u / L}` is `L` if `L ∣ u`, and `0` otherwise. -/
theorem sum_fin_exp_two_pi_mul (L : ℕ) [NeZero L] (u : ℤ) :
    ∑ x : Fin L, exp (((2 * Real.pi * (x : ℕ) / L * u : ℝ) : ℂ) * I) =
      if (L : ℤ) ∣ u then (L : ℂ) else 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hterm (x : ℕ) : exp (((2 * Real.pi * x / L * u : ℝ) : ℂ) * I) =
      exp (((2 * Real.pi / L * u : ℝ) : ℂ) * I) ^ x := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ exp (((2 * Real.pi / L * u : ℝ) : ℂ) * I) ^ x) L]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have h₁ : (2 * Real.pi / L * ((L * t : ℤ) : ℝ) : ℝ) = t * (2 * Real.pi) := by
      push_cast
      field_simp
    have h₂ : exp (((2 * Real.pi / L * ((L * t : ℤ) : ℝ) : ℝ) : ℂ) * I) = 1 := by
      rw [h₁, ← Complex.exp_int_mul_two_pi_mul_I t]
      congr 1
      push_cast
      ring
    rw [h₂]
    simp
  · have hζ : exp (((2 * Real.pi / L * u : ℝ) : ℂ) * I) ≠ 1 := by
      intro h₁
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h₁
      apply h
      have h₂ : ((2 * Real.pi / L * u : ℝ) : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ I_ne_zero
        rw [hm]
        push_cast
        ring
      have h₃ : 2 * Real.pi / L * u = m * (2 * Real.pi) := Complex.ofReal_injective h₂
      refine ⟨m, Int.cast_injective (α := ℝ) ?_⟩
      push_cast
      calc (u : ℝ) = 2 * Real.pi / L * u * (L / (2 * Real.pi)) := by field_simp
        _ = m * (2 * Real.pi) * (L / (2 * Real.pi)) := by rw [h₃]
        _ = L * m := by field_simp
    have hζL : exp (((2 * Real.pi / L * u : ℝ) : ℂ) * I) ^ L = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I u]
      congr 1
      push_cast
      field_simp
    rw [geom_sum_eq hζ, hζL, sub_self, zero_div]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) [NeZero L]

/-- The momentum `2π x / L` of a cell offset `x ∈ {0, …, L - 1}^ι`. -/
noncomputable def cellMomentum (x : ι → Fin L) : ι → ℝ :=
  fun a ↦ 2 * Real.pi * (x a : ℕ) / L

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
theorem exists_eq_nsmul_iff (u : ι → ℤ) :
    (∃ t : ι → ℤ, u = L • t) ↔ ∀ a, (L : ℤ) ∣ u a := by
  constructor
  · rintro ⟨t, rfl⟩ a
    exact ⟨t a, by simp⟩
  · intro h
    choose t ht using h
    exact ⟨t, funext fun a ↦ by simp [ht a]⟩

/-- **Orthogonality of the characters of the cell**: `∑_x e^{2πi x·u/L} = L^d` if `u ∈ L ℤ^ι`,
and `0` otherwise. -/
theorem sum_exp_dotInt_cellMomentum (u : ι → ℤ) :
    ∑ x : ι → Fin L, exp ((dotInt (cellMomentum L x) u : ℂ) * I) =
      if ∀ a, (L : ℤ) ∣ u a then (L : ℂ) ^ Fintype.card ι else 0 := by
  have h₁ (x : ι → Fin L) : exp ((dotInt (cellMomentum L x) u : ℂ) * I) =
      ∏ a, exp (((2 * Real.pi * (x a : ℕ) / L * u a : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotInt, cellMomentum]
    push_cast
    rw [Finset.sum_mul]
  have h₂ : ∑ x : ι → Fin L, ∏ a, exp (((2 * Real.pi * (x a : ℕ) / L * u a : ℝ) : ℂ) * I) =
      ∏ a, ∑ j : Fin L, exp (((2 * Real.pi * (j : ℕ) / L * u a : ℝ) : ℂ) * I) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [h₁, h₂, sum_fin_exp_two_pi_mul, Fintype.prod_ite_zero, prod_const, card_univ]

omit [Fintype ι] [DecidableEq ι] in
/-- `r' - r ∈ L ℤ^ι` for cell offsets only if `r = r'`. -/
theorem dvd_cellOffset_sub_iff (w : ι → ℤ) (r r' r'' : ι → Fin L) :
    (∀ a, (L : ℤ) ∣ (cellOffset r - cellOffset r' -
      (L • w + cellOffset r - cellOffset r'')) a) ↔ r'' = r' := by
  rw [← exists_eq_nsmul_iff]
  constructor
  · rintro ⟨t, ht⟩
    have h : L • (t + w) + cellOffset r' = L • (0 : ι → ℤ) + cellOffset r'' := by
      rw [smul_add, ← ht, smul_zero]
      abel
    exact ((smul_add_cellOffset_inj L).1 h).2.symm
  · rintro rfl
    exact ⟨-w, by rw [smul_neg]; abel⟩

omit [Fintype ι] [DecidableEq ι] in
theorem dvd_cellOffset_sub_cellOffset_iff (p q : ι → Fin L) :
    (∀ a, (L : ℤ) ∣ (cellOffset q - cellOffset p) a) ↔ p = q := by
  rw [← exists_eq_nsmul_iff]
  constructor
  · rintro ⟨t, ht⟩
    have h : L • (0 : ι → ℤ) + cellOffset q = L • t + cellOffset p := by
      rw [smul_zero, ← ht]
      abel
    exact ((smul_add_cellOffset_inj L).1 h).2.symm
  · rintro rfl
    exact ⟨0, by simp⟩

end CharacterSum

/-! ### Block-diagonal matrices over a finite base -/

section FibreDiag

variable {o n : Type*} [Fintype o] [DecidableEq o] [Fintype n] [DecidableEq n]

/-- **The block-diagonal matrix** on `o × n` with the blocks `B p`, `p ∈ o`:
`Matrix.blockDiagonal B` with the factors of the index swapped. -/
noncomputable def fibreDiag (B : o → Matrix n n ℂ) : Matrix (o × n) (o × n) ℂ :=
  Matrix.reindex (Equiv.prodComm n o) (Equiv.prodComm n o) (Matrix.blockDiagonal B)

omit [Fintype o] [Fintype n] [DecidableEq n] in
theorem fibreDiag_apply (B : o → Matrix n n ℂ) (p q : o) (i j : n) :
    fibreDiag B (p, i) (q, j) = if p = q then B p i j else 0 := by
  simp [fibreDiag, Matrix.blockDiagonal_apply]

omit [DecidableEq n] in
theorem fibreDiag_mul (B C : o → Matrix n n ℂ) :
    fibreDiag (fun p ↦ B p * C p) = fibreDiag B * fibreDiag C := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp only [fibreDiag_apply, ↓reduceIte]
    split_ifs with hpq
    · rfl
    · simp
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [fibreDiag_apply, ite_eq_right (Ne.symm hp'), zero_mul]
  · simp

omit [Fintype o] [Fintype n] [DecidableEq n] in
theorem fibreDiag_add (B C : o → Matrix n n ℂ) : fibreDiag (B + C) = fibreDiag B + fibreDiag C := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [fibreDiag_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

omit [Fintype o] [Fintype n] [DecidableEq n] in
theorem fibreDiag_smul (c : ℝ) (B : o → Matrix n n ℂ) : fibreDiag (c • B) = c • fibreDiag B := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [fibreDiag_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

omit [Fintype o] [Fintype n] in
theorem fibreDiag_one : fibreDiag (fun _ : o ↦ (1 : Matrix n n ℂ)) = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [fibreDiag_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

omit [Fintype o] [Fintype n] [DecidableEq n] in
theorem fibreDiag_conjTranspose (B : o → Matrix n n ℂ) :
    fibreDiag (fun p ↦ (B p)ᴴ) = (fibreDiag B)ᴴ := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [fibreDiag_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, fibreDiag_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq, Ne.symm hpq]

omit [DecidableEq n] in
theorem trace_fibreDiag (B : o → Matrix n n ℂ) :
    (fibreDiag B).trace = ∑ p, (B p).trace := by
  simp [Matrix.trace, Fintype.sum_prod_type, fibreDiag_apply]

omit [DecidableEq n] in
theorem fibreDiag_mulVec_apply (B : o → Matrix n n ℂ) (w : o × n → ℂ) (p : o) (i : n) :
    (fibreDiag B *ᵥ w) (p, i) = (B p *ᵥ fun j ↦ w (p, j)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp [fibreDiag_apply, Matrix.mulVec, dotProduct]
  · intro q _ hq
    exact Finset.sum_eq_zero fun j _ ↦ by rw [fibreDiag_apply, ite_eq_right (Ne.symm hq), zero_mul]
  · simp

omit [DecidableEq n] in
/-- The quadratic form of a block-diagonal matrix is the sum of those of its blocks. -/
theorem dotProduct_mulVec_fibreDiag (B : o → Matrix n n ℂ) (w : o × n → ℂ) :
    star w ⬝ᵥ (fibreDiag B *ᵥ w) =
      ∑ p, star (fun j ↦ w (p, j)) ⬝ᵥ (B p *ᵥ fun j ↦ w (p, j)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [fibreDiag_mulVec_apply, Pi.star_apply, dotProduct]

omit [Fintype o] [Fintype n] [DecidableEq n] in
/-- **The transfer of quadratic-form inequalities** to the blocks:
`γ Re ⟨w, D_S w⟩ ≤ Re ⟨w, D_T w⟩` for every `w` iff `γ Re ⟨c, S_p c⟩ ≤ Re ⟨c, T_p c⟩` for every
block `p` and every `c`. -/
theorem forall_mul_re_dotProduct_fibreDiag_le_iff [Fintype o] [Fintype n] (S T : o → Matrix n n ℂ)
    (γ : ℝ) :
    (∀ w, γ * RCLike.re (star w ⬝ᵥ (fibreDiag S *ᵥ w)) ≤
        RCLike.re (star w ⬝ᵥ (fibreDiag T *ᵥ w))) ↔
      ∀ p c, γ * RCLike.re (star c ⬝ᵥ (S p *ᵥ c)) ≤ RCLike.re (star c ⬝ᵥ (T p *ᵥ c)) := by
  constructor
  · intro h p c
    set w : o × n → ℂ := fun qj ↦ if qj.1 = p then c qj.2 else 0
    have key (U : o → Matrix n n ℂ) :
        star w ⬝ᵥ (fibreDiag U *ᵥ w) = star c ⬝ᵥ (U p *ᵥ c) := by
      rw [dotProduct_mulVec_fibreDiag, Finset.sum_eq_single p]
      · have : (fun j ↦ w (p, j)) = c := funext fun j ↦ by simp [w]
        rw [this]
      · intro q _ hq
        have : (fun j ↦ w (q, j)) = 0 := funext fun j ↦ by simp [w, hq]
        rw [this, Matrix.mulVec_zero, dotProduct_zero]
      · simp
    have := h w
    rwa [key, key] at this
  · intro h w
    rw [dotProduct_mulVec_fibreDiag, dotProduct_mulVec_fibreDiag, map_sum, map_sum,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ h p _

/-- The embedding `c ↦ (p, c)` of the fibre at `p`. -/
noncomputable def fibreEmb (p : o) : Matrix (o × n) n ℂ :=
  Matrix.of fun qi j ↦ if qi = (p, j) then 1 else 0

theorem fibreEmb_conjTranspose_mul (p : o) :
    (fibreEmb (n := n) p)ᴴ * fibreEmb (n := n) p = 1 := by
  ext i j
  simp only [fibreEmb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (p, i)]
  · by_cases h : i = j <;> simp [h]
  · intro x _ hx
    simp [hx]
  · simp

theorem fibreEmb_conjTranspose_mul_fibreDiag_mul (B : o → Matrix n n ℂ) (p : o) :
    (fibreEmb p)ᴴ * fibreDiag B * fibreEmb p = B p := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fibreEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single (p, j)]
  · rw [Finset.sum_eq_single (p, i)]
    · simp [fibreDiag_apply]
    · intro x _ hx
      simp [hx]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

omit [Fintype o] in
theorem fibreDiag_pi_single (p : o) (A : Matrix n n ℂ) :
    fibreDiag (Pi.single p A) = fibreEmb p * A * (fibreEmb p)ᴴ := by
  ext ⟨q, i⟩ ⟨q', j⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fibreEmb, Matrix.of_apply,
    fibreDiag_apply, Prod.mk.injEq]
  by_cases hq : q = p
  · subst hq
    by_cases hq' : q = q'
    · subst hq'
      simp
    · simp [hq', Ne.symm hq']
  · simp [hq]

omit [Fintype n] [DecidableEq n] in
theorem fibreDiag_eq_sum (B : o → Matrix n n ℂ) :
    fibreDiag B = ∑ p, fibreDiag (Pi.single p (B p)) := by
  ext ⟨q, i⟩ ⟨q', j⟩
  simp only [Matrix.sum_apply, fibreDiag_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

section Norm

open scoped Matrix.Norms.L2Operator

omit [Fintype o] [DecidableEq o] in
theorem norm_one_matrix_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

omit [Fintype o] [DecidableEq o] in
theorem norm_le_one_of_conjTranspose_mul_self_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m n ℂ} (hP : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP] at h
  nlinarith [norm_nonneg P, norm_one_matrix_le (n := n)]

theorem norm_fibreEmb_le (p : o) : ‖fibreEmb (n := n) p‖ ≤ 1 :=
  norm_le_one_of_conjTranspose_mul_self_eq_one (fibreEmb_conjTranspose_mul p)

/-- **Each block is bounded by the block-diagonal matrix**: `‖B p‖ ≤ ‖fibreDiag B‖`. -/
theorem norm_le_norm_fibreDiag (B : o → Matrix n n ℂ) (p : o) : ‖B p‖ ≤ ‖fibreDiag B‖ := by
  calc ‖B p‖ = ‖(fibreEmb p)ᴴ * fibreDiag B * fibreEmb p‖ := by
        rw [fibreEmb_conjTranspose_mul_fibreDiag_mul]
    _ ≤ ‖(fibreEmb p)ᴴ‖ * ‖fibreDiag B‖ * ‖fibreEmb (n := n) p‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖fibreDiag B‖ * 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
      · exact norm_fibreEmb_le p
      · exact norm_fibreEmb_le p
    _ = ‖fibreDiag B‖ := by ring

/-- **The block-diagonal matrix is bounded by its blocks**: if `‖B p‖ ≤ M` for every `p`, then
`‖fibreDiag B‖ ≤ M`. -/
theorem norm_fibreDiag_le [Nonempty o] (B : o → Matrix n n ℂ) {M : ℝ} (hM : ∀ p, ‖B p‖ ≤ M) :
    ‖fibreDiag B‖ ≤ M := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.arbitrary o))
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
  have hblock (p : o) :
      ∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fibreDiag B) x) (p, i)‖ ^ 2 ≤
        M ^ 2 * ∑ i, ‖x (p, i)‖ ^ 2 := by
    set y : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ x (p, j)
    have h₁ := Matrix.l2_opNorm_mulVec (B p) y
    have h₂ : ‖(EuclideanSpace.equiv n ℂ).symm (B p *ᵥ y)‖ ^ 2 =
        ∑ i, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fibreDiag B) x) (p, i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp [y, fibreDiag_mulVec_apply]
    have h₃ : ‖y‖ ^ 2 = ∑ i, ‖x (p, i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [← h₂, ← h₃, ← mul_pow]
    gcongr
    exact h₁.trans (by gcongr; exact hM p)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ hblock p

omit [Fintype o] [DecidableEq o] in
/-- **Ky Fan's duality for the trace norm**, attained: some contraction `C` has
`tr (C X) = ‖X‖₁`. -/
theorem exists_norm_le_one_trace_mul_eq_traceNorm (X : Matrix n n ℂ) :
    ∃ C : Matrix n n ℂ, ‖C‖ ≤ 1 ∧ (C * X).trace = (Matrix.traceNorm X : ℂ) := by
  obtain ⟨C, -, hC₁, hC⟩ :=
    (Matrix.toEuclideanLin X).exists_trace_comp_eq_sum_singularValues (Fintype.card n)
  refine ⟨Matrix.toEuclideanLin.symm C, ?_, ?_⟩
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    have : (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.toEuclideanLin.symm C)) y = C y := by
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        LinearEquiv.apply_symm_apply]
    rw [this]
    exact hC₁ y
  · have hmul : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm C * X) =
        C ∘ₗ Matrix.toEuclideanLin X := by
      rw [Matrix.toLpLin_mul_same, LinearEquiv.apply_symm_apply]
    rw [← Matrix.trace_toEuclideanLin, hmul, hC]
    have hN : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin X)) ≤ Fintype.card n :=
      (Submodule.finrank_le _).trans (by simp)
    unfold Matrix.traceNorm
    rw [LinearMap.schattenNorm_eq_sum_range _ one_ne_zero hN]
    simp

theorem traceNorm_fibreDiag_pi_single_le (p : o) (A : Matrix n n ℂ) :
    Matrix.traceNorm (fibreDiag (Pi.single p A)) ≤ Matrix.traceNorm A := by
  classical
  obtain ⟨C, hC, hCt⟩ := exists_norm_le_one_trace_mul_eq_traceNorm (fibreDiag (Pi.single p A))
  have h : (C * fibreDiag (Pi.single p A)).trace =
      (A * ((fibreEmb p)ᴴ * C * fibreEmb p)).trace := by
    rw [fibreDiag_pi_single, Matrix.trace_mul_comm C, Matrix.mul_assoc (fibreEmb p * A),
      Matrix.mul_assoc (fibreEmb p) A, Matrix.trace_mul_comm (fibreEmb p), Matrix.mul_assoc A]
  have hn : ‖(fibreEmb p)ᴴ * C * fibreEmb (n := n) p‖ ≤ 1 :=
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (by
        rw [Matrix.l2_opNorm_conjTranspose]
        calc ‖fibreEmb (n := n) p‖ * ‖C‖ * ‖fibreEmb (n := n) p‖ ≤ 1 * 1 * 1 := by
              gcongr
              · exact norm_fibreEmb_le p
              · exact norm_fibreEmb_le p
          _ = 1 := by ring)
  have h₁ := Matrix.norm_trace_mul_le_traceNorm_mul A ((fibreEmb p)ᴴ * C * fibreEmb p)
  rw [← h, hCt, Complex.norm_real, Real.norm_of_nonneg (Matrix.traceNorm_nonneg _)] at h₁
  exact h₁.trans (by nlinarith [Matrix.traceNorm_nonneg A])

/-- **The trace norm of a block-diagonal matrix** is the sum of the trace norms of its blocks. -/
theorem traceNorm_fibreDiag [Nonempty o] (B : o → Matrix n n ℂ) :
    Matrix.traceNorm (fibreDiag B) = ∑ p, Matrix.traceNorm (B p) := by
  refine le_antisymm ?_ ?_
  · rw [fibreDiag_eq_sum]
    exact (Matrix.traceNorm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ traceNorm_fibreDiag_pi_single_le p (B p))
  · choose C hC hCt using fun p ↦ exists_norm_le_one_trace_mul_eq_traceNorm (B p)
    have hCn : ‖fibreDiag C‖ ≤ 1 := norm_fibreDiag_le C hC
    have h : (fibreDiag B * fibreDiag C).trace = ((∑ p, Matrix.traceNorm (B p) : ℝ) : ℂ) := by
      rw [Matrix.trace_mul_comm, ← fibreDiag_mul, trace_fibreDiag]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ hCt p
    have h₁ := Matrix.norm_trace_mul_le_traceNorm_mul (fibreDiag B) (fibreDiag C)
    rw [h, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun p _ ↦ Matrix.traceNorm_nonneg _)] at h₁
    exact h₁.trans (by nlinarith [Matrix.traceNorm_nonneg (fibreDiag B)])

end Norm

end FibreDiag

/-! ### The folded symbol -/

section FoldSym

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) [NeZero L]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The momenta of the fine Brillouin zone over a coarse momentum** `κ`: `κ_p = (κ + 2πp)/L`,
`p ∈ {0, …, L - 1}^ι`. -/
noncomputable def foldMomentum (κ : ι → ℝ) (p : ι → Fin L) : ι → ℝ :=
  fun a ↦ (κ a + 2 * Real.pi * (p a : ℕ)) / L

omit [DecidableEq ι] [NeZero L] in
theorem dotInt_foldMomentum (κ : ι → ℝ) (p : ι → Fin L) (u : ι → ℤ) :
    dotInt (foldMomentum L κ p) u = dotInt κ u / L + dotInt (cellMomentum L p) u := by
  simp only [dotInt, foldMomentum, cellMomentum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

omit [DecidableEq ι] [NeZero L] in
theorem dotInt_cellMomentum_comm (p r : ι → Fin L) :
    dotInt (cellMomentum L p) (cellOffset r) = dotInt (cellMomentum L r) (cellOffset p) := by
  simp only [dotInt, cellMomentum, cellOffset_apply, Int.cast_natCast]
  exact sum_congr rfl fun a _ ↦ by ring

/-- `∑_p e^{iκ_p·u} = e^{iκ·u/L} L^d [u ∈ L ℤ^ι]`. -/
theorem sum_exp_dotInt_foldMomentum (κ : ι → ℝ) (u : ι → ℤ) :
    ∑ p : ι → Fin L, exp ((dotInt (foldMomentum L κ p) u : ℂ) * I) =
      exp (((dotInt κ u / L : ℝ) : ℂ) * I) *
        if ∀ a, (L : ℤ) ∣ u a then (L : ℂ) ^ Fintype.card ι else 0 := by
  simp only [dotInt_foldMomentum, ofReal_add, add_mul, Complex.exp_add, ← Finset.mul_sum,
    sum_exp_dotInt_cellMomentum]

/-- **The fold of a symbol**: `foldSym L s κ _{(r,i),(r',j)} = L^{-d} ∑_p e^{iκ_p·(r - r')}
s(κ_p)_{ij}`, `κ_p = (κ + 2πp)/L`. -/
noncomputable def foldSym (s : (ι → ℝ) → Matrix n n ℂ) (κ : ι → ℝ) :
    Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Matrix.of fun ri rj ↦ ((L : ℂ) ^ Fintype.card ι)⁻¹ *
    ∑ p, exp ((dotInt (foldMomentum L κ p) (cellOffset ri.1 - cellOffset rj.1) : ℂ) * I) *
      s (foldMomentum L κ p) ri.2 rj.2

omit [Fintype n] [DecidableEq n] [NeZero L] in
theorem foldSym_apply (s : (ι → ℝ) → Matrix n n ℂ) (κ : ι → ℝ) (r r' : ι → Fin L) (i j : n) :
    foldSym L s κ (r, i) (r', j) = ((L : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ p, exp ((dotInt (foldMomentum L κ p) (cellOffset r - cellOffset r') : ℂ) * I) *
        s (foldMomentum L κ p) i j :=
  rfl

/-! #### The symbol of the fold -/

omit [DecidableEq ι] [DecidableEq n] in
theorem symb_eq_sum_of_support_subset {m : Type*} (K : (ι → ℤ) →₀ Matrix m m ℂ)
    {T : Finset (ι → ℤ)} (hT : K.support ⊆ T) (κ : ι → ℝ) :
    symb K κ = ∑ w ∈ T, monoSymbol w (K w) κ :=
  Finset.sum_subset hT fun w _ hw ↦ by rw [Finsupp.notMem_support_iff.1 hw, monoSymbol_zero_right]

omit [Fintype n] [DecidableEq n] in
/-- **Poisson summation over the cell**: the entries of the folded symbol of `symb k` are those of
the symbol of the phase-free fold, `∑_w e^{-iκ·w} k(L w + r - r')_{ij}`. -/
theorem foldSym_symb_apply (k : (ι → ℤ) →₀ Matrix n n ℂ) {T : Finset (ι → ℤ)}
    (hT : foldSupport L k ⊆ T) (κ : ι → ℝ) (r r' : ι → Fin L) (i j : n) :
    foldSym L (symb k) κ (r, i) (r', j) =
      ∑ w ∈ T, exp (-(dotInt κ w : ℂ) * I) * k (L • w + cellOffset r - cellOffset r') i j := by
  have hL : (L : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h₁ (κ' : ι → ℝ) : symb k κ' i j =
      ∑ v ∈ k.support, exp (-(dotInt κ' v : ℂ) * I) * k v i j := by
    simp only [symb, symbOn, Matrix.sum_apply, monoSymbol, Matrix.smul_apply, smul_eq_mul]
  have h₂ (v : ι → ℤ) : ∑ p : ι → Fin L, ((L : ℂ) ^ Fintype.card ι)⁻¹ *
      (exp ((dotInt (foldMomentum L κ p) (cellOffset r - cellOffset r') : ℂ) * I) *
        (exp (-(dotInt (foldMomentum L κ p) v : ℂ) * I) * k v i j)) =
      k v i j * exp (((dotInt κ (cellOffset r - cellOffset r' - v) / L : ℝ) : ℂ) * I) *
        if ∀ a, (L : ℤ) ∣ (cellOffset r - cellOffset r' - v) a then 1 else 0 := by
    have h₃ (p : ι → Fin L) :
        exp ((dotInt (foldMomentum L κ p) (cellOffset r - cellOffset r') : ℂ) * I) *
          exp (-(dotInt (foldMomentum L κ p) v : ℂ) * I) =
        exp ((dotInt (foldMomentum L κ p) (cellOffset r - cellOffset r' - v) : ℂ) * I) := by
      rw [← Complex.exp_add, dotInt_sub_right (foldMomentum L κ p) (cellOffset r - cellOffset r')]
      congr 1
      push_cast
      ring
    calc _ = ((L : ℂ) ^ Fintype.card ι)⁻¹ * k v i j * ∑ p : ι → Fin L,
          exp ((dotInt (foldMomentum L κ p) (cellOffset r - cellOffset r' - v) : ℂ) * I) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← h₃]
          ring
      _ = _ := by
          rw [sum_exp_dotInt_foldMomentum]
          split_ifs
          · field_simp
          · simp
  rw [foldSym_apply]
  simp only [h₁, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h₂]
  rw [sum_support_eq_sum_foldSupport L k hT r]
  · refine sum_congr rfl fun w _ ↦ ?_
    simp only [dvd_cellOffset_sub_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [show cellOffset r - cellOffset r' - (L • w + cellOffset r - cellOffset r') = L • -w by
      rw [smul_neg]; abel, dotInt_nsmul_right, dotInt_neg_right, mul_comm]
    congr 2
    have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    push_cast
    field_simp
  · intro v hv
    simp [hv]

/-- The shift `b_{rr'} = L Θ(·, r + r')` of the momentum in the symbol of the fold. -/
noncomputable def foldShift (Θ : ι → ι → ℝ) (r r' : ι → Fin L) : ι → ℝ :=
  fun a ↦ L * ∑ c, Θ a c * (((r c : ℕ) : ℝ) + ((r' c : ℕ) : ℝ))

omit [DecidableEq ι] [NeZero L] in
theorem foldShift_zero (r r' : ι → Fin L) : foldShift L (0 : ι → ι → ℝ) r r' = 0 := by
  funext a
  simp [foldShift]

omit [DecidableEq ι] [NeZero L] in
theorem intPhase_nsmul_eq_dotInt (Θ : ι → ι → ℝ) (w : ι → ℤ) (r r' : ι → Fin L) :
    intPhase Θ (L • w) (cellOffset r + cellOffset r') = dotInt (foldShift L Θ r r') w := by
  simp only [intPhase_apply, dotInt, foldShift, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_
  simp only [Pi.smul_apply, Pi.add_apply, cellOffset_apply, nsmul_eq_mul, Int.cast_mul,
    Int.cast_add, Int.cast_natCast]
  ring

omit [Fintype n] [DecidableEq n] in
/-- **The symbol of the fold is the folded symbol**: `symb (foldK L Θ k) κ _{(r,i),(r',j)} =
e^{iΘ(r,r')} foldSym L (symb k) (κ - b_{rr'}) _{(r,i),(r',j)}`, `b_{rr'} = L Θ(·, r + r')`. -/
theorem symb_foldK_apply (Θ : ι → ι → ℝ) (k : (ι → ℤ) →₀ Matrix n n ℂ) (κ : ι → ℝ)
    (r r' : ι → Fin L) (i j : n) :
    symb (foldK L Θ k) κ (r, i) (r', j) =
      exp ((intPhase Θ (cellOffset r) (cellOffset r') : ℂ) * I) *
        foldSym L (symb k) (κ - foldShift L Θ r r') (r, i) (r', j) := by
  rw [symb_eq_sum_of_support_subset _ (support_foldK_subset L k),
    foldSym_symb_apply L k subset_rfl, Matrix.sum_apply, Finset.mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [monoSymbol, Matrix.smul_apply, smul_eq_mul, foldK_apply, dotInt_sub_left, foldPhase,
    intPhase_nsmul_eq_dotInt, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
/-- **The symbol of the phase-free fold is the folded symbol**. -/
theorem symb_foldK_zero (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    symb (foldK L 0 k) = foldSym L (symb k) := by
  funext κ
  ext ⟨r, i⟩ ⟨r', j⟩
  rw [symb_foldK_apply, foldShift_zero, sub_zero]
  simp [intPhase_apply]

/-! #### The corner and the actual positions -/

/-- **The fold of a symbol in the actual cell positions**:
`foldSymPhys L s K _{(r,i),(r',j)} = L^{-d} ∑_p e^{2πi p·(r - r')/L} s((K + 2πp)/L)_{ij}`. -/
noncomputable def foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Matrix.of fun ri rj ↦ ((L : ℂ) ^ Fintype.card ι)⁻¹ *
    ∑ p, exp ((dotInt (cellMomentum L p) (cellOffset ri.1 - cellOffset rj.1) : ℂ) * I) *
      s (foldMomentum L K p) ri.2 rj.2

omit [NeZero L] [Fintype n] [DecidableEq n] in
theorem foldSymPhys_apply (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) (r r' : ι → Fin L)
    (i j : n) :
    foldSymPhys L s K (r, i) (r', j) = ((L : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ p, exp ((dotInt (cellMomentum L p) (cellOffset r - cellOffset r') : ℂ) * I) *
        s (foldMomentum L K p) i j :=
  rfl

/-- The phase `E(K) = diag e^{iK·r/L}` relating the corner and the actual positions. -/
noncomputable def cornerPhase (K : ι → ℝ) : Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Matrix.diagonal fun ri ↦ exp (((dotInt K (cellOffset ri.1) / L : ℝ) : ℂ) * I)

theorem star_exp_ofReal_mul_I (x : ℝ) :
    star (exp ((x : ℂ) * I)) = exp (((-x : ℝ) : ℂ) * I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

omit [NeZero L] in
/-- **The corner fold is the fold in the actual positions conjugated by `E(K)`**:
`foldSym L s K = E(K) foldSymPhys L s K E(K)ᴴ`. -/
theorem foldSym_eq_cornerPhase_mul (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSym L s K = cornerPhase L K * foldSymPhys L s K * (cornerPhase L K)ᴴ := by
  ext ⟨r, i⟩ ⟨r', j⟩
  rw [cornerPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    foldSym_apply, foldSymPhys_apply, Pi.star_apply, star_exp_ofReal_mul_I]
  dsimp only
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  have he : exp ((dotInt (foldMomentum L K p) (cellOffset r - cellOffset r') : ℂ) * I) =
      exp (((dotInt K (cellOffset r) / L : ℝ) : ℂ) * I) *
        exp ((dotInt (cellMomentum L p) (cellOffset r - cellOffset r') : ℂ) * I) *
          exp (((-(dotInt K (cellOffset r') / L) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, dotInt_foldMomentum, dotInt_sub_right K]
    congr 1
    push_cast
    ring
  rw [he]
  ring

/-! #### The unitary block diagonalisation -/

variable (n) in
/-- **The Bloch basis of the cell**: the constant unitary
`U₀_{(r,i),(p,j)} = L^{-d/2} e^{2πi p·r/L} δ_{ij}`. -/
noncomputable def cellBasis : Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Matrix.of fun ri pj ↦ if ri.2 = pj.2 then
    (((Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
      exp ((dotInt (cellMomentum L pj.1) (cellOffset ri.1) : ℂ) * I) else 0

omit [DecidableEq ι] [NeZero L] [Fintype n] in
theorem cellBasis_apply (r p : ι → Fin L) (i j : n) :
    cellBasis L n (r, i) (p, j) = if i = j then
      (((Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        exp ((dotInt (cellMomentum L p) (cellOffset r) : ℂ) * I) else 0 :=
  rfl

omit [DecidableEq ι] [NeZero L] [Fintype n] [DecidableEq n] in
theorem ofReal_sqrt_inv_mul_self :
    (((Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) =
      ((L : ℂ) ^ Fintype.card ι)⁻¹ := by
  rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- **The Bloch basis is unitary**: `U₀ᴴ U₀ = 1`. -/
theorem cellBasis_conjTranspose_mul : (cellBasis (ι := ι) L n)ᴴ * cellBasis L n = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have h₁ (r : ι → Fin L) :
      ∑ m, (cellBasis L n)ᴴ (p, i) (r, m) * cellBasis L n (r, m) (q, j) =
        if i = j then ((L : ℂ) ^ Fintype.card ι)⁻¹ *
          exp ((dotInt (cellMomentum L r) (cellOffset q - cellOffset p) : ℂ) * I) else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.conjTranspose_apply, cellBasis_apply, cellBasis_apply, ite_eq_left rfl,
        star_mul', star_exp_ofReal_mul_I, Complex.star_def, Complex.conj_ofReal]
      split_ifs with hij
      · rw [← ofReal_sqrt_inv_mul_self (ι := ι) L, dotInt_sub_right,
          ← dotInt_cellMomentum_comm L q r, ← dotInt_cellMomentum_comm L p r]
        have he : exp (((-dotInt (cellMomentum L p) (cellOffset r) : ℝ) : ℂ) * I) *
            exp ((dotInt (cellMomentum L q) (cellOffset r) : ℂ) * I) =
            exp (((dotInt (cellMomentum L q) (cellOffset r) -
              dotInt (cellMomentum L p) (cellOffset r) : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
      · rw [mul_zero]
    · intro m _ hm
      rw [Matrix.conjTranspose_apply, cellBasis_apply, ite_eq_right hm, star_zero, zero_mul]
    · simp
  simp only [h₁]
  by_cases hij : i = j
  · subst hij
    have hL : (L : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    simp only [↓reduceIte, ← Finset.mul_sum, sum_exp_dotInt_cellMomentum,
      dvd_cellOffset_sub_cellOffset_iff, Prod.mk.injEq, and_true]
    split_ifs
    · exact inv_mul_cancel₀ hL
    · exact mul_zero _
  · simp [hij]

theorem cellBasis_mul_conjTranspose : cellBasis (ι := ι) L n * (cellBasis L n)ᴴ = 1 :=
  mul_eq_one_comm.1 (cellBasis_conjTranspose_mul L)

omit [NeZero L] in
theorem cellBasis_mul_fibreDiag_apply (B : (ι → Fin L) → Matrix n n ℂ) (r q : ι → Fin L)
    (i m : n) :
    (cellBasis (ι := ι) L n * fibreDiag B) (r, i) (q, m) =
      (((Real.sqrt ((L : ℝ) ^ Fintype.card ι))⁻¹ : ℝ) : ℂ) *
        exp ((dotInt (cellMomentum L q) (cellOffset r) : ℂ) * I) * B q i m := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single i]
    · rw [cellBasis_apply, fibreDiag_apply, ite_eq_left rfl, ite_eq_left rfl]
    · intro j _ hj
      rw [cellBasis_apply, ite_eq_right (Ne.symm hj), zero_mul]
    · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [fibreDiag_apply, ite_eq_right hp, mul_zero]
  · simp

omit [NeZero L] in
/-- **The unitary block diagonalisation**: `foldSymPhys L s K = U₀ D U₀ᴴ` with the constant
unitary `U₀ = cellBasis L n` and `D = fibreDiag (s((K + 2πp)/L))_p`. -/
theorem foldSymPhys_eq_cellBasis_mul (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L s K =
      cellBasis (ι := ι) L n * fibreDiag (fun p ↦ s (foldMomentum L K p)) *
        (cellBasis L n)ᴴ := by
  ext ⟨r, i⟩ ⟨r', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, foldSymPhys_apply, Finset.mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [cellBasis_mul_fibreDiag_apply, Matrix.conjTranspose_apply, cellBasis_apply,
      ite_eq_left rfl, star_mul', star_exp_ofReal_mul_I, Complex.star_def, Complex.conj_ofReal]
    have h := ofReal_sqrt_inv_mul_self (ι := ι) L
    have he : exp ((dotInt (cellMomentum L q) (cellOffset r) : ℂ) * I) *
        exp (((-dotInt (cellMomentum L q) (cellOffset r') : ℝ) : ℂ) * I) =
        exp ((dotInt (cellMomentum L q) (cellOffset r - cellOffset r') : ℂ) * I) := by
      rw [← Complex.exp_add, dotInt_sub_right]
      congr 1
      push_cast
      ring
    rw [← h, ← he]
    ring
  · intro m _ hm
    rw [Matrix.conjTranspose_apply, cellBasis_apply, ite_eq_right (Ne.symm hm), star_zero,
      mul_zero]
  · simp

/-! #### The fold is a unital `*`-homomorphism -/

/-- **The fold is multiplicative.** -/
theorem foldSymPhys_mul (s t : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ s κ * t κ) K = foldSymPhys L s K * foldSymPhys L t K := by
  rw [foldSymPhys_eq_cellBasis_mul, foldSymPhys_eq_cellBasis_mul, foldSymPhys_eq_cellBasis_mul,
    fibreDiag_mul (fun p ↦ s (foldMomentum L K p))]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cellBasis (ι := ι) L n)ᴴ (cellBasis L n), cellBasis_conjTranspose_mul,
    Matrix.one_mul]

/-- **The fold is unital.** -/
theorem foldSymPhys_one (K : ι → ℝ) : foldSymPhys L (fun _ ↦ (1 : Matrix n n ℂ)) K = 1 := by
  rw [foldSymPhys_eq_cellBasis_mul, fibreDiag_one, Matrix.mul_one, cellBasis_mul_conjTranspose]

omit [NeZero L] in
/-- **The fold commutes with the adjoint.** -/
theorem foldSymPhys_conjTranspose (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ (s κ)ᴴ) K = (foldSymPhys L s K)ᴴ := by
  rw [foldSymPhys_eq_cellBasis_mul, foldSymPhys_eq_cellBasis_mul,
    fibreDiag_conjTranspose (fun p ↦ s (foldMomentum L K p)), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [NeZero L] [Fintype n] [DecidableEq n] in
/-- **The fold is additive.** -/
theorem foldSymPhys_add (s t : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ s κ + t κ) K = foldSymPhys L s K + foldSymPhys L t K := by
  ext ⟨r, i⟩ ⟨r', j⟩
  simp only [foldSymPhys_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [NeZero L] [Fintype n] [DecidableEq n] in
theorem foldSymPhys_sub (s t : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ s κ - t κ) K = foldSymPhys L s K - foldSymPhys L t K := by
  ext ⟨r, i⟩ ⟨r', j⟩
  simp only [foldSymPhys_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [NeZero L] [Fintype n] [DecidableEq n] in
/-- **The fold is `ℂ`-linear.** -/
theorem foldSymPhys_smul (z : ℂ) (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ z • s κ) K = z • foldSymPhys L s K := by
  ext ⟨r, i⟩ ⟨r', j⟩
  simp only [foldSymPhys_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

omit [NeZero L] [Fintype n] [DecidableEq n] in
theorem foldSymPhys_sum {β : Type*} (S : Finset β) (s : β → (ι → ℝ) → Matrix n n ℂ)
    (K : ι → ℝ) :
    foldSymPhys L (fun κ ↦ ∑ b ∈ S, s b κ) K = ∑ b ∈ S, foldSymPhys L (s b) K := by
  ext ⟨r, i⟩ ⟨r', j⟩
  simp only [foldSymPhys_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [NeZero L] [Fintype n] [DecidableEq n] in
theorem foldSymPhys_zero (K : ι → ℝ) : foldSymPhys L (fun _ ↦ (0 : Matrix n n ℂ)) K = 0 := by
  ext ⟨r, i⟩ ⟨r', j⟩
  simp [foldSymPhys_apply]

/-- **The trace of the fold** is the sum of the traces of the blocks. -/
theorem trace_foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    (foldSymPhys L s K).trace = ∑ p, (s (foldMomentum L K p)).trace := by
  rw [foldSymPhys_eq_cellBasis_mul, Matrix.trace_mul_cycle, cellBasis_conjTranspose_mul,
    Matrix.one_mul, trace_fibreDiag]

omit [NeZero L] in
/-- **The quadratic form of the fold** is that of its blocks, in the Bloch basis. -/
theorem dotProduct_mulVec_foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ)
    (v : (ι → Fin L) × n → ℂ) :
    star v ⬝ᵥ (foldSymPhys L s K *ᵥ v) =
      star ((cellBasis (ι := ι) L n)ᴴ *ᵥ v) ⬝ᵥ
        (fibreDiag (fun p ↦ s (foldMomentum L K p)) *ᵥ ((cellBasis L n)ᴴ *ᵥ v)) := by
  rw [foldSymPhys_eq_cellBasis_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- **The transfer of quadratic-form inequalities** through the fold:
`γ Re ⟨v, F(s) v⟩ ≤ Re ⟨v, F(t) v⟩` for every `v` iff
`γ Re ⟨c, s(κ_p) c⟩ ≤ Re ⟨c, t(κ_p) c⟩` for every `p` and every `c`. -/
theorem forall_mul_re_dotProduct_foldSymPhys_le_iff (s t : (ι → ℝ) → Matrix n n ℂ)
    (K : ι → ℝ) (γ : ℝ) :
    (∀ v, γ * RCLike.re (star v ⬝ᵥ (foldSymPhys L s K *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (foldSymPhys L t K *ᵥ v))) ↔
      ∀ p c, γ * RCLike.re (star c ⬝ᵥ (s (foldMomentum L K p) *ᵥ c)) ≤
        RCLike.re (star c ⬝ᵥ (t (foldMomentum L K p) *ᵥ c)) := by
  rw [← forall_mul_re_dotProduct_fibreDiag_le_iff (fun p ↦ s (foldMomentum L K p))
    (fun p ↦ t (foldMomentum L K p)) γ]
  simp only [dotProduct_mulVec_foldSymPhys]
  constructor
  · intro h w
    have := h (cellBasis (ι := ι) L n *ᵥ w)
    rwa [Matrix.mulVec_mulVec, cellBasis_conjTranspose_mul, Matrix.one_mulVec] at this
  · intro h v
    exact h _

section Norm

open scoped Matrix.Norms.L2Operator

theorem cellBasis_mem_unitary :
    cellBasis (ι := ι) L n ∈ unitary (Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ) :=
  Matrix.mem_unitaryGroup_iff'.2 <| by
    rw [Matrix.star_eq_conjTranspose]
    exact cellBasis_conjTranspose_mul L

/-- **The operator norm of the fold** is that of the block-diagonal matrix of its blocks. -/
theorem norm_foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    ‖foldSymPhys L s K‖ = ‖fibreDiag fun p ↦ s (foldMomentum L K p)‖ := by
  have hU := cellBasis_mem_unitary (ι := ι) L (n := n)
  rw [foldSymPhys_eq_cellBasis_mul, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]

/-- **Each block is bounded by the fold**: `‖s((K + 2πp)/L)‖ ≤ ‖foldSymPhys L s K‖`. -/
theorem norm_le_norm_foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) (p : ι → Fin L) :
    ‖s (foldMomentum L K p)‖ ≤ ‖foldSymPhys L s K‖ := by
  rw [norm_foldSymPhys]
  exact norm_le_norm_fibreDiag (fun p ↦ s (foldMomentum L K p)) p

/-- **The norm of the fold is the supremum of the norms of the blocks**:
`‖foldSymPhys L s K‖ ≤ M` iff `‖s((K + 2πp)/L)‖ ≤ M` for every `p`. -/
theorem norm_foldSymPhys_le_iff (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) {M : ℝ} :
    ‖foldSymPhys L s K‖ ≤ M ↔ ∀ p, ‖s (foldMomentum L K p)‖ ≤ M := by
  refine ⟨fun h p ↦ (norm_le_norm_foldSymPhys L s K p).trans h, fun h ↦ ?_⟩
  have : Nonempty (ι → Fin L) := ⟨0⟩
  rw [norm_foldSymPhys]
  exact norm_fibreDiag_le _ h

/-- **The trace norm of the fold** is the sum of the trace norms of the blocks. -/
theorem traceNorm_foldSymPhys (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    Matrix.traceNorm (foldSymPhys L s K) =
      ∑ p, Matrix.traceNorm (s (foldMomentum L K p)) := by
  have : Nonempty (ι → Fin L) := ⟨0⟩
  rw [← traceNorm_fibreDiag (fun p ↦ s (foldMomentum L K p)), foldSymPhys_eq_cellBasis_mul]
  set U := cellBasis (ι := ι) L n
  set D := fibreDiag fun p ↦ s (foldMomentum L K p)
  have hU : ‖U‖ ≤ 1 := norm_le_one_of_conjTranspose_mul_self_eq_one (cellBasis_conjTranspose_mul L)
  have hUc : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hU
  have hD : Uᴴ * (U * D * Uᴴ) * U = D := by
    calc Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [cellBasis_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · calc Matrix.traceNorm (U * D * Uᴴ) ≤ ‖U‖ * Matrix.traceNorm D * ‖Uᴴ‖ :=
          Matrix.traceNorm_mul_mul_le _ _ _
      _ ≤ 1 * Matrix.traceNorm D * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU (Matrix.traceNorm_nonneg D)) hUc
            (norm_nonneg _) (by simpa using Matrix.traceNorm_nonneg D)
      _ = Matrix.traceNorm D := by ring
  · calc Matrix.traceNorm D = Matrix.traceNorm (Uᴴ * (U * D * Uᴴ) * U) := by rw [hD]
      _ ≤ ‖Uᴴ‖ * Matrix.traceNorm (U * D * Uᴴ) * ‖U‖ := Matrix.traceNorm_mul_mul_le _ _ _
      _ ≤ 1 * Matrix.traceNorm (U * D * Uᴴ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUc (Matrix.traceNorm_nonneg _)) hU
            (norm_nonneg _) (by simpa using Matrix.traceNorm_nonneg _)
      _ = Matrix.traceNorm (U * D * Uᴴ) := by ring

/-- **The fold of an inverse is the inverse of the fold**, if the blocks are invertible. -/
theorem foldSymPhys_inv (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ)
    (hs : ∀ p, IsUnit (s (foldMomentum L K p))) :
    foldSymPhys L (fun κ ↦ (s κ)⁻¹) K = (foldSymPhys L s K)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← foldSymPhys_mul]
  have h : foldSymPhys L (fun κ ↦ (s κ)⁻¹ * s κ) K =
      foldSymPhys L (fun _ ↦ (1 : Matrix n n ℂ)) K := by
    rw [foldSymPhys_eq_cellBasis_mul, foldSymPhys_eq_cellBasis_mul]
    congr 3
    funext p
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hs p))
  rw [h, foldSymPhys_one]

/-- **The sandwich transfers blockwise**: `F(J)⁻¹ F(s) F(J)⁻¹ = F(J⁻¹ s J⁻¹)`, so
`‖F(J)⁻¹ F(s) F(J)⁻¹‖ ≤ M` iff `‖J⁻¹ s J⁻¹‖ ≤ M` at every `(K + 2πp)/L`. -/
theorem norm_foldSymPhys_sandwich_le_iff (J s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ)
    (hJ : ∀ p, IsUnit (J (foldMomentum L K p))) {M : ℝ} :
    ‖(foldSymPhys L J K)⁻¹ * foldSymPhys L s K * (foldSymPhys L J K)⁻¹‖ ≤ M ↔
      ∀ p, ‖(J (foldMomentum L K p))⁻¹ * s (foldMomentum L K p) *
        (J (foldMomentum L K p))⁻¹‖ ≤ M := by
  rw [← foldSymPhys_inv L J K hJ, ← foldSymPhys_mul, ← foldSymPhys_mul,
    norm_foldSymPhys_le_iff]

end Norm

/-! #### Quasi-periodicity -/

omit [DecidableEq ι] [Fintype ι] in
theorem val_add_one_eq (x : Fin L) :
    ((x + 1 : Fin L) : ℕ) = if (x : ℕ) + 1 = L then 0 else (x : ℕ) + 1 := by
  rw [Fin.val_add, Fin.val_one']
  have hx := x.isLt
  rcases Nat.lt_or_ge 1 L with hL | hL
  · rw [Nat.mod_eq_of_lt hL]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have hL1 : L = 1 := le_antisymm hL (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    subst hL1
    simp

theorem dotInt_single_left (a : ι) (c : ℝ) (u : ι → ℤ) :
    dotInt (Pi.single a c) u = c * u a := by
  simp [dotInt, Pi.single_apply]

omit [Fintype ι] in
theorem foldMomentum_add_two_pi (a : ι) (K : ι → ℝ) (p : ι → Fin L) :
    foldMomentum L (K + Pi.single a (2 * Real.pi)) p =
      foldMomentum L K (p + Pi.single a 1) +
        if (p a : ℕ) + 1 = L then Pi.single a (2 * Real.pi) else 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [foldMomentum, Pi.add_apply, Pi.single_eq_same, val_add_one_eq]
    split_ifs with h
    · have hR : ((p b : ℕ) : ℝ) = L - 1 := by
        have : ((p b : ℕ) : ℝ) + 1 = L := by exact_mod_cast h
        linarith
      simp only [Pi.single_eq_same, hR, Nat.cast_zero]
      field_simp
      ring
    · simp only [Pi.zero_apply, add_zero]
      push_cast
      field_simp
      ring
  · simp [foldMomentum, hb, ite_apply]

omit [Fintype ι] in
theorem cellMomentum_add_single (a : ι) (p : ι → Fin L) :
    cellMomentum L (p + Pi.single a 1) =
      cellMomentum L p + Pi.single a (2 * Real.pi / L) -
        if (p a : ℕ) + 1 = L then Pi.single a (2 * Real.pi) else 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  funext b
  by_cases hb : b = a
  · subst hb
    simp only [cellMomentum, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, val_add_one_eq]
    split_ifs with h
    · have hR : ((p b : ℕ) : ℝ) = L - 1 := by
        have : ((p b : ℕ) : ℝ) + 1 = L := by exact_mod_cast h
        linarith
      simp only [Pi.single_eq_same, hR, Nat.cast_zero]
      field_simp
      ring
    · simp only [Pi.zero_apply, sub_zero]
      push_cast
      field_simp
  · simp [cellMomentum, hb, ite_apply]

/-- The phase `V_a = diag e^{-2πi r_a/L}` of the translation by `2π e_a` of the coarse
momentum. -/
noncomputable def cellShiftPhase (a : ι) : Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Matrix.diagonal fun ri ↦ exp (((-(2 * Real.pi * ((ri.1 a : ℕ) : ℝ) / L)) : ℝ) * I)

/-- **Quasi-periodicity of the fold**: for a symbol `2π`-periodic in the coordinate `a`,
`foldSymPhys L s (K + 2π e_a) = V_a (foldSymPhys L s K) V_aᴴ`, `V_a = diag e^{-2πi r_a/L}`. -/
theorem foldSymPhys_add_two_pi (a : ι) {s : (ι → ℝ) → Matrix n n ℂ}
    (hs : ∀ κ, s (κ + Pi.single a (2 * Real.pi)) = s κ) (K : ι → ℝ) :
    foldSymPhys L s (K + Pi.single a (2 * Real.pi)) =
      cellShiftPhase L a * foldSymPhys L s K * (cellShiftPhase L a)ᴴ := by
  have hS (p : ι → Fin L) : s (foldMomentum L (K + Pi.single a (2 * Real.pi)) p) =
      s (foldMomentum L K (p + Pi.single a 1)) := by
    rw [foldMomentum_add_two_pi]
    split_ifs
    · exact hs _
    · rw [add_zero]
  have hE (p : ι → Fin L) (u : ι → ℤ) : exp ((dotInt (cellMomentum L p) u : ℂ) * I) =
      exp (((-(2 * Real.pi * u a / L)) : ℝ) * I) *
        exp ((dotInt (cellMomentum L (p + Pi.single a 1)) u : ℂ) * I) := by
    rw [cellMomentum_add_single, dotInt_sub_left, dotInt_add_left, dotInt_single_left,
      ← Complex.exp_add]
    split_ifs
    · rw [dotInt_single_left, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨u a, by push_cast; ring⟩
    · congr 1
      simp only [dotInt, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      push_cast
      ring
  ext ⟨r, i⟩ ⟨r', j⟩
  set u := cellOffset r - cellOffset r'
  have key : ∑ p : ι → Fin L, exp ((dotInt (cellMomentum L p) u : ℂ) * I) *
      s (foldMomentum L (K + Pi.single a (2 * Real.pi)) p) i j =
      exp (((-(2 * Real.pi * u a / L)) : ℝ) * I) *
        ∑ q : ι → Fin L, exp ((dotInt (cellMomentum L q) u : ℂ) * I) *
          s (foldMomentum L K q) i j := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single a 1)) _ _ fun p ↦ ?_
    rw [Equiv.coe_addRight, hS, hE p u]
    ring
  rw [cellShiftPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    foldSymPhys_apply, foldSymPhys_apply, key, Pi.star_apply, star_exp_ofReal_mul_I]
  dsimp only
  have he : exp (((-(2 * Real.pi * u a / L)) : ℝ) * I) =
      exp (((-(2 * Real.pi * ((r a : ℕ) : ℝ) / L)) : ℝ) * I) *
        exp (((-(-(2 * Real.pi * ((r' a : ℕ) : ℝ) / L))) : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [u, Pi.sub_apply, cellOffset_apply]
    push_cast
    ring
  rw [he]
  ring

/-! #### The derivative -/

/-- The fold of a family of blocks: `B ↦ U₀ (fibreDiag B) U₀ᴴ`, as an `ℝ`-linear map. -/
noncomputable def foldLin :
    ((ι → Fin L) → Matrix n n ℂ) →ₗ[ℝ] Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ where
  toFun B := cellBasis (ι := ι) L n * fibreDiag B * (cellBasis L n)ᴴ
  map_add' B C := by
    rw [fibreDiag_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by
    rw [fibreDiag_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [NeZero L] in
theorem foldSymPhys_eq_foldLin (s : (ι → ℝ) → Matrix n n ℂ) (K : ι → ℝ) :
    foldSymPhys L s K = foldLin L (fun p ↦ s (foldMomentum L K p)) :=
  foldSymPhys_eq_cellBasis_mul L s K

section Deriv

open scoped Matrix.Norms.L2Operator

/-- **The derivative of the fold**: `∂_a foldSymPhys L s = L⁻¹ foldSymPhys L (∂_a s)`. -/
theorem pderiv_foldSymPhys (a : ι) {s : (ι → ℝ) → Matrix n n ℂ}
    (hs : ∀ κ, LineDifferentiableAt ℝ s κ (Pi.single a 1)) (K : ι → ℝ) :
    MagneticSymbol.pderiv a (foldSymPhys L s) K =
      (L : ℂ)⁻¹ • foldSymPhys L (MagneticSymbol.pderiv a s) K := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hmom (t : ℝ) (p : ι → Fin L) : foldMomentum L (K + t • Pi.single a 1) p =
      foldMomentum L K p + (t / L) • Pi.single a 1 := by
    funext b
    simp only [foldMomentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs
    · field_simp
      ring
    · simp
  have hS : HasDerivAt (fun t : ℝ ↦ fun p ↦ s (foldMomentum L (K + t • Pi.single a 1) p))
      (fun p ↦ (L : ℝ)⁻¹ • MagneticSymbol.pderiv a s (foldMomentum L K p)) 0 := by
    refine hasDerivAt_pi.2 fun p ↦ ?_
    simp only [hmom]
    have hh : HasDerivAt (fun t : ℝ ↦ t / L) (L : ℝ)⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (L : ℝ)
    have hg : HasDerivAt (fun t : ℝ ↦ s (foldMomentum L K p + t • Pi.single a 1))
        (MagneticSymbol.pderiv a s (foldMomentum L K p)) 0 := (hs _).hasLineDerivAt
    exact hg.scomp_of_eq (0 : ℝ) hh (by simp)
  have h := (LinearMap.toContinuousLinearMap
    (foldLin (ι := ι) L (n := n))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hS
  have hfun : (fun t : ℝ ↦ foldSymPhys L s (K + t • Pi.single a 1)) =
      (LinearMap.toContinuousLinearMap (foldLin (ι := ι) L (n := n))) ∘
        (fun t : ℝ ↦ fun p ↦ s (foldMomentum L (K + t • Pi.single a 1) p)) := by
    funext t
    rw [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', foldSymPhys_eq_foldLin]
  rw [MagneticSymbol.pderiv_eq (show HasLineDerivAt ℝ (foldSymPhys L s) _ K (Pi.single a 1) from
    hfun ▸ h), LinearMap.coe_toContinuousLinearMap', foldSymPhys_eq_foldLin,
    show (fun p ↦ (L : ℝ)⁻¹ • MagneticSymbol.pderiv a s (foldMomentum L K p)) =
      (L : ℝ)⁻¹ • (fun p ↦ MagneticSymbol.pderiv a s (foldMomentum L K p)) from rfl,
    map_smul, ← Complex.coe_smul]
  push_cast
  rfl

omit [NeZero L] in
/-- The fold of a smooth symbol is smooth. -/
theorem contDiff_foldSymPhys {s : (ι → ℝ) → Matrix n n ℂ} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (foldSymPhys L s) := by
  have hm (p : ι → Fin L) : ContDiff ℝ ∞ fun K : ι → ℝ ↦ foldMomentum L K p :=
    contDiff_pi.2 fun b ↦ ((contDiff_apply ℝ (fun _ ↦ ℝ) b).add contDiff_const).div_const _
  have h : ContDiff ℝ ∞ fun K : ι → ℝ ↦ fun p ↦ s (foldMomentum L K p) :=
    contDiff_pi.2 fun p ↦ hs.comp (hm p)
  have h' := (LinearMap.toContinuousLinearMap (foldLin (ι := ι) L (n := n))).contDiff.comp h
  convert h' using 1
  funext K
  rw [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', foldSymPhys_eq_foldLin]

end Deriv

/-! #### The Brillouin zone of the coarse lattice -/

section BrillouinZone

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [Fintype ι] [DecidableEq ι] in
/-- **Folding an interval**: for a continuous `2π`-periodic `f`,
`∫_{-π}^{π} ∑_{j < L} f((s + 2πj)/L) ds = L ∫_{-π}^{π} f`. -/
theorem intervalIntegral_sum_fold {f : ℝ → E} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∫ s in -Real.pi..Real.pi, ∑ j : Fin L, f ((s + 2 * Real.pi * (j : ℕ)) / L) =
      (L : ℝ) • ∫ s in -Real.pi..Real.pi, f s := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [intervalIntegral.integral_finsetSum fun (j : Fin L) _ ↦
    (by fun_prop : Continuous fun s ↦ f ((s + 2 * Real.pi * (j : ℕ)) / L)).intervalIntegrable _ _]
  have hterm (j : ℕ) : ∫ s in -Real.pi..Real.pi, f ((s + 2 * Real.pi * j) / L) =
      (L : ℝ) • ∫ x in (-Real.pi + 2 * Real.pi * j) / L..(-Real.pi + 2 * Real.pi * (j + 1 : ℕ)) / L,
        f x := by
    rw [intervalIntegral.integral_comp_add_right (fun s ↦ f (s / L)) (2 * Real.pi * j),
      intervalIntegral.integral_comp_div f hL]
    congr 2
    push_cast
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∫ s in -Real.pi..Real.pi,
    f ((s + 2 * Real.pi * j) / L)) L]
  simp only [hterm, ← Finset.smul_sum]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ ↦ (-Real.pi + 2 * Real.pi * j) / L) fun k _ ↦ hf.intervalIntegrable _ _]
  congr 1
  have h := hper.intervalIntegral_add_eq (-Real.pi / L) (-Real.pi)
  have e₁ : (-Real.pi + 2 * Real.pi * ((0 : ℕ) : ℝ)) / L = -Real.pi / L := by simp
  have e₂ : (-Real.pi + 2 * Real.pi * (L : ℝ)) / L = -Real.pi / L + 2 * Real.pi := by
    field_simp
  have e₃ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [e₁, e₂, h, e₃]

omit [DecidableEq ι] in
/-- **Folding one coordinate of the Brillouin zone**: for `F` continuous and `2π`-periodic in the
coordinate `a`, `∫_{BZ} ∑_{j < L} F(κ with κ_a ↦ (κ_a + 2πj)/L) = L ∫_{BZ} F`. -/
theorem integral_brillouinZone_fold_coord [DecidableEq ι] (a : ι) {F : (ι → ℝ) → E}
    (hF : Continuous F) (hp : ∀ κ, F (κ + Pi.single a (2 * Real.pi)) = F κ) :
    ∫ κ in brillouinZone ι,
        ∑ j : Fin L, F (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L)) =
      (L : ℝ) • ∫ κ in brillouinZone ι, F κ := by
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun i ↦ i ≠ a)
  set ν : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have hμ : volume.restrict (brillouinZone ι) = Measure.pi fun _ : ι ↦ ν := by
    rw [brillouinZone, volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving e (Measure.pi fun _ : ι ↦ ν)
      ((Measure.pi fun _ : {i // i ≠ a} ↦ ν).prod (Measure.pi fun _ : {i // ¬i ≠ a} ↦ ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ ↦ ν) _
  have : Unique {i // ¬i ≠ a} :=
    ⟨⟨⟨a, by simp⟩⟩, fun ⟨i, hi⟩ ↦ Subtype.ext (not_not.1 hi)⟩
  have hu := measurePreserving_piUnique (fun _ : {i // ¬i ≠ a} ↦ ν)
  have slice (G : (ι → ℝ) → E) (hG : Continuous G) : ∫ κ in brillouinZone ι, G κ =
      ∫ x, (∫ s in Set.Icc (-Real.pi) Real.pi, G (e.symm (x, fun _ ↦ 0) + s • Pi.single a 1))
        ∂(Measure.pi fun _ : {i // i ≠ a} ↦ ν) := by
    have hint : Integrable G (Measure.pi fun _ : ι ↦ ν) := by
      rw [← hμ]
      exact hG.continuousOn.integrableOn_compact isCompact_brillouinZone
    have hint' : Integrable (fun z ↦ G (e.symm z))
        ((Measure.pi fun _ : {i // i ≠ a} ↦ ν).prod (Measure.pi fun _ : {i // ¬i ≠ a} ↦ ν)) := by
      rw [← hmp.integrable_comp_emb e.measurableEmbedding]
      simpa [Function.comp_def] using hint
    have hcomp := hmp.integral_comp' (fun z ↦ G (e.symm z))
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp
    rw [hμ, hcomp, integral_prod _ hint']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hcomp' := hu.integral_comp'
      (fun s ↦ G (e.symm (x, (MeasurableEquiv.piUnique _).symm s)))
    simp only [MeasurableEquiv.symm_apply_apply] at hcomp'
    rw [hcomp']
    have hs (s : ℝ) : e.symm (x, (MeasurableEquiv.piUnique _).symm s) =
        e.symm (x, fun _ ↦ 0) + s • Pi.single a 1 := by
      rw [← MagneticSymbol.piEquiv_symm_eq]
      congr 2
    simp only [hs]
    rfl
  have hG : Continuous fun κ : ι → ℝ ↦
      ∑ j : Fin L, F (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L)) :=
    continuous_finsetSum _ fun j _ ↦ hF.comp
      (continuous_id.update a (((continuous_apply a).add continuous_const).div_const _))
  rw [slice _ hG, slice F hF, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  set κ₀ := e.symm (x, fun _ ↦ 0)
  have hκ₀ : κ₀ a = 0 := by
    simp [κ₀, e]
  have hval (s : ℝ) : (κ₀ + s • Pi.single a 1 : ι → ℝ) a = s := by
    simp [hκ₀]
  have hupd (s t : ℝ) : Function.update (κ₀ + s • Pi.single a 1) a t = κ₀ + t • Pi.single a 1 := by
    funext b
    by_cases hb : b = a
    · subst hb
      simp [hκ₀]
    · simp [hb]
  simp only [hval, hupd]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine intervalIntegral_sum_fold L (f := fun t ↦ F (κ₀ + t • Pi.single a 1)) (by fun_prop)
    fun t ↦ ?_
  change F (κ₀ + (t + 2 * Real.pi) • Pi.single a 1) = F (κ₀ + t • Pi.single a 1)
  rw [← hp (κ₀ + t • Pi.single a 1)]
  congr 1
  funext b
  by_cases hb : b = a
  · subst hb
    simp
    ring
  · simp [hb]

/-- **The Brillouin-zone scaling of the fold**: for a continuous `2π`-periodic `g`,
`∫_{BZ} ∑_p g((κ + 2πp)/L) dκ = L^d ∫_{BZ} g`. -/
theorem integral_brillouinZone_sum_foldMomentum {g : (ι → ℝ) → E} (hg : Continuous g)
    (hp : ∀ a κ, g (κ + Pi.single a (2 * Real.pi)) = g κ) :
    ∫ κ in brillouinZone ι, ∑ p, g (foldMomentum L κ p) =
      (L : ℝ) ^ Fintype.card ι • ∫ κ in brillouinZone ι, g κ := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  let T (S : Finset ι) (κ : ι → ℝ) : E := ∑ p : ι → Fin L,
    g (fun b ↦ if b ∈ S then (κ b + 2 * Real.pi * (p b : ℕ)) / L else κ b)
  have hT (S : Finset ι) : Continuous (T S) :=
    continuous_finsetSum _ fun p _ ↦ hg.comp (continuous_pi fun b ↦ by
      split_ifs
      · exact ((continuous_apply b).add continuous_const).div_const _
      · exact continuous_apply b)
  have hTp (S : Finset ι) (a : ι) (ha : a ∉ S) (κ : ι → ℝ) :
      T S (κ + Pi.single a (2 * Real.pi)) = T S κ := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have harg : (fun b ↦ if b ∈ S then
        ((κ + Pi.single a (2 * Real.pi) : ι → ℝ) b + 2 * Real.pi * (p b : ℕ)) / L
          else (κ + Pi.single a (2 * Real.pi) : ι → ℝ) b) =
        (fun b ↦ if b ∈ S then (κ b + 2 * Real.pi * (p b : ℕ)) / L else κ b) +
          Pi.single a (2 * Real.pi) := by
      funext b
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · by_cases hbS : b ∈ S <;> simp [hb, hbS]
    exact (congrArg g harg).trans (hp a _)
  have hsum (S : Finset ι) (a : ι) (ha : a ∉ S) (κ : ι → ℝ) :
      ∑ j : Fin L, T S (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L)) =
        (L : ℝ) • T (insert a S) κ := by
    let h : (ι → Fin L) → E := fun q ↦
      g (fun b ↦ if b ∈ insert a S then (κ b + 2 * Real.pi * (q b : ℕ)) / L else κ b)
    have harg (j : Fin L) (p : ι → Fin L) :
        g (fun b ↦ if b ∈ S then (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L) b +
          2 * Real.pi * (p b : ℕ)) / L
            else Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L) b) =
          h (Function.update p a j) := by
      simp only [h]
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · simp [hb]
    let σ : (ι → Fin L) × Fin L ≃ (ι → Fin L) × Fin L :=
      { toFun := fun x ↦ (Function.update x.1 a x.2, x.1 a)
        invFun := fun x ↦ (Function.update x.1 a x.2, x.1 a)
        left_inv := fun x ↦ by simp
        right_inv := fun x ↦ by simp }
    calc ∑ j : Fin L, T S (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L))
        = ∑ j : Fin L, ∑ p : ι → Fin L, h (Function.update p a j) := by
          simp only [T, harg]
      _ = ∑ x : (ι → Fin L) × Fin L, h (Function.update x.1 a x.2) := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      _ = ∑ x : (ι → Fin L) × Fin L, h x.1 :=
          Fintype.sum_equiv σ _ _ fun x ↦ rfl
      _ = (L : ℝ) • T (insert a S) κ := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
          rfl
  have main (S : Finset ι) :
      ∫ κ in brillouinZone ι, T S κ = (L : ℝ) ^ Fintype.card ι • ∫ κ in brillouinZone ι, g κ := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 (κ : ι → ℝ) : T ∅ κ = (L : ℝ) ^ Fintype.card ι • g κ := by
        simp only [T, Finset.notMem_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
      simp_rw [h0]
      rw [integral_smul]
    | insert a S ha ih =>
      have h1 (κ : ι → ℝ) : T (insert a S) κ = (L : ℝ)⁻¹ •
          ∑ j : Fin L, T S (Function.update κ a ((κ a + 2 * Real.pi * (j : ℕ)) / L)) := by
        rw [hsum S a ha, smul_smul, inv_mul_cancel₀ hL, one_smul]
      simp_rw [h1]
      rw [integral_smul, integral_brillouinZone_fold_coord L a (hT S) (hTp S a ha), ih,
        smul_smul, inv_mul_cancel₀ hL, one_smul]
  have h := main Finset.univ
  simp only [T, Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- **The Brillouin-zone scaling of the fold**, as averages:
`(2π)^{-d} ∫_{BZ} ∑_p g((κ + 2πp)/L) = L^d (2π)^{-d} ∫_{BZ} g`. -/
theorem average_brillouinZone_sum_foldMomentum {g : (ι → ℝ) → E} (hg : Continuous g)
    (hp : ∀ a κ, g (κ + Pi.single a (2 * Real.pi)) = g κ) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι, ∑ p, g (foldMomentum L κ p) =
      (L : ℝ) ^ Fintype.card ι •
        (((2 * Real.pi) ^ Fintype.card ι)⁻¹ • ∫ κ in brillouinZone ι, g κ) := by
  rw [integral_brillouinZone_sum_foldMomentum L hg hp, smul_comm]

end BrillouinZone

/-! #### The fold of jets of symbols -/

section Jet

open scoped Matrix.Norms.L2Operator
open MagneticSymbol (Jet pderiv)

/-- **The fold of a jet of symbols**, coefficientwise: `⟨F c₀, F c₁, F c₂⟩`,
`F = foldSymPhys L`. -/
noncomputable def foldJetPhys (t : Jet ι (Matrix n n ℂ)) :
    Jet ι (Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ) :=
  ⟨foldSymPhys L t.c₀, foldSymPhys L t.c₁, foldSymPhys L t.c₂⟩

omit [NeZero L] in
theorem foldJetPhys_smooth {t : Jet ι (Matrix n n ℂ)} (ht : t.Smooth) :
    (foldJetPhys L t).Smooth :=
  ⟨contDiff_foldSymPhys L ht.1, contDiff_foldSymPhys L ht.2.1, contDiff_foldSymPhys L ht.2.2⟩

theorem foldJetPhys_one : foldJetPhys L (Jet.one : Jet ι (Matrix n n ℂ)) = Jet.one := by
  refine Jet.ext ?_ ?_ ?_ <;> funext K
  · exact foldSymPhys_one L K
  · exact foldSymPhys_zero L K
  · exact foldSymPhys_zero L K

theorem pderiv_foldSymPhys_fun (a : ι) {s : (ι → ℝ) → Matrix n n ℂ} (hs : ContDiff ℝ ∞ s) :
    pderiv a (foldSymPhys L s) = fun K ↦ (L : ℂ)⁻¹ • foldSymPhys L (pderiv a s) K :=
  funext fun K ↦ pderiv_foldSymPhys L a
    (fun κ ↦ (MagneticSymbol.differentiableAt_of_contDiff hs κ).lineDifferentiableAt) K

theorem pderiv_pderiv_foldSymPhys (a c : ι) {s : (ι → ℝ) → Matrix n n ℂ}
    (hs : ContDiff ℝ ∞ s) (K : ι → ℝ) :
    pderiv c (pderiv a (foldSymPhys L s)) K =
      ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) • foldSymPhys L (pderiv c (pderiv a s)) K := by
  have hs' := MagneticSymbol.contDiff_pderiv hs a
  rw [pderiv_foldSymPhys_fun L a hs, MagneticSymbol.pderiv_const_smul
      (MagneticSymbol.differentiableAt_of_contDiff (contDiff_foldSymPhys L hs') K),
    pderiv_foldSymPhys L c
      (fun κ ↦ (MagneticSymbol.differentiableAt_of_contDiff hs' κ).lineDifferentiableAt) K,
    smul_smul]

/-- **The fold of jets is compatible with the truncated product**: for the phase `L²Θ` of the
coarse lattice, `F(t) ⋆ F(u) = F(t ⋆ u)`. -/
theorem foldJetPhys_star (Θ : ι → ι → ℝ) {t u : Jet ι (Matrix n n ℂ)} (ht : t.Smooth)
    (hu : u.Smooth) :
    MagneticSymbol.star ((L : ℝ) ^ 2 • Θ) (foldJetPhys L t) (foldJetPhys L u) =
      foldJetPhys L (MagneticSymbol.star Θ t u) := by
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have k₁ (a b : ι) (X Y : Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ) :
      ((((L : ℝ) ^ 2 • Θ) a b : ℝ) : ℂ) • (((L : ℂ)⁻¹ • X) * ((L : ℂ)⁻¹ • Y)) =
        (Θ a b : ℂ) • (X * Y) := by
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  have k₂ (a b c d : ι) (X Y : Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ) :
      ((((L : ℝ) ^ 2 • Θ) a b * ((L : ℝ) ^ 2 • Θ) c d : ℝ) : ℂ) •
        ((((L : ℂ)⁻¹ * (L : ℂ)⁻¹) • X) * (((L : ℂ)⁻¹ * (L : ℂ)⁻¹) • Y)) =
        ((Θ a b * Θ c d : ℝ) : ℂ) • (X * Y) := by
    rw [smul_mul_smul_comm, smul_smul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  refine Jet.ext ?_ ?_ ?_ <;> funext K
  · exact (foldSymPhys_mul L _ _ K).symm
  · simp only [MagneticSymbol.star, foldJetPhys, pderiv_foldSymPhys_fun L _ ht.1,
      pderiv_foldSymPhys_fun L _ hu.1, k₁, foldSymPhys_sub, foldSymPhys_add, foldSymPhys_mul,
      foldSymPhys_smul, foldSymPhys_sum]
  · simp only [MagneticSymbol.star, foldJetPhys, pderiv_pderiv_foldSymPhys L _ _ ht.1,
      pderiv_pderiv_foldSymPhys L _ _ hu.1]
    simp only [pderiv_foldSymPhys_fun L _ ht.1, pderiv_foldSymPhys_fun L _ hu.1,
      pderiv_foldSymPhys_fun L _ ht.2.1, pderiv_foldSymPhys_fun L _ hu.2.1, k₁, k₂, smul_add,
      foldSymPhys_sub, foldSymPhys_add, foldSymPhys_mul, foldSymPhys_smul, foldSymPhys_sum]

theorem isUnit_foldSymPhys {s : (ι → ℝ) → Matrix n n ℂ} (hs : ∀ κ, IsUnit (s κ))
    (K : ι → ℝ) : IsUnit (foldSymPhys L s K) := by
  have h : foldSymPhys L s K * foldSymPhys L (fun κ ↦ Ring.inverse (s κ)) K = 1 := by
    rw [← foldSymPhys_mul]
    simp only [Ring.mul_inverse_cancel _ (hs _)]
    exact foldSymPhys_one L K
  exact ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

/-- **The fold of jets is compatible with the `⋆`-inverse.** -/
theorem foldJetPhys_starInv (Θ : ι → ι → ℝ) {a : Jet ι (Matrix n n ℂ)} (ha : a.Smooth)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) :
    foldJetPhys L (MagneticSymbol.starInv Θ a) =
      MagneticSymbol.starInv ((L : ℝ) ^ 2 • Θ) (foldJetPhys L a) := by
  set θ' := (L : ℝ) ^ 2 • Θ
  set g := MagneticSymbol.starInv Θ a
  have hg := ha.starInv (θ := Θ) hu
  have hFa := foldJetPhys_smooth L ha
  have hFg := foldJetPhys_smooth L hg
  have hFu (K : ι → ℝ) : IsUnit ((foldJetPhys L a).c₀ K) := isUnit_foldSymPhys L hu K
  have h₁ : MagneticSymbol.star θ' (foldJetPhys L a) (foldJetPhys L g) = Jet.one := by
    rw [foldJetPhys_star L Θ ha hg, MagneticSymbol.star_starInv hu, foldJetPhys_one]
  calc foldJetPhys L g = MagneticSymbol.star θ' Jet.one (foldJetPhys L g) :=
        (MagneticSymbol.one_star _).symm
    _ = MagneticSymbol.star θ' (MagneticSymbol.star θ'
          (MagneticSymbol.starInv θ' (foldJetPhys L a)) (foldJetPhys L a)) (foldJetPhys L g) := by
        rw [MagneticSymbol.starInv_star hFa hFu]
    _ = MagneticSymbol.star θ' (MagneticSymbol.starInv θ' (foldJetPhys L a))
          (MagneticSymbol.star θ' (foldJetPhys L a) (foldJetPhys L g)) :=
        MagneticSymbol.star_assoc (hFa.starInv hFu) hFa hFg
    _ = MagneticSymbol.starInv θ' (foldJetPhys L a) := by
        rw [h₁, MagneticSymbol.star_one]

theorem star_exp_ofReal_mul_I_mul_self (x : ℝ) :
    star (exp ((x : ℂ) * I)) * exp ((x : ℂ) * I) = 1 := by
  rw [star_exp_ofReal_mul_I, ← Complex.exp_add,
    show ((-x : ℝ) : ℂ) * I + (x : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero]

omit [NeZero L] in
/-- The phases `V_a` are unitary: `V_aᴴ V_a = 1`. -/
theorem cellShiftPhase_conjTranspose_mul (a : ι) :
    (cellShiftPhase (n := n) L a)ᴴ * cellShiftPhase L a = 1 := by
  rw [cellShiftPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext ri
  rw [Pi.star_apply, star_exp_ofReal_mul_I_mul_self]

omit [NeZero L] in
/-- The phases `V_a` are unitary: `V_a V_aᴴ = 1`. -/
theorem cellShiftPhase_mul_conjTranspose (a : ι) :
    cellShiftPhase (n := n) L a * (cellShiftPhase L a)ᴴ = 1 :=
  mul_eq_one_comm.1 (cellShiftPhase_conjTranspose_mul L a)

/-- **The fold of a periodic symbol is quasi-periodic**, with the multipliers `V_a`, `V_aᴴ`. -/
theorem foldSymPhys_isQPeriodic {s : (ι → ℝ) → Matrix n n ℂ}
    (hs : MagneticSymbol.IsPeriodic s) :
    MagneticSymbol.IsQPeriodic (cellShiftPhase L) (fun a ↦ (cellShiftPhase L a)ᴴ)
      (foldSymPhys L s) :=
  fun a K ↦ foldSymPhys_add_two_pi L a (hs a) K

/-- **The fold of a periodic jet is quasi-periodic**, with the multipliers `V_a`, `V_aᴴ`. -/
theorem foldJetPhys_qPeriodic {t : Jet ι (Matrix n n ℂ)} (ht : t.Periodic) :
    MagneticSymbol.Jet.QPeriodic (cellShiftPhase L) (fun a ↦ (cellShiftPhase L a)ᴴ)
      (foldJetPhys L t) :=
  ⟨foldSymPhys_isQPeriodic L ht.1, foldSymPhys_isQPeriodic L ht.2.1,
    foldSymPhys_isQPeriodic L ht.2.2⟩

end Jet

end FoldSym

end MagneticKernel
