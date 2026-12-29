/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.SeamHeight
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Charpoly.SquareZero
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.ShiftDeterminant
public import GibbsMeasure.Model.ChamberDirac.Symbol

/-!
# The leading twisted principal minors of the level-zero operator

Let `K = D + c Π_L` be the zero-field level-zero operator on `(ℤ/N)^(n+1)`, `N = L N'`, with
aligned blocks `β` of side `L` (`L ≥ 3`, `N' ≥ 2`). Its entries of height increment `L - 1` along
`μ₀` (`ite_blockHeight_eq_penalty_add_crossing`) are `K⁺ = U W + C`: the penalty `U W` from the
first to the last layer of each block, and the crossing hops `C` out of the last layer along
`+e_{μ₀}`, with spin block `E = -(w_{n+1}/2)(ρ - γ_{μ₀})`. Since `C² = 0` and `W U = 0`,
Sylvester's identity reduces `det (1 + X K⁺)` to `det (1 - X² W C U)`
(`Matrix.det_one_add_mul_add_of_mul_self_eq_zero`), and `W C U = q T` is the block shift of `E`
along `μ₀` on the `N'^(n+1)` blocks, `q = κ L^n c / |block|` with `κ` the chamber labels whose
external bond moves along `+e_{μ₀}`. The shift determinant (`Matrix.det_one_add_smul_shift`) gives

  `e_{2N'}(K⁺) = - N'^n q^{N'} tr E^{N'}` (`sum_det_submatrix_penalty_add_crossing`),

the sum of the `2N' × 2N'` principal minors: step (G-d) of the certificate of Divergences
QED3-CHAR-EVENNESS. The entries of increment `-(L - 1)` are those of `K⁺` for the transposed spin
matrices `-γᵀ`, transposed (`transpose_ite_blockHeight_eq_neg`), so
`e_{2N'}(K⁻) = - N'^n q^{N'} tr E'^{N'}`, `E' = -(w_{n+1}/2)(ρ + γ_{μ₀}ᵀ)`.

## Main results

* `Matrix.trace_pow_smul_one_add_smul` (in `Mathlib/LinearAlgebra/Matrix/Charpoly/Twist`):
  `tr ((a + b G)^k)` for an involution `G`.
* `penalty_add_crossing_eq`: `K⁺ = U W + C`; `crossing_mul_self` (`C² = 0`),
  `lastLayer_mul_firstLayer` (`W U = 0`), `lastLayer_mul_crossing_mul_firstLayer` (`W C U = q T`).
* `sum_det_submatrix_penalty_add_crossing`: `e_{2N'}(K⁺) = - N'^n q^{N'} tr E^{N'}`.
* `transpose_ite_blockHeight_eq_neg`, `sum_det_submatrix_ite_blockHeight_eq_neg`: the same for
  `K⁻` at `-γᵀ`; `Matrix.sum_det_submatrix_transpose` (in
  `Mathlib/LinearAlgebra/Matrix/Charpoly/Twist`).

Input at its home: `ZMod.val_add_one_mod_eq_zero` (`AbelianGauge/QuasiPeriodic`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell ZMod Polynomial

namespace Matrix

variable {s : Type*} [Fintype s] [DecidableEq s]

end Matrix

namespace ZMod

end ZMod

namespace AffineSignedPerm

section Leading

variable {n N N' L : ℕ} [NeZero N] [NeZero N'] {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {β : (Fin (n + 1) → ZMod N) → (Fin (n + 1) → ZMod N')}

/-- **The entries of increment `L - 1` are a penalty of rank structure plus the crossings**:
`K⁺ = U W + C`, `U` the indicator of the first layer of each block times `c / |block|`, `W` that of
the last layer, `C` the crossing hops (`ite_blockHeight_eq_penalty_add_crossing`). -/
theorem penalty_add_crossing_eq (hL : 3 ≤ L) (hN' : 2 ≤ N') (hNL : L * N' = N)
    (hβ : IsTorusBlocks L β) (μ₀ : Fin (n + 1)) {Nb : ℕ}
    (hblock : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β v.1 = e} = Nb)
    (c : ℂ) :
    (of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
          ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = ((L - 1 : ℕ) : ℤ) then
        (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b
      else 0) =
      (of fun (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (e : (Fin (n + 1) → ZMod N') × s) ↦
        if β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e.2 then c / Nb else 0) *
        (of fun (e : (Fin (n + 1) → ZMod N') × s)
            (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
          if β b.1.1 = e.1 ∧ (b.1.1 μ₀).val % L = L - 1 ∧ b.2 = e.2 then (1 : ℂ) else 0) +
      of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
            chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
          -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0 := by
  ext a b
  rw [of_apply, ite_blockHeight_eq_penalty_add_crossing γ w ρ M hL hN' hNL hβ μ₀ c a b,
    Matrix.add_apply, of_apply, Matrix.mul_apply, Fintype.sum_eq_single (β a.1.1, a.2) fun e he ↦ by
      rw [of_apply, ite_eq_right fun h ↦ he (Prod.ext h.1.symm h.2.2.symm), zero_mul]]
  congr 1
  simp only [of_apply, blockMeanUnits_apply, hblock, Pi.one_apply, inv_one, Units.val_one,
    one_mul]
  by_cases h1 : β a.1.1 = β b.1.1 <;> by_cases h2 : (a.1.1 μ₀).val % L = 0 <;>
    by_cases h3 : (b.1.1 μ₀).val % L = L - 1 <;> by_cases h4 : a.2 = b.2 <;>
    simp [h1, h2, h3, h4, @eq_comm _ (β b.1.1), @eq_comm _ b.2, div_eq_mul_inv]

/-- **The crossings square to zero**: a crossing lands in a first layer, which has none. -/
theorem crossing_mul_self (hL : 2 ≤ L) (μ₀ : Fin (n + 1)) :
    (of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
          chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
        -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) *
      (of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
            chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
          -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) = 0 := by
  ext a d
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp only [of_apply]
  by_cases hab : (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
      chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1
  · have hb : (b.1.1 μ₀).val % L = 0 := by
      rcases chamberNeighbor_fst_apply_cases a.1 (Fin.last (n + 1)) μ₀ with
        ⟨-, -, -, h5⟩ | ⟨-, -, h6, -⟩ | ⟨h6, -⟩
      · rw [hab.2.2.2] at h5
        rw [h5]
        exact val_add_one_mod_eq_zero (by omega) hab.1
      · rw [hab.2.2.1] at h6
        exact absurd h6 (by decide)
      · exact absurd ⟨rfl, hab.2.1⟩ h6
    rw [ite_eq_right (show ¬((b.1.1 μ₀).val % L = L - 1 ∧ b.1.2.right 0 = μ₀ ∧
      b.1.2.left μ₀ = 1 ∧ chamberNeighbor (torusCast N) b.1 (Fin.last (n + 1)) = d.1) from
        fun h ↦ by omega), mul_zero]
  · rw [ite_eq_right hab, zero_mul]

omit [NeZero N'] in
/-- **The last layers do not meet the first layers.** -/
theorem lastLayer_mul_firstLayer (hL : 2 ≤ L) (μ₀ : Fin (n + 1)) (c : ℂ) (Nb : ℕ) :
    (of fun (e : (Fin (n + 1) → ZMod N') × s)
        (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
      if β b.1.1 = e.1 ∧ (b.1.1 μ₀).val % L = L - 1 ∧ b.2 = e.2 then (1 : ℂ) else 0) *
      (of fun (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (e : (Fin (n + 1) → ZMod N') × s) ↦
        if β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e.2 then c / Nb else 0) = 0 := by
  ext e e'
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp only [of_apply]
  by_cases h : (a.1.1 μ₀).val % L = 0
  · rw [ite_eq_right (show ¬(β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = L - 1 ∧ a.2 = e.2) from
      fun h' ↦ by omega), zero_mul]
  · rw [ite_eq_right (show ¬(β a.1.1 = e'.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e'.2) from
      fun h' ↦ h h'.2.1), mul_zero]

omit [NeZero N'] in
/-- **The crossings between the layers are the block shift of `E`**: `W C U = q T`,
`q = κ L^n c / |block|`, `T (e, α) (e', α') = E α α'` if `e' = e + e_{μ₀}`, `0` otherwise, with
`E = -(w_{n+1}/2)(ρ - γ_{μ₀})` and `κ` the chamber labels whose external bond moves along
`+e_{μ₀}`. -/
theorem lastLayer_mul_crossing_mul_firstLayer (hL : 2 ≤ L) (μ₀ : Fin (n + 1))
    (hshift : ∀ x, (x μ₀).val % L = L - 1 → β (x + Pi.single μ₀ 1) = β x + Pi.single μ₀ 1)
    (hlayer : ∀ e, #{x | β x = e ∧ (x μ₀).val % L = L - 1} = L ^ n) (c : ℂ) (Nb : ℕ) :
    (of fun (e : (Fin (n + 1) → ZMod N') × s)
        (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
      if β b.1.1 = e.1 ∧ (b.1.1 μ₀).val % L = L - 1 ∧ b.2 = e.2 then (1 : ℂ) else 0) *
      (of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
            chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
          -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) *
      (of fun (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (e : (Fin (n + 1) → ZMod N') × s) ↦
        if β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e.2 then c / Nb else 0) =
      (((#{r : SignedPerm (Fin (n + 1)) | r.right 0 = μ₀ ∧ r.left μ₀ = 1} * L ^ n : ℕ) : ℂ) *
          (c / Nb)) •
        of fun (e e' : (Fin (n + 1) → ZMod N') × s) ↦ if e'.1 = e.1 + Pi.single μ₀ 1 then
          (-((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - γ μ₀)) e.2 e'.2 else 0 := by
  set E : Matrix s s ℂ := -((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - γ μ₀) with hE
  have hhop (r : SignedPerm (Fin (n + 1))) (h1 : r.right 0 = μ₀) (h2 : r.left μ₀ = 1)
      (α α' : s) : -bondHopping γ w ρ r (Fin.last (n + 1)) α α' = E α α' := by
    rw [bondHopping, bondDirection_last, h1, h2, hE]
    simp [Pi.single_apply]
  have hCU (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (e' : (Fin (n + 1) → ZMod N') × s) :
      ((of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
            chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
          -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) *
      (of fun (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (e : (Fin (n + 1) → ZMod N') × s) ↦
        if β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e.2 then c / Nb else 0)) a e' =
      if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
          β a.1.1 + Pi.single μ₀ 1 = e'.1 then E a.2 e'.2 * (c / Nb) else 0 := by
    rw [Matrix.mul_apply]
    by_cases hx : (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1
    · have hnb : (chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1))).1 =
          a.1.1 + Pi.single μ₀ 1 := by
        have hy := chamberNeighbor_last_fst (torusCast N) a.1
        rw [torusCast_single, hx.2.1, hx.2.2] at hy
        simpa using hy
      have hr0 : ((a.1.1 + Pi.single μ₀ 1 : Fin (n + 1) → ZMod N) μ₀).val % L = 0 := by
        rw [Pi.add_apply, Pi.single_eq_same]
        exact val_add_one_mod_eq_zero (by omega) hx.1
      rw [Fintype.sum_eq_single (chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)), e'.2)
        fun b hb ↦ ?_]
      · rw [of_apply, of_apply, ite_eq_left ⟨hx.1, hx.2.1, hx.2.2, rfl⟩,
          hhop _ hx.2.1 hx.2.2]
        dsimp only
        rw [hnb, hshift _ hx.1]
        by_cases he : β a.1.1 + Pi.single μ₀ 1 = e'.1
        · rw [ite_eq_left ⟨he, hr0, rfl⟩, ite_eq_left ⟨hx.1, hx.2.1, hx.2.2, he⟩]
        · rw [ite_eq_right fun h ↦ he h.1, ite_eq_right fun h ↦ he h.2.2.2, mul_zero]
      · rw [of_apply, of_apply]
        by_cases h1 : chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1
        · rw [ite_eq_right (show ¬(β b.1.1 = e'.1 ∧ (b.1.1 μ₀).val % L = 0 ∧ b.2 = e'.2) from
            fun h ↦ hb (Prod.ext h1.symm h.2.2)), mul_zero]
        · rw [ite_eq_right (show ¬((a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧
            a.1.2.left μ₀ = 1 ∧ chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1) from
              fun h ↦ h1 h.2.2.2), zero_mul]
    · rw [Finset.sum_eq_zero fun b _ ↦ by
          rw [of_apply, ite_eq_right fun h ↦ hx ⟨h.1, h.2.1, h.2.2.1⟩, zero_mul],
        ite_eq_right fun h ↦ hx ⟨h.1, h.2.1, h.2.2.1⟩]
  have hcount (e : Fin (n + 1) → ZMod N') :
      #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β v.1 = e ∧
        (v.1 μ₀).val % L = L - 1 ∧ v.2.right 0 = μ₀ ∧ v.2.left μ₀ = 1} =
        #{r : SignedPerm (Fin (n + 1)) | r.right 0 = μ₀ ∧ r.left μ₀ = 1} * L ^ n := by
    rw [← hlayer e, mul_comm, ← Finset.card_product]
    congr 1
    ext ⟨x, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_assoc]
  rw [Matrix.mul_assoc]
  ext e e'
  rw [Matrix.mul_apply, Matrix.smul_apply, of_apply, smul_eq_mul, Fintype.sum_prod_type]
  simp only [hCU, of_apply]
  have hinner (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
      ∑ α : s, (if β v.1 = e.1 ∧ (v.1 μ₀).val % L = L - 1 ∧ α = e.2 then (1 : ℂ) else 0) *
        (if (v.1 μ₀).val % L = L - 1 ∧ v.2.right 0 = μ₀ ∧ v.2.left μ₀ = 1 ∧
          β v.1 + Pi.single μ₀ 1 = e'.1 then E α e'.2 * (c / Nb) else 0) =
      (if β v.1 = e.1 ∧ (v.1 μ₀).val % L = L - 1 ∧ v.2.right 0 = μ₀ ∧ v.2.left μ₀ = 1 then
        (1 : ℂ) else 0) *
        (if e'.1 = e.1 + Pi.single μ₀ 1 then E e.2 e'.2 * (c / Nb) else 0) := by
    rw [Fintype.sum_eq_single e.2 fun α hα ↦ by rw [ite_eq_right fun h ↦ hα h.2.2, zero_mul]]
    by_cases h1 : β v.1 = e.1 <;> by_cases h2 : (v.1 μ₀).val % L = L - 1 <;>
      by_cases h3 : v.2.right 0 = μ₀ <;> by_cases h4 : v.2.left μ₀ = 1 <;>
      by_cases h5 : e'.1 = e.1 + Pi.single μ₀ 1 <;>
      simp [h1, h2, h3, h4, h5, @eq_comm _ (e.1 + Pi.single μ₀ 1)]
  simp only [hinner]
  rw [← Finset.sum_mul, Finset.sum_boole, hcount]
  split_ifs <;> push_cast <;> ring

/-- **The leading twisted principal minors**: the sum of the `2N' × 2N'` principal minors of the
entries of height increment `L - 1` is `e_{2N'}(K⁺) = - N'^n q^{N'} tr E^{N'}`,
`q = κ L^n c / |block|`, `E = -(w_{n+1}/2)(ρ - γ_{μ₀})` (Sylvester for `K⁺ = U W + C`, `C² = 0`,
`W U = 0`, then the block-shift determinant of `W C U = q T`). -/
theorem sum_det_submatrix_penalty_add_crossing (hL : 3 ≤ L) (hN' : 2 ≤ N') (hNL : L * N' = N)
    (hβ : IsTorusBlocks L β) (μ₀ : Fin (n + 1))
    (hshift : ∀ x, (x μ₀).val % L = L - 1 → β (x + Pi.single μ₀ 1) = β x + Pi.single μ₀ 1)
    (hlayer : ∀ e, #{x | β x = e ∧ (x μ₀).val % L = L - 1} = L ^ n) {Nb : ℕ}
    (hblock : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β v.1 = e} = Nb)
    (c : ℂ) :
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
            ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = ((L - 1 : ℕ) : ℤ)
        then (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b
        else 0).submatrix (Subtype.val : S → _) Subtype.val).det =
      -((N' : ℂ) ^ n) *
        ((((#{r : SignedPerm (Fin (n + 1)) | r.right 0 = μ₀ ∧ r.left μ₀ = 1} * L ^ n : ℕ) : ℂ) *
          (c / Nb)) ^ N' *
          trace ((-((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - γ μ₀)) ^ N')) := by
  set q : ℂ := ((#{r : SignedPerm (Fin (n + 1)) | r.right 0 = μ₀ ∧ r.left μ₀ = 1} * L ^ n : ℕ) :
    ℂ) * (c / Nb) with hq
  set E : Matrix s s ℂ := -((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - γ μ₀) with hE
  set U := of fun (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (e : (Fin (n + 1) → ZMod N') × s) ↦
    if β a.1.1 = e.1 ∧ (a.1.1 μ₀).val % L = 0 ∧ a.2 = e.2 then c / Nb else 0 with hU
  set W := of fun (e : (Fin (n + 1) → ZMod N') × s)
      (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦
    if β b.1.1 = e.1 ∧ (b.1.1 μ₀).val % L = L - 1 ∧ b.2 = e.2 then (1 : ℂ) else 0 with hW
  set C := of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    if (a.1.1 μ₀).val % L = L - 1 ∧ a.1.2.right 0 = μ₀ ∧ a.1.2.left μ₀ = 1 ∧
        chamberNeighbor (torusCast N) a.1 (Fin.last (n + 1)) = b.1 then
      -bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0 with hC
  set T := of fun (e e' : (Fin (n + 1) → ZMod N') × s) ↦
    if e'.1 = e.1 + Pi.single μ₀ 1 then E e.2 e'.2 else 0 with hT
  have hK := penalty_add_crossing_eq γ w ρ M hL hN' hNL hβ μ₀ hblock c
  have hCC : C * C = 0 := crossing_mul_self γ w ρ (by omega) μ₀
  have hWU : W * U = 0 := lastLayer_mul_firstLayer (by omega) μ₀ c Nb
  have hWCU : W * C * U = q • T :=
    lastLayer_mul_crossing_mul_firstLayer γ w ρ (by omega) μ₀ hshift hlayer c Nb
  rw [← Matrix.coeff_det_one_add_X_smul_eq_sum_minors, hK]
  have hsyl : det (1 + (X : ℂ[X]) • (U * W + C).map Polynomial.C) =
      det (1 + (X : ℂ[X]) ^ 2 • (-q • T).map Polynomial.C) := by
    have hmap : (X : ℂ[X]) • (U * W + C).map Polynomial.C =
        ((X : ℂ[X]) • U.map Polynomial.C) * W.map Polynomial.C +
          (X : ℂ[X]) • C.map Polynomial.C := by
      rw [Matrix.map_add _ (map_add Polynomial.C), Matrix.map_mul, smul_add, Matrix.smul_mul]
    have hCC' : ((X : ℂ[X]) • C.map Polynomial.C) * ((X : ℂ[X]) • C.map Polynomial.C) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hCC,
        Matrix.map_zero _ (map_zero _), smul_zero, smul_zero]
    have e1 : W.map Polynomial.C * ((X : ℂ[X]) • U.map Polynomial.C) = 0 := by
      rw [Matrix.mul_smul, ← Matrix.map_mul, hWU, Matrix.map_zero _ (map_zero _), smul_zero]
    have e2 : W.map Polynomial.C * ((X : ℂ[X]) • C.map Polynomial.C) *
        ((X : ℂ[X]) • U.map Polynomial.C) = ((X : ℂ[X]) * X) • (q • T).map Polynomial.C := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hWCU]
    rw [hmap, det_one_add_mul_add_of_mul_self_eq_zero _ _ _ hCC',
      det_one_add_X_smul_of_mul_self_eq_zero hCC, one_mul, e1, e2, add_zero]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, map_neg, neg_mul, mul_neg]
    ring_nf
  have hexp : det (1 + (X : ℂ[X]) ^ 2 • (-q • T).map Polynomial.C) =
      expand ℂ 2 (det (1 + (X : ℂ[X]) • (-q • T).map Polynomial.C)) := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [one_apply_ne h]
  have hN'0 : 0 < N' := by omega
  set h := det (1 + (X : ℂ[X]) • (-(q ^ N') • E ^ N').map Polynomial.C) with hh
  have hfun : det (1 + (X : ℂ[X]) • (-q • T).map Polynomial.C) =
      (expand ℂ N' h) ^ (N' ^ n) := by
    refine Polynomial.funext fun t ↦ ?_
    rw [eval_det_one_add_X_smul, eval_pow, expand_eval, hh, eval_det_one_add_X_smul, smul_smul,
      hT, det_one_add_smul_shift, Fintype.card_fin, Nat.add_sub_cancel, smul_smul]
    congr 2
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have hh0 : h.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, hh, eval_det_one_add_X_smul, zero_smul, add_zero, det_one]
  rw [hsyl, hexp, coeff_expand_mul' (by norm_num : 0 < 2), hfun, ← map_pow]
  have := coeff_expand_mul' hN'0 (h ^ N' ^ n) 1
  rw [mul_one] at this
  rw [this, coeff_one_pow_of_coeff_zero_eq_one hh0, hh, coeff_det_one_add_X_smul_one, trace_smul,
    smul_eq_mul]
  push_cast
  ring

omit [Fintype s] [NeZero N'] in
/-- **The entries of increment `-(L - 1)` are the transposed entries of increment `L - 1` at the
spin matrices `-γᵀ`** (`transpose_chamberDiracC`, `transpose_blockMeanUnits`, `seamWind_swap`). -/
theorem transpose_ite_blockHeight_eq_neg (hN : 1 < N) (μ₀ : Fin (n + 1)) (c : ℂ) :
    (of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
          ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = -((L - 1 : ℕ) : ℤ)
      then (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b
      else 0)ᵀ =
      of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
            ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = ((L - 1 : ℕ) : ℤ)
        then (chamberDiracC (torusCast N) (fun ν ↦ -(γ ν)ᵀ) w ρ M (fun _ ↦ 1) +
          c • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b
        else 0 := by
  have hK : (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)ᵀ =
      chamberDiracC (torusCast N) (fun ν ↦ -(γ ν)ᵀ) w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 := by
    rw [transpose_add, transpose_smul, transpose_chamberDiracC, transpose_blockMeanUnits]
    congr 3
    all_goals (funext x; simp)
  have hK' (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
      (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) b a =
      (chamberDiracC (torusCast N) (fun ν ↦ -(γ ν)ᵀ) w ρ M (fun _ ↦ 1) + c • blockMeanUnits
        (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b := by
    rw [← hK, transpose_apply]
  ext a b
  rw [transpose_apply, of_apply, of_apply, hK', seamWind_swap hN (a.1.1 μ₀) (b.1.1 μ₀)]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- **The leading minors of the entries of increment `-(L - 1)`**: `e_{2N'}(K⁻)` is
`e_{2N'}(K⁺)` at the spin matrices `-γᵀ` (`sum_det_submatrix_penalty_add_crossing`). -/
theorem sum_det_submatrix_ite_blockHeight_eq_neg (hL : 3 ≤ L) (hN' : 2 ≤ N')
    (hNL : L * N' = N) (hβ : IsTorusBlocks L β) (μ₀ : Fin (n + 1))
    (hshift : ∀ x, (x μ₀).val % L = L - 1 → β (x + Pi.single μ₀ 1) = β x + Pi.single μ₀ 1)
    (hlayer : ∀ e, #{x | β x = e ∧ (x μ₀).val % L = L - 1} = L ^ n) {Nb : ℕ}
    (hblock : ∀ e, #{v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β v.1 = e} = Nb)
    (c : ℂ) :
    ∑ S ∈ univ.powersetCard (2 * N'),
      ((of fun a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        if blockHeight L (b.1.1 μ₀) - blockHeight L (a.1.1 μ₀) +
            ((2 * N' * (L - 1) : ℕ) : ℤ) * seamWind (a.1.1 μ₀) (b.1.1 μ₀) = -((L - 1 : ℕ) : ℤ)
        then (chamberDiracC (torusCast N) γ w ρ M (fun _ ↦ 1) + c • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1) a b
        else 0).submatrix (Subtype.val : S → _) Subtype.val).det =
      -((N' : ℂ) ^ n) *
        ((((#{r : SignedPerm (Fin (n + 1)) | r.right 0 = μ₀ ∧ r.left μ₀ = 1} * L ^ n : ℕ) : ℂ) *
          (c / Nb)) ^ N' *
          trace ((-((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 + (γ μ₀)ᵀ)) ^ N')) := by
  have hN : 1 < N := by
    have := Nat.mul_le_mul (show 1 ≤ L by omega) hN'
    omega
  rw [← sum_det_submatrix_transpose, transpose_ite_blockHeight_eq_neg γ w ρ M hN μ₀ c,
    sum_det_submatrix_penalty_add_crossing (fun ν ↦ -(γ ν)ᵀ) w ρ M hL hN' hNL hβ μ₀ hshift hlayer
      hblock c, sub_neg_eq_add]

end Leading

end AffineSignedPerm
