/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarInverse
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockColumn

/-!
# Physical normalization of the scalar squared Gram

The fine and coarse physical Hilbert volumes are `η^d` and `(η ℓ(c))^d`.
Their orthonormal-coordinate ratio is `ℓ(c)^(-d/2)`. Multiplying the scalar
inverse by `η²` and the coarse input by `(η ℓ(c))⁻²` cancels the mesh exactly.
The resulting squared Gram is the normalization of the actual `cornerGreenSq`.
It is distinct from the one-form covariance Gram.

The ambient column is the actual Dirichlet solution. Its normalized forward Hilbert
blocks and their differences retain the exact fine/coarse cell volume ratio.
Native scale comparison and corner counting bound both weighted absolute block
sums of these columns and of their Gram difference. A usable counting rate is
chosen before the lattice. The flat normalized inverse is the native scaled corner
inverse, with invertibility and both absolute sums proved below. Perturbing this
baseline gives the actual inverse-Gram bound and inverse difference at a common
rate and threshold chosen before the volume. The same witnesses bound the actual
normalized covariant-gradient columns on every ambient link. Their cell counting
costs the square root of the number of directions and no colour dimension factor.
The normalized Gram formula gives the existing Landau complement exactly.
REG-X still owes explicit source constants and both physical projection density
sums on the original source domains before rs60 (9.1) can be claimed.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- A single coarse colour fibre produces the actual zero-extended Dirichlet
column. The corner belongs to the retained coarse coordinates. -/
theorem scalarColumn_single_mulVec_eq_dirichletSolution
    (S : Finset (ι → ZMod n)) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
    Function.extend Subtype.val
      (((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ) *ᵥ
        fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) 0 =
      dirichletSolution S L k Ω U Q a
        (Qᴴ *ᵥ fun b : (ι → ZMod n) × κ ↦ if b.1 = c then v b.2 else 0) := by
  rw [← mulVec_mulVec]
  unfold dirichletSolution
  congr 1
  congr 1
  change (Qᴴ.submatrix Subtype.val Subtype.val *ᵥ
    fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) = _
  rw [submatrix_mulVec_eq_mulVec_extend Subtype.val_injective Subtype.val Qᴴ]
  have hs : Function.extend Subtype.val
      (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) 0 =
      fun b : (ι → ZMod n) × κ ↦ if b.1 = c then v b.2 else 0 := by
    funext b
    by_cases hb : layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S
    · exact (@Subtype.val_injective _ (fun b : (ι → ZMod n) × κ ↦
        layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S)).extend_apply
        (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0)
        (0 : (ι → ZMod n) × κ → ℂ) ⟨b, hb⟩
    · have hbc : b.1 ≠ c := fun h ↦ hb (h ▸ hc)
      rw [Function.extend_apply' _ _ _ (by simpa using hb)]
      simp [hbc]
  rw [hs]

/-- Converting colour-column bounds to normalized Hilbert blocks retains the
complete ambient cell volume even when the Dirichlet support cuts that cell.
This is a norm conversion, not an analytic estimate for a source operator. -/
theorem blockNorm_normalised_column_le_of_norm_extend_single_le
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (A : Matrix {b : (ι → ZMod n) × κ // b.1 ∈ S} (CornerIndex L k Ω S κ) ℂ)
    {y c : ι → ZMod n} (hy : layerCorner L k Ω y = y) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ v : EuclideanSpace ℂ κ, ∀ x, layerCorner L k Ω x = y →
      ‖euclideanField (Function.extend Subtype.val
        (A *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) 0) x‖ ≤ B * ‖v‖) :
    blockNorm
        (fun b : {b : (ι → ZMod n) × κ // b.1 ∈ S} ↦ layerCorner L k Ω b.1.1)
        (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
        (A * diagonal (fun j : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)) y c ≤
      B * Real.sqrt (layerScale L k Ω y ^ Fintype.card ι) /
        Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4)) := by
  classical
  have hcol := l2_blockNorm_le_of_norm_extend_single_le Subtype.val_injective
    Subtype.val_injective (layerCorner L k Ω) A hB hA
  rw [card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested
    hgeom.block hy] at hcol
  have hd := l2_blockNorm_mul_diagonal_le A
    (inv_nonneg.2 (Real.sqrt_nonneg (layerScale L k Ω c ^ (Fintype.card ι + 4))))
    (y := y) (y' := c) (p := fun b ↦ layerCorner L k Ω b.1.1)
    (q := fun j ↦ j.1.1) (s := fun j : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    (fun j hj ↦ by
      rw [hj, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  exact hd.trans ((mul_le_mul_of_nonneg_left hcol (by positivity)).trans_eq (by ring))


/-- Exponential scalar column control gives the forward normalized Hilbert block
bound with the exact square-root fine/coarse volume ratio. This conversion applies
unchanged to a difference of columns. -/
theorem blockNorm_normalised_column_le_of_weight
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (A : Matrix {b : (ι → ZMod n) × κ // b.1 ∈ S} (CornerIndex L k Ω S κ) ℂ)
    {y c : ι → ZMod n} (hy : layerCorner L k Ω y = y) {B τ : ℝ} (hB : 0 ≤ B)
    (hA : ∀ v : EuclideanSpace ℂ κ,
      ‖fun x ↦ (Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω x) c) / layerScale L k Ω x ^ 2) •
          euclideanField (Function.extend Subtype.val
            (A *ᵥ fun j : CornerIndex L k Ω S κ ↦
              if j.1.1 = c then v j.1.2 else 0) 0) x‖ ≤ B * ‖v‖) :
    blockNorm
        (fun b : {b : (ι → ZMod n) × κ // b.1 ∈ S} ↦ layerCorner L k Ω b.1.1)
        (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
        (A * diagonal (fun j : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)) y c ≤
      B * (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
          Real.exp (-(τ * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
  let t := τ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hbound := blockNorm_normalised_column_le_of_norm_extend_single_le hgeom S A hy
    (c := c) (B := B * layerScale L k Ω y ^ 2 * Real.exp (-t)) (by positivity) ?_
  · refine hbound.trans_eq ?_
    rw [sqrt_layerScale_pow_add_four y]
    ring
  · intro v x hx
    have hscale : layerScale L k Ω x = layerScale L k Ω y := by
      rw [← hx, layerScale, layerScale,
        layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
    have hh := (norm_le_pi_norm _ x).trans (hA v)
    rw [norm_smul, Real.norm_eq_abs, hx, hscale,
      abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos hℓ))] at hh
    change Real.exp t / layerScale L k Ω y ^ 2 * _ ≤ B * ‖v‖ at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hℓ)] at hh
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).1
    calc
      _ ≤ B * ‖v‖ * layerScale L k Ω y ^ 2 := by simpa only [mul_comm] using hh
      _ = B * layerScale L k Ω y ^ 2 * ‖v‖ *
          (Real.exp t * Real.exp (-t)) := by rw [he]; ring
      _ = _ := by ring


/-- The normalized ambient gradient column has the exact square-root direction
and cell-volume multiplicities. All ambient links occur, including entering links.
This is a norm conversion; its analytic premise is discharged below. -/
theorem blockNorm_normalised_gradient_column_le_of_weight
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (A : Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)
    {y c : ι → ZMod n} (hy : layerCorner L k Ω y = y) {B τ : ℝ} (hB : 0 ≤ B)
    (hA : ∀ v : EuclideanSpace ℂ κ,
      ‖fun b : (ι → ZMod n) × ι ↦ (Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1) c) / layerScale L k Ω b.1) •
          euclideanField (A *ᵥ fun j : CornerIndex L k Ω S κ ↦
            if j.1.1 = c then v j.1.2 else 0) b‖ ≤ B * ‖v‖) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun j : CornerIndex L k Ω S κ ↦ j.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * A *
          diagonal (fun j : CornerIndex L k Ω S κ ↦
            (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)) y c ≤
      B * Real.sqrt (Fintype.card ι) *
        (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
            Real.exp (-(τ * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c)) := by
  classical
  let t := τ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c
  let T := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
    (layerScale L k Ω b.1.1 : ℂ)) * A
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hcol := l2_blockNorm_le_of_norm_extend_single_le Function.injective_id
    Subtype.val_injective (fun b : (ι → ZMod n) × ι ↦ layerCorner L k Ω b.1)
    T (y := y) (z := c) (B := B * layerScale L k Ω y ^ 2 * Real.exp (-t)) (by positivity) ?_
  · have hcard : (Finset.univ.filter fun b : (ι → ZMod n) × ι ↦
        layerCorner L k Ω b.1 = y).card =
        (Finset.univ.filter fun x ↦ layerCorner L k Ω x = y).card * Fintype.card ι := by
      have heq : (Finset.univ.filter fun b : (ι → ZMod n) × ι ↦
          layerCorner L k Ω b.1 = y) =
          (Finset.univ.filter fun x ↦ layerCorner L k Ω x = y) ×ˢ Finset.univ := by
        ext b
        simp
      rw [heq, Finset.card_product, Finset.card_univ]
    rw [hcard, Nat.cast_mul, card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd
      hgeom.nested hgeom.block hy, Real.sqrt_mul (by positivity)] at hcol
    have hd := l2_blockNorm_mul_diagonal_le T
      (inv_nonneg.2 (Real.sqrt_nonneg (layerScale L k Ω c ^ (Fintype.card ι + 4))))
      (y := y) (y' := c) (p := fun b ↦ layerCorner L k Ω b.1.1)
      (q := fun j ↦ j.1.1) (s := fun j : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
      (fun j hj ↦ by rw [hj, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    refine hd.trans ((mul_le_mul_of_nonneg_left hcol (by positivity)).trans_eq ?_)
    rw [sqrt_layerScale_pow_add_four y]
    ring
  · intro v b hb
    have hscale : layerScale L k Ω b.1 = layerScale L k Ω y := by
      rw [← hb, layerScale, layerScale,
        layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
    have hh := (norm_le_pi_norm _ b).trans (hA v)
    rw [norm_smul, Real.norm_eq_abs, hb, hscale,
      abs_of_pos (div_pos (Real.exp_pos _) hℓ)] at hh
    rw [div_mul_eq_mul_div, div_le_iff₀ hℓ] at hh
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hf : euclideanField (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
        if j.1.1 = c then v j.1.2 else 0) b =
        layerScale L k Ω b.1 • euclideanField (A *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b := by
      dsimp only [T]
      rw [← Matrix.mulVec_mulVec (fun j ↦ if j.1.1 = c then v j.1.2 else 0)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ))) A]
      exact euclideanField_diagonal_mulVec (fun b : (ι → ZMod n) × ι ↦
        layerScale L k Ω b.1) _ b
    simp only [Function.extend_id]
    change ‖euclideanField (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
      if j.1.1 = c then v j.1.2 else 0) b‖ ≤ _
    rw [hf, hscale, norm_smul, Real.norm_of_nonneg hℓ.le]
    apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).1
    calc
      _ ≤ layerScale L k Ω y * (B * ‖v‖ * layerScale L k Ω y) := by
        convert mul_le_mul_of_nonneg_left hh hℓ.le using 1; ring
      _ = B * layerScale L k Ω y ^ 2 * ‖v‖ *
          (Real.exp t * Real.exp (-t)) := by rw [he]; ring
      _ = _ := by ring


/-- Native scale comparison absorbs the exact square-root cell volume ratio.
Corner counting then bounds both weighted absolute block sums. The constants
here are conservative internal witnesses. -/
theorem blockSchurNorm_le_of_sqrt_layerScale_ratio
    {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    {p : m' → ι → ZMod n} {q : n' → ι → ZMod n} {A : Matrix m' n' ℂ}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {ν τ C : ℝ} {r : ℕ} (hν : 0 < ν)
    (hr : 2 * ν + r * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) (hC : 0 ≤ C)
    (hp : ∀ i, layerCorner L k Ω (p i) = p i)
    (hq : ∀ j, layerCorner L k Ω (q j) = q j)
    (hA : ∀ y c, layerCorner L k Ω y = y → layerCorner L k Ω c = c →
      blockNorm p q A y c ≤ C *
        (Real.sqrt (layerScale L k Ω y ^ r) / Real.sqrt (layerScale L k Ω c ^ r)) *
          Real.exp (-(τ * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c))) :
    (blockSchurNorm (expWeight ν (layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω)) p q A : ℝ) ≤
      (C * (L : ℝ) ^ r) * layerSumConst (Fintype.card ι) L ν := by
  have hℓ (c : ι → ZMod n) : 0 < Real.sqrt (layerScale L k Ω c ^ r) :=
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hgeom.one_le c) r)
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (r := τ - r * (Real.log L / (ϱ - 1))) (by linarith only [hr]) hcount
    (by positivity) hp hq fun y c hy hc ↦ ?_
  have hs := sqrt_layerScale_pow_le hgeom hϱ hsep r c y
  rw [layerDist_comm (Nat.cast_nonneg L) c y] at hs
  have hratio : Real.sqrt (layerScale L k Ω y ^ r) /
      Real.sqrt (layerScale L k Ω c ^ r) ≤
      (L : ℝ) ^ r * Real.exp (r * (Real.log L / (ϱ - 1)) * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c) := by
    exact (div_le_iff₀ (hℓ c)).2 (hs.trans_eq (by ring))
  refine (hA y c hy hc).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio hC) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc C, mul_assoc C, mul_assoc ((L : ℝ) ^ r), ← Real.exp_add]
  congr 3
  ring

/-- The physical scalar column in orthonormal coarse coordinates is mesh independent.
The same scalar inverse and the same site mean occur on both sides. -/
theorem physical_scalarColumn_eq_normalised (S : Finset (ι → ZMod n))
    {η : ℝ} (hη : η ≠ 0) :
    ((η : ℂ) ^ 2 • (multiscaleOperatorOn S L k Ω U Q a)⁻¹) *
        (diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ Fintype.card ι) : ℂ)⁻¹) *
          averageOn S L k Ω Q)ᴴ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦
          (((η * layerScale L k Ω i.1.1 : ℝ) : ℂ) ^ 2)⁻¹) =
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) := by
  have hη' : (η : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hη)
  have hd : diagonal (fun i : CornerIndex L k Ω S κ ↦
      (((η * layerScale L k Ω i.1.1 : ℝ) : ℂ) ^ 2)⁻¹) =
      ((η : ℂ) ^ 2)⁻¹ • diagonal (fun i : CornerIndex L k Ω S κ ↦
        ((layerScale L k Ω i.1.1 : ℂ) ^ 2)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Complex.ofReal_mul, mul_pow, smul_eq_mul, mul_comm]
    · simp [hij]
  rw [hd]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hη', one_smul]
  rw [Matrix.mul_assoc, conjTranspose_orthonormal_averageOn_mul_diagonal]
  rw [Matrix.mul_assoc]

/-- The normalized column acts by the actual Dirichlet solution on the extended
coarse source. Equality holds on the whole ambient field, hence on every incoming
boundary difference after applying the existing covariant difference matrix. -/
theorem normalised_scalarColumn_mulVec_eq_dirichletSolution
    (S : Finset (ι → ZMod n)) (v : CornerIndex L k Ω S κ → ℂ) :
    let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
    let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    Function.extend Subtype.val ((G * (averageOn S L k Ω Q)ᴴ * D) *ᵥ v) 0 =
      dirichletSolution S L k Ω U Q a
        (Qᴴ *ᵥ Function.extend Subtype.val (D *ᵥ v) 0) := by
  dsimp only
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  unfold dirichletSolution
  congr 1
  congr 1
  exact submatrix_mulVec_eq_mulVec_extend Subtype.val_injective Subtype.val Qᴴ _

/-- The normalized scalar column has the actual normalized `Q G² Q*` as its Gram.
Hermiticity is proved for the existing Dirichlet operator, with no flat-field restriction. -/
theorem normalised_scalarColumn_conjTranspose_mul_self (S : Finset (ι → ZMod n)) :
    let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
    let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    (G * (averageOn S L k Ω Q)ᴴ * D)ᴴ * (G * (averageOn S L k Ω Q)ᴴ * D) =
      D * cornerGreenSq S L k Ω U Q a * D := by
  dsimp only
  have hG := (isHermitian_multiscaleOperatorOn (U := U) (Q := Q) (a := a)
    (L := L) (k := k) (Ω := Ω) S).inv.eq
  have hD : (diagonal (fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹))ᴴ =
      diagonal (fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by
      rw [Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal])
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hD, hG,
    cornerGreenSq, Matrix.mul_assoc]

/-- Inversion of the normalized scalar Gram is the native scaled corner inverse.
No invertibility assumption is needed for this algebraic identity. -/
theorem normalised_scalarColumn_gram_inv (hL : 0 < L) (S : Finset (ι → ZMod n)) :
    let G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
    let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    ((G * (averageOn S L k Ω Q)ᴴ * D)ᴴ * (G * (averageOn S L k Ω Q)ᴴ * D))⁻¹ =
      diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
        (cornerGreenSq S L k Ω U Q a)⁻¹ *
        diagonal (fun i : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) := by
  dsimp only
  rw [normalised_scalarColumn_conjTranspose_mul_self]
  let w : CornerIndex L k Ω S κ → ℂ := fun i ↦
    (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)
  have hw (i : CornerIndex L k Ω S κ) : w i ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos (layerScale_pos hL _) _)).ne'
  have hinv : (diagonal fun i ↦ (w i)⁻¹)⁻¹ = diagonal w := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hw i))
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv]
  simp only [Matrix.mul_assoc]
  rfl

/-- Normalizing the scalar columns leaves the actual Landau complement unchanged.
This exact identity also permits independent left and right reads, including all
ambient covariant differences. It assumes no invertibility of the Gram. -/
theorem one_sub_multiscaleLandauProjection_eq_normalised_scalarColumn
    (hL : 0 < L) (S : Finset (ι → ZMod n)) :
    let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
    let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    let A := X * D
    1 - multiscaleLandauProjection S L k Ω U Q a = A * (Aᴴ * A)⁻¹ * Aᴴ := by
  dsimp only
  rw [normalised_scalarColumn_gram_inv hL,
    one_sub_multiscaleLandauProjection]
  let d : CornerIndex L k Ω S κ → ℂ := fun i ↦
    (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)
  have hd (i : CornerIndex L k Ω S κ) : d i ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pow_pos (layerScale_pos hL _) _)).ne'
  exact (mul_diagonal_inv_mul_conjTranspose_eq _ _ hd
    (fun i ↦ Complex.conj_ofReal _)).symm


end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- Forward normalized scalar columns and their differences in Hilbert colour-block
norms, and both weighted absolute sums of the columns and their Gram difference.
The covariant-gradient columns retain all ambient links and the exact square-root
direction multiplicity. Counting is available at any admissible separation, so a
common rate can be chosen before volume, depth and support.
The common-gauge inputs are those of the scalar bootstrap. These are internal
witnesses; original-boundary instances and literal rs60 constants remain owed in REG-X. -/
theorem exists_blockNorm_normalised_scalarColumn_le_and_sub
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ C τ ϱ δ₀ : ℝ, 0 ≤ C ∧ 0 < τ ∧ 1 < ϱ ∧ 0 < δ₀ ∧
    (2 * (τ / 4) + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ) ∧
    (2 * Fintype.card ι * Real.log L ≤ (τ / 4) / 2 * (ϱ - 1)) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (δ : ℝ),
      0 ≤ δ → δ ≤ δ₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          δ / layerScale L k Ω p.site ^ 2) →
    ∀ H ε : ℝ, 0 < H → 0 ≤ ε → ε ≤ 1 →
      (∀ x, layerScale L k Ω x ≤ H) →
      (∀ l, ‖(ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / H) →
      (∀ x, ‖divergence (Pi.single · 1)
        (fun l ↦ (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
          Fintype.card ι * ε / H ^ 2) →
      (∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
        ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ ε) →
      let Cw := Real.exp (τ * Fintype.card ι) * C * Real.exp (τ * Fintype.card ι)
      let J := Real.exp (τ * (2 * Fintype.card ι + 2))
      let CE := Fintype.card ι * (3 + J) + 2
      Cw * (CE * ε) ≤ 1 / 2 →
      let Q := cellKernelMatrix L k Ω
        (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
      let Q₀ := cellKernelMatrix L k Ω
        (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      let A := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ
      let A₀ := (multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ * (averageOn S L k Ω Q₀)ᴴ
      let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
      let T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ :=
        (torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val * A
      let T₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ :=
        (torusDiffMatrix 1).submatrix id Subtype.val * A₀
      let AD : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
          T * D
      let AD₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
          T₀ * D
      let pD := fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        layerCorner L k Ω b.1.1
      let p := fun b : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} ↦
        layerCorner L k Ω b.1.1
      let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
      (∀ y c, layerCorner L k Ω y = y → (layerCorner L k Ω c = c ∧ c ∈ S) →
        let r := (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
            Real.exp (-(τ * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c))
        blockNorm p q (A * D) y c ≤ 2 * Cw * r ∧
          blockNorm p q (A * D - A₀ * D) y c ≤
            2 * Cw * ε * (1 + CE * Cw) * r) ∧
      (∀ y c, layerCorner L k Ω y = y → (layerCorner L k Ω c = c ∧ c ∈ S) →
        let r := (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
            Real.exp (-(τ * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c))
        blockNorm pD q AD y c ≤
            2 * Cw * (1 + ε * (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι) * r ∧
          blockNorm pD q (AD - AD₀) y c ≤
            2 * Cw * ε * (1 + CE * Cw + (L : ℝ) ^ 2 * J) *
              Real.sqrt (Fintype.card ι) * r) ∧
      ∀ (ϱ' : ℝ), 1 < ϱ' →
        (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
          ϱ' * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ ν : ℝ, 0 < ν →
        2 * ν + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ' - 1)) ≤ τ →
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ' - 1) →
        let w := expWeight ν (layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω)
        let Kc := (2 * Cw * (L : ℝ) ^ (Fintype.card ι + 4)) *
          layerSumConst (Fintype.card ι) L ν
        let Kd := (2 * Cw * (1 + CE * Cw) * (L : ℝ) ^ (Fintype.card ι + 4)) *
          layerSumConst (Fintype.card ι) L ν
        let Gc := 2 * Cw * (1 + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
        let Gd := 2 * Cw * (1 + CE * Cw + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
        let Kg := Gc * (L : ℝ) ^ (Fintype.card ι + 4) *
          layerSumConst (Fintype.card ι) L ν
        let Kgd := Gd * (L : ℝ) ^ (Fintype.card ι + 4) *
          layerSumConst (Fintype.card ι) L ν
        (blockSchurNorm w p q (A * D) : ℝ) ≤ Kc ∧
          (blockSchurNorm w p q (A * D - A₀ * D) : ℝ) ≤ Kd * ε ∧
          (blockSchurNorm w q q
            ((A * D)ᴴ * (A * D) - (A₀ * D)ᴴ * (A₀ * D)) : ℝ) ≤
              (2 * Kc + Kd) * Kd * ε ∧
          (blockSchurNorm w pD q AD : ℝ) ≤ Kg ∧
          (blockSchurNorm w pD q (AD - AD₀) : ℝ) ≤ Kgd * ε := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨C, τ, ϱ₀, δ₀, hC, hτ, hϱ₀, hδ₀, Hbase⟩ :=
    exists_norm_exp_weight_dirichletSolution_gaugeAverage_le_and_sub
      (ι := ι) (κ := κ) ρ hCρ hρ hL
  let ϱ := max ϱ₀ (2 + 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ)
  have hϱ : 1 < ϱ := hϱ₀.trans_le (le_max_left _ _)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  have hlarge : 32 * (Fintype.card ι + 4 : ℝ) * Real.log L ≤ τ * (ϱ - 1) := by
    have hh : 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ ≤ ϱ - 2 := by
      linarith only [le_max_right ϱ₀
        (2 + 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ)]
    have hh' := (div_le_iff₀ hτ).1 hh
    nlinarith only [hh', hτ]
  have hscaleChoice : 2 * (τ / 4) +
      (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ := by
    have hn : 0 ≤ (Fintype.card ι + 4 : ℝ) * Real.log L := by positivity
    have hs : (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hn]
    linarith only [hs]
  have hcountChoice : 2 * Fintype.card ι * Real.log L ≤ (τ / 4) / 2 * (ϱ - 1) := by
    have hdlog := mul_nonneg (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι) hlog
    nlinarith only [hlarge, hdlog, hlog]
  refine ⟨C, τ, ϱ, δ₀, hC, hτ, hϱ, hδ₀, hscaleChoice, hcountChoice,
    fun N K _ k Ω hgeom hk hsep S hS F hF U δ hδ hδ₁ hpla H ε hH hε hε₁
      hscale hU hdiv hnear hsmall ↦ ?_⟩
  have hϱ₀le : ϱ₀ ≤ ϱ := le_max_left _ _
  have hsep₀ := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱ₀le (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hS₀ := fun x hx y hy ↦ hϱ₀le.trans_lt (hS x hx y hy)
  let Q := cellKernelMatrix L k Ω
    (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
  let Q₀ := cellKernelMatrix L k Ω
    (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
  let A := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ
  let A₀ := (multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ * (averageOn S L k Ω Q₀)ᴴ
  let Cw := Real.exp (τ * Fintype.card ι) * C * Real.exp (τ * Fintype.card ι)
  let J := Real.exp (τ * (2 * Fintype.card ι + 2))
  let CE := Fintype.card ι * (3 + Real.exp (τ * (2 * Fintype.card ι + 2))) + 2
  have hCw : 0 ≤ Cw := by positivity
  have hCE : 0 ≤ CE := by positivity
  let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
    (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
  let T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ :=
    (torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val * A
  let T₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ :=
    (torusDiffMatrix 1).submatrix id Subtype.val * A₀
  let AD : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (layerScale L k Ω b.1.1 : ℂ)) *
      T * D
  let AD₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (layerScale L k Ω b.1.1 : ℂ)) *
      T₀ * D
  let pD := fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    layerCorner L k Ω b.1.1
  let p := fun b : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} ↦
    layerCorner L k Ω b.1.1
  let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
  have hblocks :
    ∀ y c, layerCorner L k Ω y = y → (layerCorner L k Ω c = c ∧ c ∈ S) →
        let r := (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
            Real.exp (-(τ * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c))
        blockNorm p q (A * D) y c ≤ 2 * Cw * r ∧
          blockNorm p q (A * D - A₀ * D) y c ≤
            2 * Cw * ε * (1 + CE * Cw) * r := by
    intro y c hy hc
    have Hcol := (Hbase N K k Ω hgeom hk hsep₀ S hS₀ F hF U δ hδ hδ₁ hpla
      H ε hH hε hε₁ hscale hU hdiv hnear c 0 0 hsmall).2
    constructor
    · have hb := blockNorm_normalised_column_le_of_weight hgeom S A hy
        (c := c) (B := 2 * Cw) (τ := τ) (by positivity) (fun z ↦ ?_)
      · exact hb.trans_eq (by ring)
      · rw [scalarColumn_single_mulVec_eq_dirichletSolution S hc]
        exact (le_max_left _ _).trans (Hcol z).1.1
    · rw [← Matrix.sub_mul]
      have hb := blockNorm_normalised_column_le_of_weight hgeom S (A - A₀) hy
        (c := c) (B := 2 * Cw * ε * (1 + CE * Cw)) (τ := τ) (by positivity) (fun z ↦ ?_)
      · exact hb.trans_eq (by ring)
      · have heq : Function.extend Subtype.val
            ((A - A₀) *ᵥ fun j : CornerIndex L k Ω S κ ↦
              if j.1.1 = c then z j.1.2 else 0) 0 =
            Function.extend Subtype.val
              (A *ᵥ fun j : CornerIndex L k Ω S κ ↦
                if j.1.1 = c then z j.1.2 else 0) 0 -
            Function.extend Subtype.val
              (A₀ *ᵥ fun j : CornerIndex L k Ω S κ ↦
                if j.1.1 = c then z j.1.2 else 0) 0 := by
          let f : CornerIndex L k Ω S κ → ℂ :=
            fun j ↦ if j.1.1 = c then z j.1.2 else 0
          funext b
          by_cases hb : b.1 ∈ S
          · let b' : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} := ⟨b, hb⟩
            change Function.extend Subtype.val ((A - A₀) *ᵥ f) 0 (Subtype.val b') =
              Function.extend Subtype.val (A *ᵥ f) 0 (Subtype.val b') -
                Function.extend Subtype.val (A₀ *ᵥ f) 0 (Subtype.val b')
            simp only [Subtype.val_injective.extend_apply, Matrix.sub_mulVec, Pi.sub_apply]
          · have hn : b ∉ Set.range (Subtype.val : {b : _ // b.1 ∈ S} → _) :=
              fun ⟨i, hi⟩ ↦ hb (hi ▸ i.2)
            simp only [Function.extend_apply' _ _ _ hn, Pi.sub_apply, Pi.zero_apply, sub_self]
        rw [heq, scalarColumn_single_mulVec_eq_dirichletSolution S hc,
          scalarColumn_single_mulVec_eq_dirichletSolution S hc]
        exact (le_max_left _ _).trans (Hcol z).1.2
  have hgradblocks :
      (∀ y c, layerCorner L k Ω y = y → (layerCorner L k Ω c = c ∧ c ∈ S) →
        let r := (Real.sqrt (layerScale L k Ω y ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω c ^ (Fintype.card ι + 4))) *
            Real.exp (-(τ * layerDist
              (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c))
        blockNorm pD q AD y c ≤
            2 * Cw * (1 + ε * (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι) * r ∧
          blockNorm pD q (AD - AD₀) y c ≤
            2 * Cw * ε * (1 + CE * Cw + (L : ℝ) ^ 2 * J) *
              Real.sqrt (Fintype.card ι) * r) := by
    intro y c hy hc
    have Hcol := (Hbase N K k Ω hgeom hk hsep₀ S hS₀ F hF U δ hδ hδ₁ hpla
      H ε hH hε hε₁ hscale hU hdiv hnear c 0 0 hsmall).2
    have heq (V : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ)
          ((ι → ZMod (towerSize L N K)) × κ) ℂ) (z : EuclideanSpace ℂ κ) :
        ((torusDiffMatrix V).submatrix id Subtype.val *
          ((multiscaleOperatorOn S L k Ω V Q' 1)⁻¹ * (averageOn S L k Ω Q')ᴴ)) *ᵥ
            (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then z j.1.2 else 0) =
        torusDiffMatrix V *ᵥ dirichletSolution S L k Ω V Q' 1
          (Q'ᴴ *ᵥ fun b ↦ if b.1 = c then z b.2 else 0) := by
      rw [← Matrix.mulVec_mulVec
        (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then z j.1.2 else 0)
        ((torusDiffMatrix V).submatrix id Subtype.val)
        ((multiscaleOperatorOn S L k Ω V Q' 1)⁻¹ * (averageOn S L k Ω Q')ᴴ)]
      rw [submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
        scalarColumn_single_mulVec_eq_dirichletSolution S hc]
    constructor
    · have hb := blockNorm_normalised_gradient_column_le_of_weight hgeom S T hy
        (c := c) (B := 2 * Cw * (1 + ε * (L : ℝ) ^ 2 * J)) (τ := τ)
        (by positivity) (fun z ↦ ?_)
      · exact hb.trans_eq (by ring)
      · dsimp only [T, A]
        rw [heq]
        exact (Hcol z).2.1
    · have hsub : AD - AD₀ =
          diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω b.1.1 : ℂ)) * (T - T₀) * D := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      have hb := blockNorm_normalised_gradient_column_le_of_weight hgeom S (T - T₀) hy
        (c := c) (B := 2 * Cw * ε * (1 + CE * Cw + (L : ℝ) ^ 2 * J))
        (τ := τ) (by positivity) (fun z ↦ ?_)
      · exact hb.trans_eq (by ring)
      · rw [Matrix.sub_mulVec]
        dsimp only [T, T₀, A, A₀]
        rw [heq, heq]
        exact (Hcol z).2.2
  refine ⟨hblocks, hgradblocks, fun ϱ' hϱ' hsep' ν hν hrate hcount ↦ ?_⟩
  let w := expWeight ν (layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω)
  let Kc := (2 * Cw * (L : ℝ) ^ (Fintype.card ι + 4)) *
    layerSumConst (Fintype.card ι) L ν
  let Kd := (2 * Cw * (1 + CE * Cw) * (L : ℝ) ^ (Fintype.card ι + 4)) *
    layerSumConst (Fintype.card ι) L ν
  let Gc := 2 * Cw * (1 + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
  let Gd := 2 * Cw * (1 + CE * Cw + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
  let Kg := Gc * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  let Kgd := Gd * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν :=
    (layerSumConst_pos _ _ (by omega) hν).le
  have hKd : 0 ≤ Kd := by positivity
  have hp (i) : layerCorner L k Ω (p i) = p i :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _
  have hq (j) : layerCorner L k Ω (q j) = q j := j.2.1
  have hrate' : 2 * ν + ((Fintype.card ι + 4 : ℕ) : ℝ) *
      (Real.log L / (ϱ' - 1)) ≤ τ := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hrate
  have hF : (blockSchurNorm w p q (A * D) : ℝ) ≤ Kc := by
    refine blockSchurNorm_le_of_sqrt_layerScale_ratio hgeom hϱ' hsep' hν hrate' hcount
      (C := 2 * Cw) (r := Fintype.card ι + 4) (by positivity) hp hq fun y c hy hc ↦ ?_
    by_cases hcs : c ∈ S
    · exact ((hblocks y c hy ⟨hc, hcs⟩).1).trans_eq (by ring)
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero (p := p) (q := q) (y := y) (y' := c)
        (fun _ j _ hj ↦ (hcs (hj ▸ j.2.2)).elim)]
      positivity
  have hdiff : (blockSchurNorm w p q (A * D - A₀ * D) : ℝ) ≤ Kd * ε := by
    have hb := blockSchurNorm_le_of_sqrt_layerScale_ratio hgeom hϱ' hsep' hν hrate' hcount
      (A := A * D - A₀ * D) (r := Fintype.card ι + 4)
      (C := 2 * Cw * ε * (1 + CE * Cw)) (by positivity) hp hq ?_
    · exact hb.trans_eq (by ring)
    · intro y c hy hc
      by_cases hcs : c ∈ S
      · exact ((hblocks y c hy ⟨hc, hcs⟩).2).trans_eq (by ring)
      · rw [l2_blockNorm_eq_zero_of_apply_eq_zero (p := p) (q := q) (y := y) (y' := c)
          (fun _ j _ hj ↦ (hcs (hj ▸ j.2.2)).elim)]
        positivity
  have hflat : (blockSchurNorm w p q (A₀ * D) : ℝ) ≤ Kc + Kd := by
    have hh := l2_blockSchurNorm_sub_le (w := w) p q (A * D) (A * D - A₀ * D)
    rw [show A * D - (A * D - A₀ * D) = A₀ * D by abel] at hh
    have hh' : (blockSchurNorm w p q (A₀ * D) : ℝ) ≤
        (blockSchurNorm w p q (A * D) : ℝ) +
          (blockSchurNorm w p q (A * D - A₀ * D) : ℝ) := by exact_mod_cast hh
    calc
      _ ≤ (blockSchurNorm w p q (A * D) : ℝ) +
          (blockSchurNorm w p q (A * D - A₀ * D) : ℝ) := hh'
      _ ≤ Kc + Kd * ε := add_le_add hF hdiff
      _ ≤ Kc + Kd := add_le_add le_rfl (mul_le_of_le_one_right hKd hε₁)
  have htri : ∀ x y z, w x z ≤ w x y * w y z :=
    expWeight_le_mul hν.le (layerDist_triangle torus_connected (Nat.cast_nonneg L))
  have hsymm : ∀ x y, w x y = w y x := fun x y ↦ by
    apply NNReal.eq
    change Real.exp (ν * layerDist _ (L : ℝ) k Ω x y) =
      Real.exp (ν * layerDist _ (L : ℝ) k Ω y x)
    rw [layerDist_comm (Nat.cast_nonneg L) x y]
  have hg : (blockSchurNorm w q q
      ((A * D)ᴴ * (A * D) - (A₀ * D)ᴴ * (A₀ * D)) : ℝ) ≤
      ((blockSchurNorm w p q (A * D) : ℝ) +
        (blockSchurNorm w p q (A₀ * D) : ℝ)) *
          (blockSchurNorm w p q (A * D - A₀ * D) : ℝ) := by
    exact_mod_cast l2_blockSchurNorm_conjTranspose_mul_sub_le htri hsymm p q (A * D) (A₀ * D)
  have hpD (i) : layerCorner L k Ω (pD i) = pD i :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _
  have hAD : (blockSchurNorm w pD q AD : ℝ) ≤ Kg := by
    have hb := blockSchurNorm_le_of_sqrt_layerScale_ratio hgeom hϱ' hsep' hν hrate' hcount
      (A := AD) (C := Gc) (r := Fintype.card ι + 4) (by positivity) hpD hq ?_
    · exact hb
    · intro y c hy hc
      by_cases hcs : c ∈ S
      · have hgb := (hgradblocks y c hy ⟨hc, hcs⟩).1
        have hcoef : 2 * Cw * (1 + ε * (L : ℝ) ^ 2 * J) *
            Real.sqrt (Fintype.card ι) ≤ Gc := by
          dsimp only [Gc]
          gcongr
          exact mul_le_of_le_one_left (sq_nonneg (L : ℝ)) hε₁
        have hh := hgb.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
        exact hh.trans_eq (by ring)
      · rw [l2_blockNorm_eq_zero_of_apply_eq_zero (p := pD) (q := q) (y := y) (y' := c)
          (fun _ j _ hj ↦ (hcs (hj ▸ j.2.2)).elim)]
        positivity
  have hADdiff : (blockSchurNorm w pD q (AD - AD₀) : ℝ) ≤ Kgd * ε := by
    have hb := blockSchurNorm_le_of_sqrt_layerScale_ratio hgeom hϱ' hsep' hν hrate' hcount
      (A := AD - AD₀) (C := Gd * ε) (r := Fintype.card ι + 4)
      (by positivity) hpD hq ?_
    · exact hb.trans_eq (by dsimp only [Kgd]; ring)
    · intro y c hy hc
      by_cases hcs : c ∈ S
      · have hh := (hgradblocks y c hy ⟨hc, hcs⟩).2
        exact hh.trans_eq (by dsimp only [Gd]; ring)
      · rw [l2_blockNorm_eq_zero_of_apply_eq_zero (p := pD) (q := q) (y := y) (y' := c)
          (fun _ j _ hj ↦ (hcs (hj ▸ j.2.2)).elim)]
        positivity
  refine ⟨hF, hdiff, hg.trans ?_, hAD, hADdiff⟩
  calc
    _ ≤ (Kc + (Kc + Kd)) * (Kd * ε) :=
      mul_le_mul (add_le_add hF hflat) hdiff (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform flat normalized-Gram invertibility and inverse bound in the Hilbert block
Schur norm, retaining both absolute sums. Cell coercivity and every flat plaquette
condition are discharged. These are internal witnesses, not the explicit constants
of rs60 (4.3)--(4.4); the source common-boundary and physical assembly remain owed. -/
theorem exists_blockSchurNorm_inv_normalised_scalarGram_one_le (hL : 2 ≤ L) :
    ∃ C τ ϱ : ℝ, 0 ≤ C ∧ 0 < τ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω (fun _ _ ↦
        (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
      let F := (multiscaleOperatorOn S L k Ω 1 Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ * D
      IsUnit (Fᴴ * F).det ∧
        (blockSchurNorm (expWeight τ (layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω))
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (Fᴴ * F)⁻¹ : ℝ) ≤ C := by
  classical
  have : NeZero L := ⟨by omega⟩
  cases isEmpty_or_nonempty κ with
  | inl hκ =>
    refine ⟨0, 1, 2, le_rfl, zero_lt_one, by norm_num,
      fun n _ k Ω _ _ S _ ↦ ?_⟩
    dsimp only
    constructor
    · rw [Matrix.det_isEmpty]
      exact isUnit_one
    · apply l2_blockSchurNorm_le_of_sum_mul_le le_rfl
      all_goals
        intro y
        apply le_of_eq
        trans ∑ _ : ι → ZMod n, (0 : ℝ)
        · apply Finset.sum_congr rfl
          intro y' _
          rw [l2_blockNorm_eq_zero_of_apply_eq_zero (fun i ↦ isEmptyElim i), mul_zero]
        · simp
  | inr hκ =>
    have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
        min (2 / (Fintype.card ι : ℝ)) 1 := by
      rw [zero_pow two_ne_zero, mul_zero]
      exact lt_min (div_pos (by norm_num) hd) zero_lt_one
    obtain ⟨B, δ, ϱ₀, hB, hδ, hϱ₀, H⟩ :=
      exists_blockNorm_scaled_inv_cornerGreenSq_le ι κ (by omega : 1 ≤ L)
        one_pos le_rfl hsmall
    let τ := δ / 2
    let ϱ := max ϱ₀ (2 + 4 * Fintype.card ι * Real.log L / τ)
    have hτ : 0 < τ := half_pos hδ
    have hϱ : 1 < ϱ := hϱ₀.trans_le (le_max_left _ _)
    have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    have hcount : 2 * Fintype.card ι * Real.log L ≤ τ / 2 * (ϱ - 1) := by
      have hh := mul_le_mul_of_nonneg_left (le_max_right ϱ₀
        (2 + 4 * Fintype.card ι * Real.log L / τ)) hτ.le
      have heq : τ * (2 + 4 * Fintype.card ι * Real.log L / τ) =
          2 * τ + 4 * Fintype.card ι * Real.log L := by field_simp
      rw [heq] at hh
      linarith only [hh, hτ]
    refine ⟨B * layerSumConst (Fintype.card ι) L τ, τ, ϱ,
      mul_nonneg hB (layerSumConst_nonneg _ _ _), hτ, hϱ,
      fun n _ k Ω hgeom hsep S hS ↦ ?_⟩
    let o : List ι := (Finset.univ : Finset ι).toList
    have ho : o.Nodup := Finset.nodup_toList _
    have ho' : ∀ μ, μ ∈ o := fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
    have hpla : ∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c (L ^ layer k Ω c) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) p : unitary _) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
              0 / layerScale L k Ω c ^ 2 := by
      intro c hc p hp
      simp [plaquetteHolonomy, squareHolonomy]
    have hsep₀ := fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right (le_max_left ϱ₀ _)
        (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk x hx y hy)
    have hbound := H n k Ω 1 o hgeom ho ho' hpla hsep₀ S hS
    have hQ := isCellAverage_layerCellSumMatrix (κ := κ) hgeom ho ho' le_rfl hpla
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_le_one
    have hK := isUnit_cornerGreenSq_layerCellSumMatrix S
      (isUnit_multiscaleOperatorOn hgeom zero_le_one (cellBound_half_pos hsmall) hQ S)
    have hQeq : cellKernelMatrix L k Ω (fun _ _ ↦
        (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
        layerCellSumMatrix o L k Ω 1 := by
      rw [← cellKernelMatrix_layerTransport]
      simp only [layerTransport_one, Submonoid.coe_one]
    rw [← hQeq] at hK hbound
    let w : CornerIndex L k Ω S κ → ℂ := fun i ↦
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹
    have hdu : IsUnit (diagonal w).det := by
      rw [det_diagonal, isUnit_iff_ne_zero]
      apply Finset.prod_ne_zero_iff.2
      intro i _
      exact inv_ne_zero (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (pow_pos (layerScale_pos hgeom.one_le _) _)).ne')
    dsimp only
    constructor
    · rw [normalised_scalarColumn_conjTranspose_mul_self, det_mul, det_mul]
      exact (hdu.mul ((isUnit_iff_isUnit_det _).1 hK)).mul hdu
    · rw [normalised_scalarColumn_gram_inv hgeom.one_le]
      exact blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hτ
        (by dsimp only [τ]; linarith) hcount hB
        (fun i ↦ i.2.1) (fun i ↦ i.2.1) fun c c' _ _ ↦ hbound c c'

/-- Uniform inverse stability for the actual normalized scalar Gram. The flat
baseline, common rate, separation and perturbation threshold are chosen before
the volume. Complete-cell support follows from the existing outer separation.
Both weighted absolute Hilbert block sums are retained throughout. The common-gauge
inputs are analytic inputs, not a source-domain construction; the constants are
internal witnesses, not rs60's printed constants. The forward estimates remain
available at this same rate, together with both actual covariant-gradient bounds. -/
theorem exists_blockSchurNorm_normalised_scalarGram_inv_le_and_sub
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ C ν ϱ δ₀ ε₀ : ℝ, 0 ≤ C ∧ 0 < ν ∧ 1 < ϱ ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (δ : ℝ),
      0 ≤ δ → δ ≤ δ₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          δ / layerScale L k Ω p.site ^ 2) →
    ∀ H ε : ℝ, 0 < H → 0 ≤ ε → ε ≤ ε₀ →
      (∀ x, layerScale L k Ω x ≤ H) →
      (∀ l, ‖(ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / H) →
      (∀ x, ‖divergence (Pi.single · 1)
        (fun l ↦ (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
          Fintype.card ι * ε / H ^ 2) →
      (∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
        ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ ε) →
      let Q := cellKernelMatrix L k Ω
        (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
      let Q₀ := cellKernelMatrix L k Ω
        (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
      let A := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ *
        (averageOn S L k Ω Q)ᴴ * D
      let A₀ := (multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ *
        (averageOn S L k Ω Q₀)ᴴ * D
      let T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ :=
        (torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val *
          ((multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ)
      let T₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ :=
        (torusDiffMatrix 1).submatrix id Subtype.val *
          ((multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ * (averageOn S L k Ω Q₀)ᴴ)
      let AD : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
          T * D
      let AD₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (layerScale L k Ω b.1.1 : ℂ)) *
          T₀ * D
      let pD := fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        layerCorner L k Ω b.1.1
      let p := fun b : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} ↦
        layerCorner L k Ω b.1.1
      let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
      let w := expWeight ν (layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω)
      (blockSchurNorm w p q A : ℝ) ≤ C ∧
        (blockSchurNorm w p q (A - A₀) : ℝ) ≤ C * ε ∧
        (blockSchurNorm w q q (Aᴴ * A - A₀ᴴ * A₀) : ℝ) ≤ C * ε ∧
        IsUnit (Aᴴ * A).det ∧
        (blockSchurNorm w q q (Aᴴ * A)⁻¹ : ℝ) ≤ C ∧
        (blockSchurNorm w q q ((Aᴴ * A)⁻¹ - (A₀ᴴ * A₀)⁻¹) : ℝ) ≤ C * ε ∧
        (blockSchurNorm w pD q AD : ℝ) ≤ C ∧
        (blockSchurNorm w pD q (AD - AD₀) : ℝ) ≤ C * ε := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨C₀, τ, ϱ₀, δ₀, hC₀, hτ, hϱ₀, hδ₀, _, _, Hcol⟩ :=
    exists_blockNorm_normalised_scalarColumn_le_and_sub (ι := ι) (κ := κ) ρ hCρ hρ hL
  obtain ⟨B₀, σ, ϱ₁, hB₀, hσ, _, Hflat⟩ :=
    exists_blockSchurNorm_inv_normalised_scalarGram_one_le (ι := ι) (κ := κ) hL
  let ν := min (τ / 4) σ
  have hν : 0 < ν := lt_min (by positivity) hσ
  let ϱ := max (max ϱ₀ ϱ₁) (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)
  have hϱ₀le : ϱ₀ ≤ ϱ := (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁le : ϱ₁ ≤ ϱ := (le_max_right _ _).trans (le_max_left _ _)
  have hϱ : 1 < ϱ := hϱ₀.trans_le hϱ₀le
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlarge : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L ≤ ν * (ϱ - 1) := by
    have hh : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν ≤ ϱ - 2 := by
      linarith only [le_max_right (max ϱ₀ ϱ₁)
        (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)]
    have hh' := (div_le_iff₀ hν).1 hh
    nlinarith only [hh', hν]
  have hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) *
      (Real.log L / (ϱ - 1)) ≤ τ := by
    have hn : 0 ≤ (Fintype.card ι + 4 : ℝ) * Real.log L := by positivity
    have hs : (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ ν := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hn]
    have hντ : ν ≤ τ / 4 := min_le_left _ _
    linarith only [hs, hντ, hτ]
  have hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    have hdlog := mul_nonneg (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι) hlog
    nlinarith only [hlarge, hdlog, hlog]
  let Cw := Real.exp (τ * Fintype.card ι) * C₀ * Real.exp (τ * Fintype.card ι)
  let J := Real.exp (τ * (2 * Fintype.card ι + 2))
  let CE := Fintype.card ι * (3 + Real.exp (τ * (2 * Fintype.card ι + 2))) + 2
  let Kc := 2 * Cw * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  let Kd := 2 * Cw * (1 + CE * Cw) * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  let Gc := 2 * Cw * (1 + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
  let Gd := 2 * Cw * (1 + CE * Cw + (L : ℝ) ^ 2 * J) * Real.sqrt (Fintype.card ι)
  let Kg := Gc * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  let Kgd := Gd * (L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν
  let E := (2 * Kc + Kd) * Kd
  have hCw : 0 ≤ Cw := by positivity
  have hCE : 0 ≤ CE := by positivity
  have hsum : 0 ≤ layerSumConst (Fintype.card ι) L ν := layerSumConst_nonneg _ _ _
  have hKc : 0 ≤ Kc := by positivity
  have hKd : 0 ≤ Kd := by positivity
  have hE : 0 ≤ E := by positivity
  have hKg : 0 ≤ Kg := by positivity
  have hKgd : 0 ≤ Kgd := by positivity
  let ε₀ := min 1 (min (1 / (2 * (Cw * CE + 1))) (1 / (2 * (E * B₀ + 1))))
  have hε₀ : 0 < ε₀ := by positivity
  let C := Kc + Kd + E + 2 * B₀ + 2 * B₀ ^ 2 * E + Kg + Kgd
  have hC : 0 ≤ C := by positivity
  have htail : 0 ≤ 2 * B₀ ^ 2 * E := mul_nonneg (by positivity) hE
  have hKcC : Kc ≤ C := by
    dsimp only [C]
    linarith only [hKd, hE, hB₀, htail, hKg, hKgd]
  have hKdC : Kd ≤ C := by
    dsimp only [C]
    linarith only [hKc, hE, hB₀, htail, hKg, hKgd]
  have hEC : E ≤ C := by
    dsimp only [C]
    linarith only [hKc, hKd, hB₀, htail, hKg, hKgd]
  have hBC : 2 * B₀ ≤ C := by
    dsimp only [C]
    linarith only [hKc, hKd, hE, htail, hKg, hKgd]
  have hEdC : 2 * B₀ ^ 2 * E ≤ C := by
    dsimp only [C]
    linarith only [hKc, hKd, hE, hB₀, hKg, hKgd]
  have hKgC : Kg ≤ C := by
    dsimp only [C]
    linarith only [hKc, hKd, hE, hB₀, htail, hKgd]
  have hKgdC : Kgd ≤ C := by
    dsimp only [C]
    linarith only [hKc, hKd, hE, hB₀, htail, hKg]
  refine ⟨C, ν, ϱ, δ₀, ε₀, hC, hν, hϱ, hδ₀, hε₀,
    fun N K _ k Ω hgeom hk hsep S hS F hF U δ hδ hδ₁ hpla H ε hH hε hε₁
      hscale hU hdiv hnear ↦ ?_⟩
  have hεone : ε ≤ 1 := hε₁.trans (min_le_left _ _)
  have hsmall : Cw * (CE * ε) ≤ 1 / 2 := by
    have he : ε ≤ 1 / (2 * (Cw * CE + 1)) :=
      hε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
    have he' := (le_div_iff₀ (by positivity : 0 < 2 * (Cw * CE + 1))).1 he
    nlinarith only [he', hε]
  have hsmallGram : E * ε * B₀ ≤ 1 / 2 := by
    have he : ε ≤ 1 / (2 * (E * B₀ + 1)) :=
      hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have he' := (le_div_iff₀ (by positivity : 0 < 2 * (E * B₀ + 1))).1 he
    nlinarith only [he', hε]
  have hsep₀ := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱ₀le (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hsep₁ := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱ₁le (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hS₀ := fun x hx y hy ↦ hϱ₀le.trans_lt (hS x hx y hy)
  have hsubset : Ω 1 ⊆ S := by
    intro x hx
    by_contra hxs
    have hh := hS x hxs x hx
    rw [SimpleGraph.dist_self, Nat.cast_zero] at hh
    exact (lt_trans zero_lt_one hϱ).not_gt hh
  have hcomplete (x) (hx : layerCorner L k Ω x ∈ S) : x ∈ S := by
    by_cases hzero : layer k Ω x = 0
    · have hc : layerCorner L k Ω x = x := by
        ext μ
        simp [layerCorner, blockCorner, hzero]
      exact hc ▸ hx
    · exact hsubset (mem_of_le_layer hgeom.nested le_rfl (by omega))
  have hflat := Hflat (towerSize L N K) k Ω hgeom hsep₁ S hcomplete
  have hcolumns := Hcol N K k Ω hgeom hk hsep₀ S hS₀ F hF U δ hδ hδ₁ hpla
    H ε hH hε hεone hscale hU hdiv hnear hsmall
  let Q := cellKernelMatrix L k Ω
    (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
  let Q₀ := cellKernelMatrix L k Ω
    (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
  let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
    (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
  let A := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ *
    (averageOn S L k Ω Q)ᴴ * D
  let A₀ := (multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ *
    (averageOn S L k Ω Q₀)ᴴ * D
  let T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ :=
    (torusDiffMatrix (ρ ∘ U)).submatrix id Subtype.val *
          ((multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ)
  let T₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ :=
    (torusDiffMatrix 1).submatrix id Subtype.val *
          ((multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ * (averageOn S L k Ω Q₀)ᴴ)
  let AD : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (layerScale L k Ω b.1.1 : ℂ)) *
      T * D
  let AD₀ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (CornerIndex L k Ω S κ) ℂ := diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    (layerScale L k Ω b.1.1 : ℂ)) *
      T₀ * D
  let pD := fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
    layerCorner L k Ω b.1.1
  let p := fun b : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} ↦
    layerCorner L k Ω b.1.1
  let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
  let dist := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
  let w := expWeight ν dist
  have hforward := hcolumns.2.2 ϱ hϱ hsep ν hν hrate hcount
  have hA := hforward.1
  have hdiff := hforward.2.1
  have hgram := hforward.2.2.1
  have hAD := hforward.2.2.2.1
  have hADdiff := hforward.2.2.2.2
  have htri : ∀ x y z, w x z ≤ w x y * w y z :=
    expWeight_le_mul hν.le (layerDist_triangle torus_connected (Nat.cast_nonneg L))
  have hsymm : ∀ x y, w x y = w y x := fun x y ↦ by
    apply NNReal.eq
    change Real.exp (ν * dist x y) = Real.exp (ν * dist y x)
    dsimp only [dist]
    rw [layerDist_comm (Nat.cast_nonneg L) x y]
  have hw1 : ∀ x y, 1 ≤ w x y :=
    fun x y ↦ one_le_expWeight hν.le (layerDist_nonneg (Nat.cast_nonneg L) x y)
  have hwd : ∀ x, w x x ≤ 1 := by
    intro x
    apply NNReal.coe_le_coe.1
    change Real.exp (ν * dist x x) ≤ 1
    dsimp only [dist]
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero]
  have hbase : (blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ : ℝ) ≤ B₀ := by
    have hwle : ∀ x y, w x y ≤ expWeight σ dist x y := by
      intro x y
      apply NNReal.coe_le_coe.1
      change Real.exp (ν * dist x y) ≤ Real.exp (σ * dist x y)
      exact Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (layerDist_nonneg (Nat.cast_nonneg L) x y))
    have hm : blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ ≤
        blockSchurNorm (expWeight σ dist) q q (A₀ᴴ * A₀)⁻¹ :=
      max_le_max (weightedRowNorm_mono hwle (fun _ _ ↦ le_rfl))
        (weightedColNorm_mono hwle (fun _ _ ↦ le_rfl))
    exact (NNReal.coe_le_coe.2 hm).trans hflat.2
  have hpert : blockSchurNorm w q q (Aᴴ * A - A₀ᴴ * A₀) *
      blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ ≤ 1 / 2 := by
    apply NNReal.coe_le_coe.1
    exact (mul_le_mul hgram hbase (by positivity) (mul_nonneg hE hε)).trans hsmallGram
  have heq : A₀ᴴ * A₀ + (Aᴴ * A - A₀ᴴ * A₀) = Aᴴ * A := by abel
  have hinv := isUnit_det_add_and_l2_blockSchurNorm_inv_add_le
    hw1 hwd htri hflat.1 hpert
  rw [heq] at hinv
  have hdinv := l2_blockSchurNorm_inv_add_sub_inv_le hw1 hwd htri hflat.1 hpert
  rw [heq] at hdinv
  have hi : (blockSchurNorm w q q (Aᴴ * A)⁻¹ : ℝ) ≤ 2 * B₀ :=
    (NNReal.coe_le_coe.2 hinv.2).trans (mul_le_mul_of_nonneg_left hbase (by norm_num))
  have hdi : (blockSchurNorm w q q ((Aᴴ * A)⁻¹ - (A₀ᴴ * A₀)⁻¹) : ℝ) ≤
      2 * B₀ ^ 2 * E * ε := by
    have hsq : (blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ : ℝ) ^ 2 ≤ B₀ ^ 2 :=
      pow_le_pow_left₀ (NNReal.coe_nonneg _) hbase 2
    have hh : 2 * (blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ : ℝ) ^ 2 *
        (blockSchurNorm w q q (Aᴴ * A - A₀ᴴ * A₀) : ℝ) ≤
        2 * B₀ ^ 2 * (E * ε) := mul_le_mul
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)) hgram
      (NNReal.coe_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg B₀))
    exact (NNReal.coe_le_coe.2 hdinv).trans (hh.trans_eq (by ring))
  exact ⟨hA.trans hKcC, hdiff.trans (mul_le_mul_of_nonneg_right hKdC hε),
    hgram.trans (mul_le_mul_of_nonneg_right hEC hε), hinv.1, hi.trans hBC,
    hdi.trans (mul_le_mul_of_nonneg_right hEdC hε), hAD.trans hKgC,
    hADdiff.trans (mul_le_mul_of_nonneg_right hKgdC hε)⟩

end LatticeGauge.Multiscale
