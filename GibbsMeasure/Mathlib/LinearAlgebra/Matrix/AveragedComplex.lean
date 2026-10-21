/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# The Landau gauge of an averaged complex

A real *averaged complex* (`Matrix.IsAveragedComplex D G Q Q'`) is a pair of composable matrices
`G : ℝ^σ → ℝ^β` (a gradient) and `D : ℝ^β → ℝ^π` (a curl) with `D G = 0`, together with an average
`Q : ℝ^β → ℝ^κ` of the fields and an average `Q' : ℝ^σ → ℝ^ζ` of the potentials, such that `Q`
kills the gradients of `ker Q'`, a closed field in `ker Q` is the gradient of a potential in
`ker Q'`, a potential in `ker Q'` with zero gradient vanishes, and `Q` has independent rows.

The *Landau gauge* asks the divergence `Gᵀ x` to be orthogonal to `Gᵀ G (ker Q')`, i.e. its
orthogonal projection onto `Δ (ker Q')`, `Δ = Gᵀ G`, to vanish. With a basis matrix `E` of
`ker Q'` (`Matrix.kerBasis`) this is `F x = 0` for `F = (Gᵀ G E)ᵀ Gᵀ`
(`Matrix.landauGaugeMatrix`, `Matrix.landauGaugeMatrix_mulVec_eq_zero_iff`). Every value of `F` is
attained by a gauge direction `G E c`, and `ker D ∩ ker F ∩ ker Q = 0`; so the gauge-fixed form
`Dᵀ D + Fᵀ F + Qᵀ Q` is positive definite and the gauge-fixed minimiser of
`GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer` applies.

## Main definitions

* `Matrix.kerBasis Q'`: the matrix whose columns are `Module.finBasis` of `ker Q'`.
* `Matrix.landauGaugeMatrix G Q'`: the gauge-fixing map `F`.
* `Matrix.IsAveragedComplex D G Q Q'`: the five conditions above.
* `Matrix.landauMinimizer D G Q Q'`: `H = M⁻¹ Qᵀ (Q M⁻¹ Qᵀ)⁻¹`, `M = Dᵀ D + Fᵀ F + Qᵀ Q`.

## Main statements

For an averaged complex:

* `Q H = 1`, and `H b` is in the Landau gauge (`IsAveragedComplex.mul_landauMinimizer`,
  `IsAveragedComplex.landau`);
* the Euler equation `Dᵀ D (H b) ∈ ran Qᵀ` (`IsAveragedComplex.exists_transpose_mulVec_eq`) and
  Pythagoras `‖D (H b + y)‖² = ‖D H b‖² + ‖D y‖²` on `ker Q`;
* `‖D H b‖²` is the least value of `‖D x‖²` on `{Q x = b}` (`IsAveragedComplex.isLeast`), and
  the minimisers are exactly `H b + G χ`, `χ ∈ ker Q'` (`IsAveragedComplex.minimizers_eq`);
* `H b` is the unique minimiser in the Landau gauge (`IsAveragedComplex.eq_landauMinimizer_iff`),
  and the unique solution of the Euler system `Q x = b`, `D x ⊥ D (ker Q)`, Landau gauge
  (`IsAveragedComplex.eq_landauMinimizer_iff_forall`); with `ran Aᵀ = (ker A)ᗮ`
  (`Matrix.exists_transpose_mulVec_eq_iff`), if `Q'` also has independent rows this is
  `Q x = b`, `Dᵀ D x ∈ ran Qᵀ`, `Gᵀ G Gᵀ x ∈ ran Q'ᵀ`
  (`IsAveragedComplex.eq_landauMinimizer_iff_euler`).
-/

@[expose] public section

open Function

namespace Matrix


variable {σ β π κ ζ : Type*} [Fintype σ]

section KerBasis

variable (Q' : Matrix ζ σ ℝ)

/-- **A basis matrix of `ker Q'`**: its columns are the vectors of `Module.finBasis`. -/
noncomputable def kerBasis : Matrix σ (Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin))) ℝ :=
  Matrix.of fun s i ↦ (Module.finBasis ℝ (LinearMap.ker Q'.mulVecLin) i : σ → ℝ) s

theorem kerBasis_mulVec (c : Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin)) → ℝ) :
    kerBasis Q' *ᵥ c =
      ((Module.finBasis ℝ (LinearMap.ker Q'.mulVecLin)).equivFun.symm c : σ → ℝ) := by
  ext s
  simp [kerBasis, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]

theorem mulVec_kerBasis_mulVec (c : Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin)) → ℝ) :
    Q' *ᵥ (kerBasis Q' *ᵥ c) = 0 := by
  rw [kerBasis_mulVec]
  exact (Module.finBasis ℝ (LinearMap.ker Q'.mulVecLin)).equivFun.symm c |>.2

theorem exists_kerBasis_mulVec_eq {χ : σ → ℝ} (h : Q' *ᵥ χ = 0) :
    ∃ c, kerBasis Q' *ᵥ c = χ :=
  ⟨(Module.finBasis ℝ (LinearMap.ker Q'.mulVecLin)).equivFun ⟨χ, h⟩, by
    rw [kerBasis_mulVec, LinearEquiv.symm_apply_apply]⟩

theorem injective_kerBasis_mulVec : Injective (kerBasis Q').mulVec := fun c c' h ↦ by
  rw [kerBasis_mulVec, kerBasis_mulVec] at h
  exact (Module.finBasis ℝ _).equivFun.symm.injective (Subtype.val_injective h)

end KerBasis

/-- **`ran Qᵀ = (ker Q)ᗮ`** for a real matrix `Q` with independent rows. -/
theorem exists_transpose_mulVec_eq_iff {m n : Type*} [Fintype m] [Fintype n] {Q : Matrix m n ℝ}
    (hQ : Injective Q.vecMul) {v : n → ℝ} :
    (∃ c, Qᵀ *ᵥ c = v) ↔ ∀ y, Q *ᵥ y = 0 → v ⬝ᵥ y = 0 := by
  classical
  constructor
  · rintro ⟨c, rfl⟩ y hy
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hy, zero_dotProduct]
  · intro hv
    have hS : (Q * Qᵀ).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self Q hQ
    set c := (Q * Qᵀ)⁻¹ *ᵥ (Q *ᵥ v)
    set w := v - Qᵀ *ᵥ c
    have hw : Q *ᵥ w = 0 := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hS.det_pos.ne'.isUnit,
        one_mulVec, sub_self]
    have hcw : (Qᵀ *ᵥ c) ⬝ᵥ w = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hw, zero_dotProduct]
    have hww : w ⬝ᵥ w = 0 := by
      rw [show w ⬝ᵥ w = v ⬝ᵥ w - (Qᵀ *ᵥ c) ⬝ᵥ w from sub_dotProduct _ _ _, hv w hw, hcw,
        sub_zero]
    exact ⟨c, (sub_eq_zero.1 (dotProduct_self_eq_zero.1 hww)).symm⟩

section LandauGauge

/-! ### The Landau gauge of an averaged complex -/

variable [Fintype β] {D : Matrix π β ℝ} {G : Matrix β σ ℝ} {Q : Matrix κ β ℝ}
  {Q' : Matrix ζ σ ℝ}

variable (G Q') in
/-- **The Landau gauge-fixing map** `Kᵀ Gᵀ`, `K = Gᵀ G E` for the basis matrix `E` of `ker Q'`.
It vanishes exactly on the fields whose divergence `Gᵀ x` is orthogonal to `Gᵀ G (ker Q')`
(`Matrix.landauGaugeMatrix_mulVec_eq_zero_iff`). -/
noncomputable def landauGaugeMatrix :
    Matrix (Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin))) β ℝ :=
  (Gᵀ * G * kerBasis Q')ᵀ * Gᵀ

theorem dotProduct_landauGaugeMatrix_mulVec (x : β → ℝ)
    (c : Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin)) → ℝ) :
    c ⬝ᵥ landauGaugeMatrix G Q' *ᵥ x =
      (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ (kerBasis Q' *ᵥ c))) := by
  rw [landauGaugeMatrix, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm,
    mulVec_mulVec, mulVec_mulVec]

/-- `F x = 0` iff the divergence `Gᵀ x` is orthogonal to `Gᵀ G χ` for every `χ ∈ ker Q'`. -/
theorem landauGaugeMatrix_mulVec_eq_zero_iff {x : β → ℝ} :
    landauGaugeMatrix G Q' *ᵥ x = 0 ↔
      ∀ χ, Q' *ᵥ χ = 0 → (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0 := by
  constructor
  · intro h χ hχ
    obtain ⟨c, rfl⟩ := exists_kerBasis_mulVec_eq Q' hχ
    rw [← dotProduct_landauGaugeMatrix_mulVec, h, dotProduct_zero]
  · intro h
    have := dotProduct_landauGaugeMatrix_mulVec (G := G) x (landauGaugeMatrix G Q' *ᵥ x)
    rw [h _ (mulVec_kerBasis_mulVec _ _)] at this
    exact dotProduct_self_eq_zero.1 this

theorem landauGaugeMatrix_mulVec_mulVec_kerBasis_mulVec
    (c : Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin)) → ℝ) :
    landauGaugeMatrix G Q' *ᵥ (G *ᵥ (kerBasis Q' *ᵥ c)) =
      (Gᵀ * G * kerBasis Q')ᵀ *ᵥ ((Gᵀ * G * kerBasis Q') *ᵥ c) := by
  simp only [landauGaugeMatrix, mulVec_mulVec, Matrix.mul_assoc]

/-- If a potential in `ker Q'` with zero gradient vanishes, `K = Gᵀ G E` is injective. -/
theorem injective_mulVec_transpose_mul_mul_kerBasis
    (hG : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0) :
    Injective (Gᵀ * G * kerBasis Q').mulVec := fun c c' h ↦ by
  set v := kerBasis Q' *ᵥ (c - c')
  have hK : Gᵀ *ᵥ (G *ᵥ v) = 0 := by
    simp only [v, mulVec_mulVec, ← Matrix.mul_assoc, mulVec_sub, h, sub_self]
  have hGv : G *ᵥ v = 0 := by
    have : (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = 0 := by
      have e : v ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ v)) = (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
        rw [dotProduct_mulVec, vecMul_transpose]
      rw [← e, hK, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 this
  have hv := hG v hGv (mulVec_kerBasis_mulVec Q' _)
  rw [← mulVec_zero (kerBasis Q')] at hv
  exact sub_eq_zero.1 (injective_kerBasis_mulVec Q' hv)

variable [Fintype κ]

variable (D G Q Q') in
/-- **An averaged gauge complex** `ℝ^σ →G ℝ^β →D ℝ^π` with averages `Q : ℝ^β → ℝ^κ` and
`Q' : ℝ^σ → ℝ^ζ`: `D G = 0`; `Q` kills the gradients of `ker Q'`; a closed field in `ker Q` is
the gradient of a potential in `ker Q'`; a potential in `ker Q'` with zero gradient vanishes;
`Q` has independent rows. -/
structure IsAveragedComplex : Prop where
  mul_eq_zero : D * G = 0
  mulVec_mulVec_eq_zero : ∀ χ, Q' *ᵥ χ = 0 → Q *ᵥ (G *ᵥ χ) = 0
  exists_eq : ∀ x, D *ᵥ x = 0 → Q *ᵥ x = 0 → ∃ χ, Q' *ᵥ χ = 0 ∧ G *ᵥ χ = x
  eq_zero : ∀ χ, G *ᵥ χ = 0 → Q' *ᵥ χ = 0 → χ = 0
  injective_vecMul : Injective Q.vecMul

namespace IsAveragedComplex

variable (h : IsAveragedComplex D G Q Q')
include h

theorem exists_gauge (x : β → ℝ) :
    ∃ v, D *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ landauGaugeMatrix G Q' *ᵥ v = landauGaugeMatrix G Q' *ᵥ x := by
  classical
  set K := Gᵀ * G * kerBasis Q'
  have hKK : (Kᵀ * K).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self K (injective_mulVec_transpose_mul_mul_kerBasis h.eq_zero)
  set c := (Kᵀ * K)⁻¹ *ᵥ (landauGaugeMatrix G Q' *ᵥ x)
  refine ⟨G *ᵥ (kerBasis Q' *ᵥ c), ?_, h.mulVec_mulVec_eq_zero _ (mulVec_kerBasis_mulVec Q' c),
    ?_⟩
  · rw [mulVec_mulVec, h.mul_eq_zero, zero_mulVec]
  · rw [landauGaugeMatrix_mulVec_mulVec_kerBasis_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ hKK.det_pos.ne'.isUnit, one_mulVec]

/-- `ker D ∩ ker F ∩ ker Q = 0`. -/
theorem eq_zero_of_mulVec_eq_zero {x : β → ℝ} (hD : D *ᵥ x = 0)
    (hF : landauGaugeMatrix G Q' *ᵥ x = 0) (hQ : Q *ᵥ x = 0) : x = 0 := by
  obtain ⟨χ, hχ, rfl⟩ := h.exists_eq x hD hQ
  obtain ⟨c, rfl⟩ := exists_kerBasis_mulVec_eq Q' hχ
  rw [landauGaugeMatrix_mulVec_mulVec_kerBasis_mulVec] at hF
  have hKc : (Gᵀ * G * kerBasis Q') *ᵥ c = 0 := by
    have : ((Gᵀ * G * kerBasis Q') *ᵥ c) ⬝ᵥ ((Gᵀ * G * kerBasis Q') *ᵥ c) = 0 := by
      have e : c ⬝ᵥ ((Gᵀ * G * kerBasis Q')ᵀ *ᵥ ((Gᵀ * G * kerBasis Q') *ᵥ c)) =
          ((Gᵀ * G * kerBasis Q') *ᵥ c) ⬝ᵥ ((Gᵀ * G * kerBasis Q') *ᵥ c) := by
        rw [dotProduct_mulVec, vecMul_transpose]
      rw [← e, hF, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 this
  have hc : c = 0 := injective_mulVec_transpose_mul_mul_kerBasis h.eq_zero
    (hKc.trans (mulVec_zero _).symm)
  rw [hc, mulVec_zero, mulVec_zero]

end IsAveragedComplex

variable [Fintype π]

omit [Fintype κ] in
/-- **Pythagoras at a stationary point**: if `D x ⊥ D y` for all `y ∈ ker Q` and `Q y = 0`,
then `‖D (x + y)‖² = ‖D x‖² + ‖D y‖²`. -/
theorem dotProduct_mulVec_add_of_forall {x y : β → ℝ}
    (hx : ∀ y, Q *ᵥ y = 0 → (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = 0) (hy : Q *ᵥ y = 0) :
    (D *ᵥ (x + y)) ⬝ᵥ (D *ᵥ (x + y)) = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) + (D *ᵥ y) ⬝ᵥ (D *ᵥ y) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (D *ᵥ y),
    hx y hy]
  ring

/-- `Dᵀ D x ∈ ran Qᵀ` gives `D x ⊥ D y` for `y ∈ ker Q`. -/
theorem dotProduct_mulVec_eq_zero_of_transpose_mulVec_eq {x : β → ℝ} {c : κ → ℝ}
    (hx : Dᵀ *ᵥ (D *ᵥ x) = Qᵀ *ᵥ c) {y : β → ℝ} (hy : Q *ᵥ y = 0) :
    (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = 0 := by
  rw [dotProduct_comm, ← vecMul_transpose, ← dotProduct_mulVec, hx, dotProduct_mulVec,
    vecMul_transpose, hy, zero_dotProduct]

namespace IsAveragedComplex

variable (h : IsAveragedComplex D G Q Q')
include h

/-- The gauge-fixed form `Dᵀ D + Fᵀ F + Qᵀ Q` is positive definite. -/
theorem posDef :
    (Dᵀ * D + (landauGaugeMatrix G Q')ᵀ * landauGaugeMatrix G Q' + (1 : ℝ) • (Qᵀ * Q)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_add,
      transpose_smul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, transpose_transpose]
  · rw [star_trivial, dotProduct_gaugeFixed_mulVec]
    have hD : 0 ≤ (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by simpa using dotProduct_star_self_nonneg (D *ᵥ x)
    have hF : 0 ≤ (landauGaugeMatrix G Q' *ᵥ x) ⬝ᵥ (landauGaugeMatrix G Q' *ᵥ x) := by
      simpa using dotProduct_star_self_nonneg (landauGaugeMatrix G Q' *ᵥ x)
    have hQ : 0 ≤ (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by simpa using dotProduct_star_self_nonneg (Q *ᵥ x)
    by_contra hle
    refine hx (h.eq_zero_of_mulVec_eq_zero (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith)))

end IsAveragedComplex

variable [DecidableEq β] [DecidableEq κ]

variable (D G Q Q') in
/-- **The Landau minimiser** `M⁻¹ Qᵀ (Q M⁻¹ Qᵀ)⁻¹` of `‖D x‖²` on `{Q x = b}`, for the
gauge-fixed form `M = Dᵀ D + Fᵀ F + Qᵀ Q`, `F = landauGaugeMatrix G Q'`. -/
noncomputable def landauMinimizer : Matrix β κ ℝ :=
  constrainedMinimizer
    (Dᵀ * D + (landauGaugeMatrix G Q')ᵀ * landauGaugeMatrix G Q' + (1 : ℝ) • (Qᵀ * Q))⁻¹ Q

namespace IsAveragedComplex

variable (h : IsAveragedComplex D G Q Q')
include h

/-- `Q H = 1`. -/
theorem mul_landauMinimizer : Q * landauMinimizer D G Q Q' = 1 :=
  mul_constrainedMinimizer (h.posDef.isUnit_det_mul_inv_mul_transpose h.injective_vecMul)

theorem mulVec_landauMinimizer_mulVec (b : κ → ℝ) :
    Q *ᵥ (landauMinimizer D G Q Q' *ᵥ b) = b := by
  rw [mulVec_mulVec, h.mul_landauMinimizer, one_mulVec]

/-- `F H = 0`. -/
theorem landauGaugeMatrix_mul_landauMinimizer :
    landauGaugeMatrix G Q' * landauMinimizer D G Q Q' = 0 :=
  mul_constrainedMinimizer_gaugeFixed h.posDef h.exists_gauge

/-- **The minimiser is in the Landau gauge**: `Gᵀ (H b) ⊥ Gᵀ G χ` for `χ ∈ ker Q'`. -/
theorem landau (b : κ → ℝ) {χ : σ → ℝ} (hχ : Q' *ᵥ χ = 0) :
    (Gᵀ *ᵥ (landauMinimizer D G Q Q' *ᵥ b)) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0 :=
  landauGaugeMatrix_mulVec_eq_zero_iff.1
    (by rw [mulVec_mulVec, h.landauGaugeMatrix_mul_landauMinimizer, zero_mulVec]) χ hχ

/-- **The Euler equation**: `Dᵀ D (H b) ∈ ran Qᵀ`. -/
theorem exists_transpose_mulVec_eq (b : κ → ℝ) :
    ∃ c, Dᵀ *ᵥ (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b)) = Qᵀ *ᵥ c := by
  set M := Dᵀ * D + (landauGaugeMatrix G Q')ᵀ * landauGaugeMatrix G Q' + (1 : ℝ) • (Qᵀ * Q)
  have hMu : IsUnit M.det := h.posDef.det_pos.ne'.isUnit
  set x := landauMinimizer D G Q Q' *ᵥ b
  have hMx : M *ᵥ x = Qᵀ *ᵥ ((Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b) := by
    simp only [x, landauMinimizer, constrainedMinimizer, mulVec_mulVec, ← Matrix.mul_assoc,
      M, mul_nonsing_inv _ hMu, Matrix.one_mul]
  have hFx : landauGaugeMatrix G Q' *ᵥ x = 0 := by
    rw [mulVec_mulVec, h.landauGaugeMatrix_mul_landauMinimizer, zero_mulVec]
  refine ⟨(Q * M⁻¹ * Qᵀ)⁻¹ *ᵥ b - b, ?_⟩
  rw [mulVec_sub, ← hMx, ← h.mulVec_landauMinimizer_mulVec b]
  simp only [M, add_mulVec, one_smul, ← mulVec_mulVec, hFx, mulVec_zero, x]
  abel

/-- **Pythagoras**: `‖D (H b + y)‖² = ‖D H b‖² + ‖D y‖²` for `Q y = 0`. -/
theorem dotProduct_mulVec_landauMinimizer_add (b : κ → ℝ) {y : β → ℝ} (hy : Q *ᵥ y = 0) :
    (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b + y)) ⬝ᵥ (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b + y)) =
      (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b)) ⬝ᵥ (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b)) +
        (D *ᵥ y) ⬝ᵥ (D *ᵥ y) := by
  obtain ⟨c, hc⟩ := h.exists_transpose_mulVec_eq b
  exact dotProduct_mulVec_add_of_forall
    (fun _ hy ↦ dotProduct_mulVec_eq_zero_of_transpose_mulVec_eq hc hy) hy

/-- **The minimiser minimises**: `‖D H b‖²` is the least value of `‖D x‖²` on `{Q x = b}`. -/
theorem isLeast (b : κ → ℝ) :
    IsLeast ((fun x ↦ (D *ᵥ x) ⬝ᵥ (D *ᵥ x)) '' {x | Q *ᵥ x = b})
      ((D *ᵥ (landauMinimizer D G Q Q' *ᵥ b)) ⬝ᵥ (D *ᵥ (landauMinimizer D G Q Q' *ᵥ b))) := by
  refine ⟨⟨_, h.mulVec_landauMinimizer_mulVec b, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hy : Q *ᵥ (x - landauMinimizer D G Q Q' *ᵥ b) = 0 := by
    rw [mulVec_sub, hx, h.mulVec_landauMinimizer_mulVec, sub_self]
  have := h.dotProduct_mulVec_landauMinimizer_add b hy
  rw [add_sub_cancel] at this
  dsimp only
  rw [this]
  have : 0 ≤ (D *ᵥ (x - landauMinimizer D G Q Q' *ᵥ b)) ⬝ᵥ
      (D *ᵥ (x - landauMinimizer D G Q Q' *ᵥ b)) := by
    simpa using dotProduct_star_self_nonneg (D *ᵥ (x - landauMinimizer D G Q Q' *ᵥ b))
  linarith

/-- **The minimisers of the ungauged problem** are `H b + G χ`, `χ ∈ ker Q'`. -/
theorem minimizers_eq (b : κ → ℝ) (x : β → ℝ) :
    (Q *ᵥ x = b ∧ ∀ z, Q *ᵥ z = b → (D *ᵥ x) ⬝ᵥ (D *ᵥ x) ≤ (D *ᵥ z) ⬝ᵥ (D *ᵥ z)) ↔
      ∃ χ, Q' *ᵥ χ = 0 ∧ x = landauMinimizer D G Q Q' *ᵥ b + G *ᵥ χ := by
  set H := landauMinimizer D G Q Q'
  constructor
  · rintro ⟨hx, hmin⟩
    have hy : Q *ᵥ (x - H *ᵥ b) = 0 := by
      rw [mulVec_sub, hx, h.mulVec_landauMinimizer_mulVec, sub_self]
    have hp := h.dotProduct_mulVec_landauMinimizer_add b hy
    rw [add_sub_cancel] at hp
    have hle := hmin _ (h.mulVec_landauMinimizer_mulVec b)
    have hD : D *ᵥ (x - H *ᵥ b) = 0 := by
      refine dotProduct_self_eq_zero.1 (le_antisymm ?_ ?_)
      · linarith
      · simpa using dotProduct_star_self_nonneg (D *ᵥ (x - H *ᵥ b))
    obtain ⟨χ, hχ, hGχ⟩ := h.exists_eq _ hD hy
    exact ⟨χ, hχ, by rw [hGχ, add_sub_cancel]⟩
  · rintro ⟨χ, hχ, rfl⟩
    have hQ := h.mulVec_mulVec_eq_zero χ hχ
    refine ⟨by rw [mulVec_add, h.mulVec_landauMinimizer_mulVec, hQ, add_zero], fun z hz ↦ ?_⟩
    have hD : D *ᵥ (G *ᵥ χ) = 0 := by rw [mulVec_mulVec, h.mul_eq_zero, zero_mulVec]
    rw [mulVec_add, hD, add_zero]
    exact (h.isLeast b).2 ⟨z, hz, rfl⟩

/-- **The Landau minimiser is the unique minimiser in the Landau gauge.** -/
theorem eq_landauMinimizer_iff (b : κ → ℝ) (x : β → ℝ) :
    x = landauMinimizer D G Q Q' *ᵥ b ↔
      Q *ᵥ x = b ∧ (∀ χ, Q' *ᵥ χ = 0 → (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0) ∧
        ∀ z, Q *ᵥ z = b → (∀ χ, Q' *ᵥ χ = 0 → (Gᵀ *ᵥ z) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0) →
          (D *ᵥ x) ⬝ᵥ (D *ᵥ x) ≤ (D *ᵥ z) ⬝ᵥ (D *ᵥ z) := by
  set H := landauMinimizer D G Q Q'
  constructor
  · rintro rfl
    exact ⟨h.mulVec_landauMinimizer_mulVec b, fun χ hχ ↦ h.landau b hχ,
      fun z hz _ ↦ (h.isLeast b).2 ⟨z, hz, rfl⟩⟩
  · rintro ⟨hx, hL, hmin⟩
    have hy : Q *ᵥ (x - H *ᵥ b) = 0 := by
      rw [mulVec_sub, hx, h.mulVec_landauMinimizer_mulVec, sub_self]
    have hp := h.dotProduct_mulVec_landauMinimizer_add b hy
    rw [add_sub_cancel] at hp
    have hle := hmin _ (h.mulVec_landauMinimizer_mulVec b) fun χ hχ ↦ h.landau b hχ
    have hD : D *ᵥ (x - H *ᵥ b) = 0 := by
      refine dotProduct_self_eq_zero.1 (le_antisymm ?_ ?_)
      · linarith
      · simpa using dotProduct_star_self_nonneg (D *ᵥ (x - H *ᵥ b))
    have hF : landauGaugeMatrix G Q' *ᵥ (x - H *ᵥ b) = 0 := by
      rw [mulVec_sub, landauGaugeMatrix_mulVec_eq_zero_iff.2 hL, mulVec_mulVec,
        h.landauGaugeMatrix_mul_landauMinimizer, zero_mulVec, sub_zero]
    exact sub_eq_zero.1 (h.eq_zero_of_mulVec_eq_zero hD hF hy)

/-- **The Euler system, weak form**: `x = H b` iff `Q x = b`, `D x ⊥ D (ker Q)` and `x` is in
the Landau gauge. -/
theorem eq_landauMinimizer_iff_forall (b : κ → ℝ) (x : β → ℝ) :
    x = landauMinimizer D G Q Q' *ᵥ b ↔
      Q *ᵥ x = b ∧ (∀ y, Q *ᵥ y = 0 → (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = 0) ∧
        ∀ χ, Q' *ᵥ χ = 0 → (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0 := by
  constructor
  · rintro rfl
    obtain ⟨c, hc⟩ := h.exists_transpose_mulVec_eq b
    exact ⟨h.mulVec_landauMinimizer_mulVec b,
      fun _ hy ↦ dotProduct_mulVec_eq_zero_of_transpose_mulVec_eq hc hy,
      fun χ hχ ↦ h.landau b hχ⟩
  · rintro ⟨hx, hc, hL⟩
    refine (h.eq_landauMinimizer_iff b x).2 ⟨hx, hL, fun z hz _ ↦ ?_⟩
    have hy : Q *ᵥ (z - x) = 0 := by rw [mulVec_sub, hx, hz, sub_self]
    have hp := dotProduct_mulVec_add_of_forall hc hy
    rw [add_sub_cancel] at hp
    rw [hp]
    have : 0 ≤ (D *ᵥ (z - x)) ⬝ᵥ (D *ᵥ (z - x)) := by
      simpa using dotProduct_star_self_nonneg (D *ᵥ (z - x))
    linarith

/-- **The Euler system**: if `Q'` has independent rows, `x = H b` iff `Q x = b`,
`Dᵀ D x ∈ ran Qᵀ` and `Δ Gᵀ x ∈ ran Q'ᵀ`, `Δ = Gᵀ G`. -/
theorem eq_landauMinimizer_iff_euler [Fintype ζ] (hQ' : Injective Q'.vecMul) (b : κ → ℝ)
    (x : β → ℝ) :
    x = landauMinimizer D G Q Q' *ᵥ b ↔
      Q *ᵥ x = b ∧ (∃ c, Dᵀ *ᵥ (D *ᵥ x) = Qᵀ *ᵥ c) ∧
        ∃ μ, Gᵀ *ᵥ (G *ᵥ (Gᵀ *ᵥ x)) = Q'ᵀ *ᵥ μ := by
  have e (χ : σ → ℝ) : (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = (Gᵀ *ᵥ (G *ᵥ (Gᵀ *ᵥ x))) ⬝ᵥ χ := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, ← mulVec_transpose]
  have hD : (∃ c, Dᵀ *ᵥ (D *ᵥ x) = Qᵀ *ᵥ c) ↔
      ∀ y, Q *ᵥ y = 0 → (D *ᵥ x) ⬝ᵥ (D *ᵥ y) = 0 := by
    rw [exists_congr fun _ ↦ eq_comm, exists_transpose_mulVec_eq_iff h.injective_vecMul]
    refine forall₂_congr fun y _ ↦ ?_
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hG : (∃ μ, Gᵀ *ᵥ (G *ᵥ (Gᵀ *ᵥ x)) = Q'ᵀ *ᵥ μ) ↔
      ∀ χ, Q' *ᵥ χ = 0 → (Gᵀ *ᵥ x) ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ χ)) = 0 := by
    rw [exists_congr fun _ ↦ eq_comm, exists_transpose_mulVec_eq_iff hQ']
    simp only [e]
  rw [hD, hG]
  exact h.eq_landauMinimizer_iff_forall b x

end IsAveragedComplex

end LandauGauge

end Matrix
