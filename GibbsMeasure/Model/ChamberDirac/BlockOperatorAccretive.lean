/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperator
public import GibbsMeasure.Model.ChamberDirac.ConnectionMap
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticNaturalNorm

/-!
# The blocked and coarse operators of an accretive fine operator

QED3.tex 31a47c5 prop:rg-step-real-inverses (l.10297–10331) at the generality of its proof: for
a fine operator `R` with `Re ⟨v, R v⟩ ≥ μ ‖v‖²`, `μ > 0`, a block map `Q` whose reverse is a
nonnegative multiple of its adjoint, `Q♯ = c Qᴴ` (the case of real connections and equal blocks),
and a penalty `b > 0`:

* `ChamberDirac.isUnit_det_terminalFineMaps_of_accretive`: the penalized operator
  `F = R + b Q♯Q` is strictly accretive with the same constant, hence invertible ("The positive
  penalty implies that `G + b_k Q*Q` is invertible");
* `ChamberDirac.isUnit_det_terminalCoarseMaps_and_inv_mul_re_le`: the coarse operator
  `D = b - b² Q F⁻¹ Q♯` is invertible and `Re ⟨v, D v⟩ ≥ b⁻¹ ‖D v‖²` (the print's
  `Re D_k ≥ b_k⁻¹ D_k* D_k`, from `D⁻¹ = b⁻¹ + Q R⁻¹ Q♯` and `Re R⁻¹ ≥ 0`);
* `ChamberDirac.isUnit_det_terminalFineMaps_terminalCoarseMaps`: a second penalty
  `K = D + b' 𝒜♯𝒜` with `𝒜♯ = c' 𝒜ᴴ`, `b' c' ≥ 0`, is invertible ("Adding `b_L P_L ≥ 0` shows
  that `K_k` is invertible").

For the block averages of the chamber, `AffineSignedPerm.blockLiftUnits_eq_smul_conjTranspose`
gives `Q♯ = N Qᴴ` for phases of modulus one and blocks of `N` sites, and
`AffineSignedPerm.norm_coe_expPhaseC_eq_one_of_star` gives modulus one for the phases of a real
connection under a real phase map.

## References

* QED3.tex 31a47c5: prop:rg-step-real-inverses l.10297–10302 and its proof l.10304–10331;
  the normalized averages and their adjoints l.10272–10295.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

/-- **The quadratic form of the penalized operator** for a reverse map `Q♯ = c Qᴴ`:
`Re ⟨v, (R + b Q♯Q) v⟩ = Re ⟨v, R v⟩ + b c ‖Q v‖²`. -/
theorem re_star_dotProduct_terminalFineMaps_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (b c : ℝ)
    (v : ι → ℂ) :
    (star v ⬝ᵥ (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re =
      (star v ⬝ᵥ (R *ᵥ v)).re + b * c * (star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)).re := by
  have h : star v ⬝ᵥ (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v) =
      star v ⬝ᵥ (R *ᵥ v) + ((b * c : ℝ) : ℂ) * (star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v)) := by
    rw [terminalFineMaps, add_mulVec, dotProduct_add, Matrix.smul_mul, smul_smul, smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.star_mulVec_dotProduct_mulVec, Complex.ofReal_mul]
  rw [h, Complex.add_re, Complex.re_ofReal_mul]

/-- **The positive penalty keeps the accretivity** (QED3.tex 31a47c5 prop:rg-step-real-inverses,
l.10313–10315): if `μ ‖v‖² ≤ Re ⟨v, R v⟩` for every `v` and `b c ≥ 0`, then
`μ ‖v‖² ≤ Re ⟨v, (R + b (c Qᴴ) Q) v⟩`. -/
theorem mul_re_le_re_star_dotProduct_terminalFineMaps_mulVec {ι κ : Type*} [Fintype ι]
    [Fintype κ] {R : Matrix ι ι ℂ} (Q : Matrix κ ι ℂ)
    {b c μ : ℝ} (hbc : 0 ≤ b * c)
    (hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (R *ᵥ v)).re) (v : ι → ℂ) :
    μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re := by
  rw [re_star_dotProduct_terminalFineMaps_mulVec]
  have h1 := hR v
  have h2 := mul_nonneg hbc (Matrix.re_star_dotProduct_self_nonneg (Q *ᵥ v))
  linarith

/-- **The penalized operator is invertible** (QED3.tex 31a47c5 prop:rg-step-real-inverses,
l.10313–10315: "The positive penalty implies that `G + b_k Q*Q` is invertible"): for a strictly
accretive `R` (`μ ‖v‖² ≤ Re ⟨v, R v⟩`, `μ > 0`) and `Q♯ = c Qᴴ` with `b c ≥ 0`. -/
theorem isUnit_det_terminalFineMaps_of_accretive {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {R : Matrix ι ι ℂ} (Q : Matrix κ ι ℂ) {b c μ : ℝ}
    (hμ : 0 < μ) (hbc : 0 ≤ b * c)
    (hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (R *ᵥ v)).re) :
    IsUnit (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b).det :=
  Matrix.isUnit_det_of_mul_re_le hμ (mul_re_le_re_star_dotProduct_terminalFineMaps_mulVec Q hbc hR)

/-- **The coarse operator is invertible with `Re D ≥ b⁻¹ D*D`** (QED3.tex 31a47c5
prop:rg-step-real-inverses, l.10315–10329: `D_k (b_k⁻¹ + Q G⁻¹ Q*) = 1`, `Re G⁻¹ ≥ 0`,
`Re D_k⁻¹ ≥ b_k⁻¹`, `Re D_k = D_k* (Re D_k⁻¹) D_k ≥ b_k⁻¹ D_k* D_k`): for `b > 0`, `Q♯ = c Qᴴ` with
`c ≥ 0` and `R` strictly accretive with constant `μ > 0`, the coarse operator
`D = b - b Q (b F⁻¹ Q♯)` is invertible and `b⁻¹ ‖D v‖² ≤ Re ⟨v, D v⟩` for every `v`. -/
theorem isUnit_det_terminalCoarseMaps_and_inv_mul_re_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {R : Matrix ι ι ℂ} (Q : Matrix κ ι ℂ) {b c μ : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hμ : 0 < μ)
    (hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (R *ᵥ v)).re) :
    IsUnit (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b).det ∧
      ∀ v, b⁻¹ * (star (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v) ⬝ᵥ
        (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re ≤
          (star v ⬝ᵥ (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re := by
  have hRu : IsUnit R.det := Matrix.isUnit_det_of_mul_re_le hμ hR
  have hF := isUnit_det_terminalFineMaps_of_accretive Q hμ (mul_nonneg hb.le hc) hR
  have hD : IsUnit (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((isUnit_terminalCoarseMaps_iff hb.ne' hF).2
      ((Matrix.isUnit_iff_isUnit_det _).2 hRu))
  have hacc : ∀ u, 0 ≤ (star u ⬝ᵥ (R *ᵥ u)).re := fun u ↦
    (mul_nonneg hμ.le (Matrix.re_star_dotProduct_self_nonneg u)).trans (hR u)
  refine ⟨hD, Matrix.re_star_dotProduct_mulVec_ge_of_inv hD fun w ↦ ?_⟩
  have key : star w ⬝ᵥ ((terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b)⁻¹ *ᵥ w) =
      ((b⁻¹ : ℝ) : ℂ) * (star w ⬝ᵥ w) +
        (c : ℂ) * (star (Qᴴ *ᵥ w) ⬝ᵥ (R⁻¹ *ᵥ (Qᴴ *ᵥ w))) := by
    rw [inv_terminalCoarseMaps hb hRu hF, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
      dotProduct_smul, Matrix.mul_smul, smul_mulVec, dotProduct_smul,
      Matrix.star_dotProduct_mul_mul_conjTranspose_mulVec, smul_eq_mul, smul_eq_mul,
      Complex.ofReal_inv]
  rw [key, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h2 := mul_nonneg hc (Matrix.re_star_dotProduct_nonsing_inv_mulVec_nonneg hRu hacc
    (Qᴴ *ᵥ w))
  linarith

/-- **The second penalty keeps the invertibility** (QED3.tex 31a47c5 prop:rg-step-real-inverses,
l.10330: "Adding `b_L P_L ≥ 0` shows that `K_k` is invertible"): with the hypotheses of
`isUnit_det_terminalCoarseMaps_and_inv_mul_re_le` and a second block map `𝒜` with
`𝒜♯ = c' 𝒜ᴴ`, `b' c' ≥ 0`, the operator `K = D + b' 𝒜♯ 𝒜` is invertible
(`Re ⟨v, K v⟩ ≥ b⁻¹ ‖D v‖²` with `D` invertible). -/
theorem isUnit_det_terminalFineMaps_terminalCoarseMaps {ι κ κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype κ'] [DecidableEq ι] [DecidableEq κ] {R : Matrix ι ι ℂ}
    (Q : Matrix κ ι ℂ) (Q₁ : Matrix κ' κ ℂ) {b c b₁ c₁ μ : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hμ : 0 < μ) (hbc₁ : 0 ≤ b₁ * c₁)
    (hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (R *ᵥ v)).re) :
    IsUnit (terminalFineMaps (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b) Q₁
      ((c₁ : ℂ) • Q₁ᴴ) b₁).det := by
  obtain ⟨hD, hDD⟩ := isUnit_det_terminalCoarseMaps_and_inv_mul_re_le Q hb hc hμ hR
  refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_of_mul_re_dotProduct_mulVec_le
    ((Matrix.isUnit_iff_isUnit_det _).2 hD) (inv_pos.2 hb) fun v ↦ ?_)
  simp only [RCLike.re_to_complex]
  rw [re_star_dotProduct_terminalFineMaps_mulVec]
  have h1 := hDD v
  have h2 := mul_nonneg hbc₁ (Matrix.re_star_dotProduct_self_nonneg (Q₁ *ᵥ v))
  linarith

end ChamberDirac

namespace AffineSignedPerm

/-- **The reverse average is a multiple of the adjoint** (QED3.tex 31a47c5 l.10289–10291: "For a
real `B` the inverse phases in the embeddings are the complex conjugates of the averaging
phases"): for phases of modulus one and blocks of `N` sites, `Q♯(ψ) = N Q(ψ)ᴴ` (the twin of
`conjTranspose_blockAverage` for `ℂˣ`-valued phases). -/
theorem blockLiftUnits_eq_smul_conjTranspose {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] (β : V → B) (ψ : V → ℂˣ) (hψ : ∀ v, ‖(ψ v : ℂ)‖ = 1) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) :
    blockLiftUnits (s := s) β ψ = ((N : ℝ) : ℂ) • (blockAverageUnits (s := s) β ψ)ᴴ := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  ext a e
  rw [blockLiftUnits_apply, Matrix.smul_apply, conjTranspose_apply, blockAverageUnits_apply, hN,
    smul_eq_mul, Complex.ofReal_natCast]
  by_cases h : β a.1 = e.1 ∧ a.2 = e.2
  · rw [ite_eq_left h, ite_eq_left h, star_mul', star_inv₀, star_natCast, Units.val_inv_eq_inv_val,
      Complex.inv_eq_conj (hψ a.1), Complex.star_def, mul_left_comm, mul_inv_cancel₀ hN',
      mul_one]
  · rw [ite_eq_right h, ite_eq_right h, star_zero, mul_zero]

/-- **The phases of a real connection have modulus one**: for a real phase map
(`τ (star A) = star (τ A)`) and a real connection (`star A = A`), `‖e^{i q τ A}‖ = 1`. -/
theorem norm_coe_expPhaseC_eq_one_of_star {L V : Type*} (q : ℝ) (τ : (L → ℂ) → V → ℂ)
    (hτ : ∀ A, τ (star A) = star (τ A)) {A : L → ℂ} (hA : star A = A) (v : V) :
    ‖(expPhaseC q τ A v : ℂ)‖ = 1 := by
  have h1 : star (τ A v) = τ A v := by
    have h := congrFun (hτ A) v
    rw [hA] at h
    exact h.symm
  have him : (τ A v).im = 0 := Complex.conj_eq_iff_im.1 h1
  rw [coe_expPhaseC, Complex.norm_exp]
  simp [Complex.mul_re, him]

end AffineSignedPerm
