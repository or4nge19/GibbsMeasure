/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticFoldSymbol
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# Regulators in the folded picture

The fold `foldJetPhys L` of jets of symbols of the fine lattice onto the coarse lattice `L ℤ^ι`
(`MagneticFoldSymbol.lean`) carries the regulated half-trace and the natural norms of [CA] §10.6
from the fine to the coarse picture, so that a fine infrared family (the proper-time regulator
`W̄`) and a coarse one (Bałaban's `W_B`) sit in one natural-norm picture:

* `traceCell_foldSymPhys`: `Tr_□ F(s) = L^d Tr_□ s` for continuous periodic `s`;
* `regulatedTrace_foldJetPhys`: **`τ_{L²Θ}[F(W)](F(H), F(O)) = L^d τ_Θ[W](H, O)`**;
* `sandwichBound_foldSymPhys`, `Jet.SandwichBounded.foldJetPhys`: bounds between `Ji` and `Ji`
  pass to bounds between `F(Ji)` and `F(Ji)`, with the coarse field strength `L² F` and the same
  constant (`∂ F(Y) = L⁻¹ F(∂Y)`);
* `integral_traceNorm_foldSymPhys`: the trace norms per cell scale by `L^d`;
* `IsNatAdmissible.foldJetPhys`: **natural admissibility passes to the fold**, with constants
  `(γ, C_v, L^d C₁)` at field strength `L² F`.

The folded jets of periodic jets are quasi-periodic (`foldJetPhys_qPeriodic`), the form in which
the coarse comparison theorems (`norm_add_sum_regulatedTrace_le_nat_of_qPeriodic`,
`norm_add_sum_regulatedTrace_averaging_le`) take them.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definitions (truncated product), (infrared
  families), Lemma (regulator change), Theorem (one-loop drift).
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator

namespace MagneticKernel

open MagneticSymbol (Jet IsPeriodic traceCell regulatedTrace SandwichBound IsNatAdmissible)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) [NeZero L]
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [NeZero L] [Fintype n] [DecidableEq n] in
theorem foldJetPhys_add (t s : Jet ι (Matrix n n ℂ)) :
    foldJetPhys L (t + s) = foldJetPhys L t + foldJetPhys L s := by
  refine Jet.ext ?_ ?_ ?_ <;> funext K
  · exact foldSymPhys_add L t.c₀ s.c₀ K
  · exact foldSymPhys_add L t.c₁ s.c₁ K
  · exact foldSymPhys_add L t.c₂ s.c₂ K

/-- **The trace per cell of a fold**: `Tr_□ F(s) = L^d Tr_□ s` for a continuous `2π`-periodic
symbol `s`, by the scaling of the Brillouin zone. -/
theorem traceCell_foldSymPhys {s : (ι → ℝ) → Matrix n n ℂ} (hs : Continuous s)
    (hp : IsPeriodic s) :
    traceCell (foldSymPhys L s) = (L : ℂ) ^ Fintype.card ι * traceCell s := by
  unfold traceCell
  simp_rw [trace_foldSymPhys]
  rw [integral_brillouinZone_sum_foldMomentum L (g := fun κ ↦ (s κ).trace) hs.matrix_trace
    (fun a κ ↦ by simp only [hp a κ]), Complex.real_smul]
  push_cast
  ring

/-- **The regulated half-trace of a fold** is `L^d` times that of the fine jets:
`τ_{L²Θ}[F(W)](F(H), F(O)) = L^d τ_Θ[W](H, O)` for periodic smooth jets with `H₀ + W₀`
pointwise invertible. -/
theorem regulatedTrace_foldJetPhys (Θ : ι → ι → ℝ) {H O W : Jet ι (Matrix n n ℂ)}
    (hHs : H.Smooth) (hOs : O.Smooth) (hWs : W.Smooth) (hHp : H.Periodic) (hOp : O.Periodic)
    (hWp : W.Periodic) (hu : ∀ κ, IsUnit ((H + W).c₀ κ)) :
    regulatedTrace ((L : ℝ) ^ 2 • Θ) (foldJetPhys L H) (foldJetPhys L O) (foldJetPhys L W) =
      (L : ℂ) ^ Fintype.card ι * regulatedTrace Θ H O W := by
  have ha : (H + W).Smooth := hHs.add hWs
  have hg := ha.starInv (θ := Θ) hu
  unfold regulatedTrace
  rw [← foldJetPhys_add, ← foldJetPhys_starInv L Θ ha hu, foldJetPhys_star L Θ hg hOs]
  have hc : Continuous (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (H + W)) O).c₂ :=
    (hg.star hOs).2.2.continuous
  have hp : IsPeriodic (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (H + W)) O).c₂ :=
    (((hHp.add hWp).starInv).star hOp).2.2
  change (1 / 2 : ℂ) * traceCell (foldSymPhys L
    (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (H + W)) O).c₂) = _
  rw [traceCell_foldSymPhys L hc hp]
  ring

/-- **Two-sided bounds pass to the fold**: if `Y` and its derivatives to order `N` are bounded
between `Ji` and `Ji` by `C`, so are `c F(Y)`, `‖c‖ ≤ 1`, and its derivatives between `F(Ji)`
and `F(Ji)`: `∂ F(Y) = L⁻¹ F(∂Y)`. -/
theorem sandwichBound_foldSymPhys {Ji : (ι → ℝ) → Matrix n n ℂ} :
    ∀ {N : ℕ} {C : ℝ} {Y : (ι → ℝ) → Matrix n n ℂ}, ContDiff ℝ ∞ Y →
      SandwichBound Ji Ji N C Y → ∀ {c : ℂ}, ‖c‖ ≤ 1 →
        SandwichBound (foldSymPhys L Ji) (foldSymPhys L Ji) N C
          (fun K ↦ c • foldSymPhys L Y K) := by
  have base {C : ℝ} {Y : (ι → ℝ) → Matrix n n ℂ} (hC : 0 ≤ C)
      (h : ∀ κ, ‖Ji κ * Y κ * Ji κ‖ ≤ C) {c : ℂ} (hc : ‖c‖ ≤ 1) (K : ι → ℝ) :
      ‖foldSymPhys L Ji K * (c • foldSymPhys L Y K) * foldSymPhys L Ji K‖ ≤ C := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← foldSymPhys_mul, ← foldSymPhys_mul, norm_smul]
    have h' : ‖foldSymPhys L (fun κ ↦ Ji κ * Y κ * Ji κ) K‖ ≤ C :=
      (norm_foldSymPhys_le_iff L _ K).2 fun p ↦ h _
    calc ‖c‖ * ‖foldSymPhys L (fun κ ↦ Ji κ * Y κ * Ji κ) K‖ ≤ 1 * C :=
          mul_le_mul hc h' (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  intro N
  induction N with
  | zero =>
    intro C Y _ h c hc
    exact base h.nonneg (fun κ ↦ h κ) hc
  | succ N ih =>
    intro C Y hY h c hc
    refine ⟨base h.nonneg (fun κ ↦ h.1 κ) hc, fun a ↦ ?_⟩
    have hL : ‖((L : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    have hd : MagneticSymbol.pderiv a (fun K ↦ c • foldSymPhys L Y K) =
        fun K ↦ (c * (L : ℂ)⁻¹) • foldSymPhys L (MagneticSymbol.pderiv a Y) K := by
      funext K
      rw [MagneticSymbol.pderiv_const_smul
        (((contDiff_foldSymPhys L hY).differentiable (by simp)) K) c a,
        pderiv_foldSymPhys L a (fun κ ↦ ((hY.differentiable (by simp)) κ).lineDifferentiableAt) K,
        smul_smul]
    rw [hd]
    refine ih (MagneticSymbol.contDiff_pderiv hY a) (h.2 a) ?_
    rw [norm_mul]
    calc ‖c‖ * ‖((L : ℂ)⁻¹)‖ ≤ 1 * 1 := mul_le_mul hc hL (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Bounded jets fold to bounded jets**: a jet bounded between `Ji` and `Ji` with field
strength `F ≥ 0` folds to a jet bounded between `F(Ji)` and `F(Ji)` with the coarse field
strength `L² F` and the same constant. -/
theorem Jet.SandwichBounded.foldJetPhys {Ji : (ι → ℝ) → Matrix n n ℂ} {F C : ℝ} (hF : 0 ≤ F)
    {t : Jet ι (Matrix n n ℂ)} (ht : t.Smooth) (h : t.SandwichBounded Ji Ji F C) :
    (MagneticKernel.foldJetPhys L t).SandwichBounded (foldSymPhys L Ji) (foldSymPhys L Ji)
      ((L : ℝ) ^ 2 * F) C := by
  have hC : 0 ≤ C := h.1.nonneg
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  have hF₁ : F ≤ (L : ℝ) ^ 2 * F := le_mul_of_one_le_left hF hL
  have k {N : ℕ} {C' : ℝ} {Y : (ι → ℝ) → Matrix n n ℂ} (hY : ContDiff ℝ ∞ Y)
      (hb : SandwichBound Ji Ji N C' Y) :
      SandwichBound (foldSymPhys L Ji) (foldSymPhys L Ji) N C' (foldSymPhys L Y) := by
    simpa using sandwichBound_foldSymPhys L hY hb (c := 1) (by simp)
  obtain ⟨b₀, b₁, b₂⟩ := h
  exact ⟨k ht.1 b₀, (k ht.2.1 b₁).mono (mul_le_mul_of_nonneg_left hF₁ hC),
    (k ht.2.2 b₂).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hF₁ 2) hC)⟩

/-- The trace norm per cell of `F(Ji) F(Y) F(Ji)` is `L^d` times that of `Ji Y Ji`, for
continuous periodic `Ji`, `Y`. -/
theorem integral_traceNorm_foldSymPhys {Ji Y : (ι → ℝ) → Matrix n n ℂ} (hJc : Continuous Ji)
    (hJp : IsPeriodic Ji) (hYc : Continuous Y) (hYp : IsPeriodic Y) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ K in brillouinZone ι,
      Matrix.traceNorm (foldSymPhys L Ji K * foldSymPhys L Y K * foldSymPhys L Ji K) =
    (L : ℝ) ^ Fintype.card ι * (((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * Y κ * Ji κ)) := by
  have hg : Continuous fun κ ↦ Matrix.traceNorm (Ji κ * Y κ * Ji κ) :=
    Matrix.continuous_traceNorm ((hJc.mul hYc).mul hJc)
  simp_rw [← foldSymPhys_mul, traceNorm_foldSymPhys]
  rw [integral_brillouinZone_sum_foldMomentum L hg (fun a κ ↦ by simp only [hJp a κ, hYp a κ]),
    smul_eq_mul]
  ring

/-- **Natural admissibility passes to the fold** ([CA] §10.6, the fine regulator in the coarse
picture): if `W` is naturally admissible for `H` with weight `J`, field strength `F ≥ 0` and
constants `(γ, C_v, C₁)`, then `F(W)` is naturally admissible for `F(H)` with weight `F(J)`, field
strength `L² F` and constants `(γ, C_v, L^d C₁)`, for periodic continuous `Ji` and periodic smooth
`W`. -/
theorem IsNatAdmissible.foldJetPhys {J Ji : (ι → ℝ) → Matrix n n ℂ} (hJic : Continuous Ji)
    (hJip : IsPeriodic Ji) {F γ Cv C₁ : ℝ} (hF : 0 ≤ F) {H W : Jet ι (Matrix n n ℂ)}
    (hWs : W.Smooth) (hWp : W.Periodic) (hW : IsNatAdmissible J Ji F γ Cv C₁ H W) :
    IsNatAdmissible (foldSymPhys L J) (foldSymPhys L Ji) ((L : ℝ) ^ 2 * F) γ Cv
      ((L : ℝ) ^ Fintype.card ι * C₁) (MagneticKernel.foldJetPhys L H)
      (MagneticKernel.foldJetPhys L W) := by
  have hLd : (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι := by positivity
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  have hF₁ : F ≤ (L : ℝ) ^ 2 * F := le_mul_of_one_le_left hF hL
  have hC₁ : 0 ≤ C₁ := (mul_nonneg (by positivity) (setIntegral_nonneg
    isClosed_brillouinZone.measurableSet fun κ _ ↦ Matrix.traceNorm_nonneg _)).trans
      hW.traceNorm_c₀
  refine ⟨fun K v ↦ ?_, Jet.SandwichBounded.foldJetPhys L hF hWs hW.bounded, ?_, ?_, ?_⟩
  · rw [Matrix.star_mulVec_dotProduct_mulVec, ← foldSymPhys_conjTranspose, ← foldSymPhys_mul]
    have e₂ : (MagneticKernel.foldJetPhys L H).c₀ K + (MagneticKernel.foldJetPhys L W).c₀ K =
        foldSymPhys L (fun κ ↦ H.c₀ κ + W.c₀ κ) K := (foldSymPhys_add L H.c₀ W.c₀ K).symm
    rw [e₂]
    refine (forall_mul_re_dotProduct_foldSymPhys_le_iff L (fun κ ↦ (J κ)ᴴ * J κ)
      (fun κ ↦ H.c₀ κ + W.c₀ κ) K γ).2 (fun p c ↦ ?_) v
    rw [← Matrix.star_mulVec_dotProduct_mulVec]
    exact hW.coercive _ c
  · change _ * ∫ K in brillouinZone ι, Matrix.traceNorm (foldSymPhys L Ji K *
      foldSymPhys L W.c₀ K * foldSymPhys L Ji K) ≤ _
    rw [integral_traceNorm_foldSymPhys L hJic hJip hWs.1.continuous hWp.1]
    exact mul_le_mul_of_nonneg_left hW.traceNorm_c₀ hLd
  · change _ * ∫ K in brillouinZone ι, Matrix.traceNorm (foldSymPhys L Ji K *
      foldSymPhys L W.c₁ K * foldSymPhys L Ji K) ≤ _
    rw [integral_traceNorm_foldSymPhys L hJic hJip hWs.2.1.continuous hWp.2.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW.traceNorm_c₁.trans
      (mul_le_mul_of_nonneg_left hF₁ hC₁)) hLd
  · change _ * ∫ K in brillouinZone ι, Matrix.traceNorm (foldSymPhys L Ji K *
      foldSymPhys L W.c₂ K * foldSymPhys L Ji K) ≤ _
    rw [integral_traceNorm_foldSymPhys L hJic hJip hWs.2.2.continuous hWp.2.2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW.traceNorm_c₂.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hF₁ 2) hC₁)) hLd

end MagneticKernel
