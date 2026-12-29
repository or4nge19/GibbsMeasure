/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCurve
public import GibbsMeasure.Model.ChamberDirac.NestedPhase

/-!
# The phases along a real direction at a complex reference

QED3.tex 31a47c5 l.14879–14882 (the segment `s 𝒜⁰ + c_θ + 𝒞` from a complex reference) and
l.17416–17423 (on `𝒲` the transport and the phases see `Im 𝒞` only): along a real link field `W`
the bond and block phases of `e^{i q R} e^{s i q W}` (`s` real) are bounded through the imaginary
part of the complex reference `R` alone. At the probe insertion `R = t ĉ + C₀` with real `ĉ` and
`C₀` these are the bounds on the phases asked by the one-cell statement along its real segment
(prop:interacting-one-cell l.18184–18216, eq:interacting-one-cell-conditions l.18190).

* `AbelianGauge.norm_bondPhaseC_linkPhaseC_mul_exp_le_of_abs_im_le`: the bond phases.
* `AbelianGauge.norm_chamberSitePhase_mul_exp_le_of_abs_im_le`: the block phases and their
  inverses (odd `L`).
* `AbelianGauge.abs_im_mul_ofReal_add_le`: the imaginary part of `t ĉ + C₀`.
* `AbelianGauge.norm_phases_chamberProbe_real_segment_le`: both phase bounds at `t ĉ + C₀` for
  `‖t‖ ≤ τ`.

## References

* QED3.tex 31a47c5: l.10289–10291, l.14879–14882, l.17416–17423, l.18184–18216.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The bond phases along a real direction see the imaginary part of the reference only**
(QED3.tex 31a47c5 l.14879–14882, l.17418–17423): for a real link field `W`, a complex reference
`R` with `|Im R| ≤ θ₁` on every link, `|q| θ₁ ≤ c` and `0 ≤ c`, every bond phase of
`e^{i q R} e^{s i q W}` (`s` real), the inverse branch included, has modulus at most `e^c`. -/
theorem norm_bondPhaseC_linkPhaseC_mul_exp_le_of_abs_im_le {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (q : ℝ) {W R : LatticeLink X (Fin (n + 1)) → ℂ}
    (hW : ∀ l, (W l).im = 0) {θ₁ c : ℝ} (hR : ∀ l, |(R l).im| ≤ θ₁) (hc : |q| * θ₁ ≤ c)
    (hc0 : 0 ≤ c) (s : ℝ) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondPhaseC p (fun l ↦ linkPhaseC q R l *
      Complex.exp (s * (Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)))) x i‖ ≤
      Real.exp c := by
  have him : ∀ l, |q * (((s : ℂ) • W + R) l).im| ≤ c := fun l ↦ by
    have e : (((s : ℂ) • W + R) l).im = (R l).im := by simp [hW]
    rw [e, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hR l) (abs_nonneg _)).trans hc
  rw [← linkPhaseC_smul_add q W R (s : ℂ)]
  exact norm_bondPhaseC_le p (Real.one_le_exp hc0)
    (fun b ↦ norm_exp_I_mul_le_and_inv_le (him _)) x i

/-- **The block phases along a real direction see the imaginary part of the reference only**
(QED3.tex 31a47c5 l.10289–10291, l.17418–17423; odd `L`): for a real link field `W` and a complex
reference `R` with `|Im R| ≤ θ₁` on every link, the block phase `e^{i q τ_k R} e^{s i q τ_k W}`
(`s` real) and its inverse have modulus at most `e^{3 L^k |q| θ₁ / 2}` at every site. -/
theorem norm_chamberSitePhase_mul_exp_le_of_abs_im_le {L : ℕ} (hL : Odd L) (k : ℕ) {T : ℕ}
    (q : ℝ) {W R : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hW : ∀ l, (W l).im = 0) {θ₁ : ℝ}
    (hR : ∀ l, |(R l).im| ≤ θ₁) (s : ℝ) (x : Fin 3 → ZMod T) :
    ‖((chamberSitePhase L k q R * fun y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _)) x :
        ℂ)‖ ≤ Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) ∧
    ‖((((chamberSitePhase L k q R * fun y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _))
          x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * ((L : ℝ) ^ k * |q| * θ₁) / 2) := by
  have hθ0 : 0 ≤ θ₁ := (abs_nonneg _).trans (hR ⟨0, 0⟩)
  have hLk0 : (L : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.pos.ne')
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * θ₁ :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) k) (abs_nonneg q)) hθ0
  have him : ∀ l, |q * (((s : ℂ) • W + R) l).im| ≤ |q| * θ₁ := fun l ↦ by
    have e : (((s : ℂ) • W + R) l).im = (R l).im := by simp [hW]
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (hR l) (abs_nonneg _)
  rw [← chamberSitePhase_smul_add L k q W R (s : ℂ)]
  have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast T) L k ZMod.torusLift hL h𝔦0
    (fun b ↦ ((s : ℂ) • W + R) (LatticeLink.equivCubicalCell.symm b))
    (fun l ↦ by
      rw [Real.norm_eq_abs]
      exact (him _).trans (le_of_eq ((eq_div_iff hLk0).2 (by ring)))) (x, 1)
  refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- **The imaginary part of a probe insertion** (QED3.tex 31a47c5 l.17416–17418: on `𝒲` the
complex part enters through its imaginary part): for a real probe `ĉ` with `|ĉ| ≤ M` and a real
background `C₀`, `|Im (t ĉ + C₀)| ≤ ‖t‖ M` on every link. -/
theorem abs_im_mul_ofReal_add_le {Y : Type*} (t : ℂ) {ĉ : Y → ℝ} {M : ℝ}
    (hĉ : ∀ l, |ĉ l| ≤ M) {C₀ : Y → ℂ} (hC₀ : ∀ l, (C₀ l).im = 0) (l : Y) :
    |(((fun l ↦ t * (ĉ l : ℂ)) + C₀) l).im| ≤ ‖t‖ * M := by
  have e : (((fun l ↦ t * (ĉ l : ℂ)) + C₀) l).im = t.im * ĉ l := by simp [hC₀]
  rw [e, abs_mul]
  exact mul_le_mul (Complex.abs_im_le_norm t) (hĉ l) (abs_nonneg _) (norm_nonneg _)

/-- **The phases of the probe insertion along a real direction** (QED3.tex 31a47c5
l.14879–14882, l.17416–17423, at the one-cell data of l.18184–18216; odd `L`): for a real link
field `W`, a real probe `ĉ` with `|ĉ| ≤ M`, a real background `C₀` and a mark with `‖t‖ ≤ τ`, every
bond phase of `e^{i q (t ĉ + C₀)} e^{s i q W}` (`s` real) has modulus at most `e^{|q| τ M}`, and
the block phase `e^{i q τ_k (t ĉ + C₀)} e^{s i q τ_k W}` and its inverse at most
`e^{3 L^k |q| τ M / 2}`. These are the bounds on the bond and block phases of the one-cell
statement along its real segment, at `ϑ = e^{|q| τ M}` and `𝔦 = L^k |q| τ M`. -/
theorem norm_phases_chamberProbe_real_segment_le {L : ℕ} (hL : Odd L) (k : ℕ) {T : ℕ} (q : ℝ)
    {W : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hW : ∀ l, (W l).im = 0)
    {ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ} {M : ℝ} (hĉ : ∀ l, |ĉ l| ≤ M)
    {C₀ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hC₀ : ∀ l, (C₀ l).im = 0) {t : ℂ} {τ : ℝ}
    (ht : ‖t‖ ≤ τ) (s : ℝ) :
    (∀ x i, ‖bondPhaseC (ZMod.torusCast T)
      (fun l ↦ linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) l *
        Complex.exp (s * (Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)))) x i‖ ≤
      Real.exp (|q| * (τ * M))) ∧
    ∀ x : Fin 3 → ZMod T,
      ‖((chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
            ZMod.torusLift (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (τ * M)) / 2) ∧
      ‖((((chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k
            ZMod.torusLift (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (τ * M)) / 2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hĉ ⟨0, 0⟩)
  have hτ : 0 ≤ τ := (norm_nonneg _).trans ht
  have hR : ∀ l, |(((fun l ↦ t * (ĉ l : ℂ)) + C₀) l).im| ≤ τ * M := fun l ↦
    (abs_im_mul_ofReal_add_le t hĉ hC₀ l).trans (mul_le_mul_of_nonneg_right ht hM)
  exact ⟨fun x i ↦ norm_bondPhaseC_linkPhaseC_mul_exp_le_of_abs_im_le (ZMod.torusCast T) q hW hR
    le_rfl (mul_nonneg (abs_nonneg q) (mul_nonneg hτ hM)) s x i,
    fun x ↦ norm_chamberSitePhase_mul_exp_le_of_abs_im_le hL k q hW hR s x⟩

end AbelianGauge
