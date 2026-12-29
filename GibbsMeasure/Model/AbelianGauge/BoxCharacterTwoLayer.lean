/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterShift

/-!
# The exact two-layer expansion of a curvature character

[QED3, thm:diag-polynomial-reduction] at a curvature character `φ_β` (QED3.tex 31a47c5:3995–4019,
`Ψ = 1`, the consumer's `P`, :4077–4081), the exact half: the real shifts of
`exists_chamberFunctional_char_eq_shift` move the link exponent of `φ_β` onto the slab links of
the link plane `c = j₀ + ½` and leave the box slab integrand `V = V_{u₁} ⋯ V_{u_N}`; the exact
chain `IsBoxSlab.exists_shiftsTo_twoLayer` then expands `V` into two-layer box integrands with
integer shifts, the character `φ_{β+η}` riding inside the factor. On every torus injective on the
box and for every factor `Φ` entire and bounded on tubes (`exists_chamberFunctional_char_eq_sum_
twoLayer`),
`Z[Φ φ_β] = e^{‖η‖²/2 + ⟨β, η⟩} ∑_{x ∈ L} e^{⟨β + η, dₓ⟩} Z[Φ(F - i(η + dₓ)) φ_{β+η} x.1]`,
every `x.1` a two-layer box integrand at `c`. The tilted-law estimate is taken once on these
terms (next step). This is a REDUCTION at the curvature characters, not the source statement at
the class `𝒫`.

* `AbelianGauge.charFactor_shift_comp`: a character riding through a second shift.
* `AbelianGauge.exists_chamberFunctional_char_eq_sum_twoLayer`: the expansion.
* `AbelianGauge.exists_charTwoLayer_witness`: its hypothesis holds at a nonzero exponent whose
  link exponent is not on the slab (so the real shift is nonzero).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

section Factor

variable {Y : Type*} [Fintype Y]

/-- **A character rides through a second shift**: `Φ(F - iξ - iη) e^{i⟨χ, F - iξ⟩} =
e^{⟨χ, ξ⟩} Φ(F - i(η + ξ)) e^{i⟨χ, F⟩}`. -/
theorem charFactor_shift_comp (Φ : (Y → ℂ) → ℂ) (χ η ξ : Y → ℝ) (F : Y → ℂ) :
    Φ (fun y ↦ (F y - (ξ y : ℂ) * Complex.I) - (η y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (χ y : ℂ) * (F y - (ξ y : ℂ) * Complex.I)) =
      (Real.exp (∑ y, χ y * ξ y) : ℂ) * (Φ (fun y ↦ F y - ((η y + ξ y : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (χ y : ℂ) * F y)) := by
  have hF : (fun y ↦ (F y - (ξ y : ℂ) * Complex.I) - (η y : ℂ) * Complex.I) =
      fun y ↦ F y - ((η y + ξ y : ℝ) : ℂ) * Complex.I := funext fun y ↦ by
    push_cast
    ring
  rw [hF, mul_left_comm, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  push_cast
  linear_combination (-((χ y : ℂ) * (ξ y : ℂ))) * Complex.I_sq

end Factor

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character, exact form**
(QED3.tex 31a47c5:3804–3870 iterated, then :3995–4019 for the box integrands): for a plaquette
exponent `β` of `ℤ^{n+1}` on the planes `lo, …, lo + d + N₂ + 2` deep enough in the box, there are
a link cochain `U` (real single-plane shifts on the planes `lo + 1, …, lo + d + N₂ + 2`) with
`d*(β + dU)` on the slab links of the planes `j₀ = lo + d + 1`, `j₀ + 1`, and a list `L` of
two-layer box integrands at `j₀` with integer box shifts, chosen once on `ℤ^{n+1}`, such that on
every torus injective on the box (background agreeing with `τ₀`) and for every factor `Φ` entire
and bounded on tubes, with `η = dU` read on the torus and `dₓ` the torus reading of `x.2`,
`Z[Φ φ_β] = e^{‖η‖²/2 + ⟨β, η⟩} ∑_{x ∈ L} e^{⟨β + η, dₓ⟩} Z[Φ(F - i(η + dₓ)) φ_{β+η} x.1]`. -/
theorem exists_chamberFunctional_char_eq_sum_twoLayer [LinearOrder (BoxSpinor B s)]
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) (μ : Fin (n + 1)) (lo : ℤ) (d N₂ D : ℕ)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
      IsInnerIn B (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 2 * (d + 1 + N₂) + 4) σ.site) :
    ∃ (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
      (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
        (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))),
      (∀ b, U b ≠ 0 → lo + 1 ≤ b.site μ ∧ b.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
        (linkEquiv.symm b).2 ≠ μ ∧
          IsInnerIn B (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 2) b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U) b ≠
          0 → b ∈ boxSlabLinks B μ (lo + (d + 1 : ℕ)) 1
            (D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 1)) ∧
      (∀ x ∈ L, IsBoxTwoLayer B s μ (lo + 1 + d) D x.1) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
        (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
          τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ, Differentiable ℂ Φ →
        (∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
          ‖Φ F‖ ≤ C) →
        chamberFunctional p γ w ρ M τ r (fun c ↦
            (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) * Complex.exp (Complex.I *
              ∑ σ, ((boxPush B p β σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) • 1) =
          (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ^ 2) / 2 +
            ∑ σ, boxPush B p β σ * coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) :
              ℂ) *
          (L.map fun x ↦ (Real.exp (∑ σ, (boxPush B p β σ +
              coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) *
                coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)) σ) :
                  ℂ) *
            chamberFunctional p γ w ρ M τ r (fun c ↦
              (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
                  ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ +
                    coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)) σ :
                      ℝ) : ℂ) * Complex.I) *
                Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ +
                  coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) *
                    (fieldStrength _ r 1 c σ : ℂ))) • boxIntegrand p x.1 c)).sum := by
  obtain ⟨U, V, hU, hδ, hV, hid⟩ := exists_chamberFunctional_char_eq_shift (r := r) γ w ρ M τ₀
    hn μ lo (d + 1) N₂ (D + 8 * n + 4 + (d + N₂) * (4 * n + 7)) hβ
  have e : D + 8 * n + 4 + (d + N₂) * (4 * n + 7) + 1 =
      D + 8 * n + 5 + (d + 1 + N₂ - 1) * (4 * n + 7) := by
    rw [show d + 1 + N₂ - 1 = d + N₂ by omega]
    ring
  have hV' : IsBoxSlab B s μ (lo + 1) (d + 1 + N₂)
      (D + 8 * n + 5 + (d + 1 + N₂ - 1) * (4 * n + 7)) V := by
    rw [← e]
    exact hV
  obtain ⟨L, hL2, hL⟩ := hV'.exists_shiftsTo_twoLayer γ w ρ M τ₀ hγ hw hρ hn D d (by omega)
  refine ⟨U, L, hU, hδ, hL2, ?_⟩
  intro X _ _ _ _ p τ hp hτ hr Φ hΦ hΦb
  have hΨ : Differentiable ℂ fun F : CubicalCell X (Fin (n + 1)) 2 → ℂ ↦
      Φ (fun σ ↦ F σ -
        ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ +
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) * F σ) :=
    (differentiable_comp_sub_mul_I hΦ _).mul (by fun_prop)
  have hΨb : ∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ,
      (∀ σ, |(F σ).im| ≤ κ) →
        ‖Φ (fun σ ↦ F σ -
          ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) *
            Complex.I) *
        Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ +
          coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) * F σ)‖ ≤ C :=
    fun κ ↦ by
      obtain ⟨C, hC⟩ := exists_norm_comp_sub_mul_I_le hΦb
        (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U)) κ
      refine ⟨C * Real.exp (∑ σ, |boxPush B p β σ +
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ| * κ), fun F hF ↦ ?_⟩
      rw [norm_mul]
      exact mul_le_mul (hC F hF) (norm_cexp_I_mul_sum_le _ F hF) (norm_nonneg _)
        ((norm_nonneg _).trans (hC F hF))
  have h2 := hL X p τ hp hτ hr _ hΨ hΨb
  refine (hid X p τ hp hτ hr Φ hΦ hΦb).trans (congrArg (_ * ·) (h2.trans
    (congrArg List.sum (List.map_congr_left fun x _ ↦ ?_))))
  exact (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦
    (congrArg (· • boxIntegrand p x.1 c) (charFactor_shift_comp Φ
      (fun σ ↦ boxPush B p β σ + coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ)
      (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U))
      (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)))
      (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)))).trans (mul_smul _ _ _))).trans
    (chamberFunctional_smul p γ w ρ M τ r _ _)

/-- **The two-layer expansion of a curvature character is not void**: on `ℤ²` (`n = 1`, normal
direction `0`), the unit exponent `β ≠ 0` of the plaquette `(0; 0, 1)` in the box `[-18, 18]²`
satisfies the hypothesis of `exists_chamberFunctional_char_eq_sum_twoLayer` at `lo = 0`, `d = 0`,
`N₂ = 0`, `D = 0`, while `d*β = -1` at the link `0 → e₁` of the plane `0`, outside the slab of the
planes `1, 2`: every `U` with `d*(β + dU)` on that slab is NONZERO. -/
theorem exists_charTwoLayer_witness :
    ∃ (B : Finset (Fin (1 + 1) → ℤ)) (β : CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 2 → ℝ),
      β ≠ 0 ∧ (∀ σ, β σ ≠ 0 → (0 : ℤ) ≤ σ.site 0 ∧
        σ.site 0 ≤ 0 + ((0 + 1 : ℕ) : ℤ) + (0 : ℕ) + 1 ∧
        IsInnerIn B (0 + 8 * 1 + 4 + (0 + 0) * (4 * 1 + 7) + 2 * (0 + 1 + 0) + 4) σ.site) ∧
      ∀ U : CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 1 → ℝ,
        (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
          (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1 U)
            b ≠ 0 → b ∈ boxSlabLinks B 0 ((0 : ℤ) + ((0 + 1 : ℕ) : ℤ)) 1
              (0 + 8 * 1 + 4 + (0 + 0) * (4 * 1 + 7) + 1)) → U ≠ 0 := by
  classical
  have hd : codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
    change totalCodiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1))
      (extend 2 (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)))
        (0 : Fin (1 + 1) → ℤ) ({1} : Finset (Fin (1 + 1))) = -1
    rw [totalCodiff_apply,
      show (Finset.univ.filter fun j : Fin (1 + 1) ↦ j ∉ ({1} : Finset (Fin (1 + 1)))) = {0}
        from by decide, Finset.sum_singleton,
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      Pi.single_eq_of_ne (by decide), Pi.single_apply, ite_eq_left (by decide)]
    simp
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-18) 18,
    Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) 1, fun h ↦ by
      simpa using congrFun h (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)), fun σ hσ ↦ ?_,
    fun U hU hU0 ↦ ?_⟩
  · have hσ' : σ = plaquetteEquiv (0, ⟨(0, 1), by decide⟩) :=
      by_contra fun h ↦ hσ (Pi.single_eq_of_ne h _)
    subst hσ'
    refine ⟨le_rfl, by simp, fun v hv ↦ ?_⟩
    have hv' : ∀ i, -18 ≤ v i ∧ v i ≤ 18 := fun i ↦ abs_le.1 ((hv i).trans_eq (by norm_num))
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    simpa using hv' i
  · subst hU0
    simp only [map_zero, add_zero] at hU
    have h1 := (hU (linkEquiv (0, 1)) (by rw [hd]; norm_num)).1
    simp at h1

end AbelianGauge
