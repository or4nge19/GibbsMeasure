/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxPlane

/-!
# The exact shift expansion of a box integrand

QED3.tex 31a47c5:3882–3891 (eq:diag-outer-identity): "The construction is on the infinite
lattice; the same relation holds for every `Φ` entire in the plaquette variables and bounded on
each tube `|Im F_σ| ≤ r` for all `σ`, `r > 0`, and every torus containing the fixed enlarged
support box." Such relations compose exactly: a factor `Φ(F - iη)` is again entire and bounded on
tubes, and the shifts add. The error of the tilted law (eq:diag-shifted-tilt,
eq:diag-outer-error) can then be taken once, at the end of a chain, where it needs a priori bounds
only for the final polynomials; and a curvature character `φ_β` rides along inside `Φ`.

* `AbelianGauge.BoxShiftsTo y L`: on every torus injective on the box whose background agrees with
  `τ₀` on the links based in it, for every `Φ` entire and bounded on tubes,
  `Z[Φ(F) y] = ∑_{x ∈ L} Z[Φ(F - i d uₓ) x.1]`, `uₓ = (2π/r) κₓ` the torus reading of the box
  shift `κₓ = x.2`.
* `BoxShiftsTo.refl`, `BoxShiftsTo.of_boxEquiv` and `BoxShiftsTo.bind` (the exact composition:
  the shifts add).
* `BoxShiftsTo.boxReducesTo`: an exact expansion is a reduction `BoxReducesTo y (∑ₓ x.1) L` in
  every tilted law (`norm_chamberFunctional_exp_shift_sub_le`).
* `differentiable_comp_sub_mul_I`, `exists_norm_comp_sub_mul_I_le`: a shifted factor is again
  entire and bounded on tubes.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

/-! ### Shifted bosonic factors -/

section Factor

variable {Y : Type*} [Finite Y] {Φ : (Y → ℂ) → ℂ}

/-- **A shifted entire factor is entire**: `F ↦ Φ(F - iη)`. -/
theorem differentiable_comp_sub_mul_I (hΦ : Differentiable ℂ Φ) (η : Y → ℝ) :
    Differentiable ℂ fun F : Y → ℂ ↦ Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) := by
  have := Fintype.ofFinite Y
  exact hΦ.comp (differentiable_id.sub_const fun y ↦ (η y : ℂ) * Complex.I)

/-- **A shifted factor bounded on tubes is bounded on tubes**: `F ↦ Φ(F - iη)`. -/
theorem exists_norm_comp_sub_mul_I_le
    (hΦb : ∀ κ : ℝ, ∃ C, ∀ F : Y → ℂ, (∀ y, |(F y).im| ≤ κ) → ‖Φ F‖ ≤ C) (η : Y → ℝ) (κ : ℝ) :
    ∃ C, ∀ F : Y → ℂ, (∀ y, |(F y).im| ≤ κ) →
      ‖Φ (fun y ↦ F y - (η y : ℂ) * Complex.I)‖ ≤ C := by
  have := Fintype.ofFinite Y
  obtain ⟨C, hC⟩ := hΦb (κ + ∑ y, |η y|)
  refine ⟨C, fun F hF ↦ hC _ fun y ↦ ?_⟩
  have h1 : (F y - (η y : ℂ) * Complex.I).im = (F y).im - η y := by simp
  rw [h1]
  exact (abs_sub _ _).trans (add_le_add (hF y)
    (Finset.single_le_sum (fun y _ ↦ abs_nonneg (η y)) (Finset.mem_univ y)))

end Factor

/-- **A list of norms of differences**: `‖∑ₓ aₓ - ∑ₓ bₓ‖ ≤ ∑ₓ cₓ` when `‖aₓ - bₓ‖ ≤ cₓ`. -/
theorem norm_list_sum_map_sub_le {α E : Type*} [SeminormedAddCommGroup E] (L : List α)
    (a b : α → E) (c : α → ℝ) (h : ∀ x ∈ L, ‖a x - b x‖ ≤ c x) :
    ‖(L.map a).sum - (L.map b).sum‖ ≤ (L.map c).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun x' hx' ↦ h x' (List.mem_cons_of_mem _ hx')))

/-- **The sum over a bound list**: `∑_{flatMap} g = ∑ₓ ∑_{f x} g`. -/
theorem list_sum_map_flatMap {α β E : Type*} [AddCommMonoid E] (L : List α) (f : α → List β)
    (g : β → E) : ((L.flatMap f).map g).sum = (L.map fun x ↦ ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

omit [Fintype s] [DecidableEq s] in
/-- **A box integrand of a list sum is the list sum of the box integrands.** -/
theorem boxIntegrand_list_sum {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p L.sum c = (L.map fun y ↦ boxIntegrand p y c).sum := by
  induction L with
  | nil => simp [boxIntegrand]
  | cons y L ih => rw [List.sum_cons, boxIntegrand_add, ih, List.map_cons, List.sum_cons]

/-- **The chamber functional of a bounded factor times a list sum of box integrands.** -/
theorem chamberFunctional_smul_boxIntegrand_list_sum {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p L.sum c) =
      (L.map fun y ↦ chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p y c)).sum := by
  induction L with
  | nil =>
    have h0 : (fun c ↦ Φ c • boxIntegrand p ([] : List (ExteriorAlgebra (BoxCoeff n r)
        (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))).sum c) = (0 : ℂ) • fun _ ↦
          (0 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := by
      funext c
      simp [boxIntegrand]
    rw [h0, chamberFunctional_smul, zero_mul]
    simp
  | cons y L ih =>
    have hsplit : (fun c ↦ Φ c • boxIntegrand p (y :: L).sum c) =
        (fun c ↦ Φ c • boxIntegrand p y c) + fun c ↦ Φ c • boxIntegrand p L.sum c := by
      funext c
      rw [List.sum_cons, boxIntegrand_add, smul_add, Pi.add_apply]
    rw [hsplit, chamberFunctional_add p γ w ρ M τ r
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC y)
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC L.sum), ih, List.map_cons, List.sum_cons]

/-- **The exact shift expansion of a box integrand** (QED3.tex 31a47c5:3882–3891,
eq:diag-outer-identity, iterated): on every torus `p` injective on the box `B` whose background
agrees with `τ₀` on the links based in the box, for every factor `Φ` of the field strength entire
and bounded on tubes, `Z[Φ(F) y] = ∑_{x ∈ L} Z[Φ(F - i d uₓ) x.1]`, `uₓ = (2π/r) κₓ` the torus
reading of the box shift `κₓ = x.2`. -/
def BoxShiftsTo (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
    (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
    ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ, Differentiable ℂ Φ →
    (∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
      ‖Φ F‖ ≤ C) →
    chamberFunctional p γ w ρ M τ r (fun c ↦
        Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) • boxIntegrand p y c) =
      (L.map fun x ↦ chamberFunctional p γ w ρ M τ r (fun c ↦
        Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
          ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (boxPush B p x.2)) σ : ℝ) :
            ℂ) * Complex.I) • boxIntegrand p x.1 c)).sum

/-- **The trivial expansion.** -/
theorem BoxShiftsTo.refl
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    BoxShiftsTo γ w ρ M τ₀ y [(y, 0)] := by
  intro X _ _ _ _ p τ _ _ _ Φ _ _
  have h0 : intShift r (boxPush B p (0 : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)) =
      0 := by
    funext b
    simp [intShift, boxPush]
  simp [h0]

variable {γ w ρ M τ₀} in
/-- **An exact identity on every torus is a trivial expansion.** -/
theorem BoxShiftsTo.of_boxEquiv
    {y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (h : BoxEquiv γ w ρ M τ₀ y y') : BoxShiftsTo γ w ρ M τ₀ y [(y', 0)] := by
  intro X _ _ _ _ p τ hp hτ hr Φ hΦ hΦb
  obtain ⟨C, hC⟩ := hΦb 0
  rw [h X p τ hp hτ hr (fun c ↦ Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)))
    (hΦ.continuous.measurable.comp (measurable_fieldStrength_complex p))
    ⟨C, fun c ↦ hC _ fun σ ↦ by simp⟩]
  exact BoxShiftsTo.refl γ w ρ M τ₀ y' X p τ hp hτ hr Φ hΦ hΦb

omit [Fintype s] [DecidableEq s] in
theorem intShift_boxPush_add {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (κ κ' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    intShift r (boxPush B p (κ + κ')) =
      intShift r (boxPush B p κ) + intShift r (boxPush B p κ') := by
  funext b
  simp only [boxPush_add, intShift, Pi.add_apply]
  push_cast
  ring

variable {γ w ρ M τ₀} in
/-- **The exact composition of shift expansions**: expanding every term of an expansion again
gives an expansion of the terms of the second expansions, with the shifts added. -/
theorem BoxShiftsTo.bind
    {y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h : BoxShiftsTo γ w ρ M τ₀ y L)
    {L' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) →
      List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
        (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h' : ∀ x ∈ L, BoxShiftsTo γ w ρ M τ₀ x.1 (L' x)) :
    BoxShiftsTo γ w ρ M τ₀ y (L.flatMap fun x ↦ (L' x).map fun z ↦ (z.1, x.2 + z.2)) := by
  intro X _ _ _ _ p τ hp hτ hr Φ hΦ hΦb
  rw [h X p τ hp hτ hr Φ hΦ hΦb, list_sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  rw [h' x hx X p τ hp hτ hr _ (differentiable_comp_sub_mul_I hΦ _)
    (exists_norm_comp_sub_mul_I_le hΦb _), List.map_map]
  refine congrArg List.sum (List.map_congr_left fun z _ ↦ ?_)
  simp only [Function.comp_apply, intShift_boxPush_add, map_add, Pi.add_apply]
  congr 1
  funext c
  congr 2
  funext σ
  push_cast
  ring

variable {γ w ρ M τ₀} in
/-- **An expansion over a finite family**: an identity `Z[Φ(F) y] = ∑ₐ Z[Φ(F - i d uₐ) Yₐ]` on
every torus, for every entire factor bounded on tubes, is the expansion of `y` into the list of the
`(Yₐ, κₐ)`. -/
theorem BoxShiftsTo.ofFn
    {y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)} {m : ℕ}
    (Y : Fin m → ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (κ : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (h : ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
      [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
      (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
      (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
        τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
      ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ, Differentiable ℂ Φ →
      (∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
        ‖Φ F‖ ≤ C) →
      chamberFunctional p γ w ρ M τ r (fun c ↦
          Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) • boxIntegrand p y c) =
        ∑ a, chamberFunctional p γ w ρ M τ r (fun c ↦
          Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
            ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (boxPush B p (κ a))) σ :
              ℝ) : ℂ) * Complex.I) • boxIntegrand p (Y a) c)) :
    BoxShiftsTo γ w ρ M τ₀ y (List.ofFn fun a ↦ (Y a, κ a)) := by
  intro X _ _ _ _ p τ hp hτ hr Φ hΦ hΦb
  rw [h X p τ hp hτ hr Φ hΦ hΦb, List.map_ofFn, List.sum_ofFn]
  rfl

variable {γ w ρ M τ₀} in
/-- **An exact expansion is a reduction** ([LP1, eq:diag-outer-error]): if `y` expands exactly
into the terms `x.1` with the box shifts `x.2`, then in every tilted law `y` reduces to `∑ₓ x.1`
up to the outer error of the list (`norm_chamberFunctional_exp_shift_sub_le` on each term). -/
theorem BoxShiftsTo.boxReducesTo [LinearOrder (BoxSpinor B s)]
    {y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h : BoxShiftsTo γ w ρ M τ₀ y L) : BoxReducesTo γ w ρ M τ₀ y (L.map Prod.fst).sum L := by
  intro X _ _ _ _ p τ hp hτ hr cV t ht Bd hB
  set Z₁ := chamberFunctional p γ w ρ M τ r (fun c ↦
    NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
      (fieldStrength _ r 1 c) • (1 : ExteriorAlgebra ℂ
        (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) with hZ₁
  have hex := h X p τ hp hτ hr _ (differentiable_cexp_mul_charExprExt cV t)
    (exists_norm_cexp_mul_charExprExt_le cV t)
  simp only [cexp_mul_charExprExt_ofReal, cexp_mul_charExprExt_sub_mul_I] at hex
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  have hsum := chamberFunctional_smul_boxIntegrand_list_sum γ w ρ M p τ hr hΦm
    (fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _) (L.map Prod.fst)
  rw [List.map_map] at hsum
  have hB0 : ∀ x ∈ L, 0 ≤ Bd (boxIntegrand p x.1) := fun x hx ↦ (norm_nonneg _).trans
    (hB _ (List.mem_map.2 ⟨x, hx, rfl⟩) 0 (zero_mem _))
  have hE : ∀ x ∈ L, 0 ≤ Real.exp (t * AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p (Pi.single μ 1)) 1
        (intShift r (boxPush B p x.2)))) cV - cV)) - 1 := fun x _ ↦
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg ht (AddMonoidAlgebra.l1Norm_nonneg _)))
  rw [outerError, List.map_map]
  unfold tiltedValue
  rw [hex, hsum, ← hZ₁]
  by_cases hZ : Z₁ = 0
  · rw [hZ]
    simp only [div_zero, sub_zero, norm_zero]
    exact List.sum_nonneg fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (hE x hx) (hB0 x hx)
  have hZpos : 0 < ‖Z₁‖ := norm_pos_iff.2 hZ
  rw [← sub_div, norm_div, div_le_iff₀ hZpos, ← List.sum_map_mul_right]
  refine norm_list_sum_map_sub_le L _ _ _ fun x hx ↦ ?_
  simp only [Function.comp_apply, pushOuter]
  refine (norm_chamberFunctional_exp_shift_sub_le p γ w ρ M τ
    (integrable_boxIntegrand p γ w ρ M τ hr (Φ := fun _ ↦ 1) measurable_const
      (C := 1) (fun _ ↦ by simp) x.1 |>.congr (Filter.Eventually.of_forall fun c ↦ by simp))
    cV _ ht (B := Bd (boxIntegrand p x.1) * ‖Z₁‖) fun β hβ ↦ ?_).trans_eq (by ring)
  have := hB _ (List.mem_map.2 ⟨x, hx, rfl⟩) β hβ
  rw [norm_div] at this
  exact (div_le_iff₀ hZpos).1 this

variable {γ w ρ M τ₀} in
/-- **An exact expansion over a finite family is a reduction to the sum of the family.** -/
theorem BoxShiftsTo.boxReducesTo_sum [LinearOrder (BoxSpinor B s)]
    {y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)} {m : ℕ}
    {Y : Fin m → ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {κ : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ}
    (h : BoxShiftsTo γ w ρ M τ₀ y (List.ofFn fun a ↦ (Y a, κ a))) :
    BoxReducesTo γ w ρ M τ₀ y (∑ a, Y a) (List.ofFn fun a ↦ (Y a, κ a)) := by
  have e : ((List.ofFn fun a ↦ (Y a, κ a)).map Prod.fst).sum = ∑ a, Y a := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  exact e ▸ h.boxReducesTo

end AbelianGauge
