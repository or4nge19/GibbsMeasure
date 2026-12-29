/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxRealShift

/-!
# Real shifts of several planes past a box integrand

QED3.tex 31a47c5:3804–3870 (eq:diag-contour-identity with `P^{(u)} = P`) iterated over a list of
REAL shifts `u₁, …, u_N`, each on the spatial links of one coordinate plane, with pairwise
disjoint supports none of which the box integrand `y` reads: on every torus injective on the box
and for every factor `Φ` entire and bounded on tubes,
`Z[Φ(F) y] = e^{‖dU‖²/2} Z[Φ(F - i dU) e^{i⟨dU, F⟩} V_{u₁} ⋯ V_{u_N} y]`, `U = ∑ₗ uₗ`. The cross
terms `⟨du_l, du_l'⟩` of the successive steps make the constant exactly `e^{‖dU‖²/2}`.

* `AbelianGauge.exists_realShift_hypotheses`: the hypotheses of
  `chamberFunctional_boxIntegrand_realShift` hold at a NONZERO shift with a nonempty set of read
  links.
* `AbelianGauge.boxShiftListExp`: the product `V_{u₁} ⋯ V_{u_N}` of the box fermion shift factors.
* `AbelianGauge.exists_boxShiftListExp_mul_eq`: it is a box integrand over the supports.
* `AbelianGauge.chamberFunctional_boxIntegrand_realShiftList`: the iterated real shift.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

/-! ### Shifted factors -/

section Factor

variable {Y : Type*} [Fintype Y]

/-- `|e^{i⟨a, F⟩}| ≤ e^{∑ |a| κ}` on the tube `|Im F| ≤ κ`. -/
theorem norm_cexp_I_mul_sum_le (a : Y → ℝ) {κ : ℝ} (F : Y → ℂ) (hF : ∀ y, |(F y).im| ≤ κ) :
    ‖Complex.exp (Complex.I * ∑ y, (a y : ℂ) * F y)‖ ≤ Real.exp (∑ y, |a y| * κ) := by
  rw [Complex.norm_exp, Complex.I_mul_re, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Real.exp_le_exp.2 (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [Complex.im_ofReal_mul]
  calc -(a y * (F y).im) ≤ |a y * (F y).im| := neg_le_abs _
    _ = |a y| * |(F y).im| := abs_mul _ _
    _ ≤ |a y| * κ := mul_le_mul_of_nonneg_left (hF y) (abs_nonneg _)

/-- **The shifted factor `F ↦ Φ(F - iη) e^{i⟨η, F⟩}` is entire.** -/
theorem differentiable_shiftedFactor {Φ : (Y → ℂ) → ℂ} (hΦ : Differentiable ℂ Φ) (η : Y → ℝ) :
    Differentiable ℂ fun F : Y → ℂ ↦ Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ∑ y, (η y : ℂ) * F y) :=
  (differentiable_comp_sub_mul_I hΦ η).mul (by fun_prop)

/-- **The shifted factor `F ↦ Φ(F - iη) e^{i⟨η, F⟩}` is bounded on tubes.** -/
theorem exists_norm_shiftedFactor_le {Φ : (Y → ℂ) → ℂ}
    (hΦb : ∀ κ : ℝ, ∃ C, ∀ F : Y → ℂ, (∀ y, |(F y).im| ≤ κ) → ‖Φ F‖ ≤ C) (η : Y → ℝ)
    (κ : ℝ) : ∃ C, ∀ F : Y → ℂ, (∀ y, |(F y).im| ≤ κ) →
      ‖Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (η y : ℂ) * F y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_comp_sub_mul_I_le hΦb η κ
  refine ⟨C * Real.exp (∑ y, |η y| * κ), fun F hF ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC F hF) (norm_cexp_I_mul_sum_le η F hF) (norm_nonneg _)
    ((norm_nonneg _).trans (hC F hF))

/-- **Two successive shifts of a factor compose** (`η₁` first, `η₂` second, `η = η₂ + η₁`):
`Φ(F - iη₂ - iη₁) e^{i⟨η₁, F - iη₂⟩} e^{i⟨η₂, F⟩} = e^{⟨η₁, η₂⟩} Φ(F - iη) e^{i⟨η, F⟩}`. -/
theorem shiftedFactor_comp (Φ : (Y → ℂ) → ℂ) (η₁ η₂ η : Y → ℝ) (hη : ∀ y, η y = η₂ y + η₁ y)
    (F : Y → ℂ) :
    Φ (fun y ↦ (F y - (η₂ y : ℂ) * Complex.I) - (η₁ y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (η₁ y : ℂ) * (F y - (η₂ y : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * ∑ y, (η₂ y : ℂ) * F y) =
      (Real.exp (∑ y, η₁ y * η₂ y) : ℂ) * (Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (η y : ℂ) * F y)) := by
  have hF : (fun y ↦ (F y - (η₂ y : ℂ) * Complex.I) - (η₁ y : ℂ) * Complex.I) =
      fun y ↦ F y - (η y : ℂ) * Complex.I := funext fun y ↦ by
    rw [hη]
    push_cast
    ring
  rw [hF, mul_assoc, ← Complex.exp_add, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hη]
  push_cast
  linear_combination (-((η₁ y : ℂ) * (η₂ y : ℂ))) * Complex.I_sq

/-- The constants of two successive shifts: `e^{‖η‖²/2} = e^{‖η₁‖²/2} e^{‖η₂‖²/2} e^{⟨η₁, η₂⟩}`
for `η = η₂ + η₁`. -/
theorem exp_half_sum_sq_eq_of_add (η₁ η₂ η : Y → ℝ) (hη : ∀ y, η y = η₂ y + η₁ y) :
    Real.exp ((∑ y, η y ^ 2) / 2) = Real.exp ((∑ y, η₁ y ^ 2) / 2) *
      Real.exp ((∑ y, η₂ y ^ 2) / 2) * Real.exp (∑ y, η₁ y * η₂ y) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h : ∀ y, η y ^ 2 = η₁ y ^ 2 + η₂ y ^ 2 + 2 * (η₁ y * η₂ y) := fun y ↦ by
    rw [hη]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem exp_mul_exp_mul_exp_mul (A B C T : ℝ) (Z : ℂ)
    (h : Real.exp T = Real.exp A * Real.exp B * Real.exp C) :
    (Real.exp A : ℂ) * ((Real.exp B : ℂ) * ((Real.exp C : ℂ) * Z)) = (Real.exp T : ℂ) * Z := by
  rw [h]
  push_cast
  ring

end Factor

/-! ### The witness -/

/-- **The hypotheses of `chamberFunctional_boxIntegrand_realShift` hold at a NONZERO shift**
with a NONEMPTY set of read links: in the box `[-2, 2]³`, the unit shift of the link
`0 → e₁` on the plane `x₀ = 0` (spatial for `μ = 0`, at depth `2`), past an integrand reading the
link `0 → e₀`. -/
theorem exists_realShift_hypotheses :
    ∃ (B : Finset (Fin (2 + 1) → ℤ)) (Λ Λu : Set (CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1))
      (u : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1 → ℝ) (μ : Fin (2 + 1)) (m : ℤ),
      u ≠ 0 ∧ Λ.Nonempty ∧ (∀ b ∈ Λ, b.site ∈ B) ∧ (∀ b ∉ Λu, u b = 0) ∧
      (∀ b, u b ≠ 0 → b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 2 b.site) ∧
      ∀ b ∈ Λ, u b = 0 := by
  classical
  have hne : (linkEquiv (0, 0) : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1) ≠
      linkEquiv (0, 1) := linkEquiv.injective.ne (by simp)
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-2) 2, {linkEquiv (0, 0)}, {linkEquiv (0, 1)},
    Pi.single (linkEquiv (0, 1)) 1, 0, 0, fun h ↦ by simpa using congrFun h (linkEquiv (0, 1)),
    Set.singleton_nonempty _, ?_, fun b hb ↦ Pi.single_eq_of_ne hb _, fun b hb ↦ ?_, ?_⟩
  · rintro b rfl
    exact Fintype.mem_piFinset.2 fun i ↦ by simp
  · have hb' : b = linkEquiv (0, 1) := by
      by_contra h
      exact hb (Pi.single_eq_of_ne h _)
    subst hb'
    refine ⟨rfl, ?_, fun v hv ↦ ?_⟩
    · rw [Equiv.symm_apply_apply]
      decide
    · rw [show (linkEquiv (0, 1) : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1).site = 0 from
        rfl, zero_add]
      exact Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hv i))
  · rintro b rfl
    exact Pi.single_eq_of_ne hne _

/-! ### The product of the shift factors -/

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

omit [Fintype s] [DecidableEq s] in
theorem boxPush_zero {X : Type*} [AddCommGroup X] [DecidableEq X] {k : ℕ}
    (p : (Fin (n + 1) → ℤ) →+ X) :
    boxPush B p (0 : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → ℝ) = 0 :=
  funext fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ rfl

variable (r) in
/-- **The product of the box fermion shift factors** `V_{u₁} ⋯ V_{u_N}` ([LP1,
eq:diag-shift-fermion-polynomial]) of a list of real shifts, each with coefficients in the links
of its support (`q = 2π/r`). -/
def boxShiftListExp [LinearOrder (BoxSpinor B s)]
    (us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)) :
    ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) :=
  (us.map fun u ↦ mapRingHom (BoxLinks n r (Function.support u)).subtype
    (boxShiftExp γ w ρ τ₀ r (B := B) (Λ := Function.support u) (2 * Real.pi / r) (η := u)
      fun _ hb ↦ Function.notMem_support.1 hb)).prod

theorem boxShiftListExp_nil [LinearOrder (BoxSpinor B s)] :
    boxShiftListExp γ w ρ τ₀ r (B := B) [] = 1 := rfl

theorem boxShiftListExp_cons [LinearOrder (BoxSpinor B s)]
    (u : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)) :
    boxShiftListExp γ w ρ τ₀ r (B := B) (u :: us) =
      mapRingHom (BoxLinks n r (Function.support u)).subtype
        (boxShiftExp γ w ρ τ₀ r (B := B) (Λ := Function.support u) (2 * Real.pi / r) (η := u)
          fun _ hb ↦ Function.notMem_support.1 hb) *
      boxShiftListExp γ w ρ τ₀ r us := rfl

/-- **The product of the shift factors times a box integrand is a box integrand** with
coefficients in any links `Λ'` containing those of the integrand and the supports of the shifts,
generated by any fields `Q'` containing those of the integrand and the fields over the box spinors
whose bond of type `n + 1` lies over the support of a shift. -/
theorem exists_boxShiftListExp_mul_eq [LinearOrder (BoxSpinor B s)]
    (us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ))
    {Λ Λ' : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)} (hΛ : Λ ⊆ Λ')
    (hus : ∀ u ∈ us, ∀ b, u b ≠ 0 → b ∈ Λ') {Q Q' : Set (BoxSpinor B s ×ₗ Fin 2)}
    (hQ : Q ⊆ Q') (hQ' : ∀ u ∈ us, ∀ q : BoxSpinor B s ×ₗ Fin 2,
      u (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1) ≠ 0 → q ∈ Q')
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) :
    ∃ y' ∈ boxFields B s Λ' Q', mapRingHom (BoxLinks n r Λ').subtype y' =
      boxShiftListExp γ w ρ τ₀ r us * mapRingHom (BoxLinks n r Λ).subtype y := by
  induction us with
  | nil =>
    exact (exists_boxFields_of_subset hΛ hy).elim fun y' h ↦
      ⟨y', boxFields_mono (fun q hq ↦ hQ hq) h.1, h.2.trans (one_mul _).symm⟩
  | cons u us ih =>
    refine (ih (fun u' hu' ↦ hus u' (List.mem_cons_of_mem _ hu'))
      (fun u' hu' ↦ hQ' u' (List.mem_cons_of_mem _ hu'))).elim fun y₁ h₁ ↦ ?_
    have hu : u ∈ u :: us := by simp
    have hsub : Function.support u ⊆ Λ' := fun b hb ↦ hus u hu b (Function.mem_support.1 hb)
    have hV := boxShiftExp_mem γ w ρ (τ₀ := τ₀) (r := r) (B := B) (Λ := Function.support u)
      (2 * Real.pi / r) (η := u) fun _ hb ↦ Function.notMem_support.1 hb
    refine (exists_boxFields_of_subset hsub hV).elim fun v hv ↦ ?_
    have hQu : ∀ q ∈ {q : BoxSpinor B s ×ₗ Fin 2 |
        u (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1) ≠ 0}, q ∈ Q' :=
      fun q hq ↦ hQ' u hu q hq
    exact ⟨v * y₁, mul_mem (boxFields_mono hQu hv.1) h₁.1, (map_mul _ v y₁).trans
      ((congrArg₂ (· * ·) hv.2 h₁.2).trans ((mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (boxShiftListExp_cons γ w ρ τ₀ u us).symm)))⟩

/-! ### The iterated real shift -/

/-- **Real shifts of several planes past a box integrand that reads none of them** (QED3.tex
31a47c5:3804–3870, eq:diag-contour-identity with `P^{(u)} = P`, iterated): for a list of real
cochains `u₁, …, u_N`, each on the spatial links of one plane deep in the box, with pairwise
disjoint supports, and a box integrand `y` whose coefficients read only links where every `uₗ`
vanishes, on every torus injective on the box (background agreeing with `τ₀`) and for every `Φ`
entire and bounded on tubes,
`Z[Φ(F) y] = e^{‖dU‖²/2} Z[Φ(F - i dU) e^{i⟨dU, F⟩} V_{u₁} ⋯ V_{u_N} y]`, `U = ∑ₗ uₗ`. -/
theorem chamberFunctional_boxIntegrand_realShiftList [LinearOrder (BoxSpinor B s)] (hn : 0 < n)
    (us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ))
    (hus : ∀ u ∈ us, ∃ (μ : Fin (n + 1)) (m : ℤ), ∀ b, u b ≠ 0 →
      b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 2 b.site)
    (hdisj : us.Pairwise fun u u' ↦ ∀ b, u b = 0 ∨ u' b = 0)
    {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)} (hΛ : ∀ b ∈ Λ, b.site ∈ B)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) (hΛus : ∀ u ∈ us, ∀ b ∈ Λ, u b = 0)
    {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
    {τ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b) (hr : 0 < r)
    {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ} (hΦ : Differentiable ℂ Φ)
    (hΦb : ∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
      ‖Φ F‖ ≤ C) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) •
        boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
      (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum) σ ^ 2) /
          2) : ℂ) *
        chamberFunctional p γ w ρ M τ r (fun c ↦
          (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
              ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum) σ : ℝ) : ℂ) *
                Complex.I) *
            Complex.exp (Complex.I * ∑ σ, ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1
              (boxPush B p us.sum) σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) •
          boxIntegrand p (boxShiftListExp γ w ρ τ₀ r us *
            mapRingHom (BoxLinks n r Λ).subtype y) c) := by
  classical
  induction us with
  | nil =>
    simp [boxShiftListExp_nil, boxPush_zero]
  | cons u us ih =>
    have hmem : ∀ u' ∈ us, u' ∈ u :: us := fun u' hu' ↦ List.mem_cons_of_mem _ hu'
    have h1 := ih (fun u' hu' ↦ hus u' (hmem u' hu')) (List.Pairwise.of_cons hdisj)
      (fun u' hu' ↦ hΛus u' (hmem u' hu'))
    have hΛ' : ∀ b ∈ Λ ∪ {b | ∃ u' ∈ us, u' b ≠ 0}, b.site ∈ B := by
      rintro b (hb | ⟨u', hu', hb⟩)
      · exact hΛ b hb
      · exact (hus u' (hmem u' hu')).elim fun _ h ↦ h.elim fun _ h ↦ (h b hb).2.2.mem
    have hdisj' : ∀ b ∈ Λ ∪ {b | ∃ u' ∈ us, u' b ≠ 0}, u b = 0 := by
      rintro b (hb | ⟨u', hu', hb⟩)
      · exact hΛus u (by simp) b hb
      · exact ((List.pairwise_cons.1 hdisj).1 u' hu' b).resolve_right hb
    -- the integrand after the shifts of `us`
    refine (exists_boxShiftListExp_mul_eq γ w ρ τ₀ us
      (Λ' := Λ ∪ {b | ∃ u' ∈ us, u' b ≠ 0}) Set.subset_union_left
      (fun u' hu' b hb ↦ Or.inr ⟨u', hu', hb⟩)
      (Q' := Q ∪ {q | ∃ u' ∈ us,
        u' (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1) ≠ 0})
      Set.subset_union_left (fun u' hu' q hq ↦ Or.inr ⟨u', hu', hq⟩) hy).elim fun y₁ h₁ ↦
      (hus u (by simp)).elim fun μ h ↦ h.elim fun m hu ↦ ?_
    have h2 := chamberFunctional_boxIntegrand_realShift γ w ρ M τ₀ hn hΛ' h₁.1
      (Λu := Function.support u) (fun _ hb ↦ Function.notMem_support.1 hb) hu hdisj' hp hτ hr
      (differentiable_shiftedFactor hΦ
        (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum)))
      (exists_norm_shiftedFactor_le hΦb
        (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum)))
    have hη : ∀ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p (u :: us).sum) σ =
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ +
          coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum) σ := fun σ ↦ by
      rw [List.sum_cons, boxPush_add, map_add, Pi.add_apply]
    have hprod : mapRingHom (BoxLinks n r (Function.support u)).subtype
        (boxShiftExp γ w ρ τ₀ r (B := B) (Λ := Function.support u) (2 * Real.pi / r)
          (η := u) fun _ hb ↦ Function.notMem_support.1 hb) *
        mapRingHom (BoxLinks n r (Λ ∪ {b | ∃ u' ∈ us, u' b ≠ 0})).subtype y₁ =
          boxShiftListExp γ w ρ τ₀ r (u :: us) * mapRingHom (BoxLinks n r Λ).subtype y :=
      (congrArg (_ * ·) h₁.2).trans ((mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (boxShiftListExp_cons γ w ρ τ₀ u us).symm))
    have h3 := (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦
      (congrArg₂ (fun z Z ↦ z • boxIntegrand p Z c)
        (shiftedFactor_comp Φ _ _ _ hη (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ))) hprod).trans
          (mul_smul _ _ _))).trans (chamberFunctional_smul p γ w ρ M τ r _ _)
    have h4 := congrArg (fun Z ↦ chamberFunctional p γ w ρ M τ r fun c ↦
      (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
        ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum) σ : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp (Complex.I * ∑ σ, ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1
          (boxPush B p us.sum) σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) •
            boxIntegrand p Z c) h₁.2.symm
    refine h1.trans ((congrArg (fun Z ↦ (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1
      (boxPush B p us.sum) σ ^ 2) / 2) : ℂ) * Z) (h4.trans (h2.trans (congrArg (fun Z ↦
        (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ ^ 2) / 2) :
          ℂ) * Z) h3)))).trans ?_)
    exact exp_mul_exp_mul_exp_mul _ _ _ _ _ (exp_half_sum_sq_eq_of_add _ _ _ hη)

end AbelianGauge
