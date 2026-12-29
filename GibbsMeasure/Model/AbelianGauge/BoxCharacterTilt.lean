/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterTwoLayer
public import GibbsMeasure.Model.AbelianGauge.DiagonalIsometryApriori

/-!
# The tilted-law estimate of the two-layer reduction of a curvature character

[QED3, thm:diag-polynomial-reduction] at a curvature character `P = φ_β` (QED3.tex
31a47c5:3986–4024; the consumer's `P`, :4077–4081), the estimate. The exact expansion
`exists_chamberFunctional_char_eq_sum_twoLayer` gives, on every torus and for every factor `Φ`
entire and bounded on tubes, `Z[Φ φ_β] = K ∑ₓ e^{⟨χ, dₓ⟩} Z[Φ(F - i(η + dₓ)) φ_χ x.1]`,
`η = dU`, `χ = β + η`, `K = e^{‖η‖²/2 + ⟨β, η⟩}`, every `x.1` a two-layer box integrand. At
`Φ = e^{tV}` each shifted factor is the shifted tilt `e^{tV^{[η + dₓ]}}` (eq:diag-shifted-tilt),
and the error is taken once, on the final terms (eq:diag-outer-error), with the a priori bounds at
the characters `φ_{β' + χ}` (eq:diag-polynomial-apriori):
`|μ^t(φ_β) - μ^t(Y_P)| ≤ C t`, `Y_P = K ∑ₓ e^{⟨χ, dₓ⟩} φ_χ x.1`.

* `boxCurvatureChar`, `boxCharExp`, `boxCharShift`, `boxCharTwoLayer`: the torus readings of
  `φ_β`, of `χ`, of the shift `η + dₓ` and of `Y_P`; `tiltedValue_boxCharTwoLayer`:
  `μ^t(Y_P) = K ∑ₓ e^{⟨χ, dₓ⟩} μ^t(φ_χ x.1)`.
* `norm_tiltedValue_sub_list_sum_le`, `exists_norm_tiltedValue_sub_list_sum_le_mul`: the estimate
  of an exact shift identity, on one torus and on a volume sequence.
* `exists_charTwoLayer_norm_sub_le_mul`: the estimate on every volume sequence with bounded
  shifted differences and a priori bounds; `exists_charTwoLayer_norm_sub_le_mul_arrayTilt`: for the
  periodic array tilt under `BoxApriori`; `exists_charTwoLayer_norm_sub_le_mul_diagTorus`: on `D_i`
  with no remaining hypothesis on the laws.
* `exists_charTwoLayer_witness_three`: on `ℤ³` the hypothesis on `β` holds at a nonzero exponent
  whose link exponent is off the slab (every admissible `U` is nonzero).

This is a REDUCTION at the curvature characters (`Ψ = 1`), not the source statement at the class
`𝒫` (real `δ_a` with fermions).
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

/-! ### Torus readings of real box cochains -/

section Push

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {X : Type*} [AddCommGroup X] [DecidableEq X]

/-- **The torus reading of a real box cochain is bounded by its `ℓ¹` mass over the box.** -/
theorem abs_boxPush_real_le {k : ℕ} (p : (Fin (n + 1) → ℤ) →+ X)
    (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → ℝ) (c : CubicalCell X (Fin (n + 1)) k) :
    |boxPush B p f c| ≤ ∑ x ∈ B, ∑ I, |f ⟨x, I⟩| := by
  unfold boxPush
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans (sum_le_sum fun x _ ↦ ?_))
  exact single_le_sum (f := fun I ↦ |f ⟨x, I⟩|) (fun _ _ ↦ abs_nonneg _) (mem_univ c.dirs)

/-- **The torus reading of a box cochain lives over the image of the box.** -/
theorem exists_mem_eq_site_of_boxPush_ne_zero {k : ℕ} {R : Type*} [AddCommMonoid R]
    (p : (Fin (n + 1) → ℤ) →+ X) (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R)
    {c : CubicalCell X (Fin (n + 1)) k} (hc : boxPush B p f c ≠ 0) : ∃ x ∈ B, p x = c.site := by
  obtain ⟨x, hx, -⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

/-- **The torus reading of a plaquette cochain of the box lives on the image of
`boxShiftCells B`.** -/
theorem mem_image_boxShiftCells_of_boxPush_ne_zero {R : Type*} [AddCommMonoid R]
    (p : (Fin (n + 1) → ℤ) →+ X) (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → R)
    {σ : CubicalCell X (Fin (n + 1)) 2} (hσ : boxPush B p f σ ≠ 0) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) := by
  obtain ⟨x, hx, hxσ⟩ := exists_mem_eq_site_of_boxPush_ne_zero p f hσ
  have h : p (x + (none : Option (Fin (n + 1))).elim 0 fun j ↦ -Pi.single j 1) = σ.site := by
    simpa using hxσ
  exact mem_image.2 ⟨_, mem_boxShiftCells hx none σ.dirs, CubicalCell.ext h rfl⟩

/-- **The curl of a torus link cochain living over the image of the box lives near the box**:
if `u` vanishes at the links based off `p B`, then `du` vanishes off the image of
`boxShiftCells B`. -/
theorem mem_image_boxShiftCells_of_coboundary_ne_zero (p : (Fin (n + 1) → ℤ) →+ X)
    {u : CubicalCell X (Fin (n + 1)) 1 → ℝ}
    (hu : ∀ (z : X) (μ : Fin (n + 1)), u (linkEquiv (z, μ)) ≠ 0 → ∃ x ∈ B, p x = z)
    {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ ≠ 0) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) := by
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective σ
  rw [coboundary_one_apply _ _ h] at hσ
  have hmem : ∀ x ∈ B, ∀ o : Option (Fin (n + 1)),
      p (x + o.elim 0 (fun j ↦ -Pi.single j 1)) = y →
        plaquetteEquiv (y, ⟨(μ, ν), h⟩) ∈ (boxShiftCells B).image (RandomField.torusCell p 2) :=
    fun x hx o hxo ↦ mem_image.2 ⟨_, mem_boxShiftCells hx o _, CubicalCell.ext hxo rfl⟩
  by_cases h1 : u (linkEquiv (y, μ)) = 0
  · by_cases h2 : u (linkEquiv (y + p (Pi.single μ 1), ν)) = 0
    · by_cases h3 : u (linkEquiv (y + p (Pi.single ν 1), μ)) = 0
      · by_cases h4 : u (linkEquiv (y, ν)) = 0
        · exact absurd (by rw [h1, h2, h3, h4]; ring) hσ
        · obtain ⟨x, hx, hxy⟩ := hu y ν h4
          exact hmem x hx none (by simpa using hxy)
      · obtain ⟨x, hx, hxy⟩ := hu _ μ h3
        exact hmem x hx (some ν) (by simp [map_add, map_neg, hxy])
    · obtain ⟨x, hx, hxy⟩ := hu _ ν h2
      exact hmem x hx (some μ) (by simp [map_add, map_neg, hxy])
  · obtain ⟨x, hx, hxy⟩ := hu y μ h1
    exact hmem x hx none (by simpa using hxy)

/-- **The curl of the torus reading of a real box link cochain lives near the box.** -/
theorem mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero (p : (Fin (n + 1) → ℤ) →+ X)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (boxPush B p U) σ ≠ 0) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) :=
  mem_image_boxShiftCells_of_coboundary_ne_zero p (fun _ _ hz ↦
    exists_mem_eq_site_of_boxPush_ne_zero p U hz) hσ

end Push

/-! ### Elementary bounds -/

section Bounds

/-- **A sum of a function vanishing off the image of a finite set** `T` and bounded by `b` is
bounded by `|T| b`. -/
theorem abs_sum_le_card_mul_of_mem_image {Y Z : Type*} [Fintype Y] [DecidableEq Y]
    (T : Finset Z) (q : Z → Y) {f : Y → ℝ} {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ y, |f y| ≤ b)
    (hf : ∀ y, f y ≠ 0 → y ∈ T.image q) : |∑ y, f y| ≤ T.card * b := by
  rw [← sum_subset (subset_univ (T.image q)) fun y _ hy ↦ by_contra fun h ↦ hy (hf y h)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun y _ ↦ hb y).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_image_le) hb0

/-- **The per-term outer error is `O(t)`**: `a (e^{t l} - 1) K ≤ A (e^C - 1) K t` for
`0 ≤ a ≤ A`, `0 ≤ l ≤ C`, `0 ≤ K`, `0 ≤ t ≤ 1`. -/
theorem mul_exp_mul_sub_one_mul_le {a A l C K t : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ A) (hl0 : 0 ≤ l)
    (hl : l ≤ C) (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a * ((Real.exp (t * l) - 1) * K) ≤ A * ((Real.exp C - 1) * K) * t := by
  have h2 : Real.exp (t * l) - 1 ≤ (Real.exp C - 1) * t :=
    (sub_le_sub_right (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hl ht0).trans_eq
      (mul_comm _ _))) 1).trans (RandomField.exp_mul_sub_one_le ht0 ht1)
  have h3 : 0 ≤ Real.exp (t * l) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg ht0 hl0))
  calc a * ((Real.exp (t * l) - 1) * K) ≤ A * (((Real.exp C - 1) * t) * K) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right h2 hK) (mul_nonneg h3 hK) (ha0.trans ha)
    _ = A * ((Real.exp C - 1) * K) * t := by ring

/-- **A character times a character**: `(E φ_β)(F) (φ_χ(F) G) = (E φ_{β+χ})(F) G`. -/
theorem mul_char_add_apply_smul {S M : Type*} [AddCommGroup M] [Module ℂ M]
    (E : BoundedContinuousFunction (S → ℝ) ℂ) (β χ : S →₀ ℝ) (F : S → ℝ) (G : M) :
    (E * RandomField.char β) F • (RandomField.char χ F • G) =
      (E * RandomField.char (β + χ)) F • G := by
  rw [smul_smul, RandomField.char_add, BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply, mul_assoc]

/-- **The character of a function on a finite set**: `φ_a(F) = e^{i ∑_y a_y F_y}`. -/
theorem char_equivFunOnFinite_symm_apply {Y : Type*} [Fintype Y] (a F : Y → ℝ) :
    RandomField.char (Finsupp.equivFunOnFinite.symm a) F =
      Complex.exp (Complex.I * ∑ y, (a y : ℂ) * (F y : ℂ)) := by
  rw [RandomField.char_apply, pairing_eq_sum, Finsupp.coe_equivFunOnFinite_symm, mul_comm,
    Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

end Bounds

/-! ### Torus readings of the reduction of a curvature character -/

section Reading

variable {n : ℕ} {r : ℝ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} {X : Type*}
  [AddCommGroup X] [Fintype X] [DecidableEq X]

variable (r B) in
/-- **A curvature character read on a torus** (QED3.tex 31a47c5:4077–4081, `P = φ_β`): the
character `φ_β(F) = e^{i⟨β, F⟩}` of the torus reading `boxPush B p β` of a plaquette exponent `β`
of `ℤ^{n+1}`, an integrand without fermions. -/
def boxCurvatureChar (p : (Fin (n + 1) → ℤ) →+ X)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  RandomField.char (Finsupp.equivFunOnFinite.symm (boxPush B p β)) (fieldStrength _ r 1 c) • 1

variable (B) in
/-- **The exponent `χ = β + dU` of the reduced character** read on a torus. -/
def boxCharExp (p : (Fin (n + 1) → ℤ) →+ X)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    CubicalCell X (Fin (n + 1)) 2 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun σ ↦
    boxPush B p β σ + coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ

variable (r B) in
/-- **The real shift `η + dₓ = dU + d((2π/r) κ)` of a term of the two-layer expansion** read on
a torus. -/
def boxCharShift (p : (Fin (n + 1) → ℤ) →+ X)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    CubicalCell X (Fin (n + 1)) 2 → ℝ :=
  fun σ ↦ coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ +
    coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p κ)) σ

variable (r B) in
/-- **The two-layer reduction `Y_P` of a curvature character read on a torus**
([QED3, thm:diag-polynomial-reduction] at `P = φ_β`, QED3.tex 31a47c5:3986–4024):
`Y_P = K ∑_{x ∈ L} e^{⟨χ, dₓ⟩} φ_χ x.1`, `K = e^{‖η‖²/2 + ⟨β, η⟩}`, `η = dU`, `χ = β + η`,
`dₓ = d((2π/r) x.2)`, all read on the torus `p` through the box. -/
def boxCharTwoLayer (p : (Fin (n + 1) → ℤ) →+ X)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  (L.map fun x ↦ ((Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1
      (boxPush B p U) σ ^ 2) / 2 + ∑ σ, boxPush B p β σ *
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) : ℂ) *
    ((Real.exp (∑ σ, (boxPush B p β σ +
      coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) *
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)) σ) : ℂ) *
      RandomField.char (boxCharExp B p β U) (fieldStrength _ r 1 c))) •
    boxIntegrand p x.1 c).sum

omit [Fintype X] in
/-- **The shift of a term lives near the box.** -/
theorem mem_image_boxShiftCells_of_boxCharShift_ne_zero (p : (Fin (n + 1) → ℤ) →+ X)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : boxCharShift r B p U κ σ ≠ 0) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) := by
  by_cases h0 : coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ = 0
  · refine coboundary_intShift_boxPush_ne_zero p r κ fun h1 ↦ hσ ?_
    change coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ +
      coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p κ)) σ = 0
    rw [h0, h1, add_zero]
  · exact mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero p U h0

/-- **The exponent of the reduced character lives near the box.** -/
theorem mem_image_boxShiftCells_of_mem_support_boxCharExp (p : (Fin (n + 1) → ℤ) →+ X)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : σ ∈ (boxCharExp B p β U).support) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) := by
  have h : boxPush B p β σ + coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ≠ 0 :=
    Finsupp.mem_support_iff.1 hσ
  by_cases h0 : boxPush B p β σ = 0
  · rw [h0, zero_add] at h
    exact mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero p U h
  · exact mem_image_boxShiftCells_of_boxPush_ne_zero p β h0

end Reading

/-! ### The estimate of an exact shift identity -/

section Estimate

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ}

/-- **The functional of a list sum of integrands with integrable Berezin integrals.** -/
theorem chamberFunctional_list_sum {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {ι : Type*} (L : List ι)
    (G : ι → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (hG : ∀ x, Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * G x c))
        (maxwellMeasure p r)) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ (L.map fun x ↦ G x c).sum) =
      (L.map fun x ↦ chamberFunctional p γ w ρ M τ r (G x)).sum := by
  have hint : ∀ L' : List ι, Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (L'.map fun x ↦ G x c).sum)) (maxwellMeasure p r) := fun L' ↦ by
    induction L' with
    | nil =>
      simp only [List.map_nil, List.sum_nil, mul_zero, map_zero]
      exact integrable_zero _ _ _
    | cons x L' ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, map_add]
      exact (hG x).add ih
  induction L with
  | nil =>
    have h0 : (fun c ↦ (([] : List ι).map fun x ↦ G x c).sum) = (0 : ℂ) • fun _ ↦
        (0 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := by
      funext c
      simp
    rw [h0, chamberFunctional_smul, zero_mul]
    simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    exact chamberFunctional_add p γ w ρ M τ r (hG x) (hint L)

/-- `(∑ₓ K wₓ Nₓ) / Z = K ∑ₓ wₓ (Nₓ / Z)`. -/
theorem list_sum_map_mul_div {ι : Type*} (L : List ι) (K Z : ℂ) (a N : ι → ℂ) :
    (L.map fun x ↦ K * a x * N x).sum / Z = K * (L.map fun x ↦ a x * (N x / Z)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, add_div, mul_add, ih]
    ring

/-- **The tilted value of the reduced polynomial is the weighted sum of the tilted values of its
terms**: `μ^t(Y_P) = K ∑ₓ e^{⟨χ, dₓ⟩} μ^t(φ_χ x.1)`. -/
theorem tiltedValue_boxCharTwoLayer {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))) :
    tiltedValue p γ w ρ M τ r cV t (boxCharTwoLayer r B p β U L) =
      (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ^ 2) / 2 +
        ∑ σ, boxPush B p β σ * coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) :
          ℂ) *
      (L.map fun x ↦ (Real.exp (∑ σ, (boxPush B p β σ +
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) *
          coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)) σ) : ℂ) *
        tiltedValue p γ w ρ M τ r cV t (fun c ↦ RandomField.char (boxCharExp B p β U)
          (fieldStrength _ r 1 c) • boxIntegrand p x.1 c)).sum := by
  set E := NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
  set K : ℂ := (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ^ 2) /
    2 + ∑ σ, boxPush B p β σ * coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) : ℂ)
  set a : _ → ℂ := fun x : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) ↦ (Real.exp (∑ σ, (boxPush B p β σ +
    coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) *
      coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p x.2)) σ) : ℂ)
  set χ := RandomField.char (boxCharExp B p β U)
  have e : (fun c ↦ E (fieldStrength _ r 1 c) • boxCharTwoLayer r B p β U L c) = fun c ↦
      (L.map fun x ↦ (K * a x * (E (fieldStrength _ r 1 c) * χ (fieldStrength _ r 1 c))) •
        boxIntegrand p x.1 c).sum := by
    funext c
    rw [boxCharTwoLayer, List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
    simp only [Function.comp_apply, smul_smul]
    congr 1
    ring
  have hterm : ∀ x, chamberFunctional p γ w ρ M τ r (fun c ↦
      (K * a x * (E (fieldStrength _ r 1 c) * χ (fieldStrength _ r 1 c))) •
        boxIntegrand p x.1 c) = K * a x * chamberFunctional p γ w ρ M τ r (fun c ↦
          E (fieldStrength _ r 1 c) • (χ (fieldStrength _ r 1 c) • boxIntegrand p x.1 c)) :=
    fun x ↦ by
      rw [← chamberFunctional_smul]
      congr 1
      funext c
      simp only [Pi.smul_apply, smul_smul, mul_assoc]
  unfold tiltedValue
  rw [e, chamberFunctional_list_sum γ w ρ M p τ L (fun x c ↦
    (K * a x * (E (fieldStrength _ r 1 c) * χ (fieldStrength _ r 1 c))) • boxIntegrand p x.1 c)
      fun x ↦ integrable_boxIntegrand p γ w ρ M τ hr
        (Φ := fun c ↦ K * a x * (E (fieldStrength _ r 1 c) * χ (fieldStrength _ r 1 c)))
        (((E.continuous.measurable.comp measurable_fieldStrength).mul
          (χ.continuous.measurable.comp measurable_fieldStrength)).const_mul _)
        (C := ‖K * a x‖ * (‖E‖ * ‖χ‖)) (fun c ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
            (E.norm_coe_le_norm _) (χ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
              (norm_nonneg _)) x.1]
  simp only [hterm]
  exact list_sum_map_mul_div L K _ a _

open AddMonoidAlgebra in
/-- **The tilted-law estimate of an exact shift identity, on one torus**
([QED3, eq:diag-outer-error], QED3.tex 31a47c5:3948–3965): if
`Z[e^{tV} G₀] = k ∑ₓ aₓ Z[e^{tV^{[ξₓ]}} Ψ yₓ]` and `Bₓ` bounds `|μ^t(φ_β Ψ yₓ)|` for the
exponents `β` generated by the shifted differences of `ξₓ`, then
`|μ^t(G₀) - k ∑ₓ aₓ μ^t(Ψ yₓ)| ≤ |k| ∑ₓ |aₓ| (e^{t ‖V^{[ξₓ]} - V‖₁} - 1) Bₓ`. -/
theorem norm_tiltedValue_sub_list_sum_le {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r)
    {ι : Type*} (L : List ι) (k : ℂ) (a : ι → ℂ)
    (y : ι → ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (Ψ : BoundedContinuousFunction (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ)
    (ξ : ι → CubicalCell X (Fin (n + 1)) 2 → ℝ)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (G₀ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (hid : chamberFunctional p γ w ρ M τ r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
          (fieldStrength _ r 1 c) • G₀ c) =
      k * (L.map fun x ↦ a x * chamberFunctional p γ w ρ M τ r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
          (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ x)) cV))
            (fieldStrength _ r 1 c) • (Ψ (fieldStrength _ r 1 c) • boxIntegrand p (y x) c))).sum)
    (Bd : ι → ℝ)
    (hBd : ∀ x ∈ L, ∀ β ∈ AddSubmonoid.closure
      ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ x)) cV - cV).coeff.support :
        Set _),
      ‖chamberFunctional p γ w ρ M τ r (fun c ↦
          (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) *
            RandomField.char β : BoundedContinuousFunction
              (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
            (Ψ (fieldStrength _ r 1 c) • boxIntegrand p (y x) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦
          NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
            (fieldStrength _ r 1 c) • 1)‖ ≤ Bd x) :
    ‖tiltedValue p γ w ρ M τ r cV t G₀ - k * (L.map fun x ↦ a x *
        tiltedValue p γ w ρ M τ r cV t
          (fun c ↦ Ψ (fieldStrength _ r 1 c) • boxIntegrand p (y x) c)).sum‖ ≤
      ‖k‖ * (L.map fun x ↦ ‖a x‖ * ((Real.exp (t * AddMonoidAlgebra.l1Norm
        (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ x)) cV - cV)) - 1) *
          Bd x)).sum := by
  set Z₁ := chamberFunctional p γ w ρ M τ r (fun c ↦
    NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
      (fieldStrength _ r 1 c) • (1 : ExteriorAlgebra ℂ
        (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) with hZ₁
  have hG : ∀ x, Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Ψ (fieldStrength _ r 1 c) • boxIntegrand p (y x) c))) (maxwellMeasure p r) :=
    fun x ↦ integrable_boxIntegrand p γ w ρ M τ hr
      (Ψ.continuous.measurable.comp measurable_fieldStrength)
      (fun c ↦ Ψ.norm_coe_le_norm _) (y x)
  have hS0 : 0 ≤ (L.map fun x ↦ ‖a x‖ * ((Real.exp (t * AddMonoidAlgebra.l1Norm
      (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ x)) cV - cV)) - 1) *
        Bd x)).sum :=
    List.sum_nonneg fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact mul_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.2 (Real.one_le_exp
        (mul_nonneg ht (AddMonoidAlgebra.l1Norm_nonneg _))))
          ((norm_nonneg _).trans (hBd x hx 0 (AddSubmonoid.zero_mem _))))
  have hdiv : ∀ f : ι → ℂ, (L.map fun x ↦ a x * (f x / Z₁)).sum =
      (L.map fun x ↦ a x * f x).sum / Z₁ := fun f ↦ by
    rw [div_eq_mul_inv, ← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun x _ ↦ by rw [div_eq_mul_inv, mul_assoc])
  unfold tiltedValue
  rw [hid, ← hZ₁, hdiv, mul_div_assoc, ← mul_sub, ← sub_div, norm_mul, norm_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases (norm_nonneg Z₁).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact hS0
  rw [div_le_iff₀ hpos, ← List.sum_map_mul_right]
  refine norm_list_sum_map_sub_le L _ _ _ fun x hx ↦ ?_
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_chamberFunctional_exp_shift_sub_le p γ w ρ M τ (hG x)
    cV (fun β ↦ RandomField.pairing β (ξ x)) ht (B := Bd x * ‖Z₁‖) fun β hβ ↦ ?_)
      (norm_nonneg _)).trans_eq (by ring)
  have h := hBd x hx β hβ
  rw [norm_div] at h
  exact (div_le_iff₀ hpos).1 h

/-- **The tilted-law estimate of an exact shift identity on a volume sequence**
([QED3, eq:diag-outer-error] summed once, QED3.tex 31a47c5:3956–3965 and :4012–4015): if on the
tori `Xᵢ` eventually `Z[e^{tV} G₀] = k ∑ₓ aₓ Z[e^{tV^{[ξₓ]}} Ψ yₓ]` for every `t`, the weights
`k`, `aₓ` and the shifted differences `‖V^{[ξₓ]} - V‖₁` are eventually bounded and the a priori
bounds hold uniformly in `0 ≤ t ≤ 1`, then `|μᵢᵗ(G₀) - k ∑ₓ aₓ μᵢᵗ(Ψ yₓ)| ≤ C t` for
`0 ≤ t ≤ 1` and all large `i`; `C` is `max K 0 ∑ₓ max Aₓ 0 (e^{max Cₓ 0} - 1) max Kₓ 0` in the
bounds of the hypotheses. -/
theorem exists_norm_tiltedValue_sub_list_sum_le_mul {X : ℕ → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
    (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
    (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)) (hr : 0 < r)
    {ι : Type*} (L : List ι) (k : ℕ → ℂ) (a : ℕ → ι → ℂ)
    (y : ι → ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (Ψ : ∀ i, BoundedContinuousFunction (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ)
    (ξ : ∀ i, ι → CubicalCell (X i) (Fin (n + 1)) 2 → ℝ)
    (G₀ : ∀ i, Configuration (fun μ ↦ p i (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X i × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (hid : ∀ᶠ i in Filter.atTop, ∀ t : ℝ, chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom (cV i))
          (fieldStrength _ r 1 c) • G₀ i c) =
      k i * (L.map fun x ↦ a i x * chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
        NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
          (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ i x)) (cV i)))
            (fieldStrength _ r 1 c) •
              (Ψ i (fieldStrength _ r 1 c) • boxIntegrand (p i) (y x) c))).sum)
    (hk : ∃ K, ∀ᶠ i in Filter.atTop, ‖k i‖ ≤ K)
    (ha : ∀ x, ∃ A, ∀ᶠ i in Filter.atTop, ‖a i x‖ ≤ A)
    (hC : ∀ x, ∃ C, ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm
      (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β (ξ i x)) (cV i) - cV i) ≤ C)
    (hap : ∀ x, ∃ K, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift
        (fun β ↦ RandomField.pairing β (ξ i x)) (cV i) - cV i).coeff.support : Set _),
      ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
          (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
            (cV i)) * RandomField.char β : BoundedContinuousFunction
              (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
            (Ψ i (fieldStrength _ r 1 c) • boxIntegrand (p i) (y x) c)) /
        chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
          NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
            (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K) :
    ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (G₀ i) -
        k i * (L.map fun x ↦ a i x * tiltedValue (p i) γ w ρ M (τ i) r (cV i) t
          (fun c ↦ Ψ i (fieldStrength _ r 1 c) • boxIntegrand (p i) (y x) c)).sum‖ ≤
        C * t := by
  obtain ⟨Kk, hKk⟩ := hk
  choose A hA using ha
  choose Cs hCs using hC
  choose Ks hKs using hap
  refine ⟨max Kk 0 * (L.map fun x ↦ max (A x) 0 * ((Real.exp (max (Cs x) 0) - 1) *
    max (Ks x) 0)).sum, ?_⟩
  have hev := (Filter.eventually_all_finite L.finite_toSet).2 fun x _ ↦
    ((hA x).and (hCs x)).and (hKs x)
  filter_upwards [hid, hKk, hev] with i hidi hKi hevi t ht
  refine (norm_tiltedValue_sub_list_sum_le γ w ρ M (p i) (τ i) hr L (k i) (a i) y (Ψ i) (ξ i)
    (cV i) ht.1 (G₀ i) (hidi t) (fun x ↦ max (Ks x) 0)
    (fun x hx β hβ ↦ ((hevi x hx).2 t ht β hβ).trans (le_max_left _ _))).trans ?_
  rw [mul_assoc, ← List.sum_map_mul_right]
  refine mul_le_mul (hKi.trans (le_max_left _ _)) (List.sum_le_sum fun x hx ↦
    mul_exp_mul_sub_one_mul_le (norm_nonneg _) ((hevi x hx).1.1.trans (le_max_left _ _))
      (AddMonoidAlgebra.l1Norm_nonneg _) ((hevi x hx).1.2.trans (le_max_left _ _))
        (le_max_right _ _) ht.1 ht.2) (List.sum_nonneg fun z hz ↦ ?_) (le_max_right _ _)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.2 (Real.one_le_exp
    (mul_nonneg ht.1 (AddMonoidAlgebra.l1Norm_nonneg _)))) (le_max_right _ _))

end Estimate

/-! ### The estimate at a curvature character -/

section Character

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character, on every volume sequence**
(QED3.tex 31a47c5:3986–4024 at `P = φ_β`, `g = 1`; the estimate of eq:diag-outer-error taken once
on the final terms of the exact expansion `exists_chamberFunctional_char_eq_sum_twoLayer`): for a
plaquette exponent `β` of `ℤ^{n+1}` on the planes `lo, …, lo + d + N₂ + 2` deep enough in the box,
the link cochain `U` and the two-layer box integrands `L` of the exact expansion, chosen once on
`ℤ^{n+1}`, satisfy on every volume sequence of tori `Xᵢ` eventually injective on the box, with
backgrounds eventually agreeing with `τ₀` near it, tilts `cVᵢ` whose shifted differences by the
torus readings `η + dκ` of the shifts are eventually bounded (`hC`) and the a priori bounds of the
box integrands at the characters `φ_{β' + χ}` (`hap`):
`|μᵢᵗ(φ_β) - μᵢᵗ(Y_P)| ≤ C t` for `0 ≤ t ≤ 1` and all large `i`, `Y_P = boxCharTwoLayer`
(`= K ∑ₓ e^{⟨χ, dₓ⟩} φ_χ x.1`, `tiltedValue_boxCharTwoLayer`). The constant `C` depends on `β`,
`B`, `r`, the expansion `(U, L)` and the bounds of `hC`, `hap`; not on `t` nor on `i`. -/
theorem exists_charTwoLayer_norm_sub_le_mul [LinearOrder (BoxSpinor B s)]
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
      ∀ {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
        (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
        (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)), 0 < r →
      (∀ᶠ i in Filter.atTop, Set.InjOn (p i) B) →
      (∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
        b.site ∈ B → τ i ⟨p i b.site, b.dirs⟩ = τ₀ b) →
      (∀ κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ, ∃ C : ℝ,
        ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
          (fun β ↦ RandomField.pairing β (boxCharShift r B (p i) U κ)) (cV i) - cV i) ≤ C) →
      (∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
        (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
        ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ β' ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
            (boxCharShift r B (p i) U κ)) (cV i) - cV i).coeff.support :
              Set (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)),
          ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) * RandomField.char (β' + boxCharExp B (p i) β U) :
                  BoundedContinuousFunction (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ)
                (fieldStrength _ r 1 c) • boxIntegrand (p i) P c) /
            chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K) →
      ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxCurvatureChar r B (p i) β) -
          tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxCharTwoLayer r B (p i) β U L)‖ ≤
            C * t := by
  obtain ⟨U, L, hU, hδ, hL2, hid⟩ := exists_chamberFunctional_char_eq_sum_twoLayer (r := r) γ w ρ
    M τ₀ hγ hw hρ hn μ lo d N₂ D hβ
  refine ⟨U, L, hU, hδ, hL2, ?_⟩
  intro X _ _ _ _ p τ cV hr hp hτ hC hap
  have hSU : 0 ≤ ∑ x ∈ B, ∑ I, |U ⟨x, I⟩| :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSβ : 0 ≤ ∑ x ∈ B, ∑ I, |β ⟨x, I⟩| :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hη : ∀ i σ, |coboundary (fun ν ↦ p i (Pi.single ν 1)) 1 (boxPush B (p i) U) σ| ≤
      4 * ∑ x ∈ B, ∑ I, |U ⟨x, I⟩| := fun i σ ↦
    abs_coboundary_one_le _ (fun b ↦ abs_boxPush_real_le (p i) U b) σ
  have hβp : ∀ i σ, |boxPush B (p i) β σ| ≤ ∑ x ∈ B, ∑ I, |β ⟨x, I⟩| := fun i σ ↦
    abs_boxPush_real_le (p i) β σ
  refine (exists_norm_tiltedValue_sub_list_sum_le_mul γ w ρ M p τ cV hr L
    (fun i ↦ (Real.exp ((∑ σ, coboundary (fun ν ↦ p i (Pi.single ν 1)) 1
      (boxPush B (p i) U) σ ^ 2) / 2 + ∑ σ, boxPush B (p i) β σ *
        coboundary (fun ν ↦ p i (Pi.single ν 1)) 1 (boxPush B (p i) U) σ) : ℂ))
    (fun i x ↦ (Real.exp (∑ σ, (boxPush B (p i) β σ +
      coboundary (fun ν ↦ p i (Pi.single ν 1)) 1 (boxPush B (p i) U) σ) *
        coboundary (fun ν ↦ p i (Pi.single ν 1)) 1 (intShift r (boxPush B (p i) x.2)) σ) : ℂ))
    Prod.fst (fun i ↦ RandomField.char (boxCharExp B (p i) β U))
    (fun i x ↦ boxCharShift r B (p i) U x.2) (fun i ↦ boxCurvatureChar r B (p i) β)
    ?_ ?_ ?_ (fun x ↦ hC x.2) ?_).imp fun C hC' ↦ hC'.mono fun i hi t ht ↦ ?_
  · filter_upwards [hp, hτ] with i hpi hτi t
    have h := hid (X i) (p i) (τ i) hpi hτi hr _ (differentiable_cexp_mul_charExprExt (cV i) t)
      (exists_norm_cexp_mul_charExprExt_le (cV i) t)
    simp only [cexp_mul_charExprExt_ofReal, cexp_mul_charExprExt_sub_mul_I, mul_smul] at h
    simp only [boxCurvatureChar, boxCharExp, char_equivFunOnFinite_symm_apply]
    exact h
  · refine ⟨Real.exp ((boxShiftCells B).card * (4 * ∑ x ∈ B, ∑ I, |U ⟨x, I⟩|) ^ 2 / 2 +
      (boxShiftCells B).card * ((∑ x ∈ B, ∑ I, |β ⟨x, I⟩|) * (4 * ∑ x ∈ B, ∑ I, |U ⟨x, I⟩|))),
        Filter.Eventually.of_forall fun i ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [abs_div, abs_two]
      refine div_le_div_of_nonneg_right (abs_sum_le_card_mul_of_mem_image (boxShiftCells B)
        (RandomField.torusCell (p i) 2) (sq_nonneg _) (fun σ ↦ ?_) (fun σ hσ ↦ ?_)) two_pos.le
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hη i σ) 2
      · exact mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero (p i) U fun h0 ↦
          hσ (by rw [h0]; ring)
    · refine abs_sum_le_card_mul_of_mem_image (boxShiftCells B) (RandomField.torusCell (p i) 2)
        (mul_nonneg hSβ (mul_nonneg (by norm_num) hSU)) (fun σ ↦ ?_)
          (fun σ hσ ↦ mem_image_boxShiftCells_of_coboundary_boxPush_ne_zero (p i) U
            (right_ne_zero_of_mul hσ))
      rw [abs_mul]
      exact mul_le_mul (hβp i σ) (hη i σ) (abs_nonneg _) hSβ
  · intro x
    refine ⟨Real.exp ((boxShiftCells B).card * ((∑ x ∈ B, ∑ I, |β ⟨x, I⟩| +
      4 * ∑ x ∈ B, ∑ I, |U ⟨x, I⟩|) * (4 * (|2 * Real.pi / r| *
        ∑ y ∈ B, ∑ I, |(x.2 ⟨y, I⟩ : ℝ)|)))), Filter.Eventually.of_forall fun i ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans (abs_sum_le_card_mul_of_mem_image
      (boxShiftCells B) (RandomField.torusCell (p i) 2) (mul_nonneg (add_nonneg hSβ
        (mul_nonneg (by norm_num) hSU)) (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _)
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)))) (fun σ ↦ ?_)
            (fun σ hσ ↦ coboundary_intShift_boxPush_ne_zero (p i) r x.2
              (right_ne_zero_of_mul hσ))))
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hβp i σ) (hη i σ)))
      (abs_coboundary_one_le _ (abs_intShift_boxPush_le (p i) r x.2) σ) (abs_nonneg _)
      (add_nonneg hSβ (mul_nonneg (by norm_num) hSU))
  · intro x
    obtain ⟨K, hK⟩ := hap x.1 x.2
    refine ⟨K, hK.mono fun i hi t ht β' hβ' ↦ ?_⟩
    simp only [mul_char_add_apply_smul]
    exact hi t ht β' hβ'
  · rw [tiltedValue_boxCharTwoLayer γ w ρ M (p i) (τ i) hr]
    exact hi t ht

variable [LinearOrder (BoxSpinor B s)] {α : Type*} {nf : α → Fin (n + 1) → ℤ} {A : α → ℤ} {W : ℤ}

/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character, for the periodic array
tilt** (QED3.tex 31a47c5:3986–4024 at `P = φ_β`, `g = 1`): on rectangular tori `ℤ^{n+1} ⧸ Γᵢ`
carrying a cell structure, eventually injective on the box, with backgrounds eventually agreeing
with `τ₀` near it and the whole-torus array tilts `Vᵢ = arrayTilt … cO`, the a priori bounds
`hap` of the box integrands for these tilts (`BoxApriori`, [QED3, eq:diag-polynomial-apriori])
give `|μᵢᵗ(φ_β) - μᵢᵗ(Y_P)| ≤ C t` for `0 ≤ t ≤ 1` and all large `i`, with `Y_P` the reading of
the reduction chosen once on `ℤ^{n+1}`. The shifted differences of the array tilt by the real
shifts `η + dκ` are bounded by `l1Norm_shift_arrayTilt_sub_le_of_image` (they live near the box),
and the exponents `β' + χ` met live on the torus image of the cells within
`2 expRadius cO + 1` of `boxShiftCells B` (`support_subset_of_mem_closure_shift_arrayTilt_sub`).
`C` depends on `β`, `B`, `r`, `cO`, `(U, L)` and the constants of `hap`; not on `t` nor on `i`. -/
theorem exists_charTwoLayer_norm_sub_le_mul_arrayTilt
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {per : ℕ → α → ℤ}
    [∀ i, Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) ×
      SignedPerm (Fin (n + 1))) × s)]
    [∀ i, Fintype (torusWallGroup nf A W (per i))]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    (τ : ∀ i, CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) (Fin (n + 1)) 1 → Circle)
    (hr : 0 < r)
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice nf (per i))) B)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      b.site ∈ B → τ i ⟨QuotientAddGroup.mk' (frameLattice nf (per i)) b.site, b.dirs⟩ = τ₀ b)
    (hap : BoxApriori (B := B) (r := r) γ w ρ M
      (X := fun i ↦ (Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))
      (fun i ↦ QuotientAddGroup.mk' (frameLattice nf (per i))) τ
      (fun i ↦ arrayTilt nf A W (per i) 2 cO)
      (fun i ↦ boxIntegrand (QuotientAddGroup.mk' (frameLattice nf (per i)))))
    (μ : Fin (n + 1)) (lo : ℤ) (d N₂ D : ℕ)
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
      ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (boxCurvatureChar r B (QuotientAddGroup.mk' (frameLattice nf (per i))) β) -
          tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (boxCharTwoLayer r B (QuotientAddGroup.mk' (frameLattice nf (per i))) β U L)‖ ≤
          C * t := by
  obtain ⟨U, L, hU, hδ, hL2, h⟩ := exists_charTwoLayer_norm_sub_le_mul (r := r) γ w ρ M τ₀ hγ hw
    hρ hn μ lo d N₂ D hβ
  refine ⟨U, L, hU, hδ, hL2, h (X := fun i ↦ (Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))
    (fun i ↦ QuotientAddGroup.mk' (frameLattice nf (per i))) τ
    (fun i ↦ arrayTilt nf A W (per i) 2 cO) hr hp hτ (fun κ ↦ ?_) (fun P κ ↦ ?_)⟩
  · exact ⟨_, Filter.Eventually.of_forall fun i ↦ l1Norm_shift_arrayTilt_sub_le_of_image cO
      (boxCharShift r B (QuotientAddGroup.mk' (frameLattice nf (per i))) U κ)
      (b := 4 * ∑ x ∈ B, ∑ I, |U ⟨x, I⟩| +
        4 * (|2 * Real.pi / r| * ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)|))
      (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
        abs_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _)
          (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _))))
      (fun σ ↦ (abs_add_le _ _).trans (add_le_add
        (abs_coboundary_one_le _ (fun b ↦ abs_boxPush_real_le _ U b) σ)
        (abs_coboundary_one_le _ (abs_intShift_boxPush_le _ r κ) σ)))
      (boxShiftCells B) (RandomField.torusCell (QuotientAddGroup.mk' _) 2)
      fun _ hσ ↦ mem_image_boxShiftCells_of_boxCharShift_ne_zero _ U κ hσ⟩
  · obtain ⟨K, hK⟩ := hap P (cellNbhd (Fin (n + 1)) (boxShiftCells B) (2 * expRadius cO + 1))
    refine ⟨K, hK.mono fun i hi t ht β' hβ' ↦ hi t ht _ fun σ hσ ↦ ?_⟩
    rcases mem_union.1 (Finsupp.support_add (mem_coe.1 hσ)) with h1 | h2
    · exact support_subset_of_mem_closure_shift_arrayTilt_sub cO _ (boxShiftCells B)
        (fun _ hσ' ↦ mem_image_boxShiftCells_of_boxCharShift_ne_zero _ U κ hσ') hβ' h1
    · obtain ⟨z, hz, rfl⟩ :=
        mem_image.1 (mem_image_boxShiftCells_of_mem_support_boxCharExp _ β U h2)
      have e : (⟨z.site + 0, z.dirs⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2) = z :=
        CubicalCell.ext (add_zero _) rfl
      exact ⟨z, mem_coe.2 (e ▸ mem_cellNbhd hz (δ := 0) (fun _ ↦ by
        rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _) z.dirs), rfl⟩

end Character

/-! ### The estimate on the diagonal tori `D_i` -/

section Diagonal

open Matrix

open Classical in
/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character on `D_i`, with no remaining
hypothesis on the laws** (QED3.tex 31a47c5:3986–4024 at `P = φ_β`, `g = 1`; the shape of
`IsBoxSlab.exists_twoLayer_norm_sub_le_mul_diagTorus`): with the standing data, the tilt `O` of an
offset class `A` and every sequence of covering presentations `(τᵢ, bᵢ)` of
`D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` eventually trivial on every finite set (witness
`exists_diagTorus_presentations`), a plaquette exponent `β` of `ℤ³` on the planes
`lo, …, lo + d + N₂ + 2` deep enough in the box has a link cochain `U` and two-layer box
integrands `L` at `j₀ = lo + d + 1`, chosen once on `ℤ³`, with
`|μᵢᵗ(φ_β) - μᵢᵗ(Y_P)| ≤ C t` for `0 ≤ t ≤ 1` and all large `i`,
`Y_P = K ∑ₓ e^{⟨χ, dₓ⟩} φ_χ x.1` (`boxCharTwoLayer`, `tiltedValue_boxCharTwoLayer`); `d*(β + dU)`
lives on the slab links of the planes `j₀`, `j₀ + 1`. `C` depends on `β`, `B`, `r`, the tilt `cO`,
the chamber data and the presentations; not on `t` nor on `i`. A REDUCTION at the curvature
characters (`Ψ = 1`), not the source statement at the class `𝒫`; witness
`exists_charTwoLayer_witness_three`. -/
theorem exists_charTwoLayer_norm_sub_le_mul_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)} [LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    (μ : Fin 3) (lo : ℤ) (d N₂ D : ℕ) {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
      IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4) σ.site) :
    ∃ (U : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ)
      (L : List (ExteriorAlgebra (BoxCoeff 2 r)
          (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r) ×
        (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℤ))),
      (∀ b, U b ≠ 0 → lo + 1 ≤ b.site μ ∧ b.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
        (linkEquiv.symm b).2 ≠ μ ∧
          IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2) b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1 U) b ≠
          0 → b ∈ boxSlabLinks B μ (lo + (d + 1 : ℕ)) 1
            (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 1)) ∧
      (∀ x ∈ L, IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) μ (lo + 1 + d) D x.1) ∧
      ∃ C : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
            (boxCurvatureChar r B (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) β) -
          tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
            (boxCharTwoLayer r B (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) β U L)‖ ≤
          C * t := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hap := boxApriori_diagTorus hn h8 h𝒟 hh heven h4 hq hrq hw hρ M hk' hA0 hA1 hA2 cO O hO
    hsupp hOsupp hrOh B τ bD hτ hbD hb1
  have hp : ∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
        (B : Set (Fin 3 → ℤ)) :=
    eventually_injOn_mk_diagTorus hn hk' (Finset.finite_toSet B)
  have hτ' : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin 3 → ℤ) (Fin 3) 1, b.site ∈ B →
      τ i ⟨QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) b.site, b.dirs⟩ = 1 := by
    filter_upwards [hτ, hb1 (B ∪ Finset.univ.biUnion fun ν : Fin 3 ↦
      B.image fun y ↦ y + Pi.single ν 1)] with i hτi hbi b hb
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective b
    have e := hτi y ν
    rw [hbi y (Finset.mem_union_left _ hb), hbi (y + Pi.single ν 1) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨ν, Finset.mem_univ _, Finset.mem_image_of_mem _ hb⟩)), inv_one,
      one_mul] at e
    exact e
  exact exists_charTwoLayer_norm_sub_le_mul_arrayTilt
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M 1
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne (by norm_num) (nf := diagFrame) (A := A) (W := 2 * h)
    (per := fun i ↦ ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
    cO τ hr hp hτ' hap μ lo d N₂ D hβ

/-- **The estimate at a curvature character on `D_i` is not void**: on `ℤ³` (normal direction
`0`), the unit exponent `β ≠ 0` of the plaquette `(0; 0, 1)` in the box `[-26, 26]³` satisfies the
hypothesis on `β` of `exists_charTwoLayer_norm_sub_le_mul_diagTorus` at `lo = 0`, `d = N₂ = D = 0`,
while `d*β = -1` at the link `0 → e₁` of the plane `0`, outside the slab of the planes `1, 2`:
every `U` with `d*(β + dU)` on that slab is NONZERO, so the real shift is nontrivial. The other
hypotheses are those of `IsBoxSlab.exists_twoLayer_norm_sub_le_mul_diagTorus` (standing data:
`polynomialAprioriWitness`, `diagAmplificationWitness`; presentations:
`exists_diagTorus_presentations`, `diagTorusSideWitness`). -/
theorem exists_charTwoLayer_witness_three :
    ∃ (B : Finset (Fin (2 + 1) → ℤ)) (β : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 2 → ℝ),
      β ≠ 0 ∧ (∀ σ, β σ ≠ 0 → (0 : ℤ) ≤ σ.site 0 ∧
        σ.site 0 ≤ 0 + ((0 + 1 : ℕ) : ℤ) + (0 : ℕ) + 1 ∧
        IsInnerIn B (0 + 8 * 2 + 4 + (0 + 0) * (4 * 2 + 7) + 2 * (0 + 1 + 0) + 4) σ.site) ∧
      ∀ U : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1 → ℝ,
        (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1
          (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1 U)
            b ≠ 0 → b ∈ boxSlabLinks B 0 ((0 : ℤ) + ((0 + 1 : ℕ) : ℤ)) 1
              (0 + 8 * 2 + 4 + (0 + 0) * (4 * 2 + 7) + 1)) → U ≠ 0 := by
  classical
  have hd : codiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
    change totalCodiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1))
      (extend 2 (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)))
        (0 : Fin (2 + 1) → ℤ) ({1} : Finset (Fin (2 + 1))) = -1
    rw [totalCodiff_apply,
      show (Finset.univ.filter fun j : Fin (2 + 1) ↦ j ∉ ({1} : Finset (Fin (2 + 1)))) = {0, 2}
        from by decide, Finset.sum_pair (by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({2, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({2, 1} : Finset (Fin (2 + 1))).card = 2 from by decide)]
    simp only [Pi.single_apply]
    rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    simp
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-26) 26,
    Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) 1, fun h ↦ by
      simpa using congrFun h (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)), fun σ hσ ↦ ?_,
    fun U hU hU0 ↦ ?_⟩
  · have hσ' : σ = plaquetteEquiv (0, ⟨(0, 1), by decide⟩) :=
      by_contra fun h ↦ hσ (Pi.single_eq_of_ne h _)
    subst hσ'
    refine ⟨le_rfl, by simp, fun v hv ↦ ?_⟩
    have hv' : ∀ i, -26 ≤ v i ∧ v i ≤ 26 := fun i ↦ abs_le.1 ((hv i).trans_eq (by norm_num))
    simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    simpa using hv' i
  · subst hU0
    simp only [map_zero, add_zero] at hU
    have h1 := (hU (linkEquiv (0, 1)) (by rw [hd]; norm_num)).1
    simp at h1

end Diagonal

end AbelianGauge
