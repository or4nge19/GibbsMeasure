/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.GaussianDomination
public import GibbsMeasure.Specification.ReflectionPositivity.TraceHolder
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Gaussian domination of cochain laws from transfer operators

A law of a real `k`-cochain `F` on a product torus `∏ᵢ ℤ/nᵢ` is **Gaussian dominated** when
`∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}` for every real cochain `β` (`RandomField.IsGaussianDominated` with
constant `1/2`). For a law `e^{-‖F‖²/2} w / Z` with a nonnegative weight `w`, this is the
statement that a Maxwell shift does not increase the partition function,
`Z(β) = ∫ e^{-‖F + β‖²/2} w ≤ Z(0)`, by completing the square
(`isGaussianDominated_map_withDensity`). This file reduces that inequality, for every flux sector
of the configurations, to a transfer-operator representation of `Z(β)` in each coordinate time
direction — the argument of *The Field-Strength Osterwalder–Schrader Axioms for QED in Three
Dimensions* ([Q] Theorem 3.5) and its manuscript ([M] Theorem 9.2).

## The argument

Fix a time direction `μ`. A cochain splits into its **electric** part, on the cells spanning `μ`,
and its **magnetic** part, on the cells transverse to `μ`. The **time slice** `timeSlice μ t β`
keeps the magnetic part of `β` at time `t`, replicated at every time, and has no electric part.

* **Slice Hölder** (`pow_le_prod_timeSlice_of_trace_eq`). If `Z(β) = C tr(∏ₜ Uₜ Xₜ Xₜ⋆)` with
  unitaries `Uₜ` depending on the electric part of `β` at time `t` (`Uₜ = 1` when it vanishes) and
  Hilbert–Schmidt maps `Xₜ` depending on its magnetic part at time `t` — [M] (7.42), (9.4) — then
  Schatten's inequality with `n` equal exponents removes the unitaries:
  `Z(β)^n ≤ ∏ₜ Z(timeSlice μ t β)`. The Hilbert spaces are arbitrary; for [M] they are the direct
  sums over all integer magnetic fluxes, which is why every flux sector is retained.
* **Iteration over directions** (`le_of_forall_mem_pow_le_prod_timeSlice`). The time slice in a
  direction `μ` is supported on cells transverse to `μ`; slicing it again in a second direction
  `ν` leaves the cells transverse to both. After `m` distinct directions with `k + m > d` no
  `k`-cell is left (`sliceVanishes_timeSlice`), so `Z(β) ≤ Z(0)`. For plaquettes in three
  dimensions two directions suffice: [M]'s "choose direction `e₂` as time; this same field is now
  purely electric".
* **Completing the square** (`isGaussianDominated_map_withDensity`), and the complex form
  `|E e^{∑ zᵢ ⟨βᵢ, F⟩}| ≤ e^{‖∑ (re zᵢ) βᵢ‖²/2}` (`norm_integral_cexp_pairing_le`).

The abstract reduction is `RandomField.le_of_sliceVanishes`: a nonnegative function `Z` with
`Z(a)^{|T_μ|} ≤ ∏ₜ Z(slice μ t a)` for the directions of a list along which the iterated slices of
`a` vanish satisfies `Z(a) ≤ Z(0)`.

* **A Bloch parameter** (`pow_le_prod_timeSlice_of_integral_trace_eq`): if the trace is integrated
  over a parameter `ξ`, as in the zero-flux sector of [TP] Proposition 2.1, Schatten's inequality
  at each `ξ` is followed by Hölder's inequality in `ξ`.

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`, the
  current source): Proposition 5.1 `thm:slab-gaussian`, `eq:slab-external-trace`,
  `eq:slab-magnetic-reduction`.
* [TP] *Terminal measure and pressure* (paper host, `TPM1`): Proposition 2.1
  `prop:interacting-zero-flux-domination` and `eq:interacting-zero-flux-Bloch`, Gaussian
  domination in the zero-flux sector.
* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host (the earlier
  source): Theorem 9.2 = [LP] Proposition 5.1, (7.42) = [LP] `eq:slab-external-trace`,
  (9.4) = [LP] `eq:slab-magnetic-reduction`.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, (3.41),
  Theorem 3.5.
-/

@[expose] public section

open MeasureTheory CubicalCochain
open scoped ENNReal NNReal InnerProductSpace

namespace RandomField

/-! ### The abstract reduction -/

section Slice

variable {D α : Type*} {T : D → Type*}

/-- **Iterated slices vanish**: along the list `[μ₁, …, μₘ]`, every iterated slice
`slice μₘ tₘ (⋯ (slice μ₁ t₁ a))` is `zero`. -/
def SliceVanishes (slice : (μ : D) → T μ → α → α) (zero : α) : List D → α → Prop
  | [], a => a = zero
  | μ :: l, a => ∀ t, SliceVanishes slice zero l (slice μ t a)

/-- **The reduction of Gaussian domination to slice Hölder inequalities.** If `Z ≥ 0` satisfies
`Z(a)^{|T_μ|} ≤ ∏ₜ Z(slice μ t a)` in every direction of `l`, and the iterated slices of `a` along
`l` vanish, then `Z(a) ≤ Z(0)`. -/
theorem le_of_sliceVanishes [∀ μ, Fintype (T μ)] [∀ μ, Nonempty (T μ)] {Z : α → ℝ}
    (hZ : ∀ a, 0 ≤ Z a) {slice : (μ : D) → T μ → α → α} {zero : α} :
    ∀ (l : List D), (∀ μ ∈ l, ∀ a, Z a ^ Fintype.card (T μ) ≤ ∏ t, Z (slice μ t a)) →
      ∀ a, SliceVanishes slice zero l a → Z a ≤ Z zero
  | [], _, a, h => le_of_eq (congrArg Z h)
  | μ :: l, hslice, a, h => by
    have hrec : ∀ t, Z (slice μ t a) ≤ Z zero := fun t ↦
      le_of_sliceVanishes hZ l (fun ν hν ↦ hslice ν (List.mem_cons_of_mem μ hν)) _ (h t)
    have hpow : Z a ^ Fintype.card (T μ) ≤ Z zero ^ Fintype.card (T μ) :=
      (hslice μ List.mem_cons_self a).trans ((Finset.prod_le_prod₀ (fun t _ ↦ hZ _)
        fun t _ ↦ hrec t).trans_eq (by simp))
    exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (hZ zero) hpow

end Slice

/-! ### Time slices of cubical cochains on a product -/

section TimeSlice

variable {ι : Type*} [DecidableEq ι] {A : ι → Type*} {R : Type*} [Zero R] {k : ℕ}

/-- **The time slice** of a cochain on a product `∀ i, A i` in the direction `μ` at time `t`: on a
cell transverse to `μ` it is the value of the cochain at the translate of that cell to time `t`,
and on a cell spanning `μ` it is zero. It keeps the magnetic part of the cochain at time `t`,
replicated at every time, and has no electric part. -/
def timeSlice (μ : ι) (t : A μ) (u : CubicalCell (∀ i, A i) ι k → R) :
    CubicalCell (∀ i, A i) ι k → R :=
  fun c ↦ if μ ∈ (c.dirs : Finset ι) then 0 else u ⟨Function.update c.site μ t, c.dirs⟩

/-- **The electric part** of a cochain at time `t` in the direction `μ`: its values on the cells
spanning `μ` with lowest vertex at time `t`, and zero elsewhere. -/
def electricSlice [∀ i, DecidableEq (A i)] (μ : ι) (t : A μ) (u : CubicalCell (∀ i, A i) ι k → R) :
    CubicalCell (∀ i, A i) ι k → R :=
  fun c ↦ if μ ∈ (c.dirs : Finset ι) ∧ c.site μ = t then u c else 0

theorem timeSlice_apply_of_mem {μ : ι} (t : A μ) (u : CubicalCell (∀ i, A i) ι k → R)
    {c : CubicalCell (∀ i, A i) ι k} (h : μ ∈ (c.dirs : Finset ι)) : timeSlice μ t u c = 0 :=
  by simp [timeSlice, h]

theorem timeSlice_apply_of_notMem {μ : ι} (t : A μ) (u : CubicalCell (∀ i, A i) ι k → R)
    {c : CubicalCell (∀ i, A i) ι k} (h : μ ∉ (c.dirs : Finset ι)) :
    timeSlice μ t u c = u ⟨Function.update c.site μ t, c.dirs⟩ := by
  simp [timeSlice, h]

@[simp]
theorem timeSlice_zero (μ : ι) (t : A μ) :
    timeSlice μ t (0 : CubicalCell (∀ i, A i) ι k → R) = 0 := by
  ext c
  simp [timeSlice]

/-- **A time slice has no electric part.** -/
@[simp]
theorem electricSlice_timeSlice [∀ i, DecidableEq (A i)] (μ : ι) (s t : A μ)
    (u : CubicalCell (∀ i, A i) ι k → R) :
    electricSlice μ s (timeSlice μ t u) = 0 := by
  ext c
  by_cases h : μ ∈ (c.dirs : Finset ι)
  · simp [electricSlice, timeSlice, h]
  · simp [electricSlice, h]

/-- **The magnetic part of a time slice is the same at every time.** -/
@[simp]
theorem timeSlice_timeSlice (μ : ι) (s t : A μ) (u : CubicalCell (∀ i, A i) ι k → R) :
    timeSlice μ s (timeSlice μ t u) = timeSlice μ t u := by
  ext c
  by_cases h : μ ∈ (c.dirs : Finset ι)
  · simp [timeSlice, h]
  · simp [timeSlice, h]

/-- If a cochain vanishes on every cell transverse to all directions of `l`, its iterated time
slices along `l` vanish. -/
theorem sliceVanishes_timeSlice_of_forall (l : List ι) :
    ∀ u : CubicalCell (∀ i, A i) ι k → R,
      (∀ c : CubicalCell (∀ i, A i) ι k, (∀ μ ∈ l, μ ∉ (c.dirs : Finset ι)) → u c = 0) →
        SliceVanishes (T := A) (fun μ t u ↦ timeSlice μ t u) 0 l u := by
  induction l with
  | nil =>
    intro u hu
    funext c
    exact hu c (by simp)
  | cons μ l ih =>
    intro u hu t
    refine ih _ fun c hc ↦ ?_
    dsimp only
    by_cases hμ : μ ∈ (c.dirs : Finset ι)
    · exact timeSlice_apply_of_mem t u hμ
    · rw [timeSlice_apply_of_notMem t u hμ]
      refine hu _ fun ν hν ↦ ?_
      rcases List.mem_cons.1 hν with rfl | hν
      · exact hμ
      · exact hc ν hν

/-- **After `m` distinct directions with `k + m > d`, no `k`-cell is left**: the iterated time
slices of every `k`-cochain vanish. -/
theorem sliceVanishes_timeSlice [Fintype ι] {l : List ι} (hl : l.Nodup)
    (hk : Fintype.card ι < k + l.length) (u : CubicalCell (∀ i, A i) ι k → R) :
    SliceVanishes (T := A) (fun μ t u ↦ timeSlice μ t u) 0 l u := by
  refine sliceVanishes_timeSlice_of_forall l u fun c hc ↦ absurd hc ?_
  intro h
  have hdisj : Disjoint (c.dirs : Finset ι) l.toFinset :=
    Finset.disjoint_left.2 fun μ hμ hμl ↦ h μ (List.mem_toFinset.1 hμl) hμ
  have := Finset.card_union_of_disjoint hdisj ▸ Finset.card_le_univ ((c.dirs : Finset ι) ∪
    l.toFinset)
  rw [Set.powersetCard.card_eq, List.toFinset_card_of_nodup hl] at this
  omega

/-- **Iteration over the time directions** ([M] Theorem 9.2, second step): if `Z ≥ 0` satisfies
the slice Hölder inequality `Z(β)^{|A μ|} ≤ ∏ₜ Z(timeSlice μ t β)` in the distinct directions of
`l`, and `k + |l|` exceeds the dimension, then `Z(β) ≤ Z(0)` for every `k`-cochain `β`. -/
theorem le_of_forall_mem_pow_le_prod_timeSlice [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {Z : (CubicalCell (∀ i, A i) ι k → R) → ℝ} (hZ : ∀ β, 0 ≤ Z β)
    {l : List ι} (hl : l.Nodup) (hk : Fintype.card ι < k + l.length)
    (hslice : ∀ μ ∈ l, ∀ β, Z β ^ Fintype.card (A μ) ≤ ∏ t, Z (timeSlice μ t β))
    (β : CubicalCell (∀ i, A i) ι k → R) : Z β ≤ Z 0 :=
  le_of_sliceVanishes (T := A) hZ l hslice β (sliceVanishes_timeSlice hl hk β)

end TimeSlice

/-! ### Slice Hölder from the transfer-operator trace -/

section Trace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ι κ : Type*}

/-- **Slice Hölder from a transfer-operator trace**: if `Z(a) = C tr(∏ⱼ Uⱼ Xⱼ Xⱼ⋆)` and each
`Z(aⱼ) = C tr((Xⱼ Xⱼ⋆)^n)`, with `Z ≥ 0`, unitaries `Uⱼ` and Hilbert–Schmidt `Xⱼ`, then
`Z(a)^n ≤ ∏ⱼ Z(aⱼ)` (`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_unitary_mul_pow_le`). -/
theorem pow_le_prod_of_trace_eq {α : Type*} {Z : α → ℝ} (hZ : ∀ a, 0 ≤ Z a)
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) {C : ℝ} (hC : 0 ≤ C) {n : ℕ} {a : α}
    {a' : Fin n → α} (U : Fin n → unitary (F →L[ℂ] F)) (X : Fin n → E →L[ℂ] F)
    (hX : ∀ j, ∑' i, ‖X j (b i)‖ₑ ^ 2 ≠ ∞)
    (htr : (Z a : ℂ) = C * ∑' k, ⟪c k, (List.ofFn fun j ↦
      (U j : F →L[ℂ] F) * (X j ∘L ContinuousLinearMap.adjoint (X j))).prod (c k)⟫_ℂ)
    (htr' : ∀ j, (Z (a' j) : ℂ) = C * ∑' k,
      ⟪c k, ((X j ∘L ContinuousLinearMap.adjoint (X j)) ^ n) (c k)⟫_ℂ) :
    Z a ^ n ≤ ∏ j, Z (a' j) := by
  have hnorm : ∀ {x : ℝ} {z : ℂ}, 0 ≤ x → (x : ℂ) = C * z → x = C * ‖z‖ := fun {x z} hx h ↦ by
    have := congrArg norm h
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hC] at this
  rw [hnorm (hZ a) htr, mul_pow]
  simp only [fun j ↦ hnorm (hZ (a' j)) (htr' j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.norm_tsum_inner_prod_ofFn_unitary_mul_pow_le b c n U X hX)
    (pow_nonneg hC n)

/-- **Slice Hölder in one time direction** ([M] Theorem 9.2, first step, from the coordinate
external-field identity [M] (7.42), [Q] (3.41)). Order the times of the direction `μ` by
`e : Fin n ≃ A μ`. Suppose that for every cochain `β`,
`Z(β) = C tr(∏ⱼ U(electric part of β at e j) X(β at e j) X(β at e j)⋆)`, with unitaries `U`,
`U(0) = 1`, and Hilbert–Schmidt maps `X` of the magnetic slices `timeSlice μ t β`. Then
`Z(β)^n ≤ ∏ₜ Z(timeSlice μ t β)`: the identity at the sliced cochain, which has no electric part
and the same magnetic part at every time, is `Z(timeSlice μ t β) = C tr((Xₜ Xₜ⋆)^n)`. -/
theorem pow_le_prod_timeSlice_of_trace_eq {ι' : Type*} [DecidableEq ι'] {A : ι' → Type*}
    [∀ i, DecidableEq (A i)] {k : ℕ} (μ : ι') [Fintype (A μ)] {n : ℕ} (e : Fin n ≃ A μ)
    {Z : (CubicalCell (∀ i, A i) ι' k → ℝ) → ℝ} (hZ : ∀ β, 0 ≤ Z β) (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ F) {C : ℝ} (hC : 0 ≤ C)
    (U : (CubicalCell (∀ i, A i) ι' k → ℝ) → unitary (F →L[ℂ] F)) (hU : U 0 = 1)
    (X : (CubicalCell (∀ i, A i) ι' k → ℝ) → E →L[ℂ] F)
    (hX : ∀ β, ∑' i, ‖X β (b i)‖ₑ ^ 2 ≠ ∞)
    (htr : ∀ β, (Z β : ℂ) = C * ∑' k, ⟪c k, (List.ofFn fun j ↦
      (U (electricSlice μ (e j) β) : F →L[ℂ] F) * (X (timeSlice μ (e j) β) ∘L
        ContinuousLinearMap.adjoint (X (timeSlice μ (e j) β)))).prod (c k)⟫_ℂ)
    (β : CubicalCell (∀ i, A i) ι' k → ℝ) :
    Z β ^ n ≤ ∏ t, Z (timeSlice μ t β) := by
  refine (pow_le_prod_of_trace_eq hZ b c hC (a' := fun j ↦ timeSlice μ (e j) β)
    (fun j ↦ U (electricSlice μ (e j) β)) (fun j ↦ X (timeSlice μ (e j) β)) (fun j ↦ hX _)
    (htr β) fun j ↦ ?_).trans_eq (Fintype.prod_equiv e _ _ fun _ ↦ rfl)
  rw [htr]
  simp only [electricSlice_timeSlice, timeSlice_timeSlice, hU, OneMemClass.coe_one, one_mul,
    List.ofFn_const, List.prod_replicate]

/-- The trace of a power of `X X⋆` in a Hilbert basis is the nonnegative real number
`‖tr ((X X⋆)^n)‖`. -/
theorem tsum_inner_pow_self_comp_adjoint_eq (c : HilbertBasis κ ℂ F) (X : E →L[ℂ] F) (n : ℕ) :
    ∑' k, ⟪c k, ((X ∘L ContinuousLinearMap.adjoint X) ^ n) (c k)⟫_ℂ =
      ((‖∑' k, ⟪c k, ((X ∘L ContinuousLinearMap.adjoint X) ^ n) (c k)⟫_ℂ‖ : ℝ) : ℂ) := by
  have hT : 0 ≤ X ∘L ContinuousLinearMap.adjoint X :=
    ContinuousLinearMap.nonneg_iff_isPositive.2
      (ContinuousLinearMap.isPositive_self_comp_adjoint X)
  set S := CFC.sqrt (X ∘L ContinuousLinearMap.adjoint X)
  have h : ∑' k, ⟪c k, ((X ∘L ContinuousLinearMap.adjoint X) ^ n) (c k)⟫_ℂ =
      ((∑' k, ‖(S ^ n) (c k)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ ContinuousLinearMap.inner_pow_apply_eq hT n (c k)
  rw [h, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]

/-- **Slice Hölder from a parameter-integrated transfer-operator trace** ([TP] Proposition 2.1,
"Hölder in `ξ`"; [LP] `eq:slab-external-trace` is the case of a one-point parameter space).
If
`Z(a) = C ∫ tr(∏ⱼ Uⱼ(ξ) Xⱼ(ξ) Xⱼ(ξ)⋆) dν(ξ)` and each `Z(aⱼ) = C ∫ tr((Xⱼ(ξ) Xⱼ(ξ)⋆)^n) dν(ξ)`,
with `Z ≥ 0`, unitaries `Uⱼ(ξ)`, Hilbert–Schmidt `Xⱼ(ξ)` and integrable traces of powers, then
`Z(a)^n ≤ ∏ⱼ Z(aⱼ)`: Schatten's inequality at each `ξ`
(`ContinuousLinearMap.norm_tsum_inner_prod_ofFn_unitary_mul_pow_le`), then Hölder's inequality in
`ξ` (`ENNReal.lintegral_pow_le_prod_lintegral`). -/
theorem pow_le_prod_of_integral_trace_eq {α : Type*} {Z : α → ℝ} (hZ : ∀ a, 0 ≤ Z a)
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) {C : ℝ} (hC : 0 ≤ C) {n : ℕ} {a : α}
    {a' : Fin n → α} {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    (U : Fin n → Ξ → unitary (F →L[ℂ] F)) (X : Fin n → Ξ → E →L[ℂ] F)
    (hX : ∀ j ξ, ∑' i, ‖X j ξ (b i)‖ₑ ^ 2 ≠ ∞)
    (hint : ∀ j, Integrable (fun ξ ↦ ∑' k, ⟪c k, ((X j ξ ∘L
      ContinuousLinearMap.adjoint (X j ξ)) ^ n) (c k)⟫_ℂ) ν)
    (htr : (Z a : ℂ) = C * ∫ ξ, ∑' k, ⟪c k, (List.ofFn fun j ↦
      (U j ξ : F →L[ℂ] F) * (X j ξ ∘L ContinuousLinearMap.adjoint (X j ξ))).prod (c k)⟫_ℂ ∂ν)
    (htr' : ∀ j, (Z (a' j) : ℂ) = C * ∫ ξ, ∑' k,
      ⟪c k, ((X j ξ ∘L ContinuousLinearMap.adjoint (X j ξ)) ^ n) (c k)⟫_ℂ ∂ν) :
    Z a ^ n ≤ ∏ j, Z (a' j) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set τ : Ξ → ℂ := fun ξ ↦ ∑' k, ⟪c k, (List.ofFn fun j ↦
    (U j ξ : F →L[ℂ] F) * (X j ξ ∘L ContinuousLinearMap.adjoint (X j ξ))).prod (c k)⟫_ℂ
  set σ : Fin n → Ξ → ℂ := fun j ξ ↦ ∑' k,
    ⟪c k, ((X j ξ ∘L ContinuousLinearMap.adjoint (X j ξ)) ^ n) (c k)⟫_ℂ
  have hnorm : ∀ {x : ℝ} {z : ℂ}, 0 ≤ x → (x : ℂ) = C * z → x = C * ‖z‖ := fun {x z} hx h ↦ by
    have := congrArg norm h
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hC] at this
  -- Schatten at each parameter
  have hpt : ∀ ξ, ‖τ ξ‖ₑ ^ n ≤ ∏ j, ‖σ j ξ‖ₑ := fun ξ ↦ by
    have h := ContinuousLinearMap.norm_tsum_inner_prod_ofFn_unitary_mul_pow_le b c n
      (fun j ↦ U j ξ) (fun j ↦ X j ξ) fun j ↦ hX j ξ
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ norm_nonneg (σ j ξ)]
    exact ENNReal.ofReal_le_ofReal h
  -- Hölder in the parameter
  have hhol := ENNReal.lintegral_pow_le_prod_lintegral hn (μ := ν) (f := fun ξ ↦ ‖τ ξ‖ₑ)
    (g := fun j ξ ↦ ‖σ j ξ‖ₑ) (fun j ↦ (hint j).aestronglyMeasurable.enorm) (ae_of_all _ hpt)
  -- the factors are integrals of nonnegative traces
  have hfac : ∀ j, ENNReal.ofReal (Z (a' j)) = ENNReal.ofReal C * ∫⁻ ξ, ‖σ j ξ‖ₑ ∂ν := fun j ↦ by
    have hσ : ∫ ξ, σ j ξ ∂ν = ((∫ ξ, ‖σ j ξ‖ ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦
        tsum_inner_pow_self_comp_adjoint_eq c (X j ξ) n)
    rw [hnorm (hZ _) (htr' j), hσ, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul hC, ofReal_integral_norm_eq_lintegral_enorm (hint j)]
  have hZa : ENNReal.ofReal (Z a) ≤ ENNReal.ofReal C * ∫⁻ ξ, ‖τ ξ‖ₑ ∂ν := by
    rw [hnorm (hZ a) htr, ENNReal.ofReal_mul hC, ofReal_norm]
    exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
  have key : ENNReal.ofReal (Z a ^ n) ≤ ENNReal.ofReal (∏ j, Z (a' j)) := by
    rw [ENNReal.ofReal_pow (hZ a), ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hZ (a' j)]
    simp only [hfac]
    calc ENNReal.ofReal (Z a) ^ n ≤ (ENNReal.ofReal C * ∫⁻ ξ, ‖τ ξ‖ₑ ∂ν) ^ n :=
          pow_le_pow_left' hZa n
      _ = ENNReal.ofReal C ^ n * (∫⁻ ξ, ‖τ ξ‖ₑ ∂ν) ^ n := mul_pow _ _ _
      _ ≤ ENNReal.ofReal C ^ n * ∏ j, ∫⁻ ξ, ‖σ j ξ‖ₑ ∂ν := mul_le_mul_right hhol _
      _ = ∏ j, ENNReal.ofReal C * ∫⁻ ξ, ‖σ j ξ‖ₑ ∂ν := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun j _ ↦ hZ (a' j))).1 key

/-- **Slice Hölder in one time direction from a parameter-integrated trace** ([TP] Proposition
2.1, first step; [LP] `eq:slab-magnetic-reduction` for a one-point parameter space). Order the
times of the direction `μ` by `e : Fin n ≃ A μ`. Suppose that for every cochain `β`,
`Z(β) = C ∫ tr(∏ⱼ U_ξ(electric part of β at e j) X_ξ(β at e j) X_ξ(β at e j)⋆) dν(ξ)`, with
unitaries `U_ξ`, `U_ξ(0) = 1`, Hilbert–Schmidt maps `X_ξ` of the magnetic slices, and integrable
traces of powers. Then `Z(β)^n ≤ ∏ₜ Z(timeSlice μ t β)`. -/
theorem pow_le_prod_timeSlice_of_integral_trace_eq {ι' : Type*} [DecidableEq ι'] {A : ι' → Type*}
    [∀ i, DecidableEq (A i)] {k : ℕ} (μ : ι') [Fintype (A μ)] {n : ℕ} (e : Fin n ≃ A μ)
    {Z : (CubicalCell (∀ i, A i) ι' k → ℝ) → ℝ} (hZ : ∀ β, 0 ≤ Z β) (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ F) {C : ℝ} (hC : 0 ≤ C) {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} (U : Ξ → (CubicalCell (∀ i, A i) ι' k → ℝ) → unitary (F →L[ℂ] F))
    (hU : ∀ ξ, U ξ 0 = 1) (X : Ξ → (CubicalCell (∀ i, A i) ι' k → ℝ) → E →L[ℂ] F)
    (hX : ∀ ξ β, ∑' i, ‖X ξ β (b i)‖ₑ ^ 2 ≠ ∞)
    (hint : ∀ β, Integrable (fun ξ ↦ ∑' k, ⟪c k, ((X ξ β ∘L
      ContinuousLinearMap.adjoint (X ξ β)) ^ n) (c k)⟫_ℂ) ν)
    (htr : ∀ β, (Z β : ℂ) = C * ∫ ξ, ∑' k, ⟪c k, (List.ofFn fun j ↦
      (U ξ (electricSlice μ (e j) β) : F →L[ℂ] F) * (X ξ (timeSlice μ (e j) β) ∘L
        ContinuousLinearMap.adjoint (X ξ (timeSlice μ (e j) β)))).prod (c k)⟫_ℂ ∂ν)
    (β : CubicalCell (∀ i, A i) ι' k → ℝ) :
    Z β ^ n ≤ ∏ t, Z (timeSlice μ t β) := by
  refine (pow_le_prod_of_integral_trace_eq hZ b c hC (a' := fun j ↦ timeSlice μ (e j) β)
    (fun j ξ ↦ U ξ (electricSlice μ (e j) β)) (fun j ξ ↦ X ξ (timeSlice μ (e j) β))
    (fun j ξ ↦ hX ξ _) (fun j ↦ hint _) (htr β) fun j ↦ ?_).trans_eq
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl)
  rw [htr]
  simp only [electricSlice_timeSlice, timeSlice_timeSlice, hU, OneMemClass.coe_one, one_mul,
    List.ofFn_const, List.prod_replicate]

end Trace

/-! ### Completing the square -/

section Normalization

variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]

/-- **The partition function with a Maxwell shift**,
`Z(β) = ∫ e^{-‖F + β‖²/2} w`, in `ℝ≥0∞` ([M] (9.1), [Q] (3.40) for `w = det 𝒟_A`). -/
noncomputable def shiftedPartition (ν : Measure Ω) (F : Ω → S → ℝ) (w : Ω → ℝ) (β : S → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ s, (F x s + β s) ^ 2) / 2) * w x) ∂ν

theorem pairing_eq_sum (β : S →₀ ℝ) (F : S → ℝ) : pairing β F = ∑ s, β s * F s :=
  Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _

theorem normSq_eq_sum (β : S →₀ ℝ) : normSq β = ∑ s, β s ^ 2 :=
  Finsupp.sum_fintype _ _ fun _ ↦ zero_pow two_ne_zero

/-- **Gaussian domination by completing the square** ([M] Theorem 9.2, last step): if no Maxwell
shift increases the partition function above `Z > 0`, the law `e^{-‖F‖²/2} w / Z` of `F` is
Gaussian dominated with constant `1/2`: `e^{⟨β, F⟩} e^{-‖F‖²/2} = e^{‖β‖²/2} e^{-‖F - β‖²/2}`. -/
theorem isGaussianDominated_map_withDensity {ν : Measure Ω} {F : Ω → S → ℝ} (hF : Measurable F)
    {w : Ω → ℝ} (hw : Measurable w) {Z : ℝ} (hZ : 0 < Z)
    (hshift : ∀ β, shiftedPartition ν F w β ≤ ENNReal.ofReal Z) :
    IsGaussianDominated (1 / 2) ((ν.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (-(∑ s, F x s ^ 2) / 2) * w x / Z)).map F) := by
  intro β
  have hmeas : Measurable fun x ↦
      ENNReal.ofReal (Real.exp (-(∑ s, F x s ^ 2) / 2) * w x / Z) := by
    refine ENNReal.measurable_ofReal.comp ((Measurable.mul ?_ hw).div_const _)
    exact Real.measurable_exp.comp ((Finset.measurable_sum _ fun s _ ↦
      ((measurable_pi_apply s).comp hF).pow_const 2).neg.div_const _)
  rw [lintegral_map (f := fun G ↦ ENNReal.ofReal (Real.exp (pairing β G)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pairing β))) hF,
    lintegral_withDensity_eq_lintegral_mul _ hmeas
    (g := fun x ↦ ENNReal.ofReal (Real.exp (pairing β (F x))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_pairing β).comp hF)))]
  simp only [Pi.mul_apply]
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (-(∑ s, F x s ^ 2) / 2) * w x / Z) *
      ENNReal.ofReal (Real.exp (pairing β (F x))) =
      ENNReal.ofReal (Real.exp (normSq β / 2) / Z) *
        ENNReal.ofReal (Real.exp (-(∑ s, (F x s + (-β : S →₀ ℝ) s) ^ 2) / 2) * w x) := by
    intro x
    by_cases hwx : 0 ≤ w x
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : ∑ s, (F x s + (-β : S →₀ ℝ) s) ^ 2 =
          ∑ s, F x s ^ 2 - 2 * pairing β (F x) + normSq β := by
        rw [pairing_eq_sum, normSq_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Finsupp.coe_neg, Pi.neg_apply]
        ring
      rw [hsq]
      have e : Real.exp (-(∑ s, F x s ^ 2) / 2) * Real.exp (pairing β (F x)) =
          Real.exp (normSq β / 2) *
            Real.exp (-(∑ s, F x s ^ 2 - 2 * pairing β (F x) + normSq β) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-(∑ s, F x s ^ 2) / 2) * w x / Z * Real.exp (pairing β (F x))
          = w x / Z * (Real.exp (-(∑ s, F x s ^ 2) / 2) * Real.exp (pairing β (F x))) := by
            ring
        _ = _ := by rw [e]; ring
    · have h1 : Real.exp (-(∑ s, F x s ^ 2) / 2) * w x / Z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (not_le.1 hwx).le) hZ.le
      have h2 : Real.exp (-(∑ s, (F x s + (-β : S →₀ ℝ) s) ^ 2) / 2) * w x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_le.1 hwx).le
      rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, zero_mul, mul_zero]
  rw [lintegral_congr fun x ↦ hpt x, lintegral_const_mul _ ?_]
  · calc ENNReal.ofReal (Real.exp (normSq β / 2) / Z) * shiftedPartition ν F w (-β : S →₀ ℝ)
        ≤ ENNReal.ofReal (Real.exp (normSq β / 2) / Z) * ENNReal.ofReal Z := by
          gcongr
          exact hshift _
      _ = ENNReal.ofReal (Real.exp ((1 / 2 : ℝ≥0) * normSq β)) := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hZ.ne']
          congr 2
          push_cast
          ring
  · refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ hw)
    exact Real.measurable_exp.comp ((Finset.measurable_sum _ fun s _ ↦
      (((measurable_pi_apply s).comp hF).add_const _).pow_const 2).neg.div_const _)

end Normalization

/-- **The complex exponential bound** ([M] Theorem 9.2, [Q] (3.44)): under Gaussian domination
with constant `C`, `|E e^{∑ᵢ zᵢ ⟨βᵢ, F⟩}| ≤ e^{C ‖∑ᵢ (re zᵢ) βᵢ‖²}`. -/
theorem norm_integral_cexp_pairing_le {S ι' : Type*} {μ : Measure (S → ℝ)} {C : ℝ≥0}
    (h : IsGaussianDominated C μ) (s : Finset ι') (z : ι' → ℂ) (β : ι' → S →₀ ℝ) :
    ‖∫ F, Complex.exp (∑ i ∈ s, z i * pairing (β i) F) ∂μ‖ ≤
      Real.exp (C * normSq (∑ i ∈ s, (z i).re • β i)) := by
  have hre : ∀ F, (∑ i ∈ s, z i * pairing (β i) F).re = pairing (∑ i ∈ s, (z i).re • β i) F := by
    intro F
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih, pairing_add_left,
        pairing_smul_left, Complex.re_mul_ofReal]
  have h1 := enorm_integral_le_lintegral_enorm (μ := μ)
    (fun F ↦ Complex.exp (∑ i ∈ s, z i * pairing (β i) F))
  simp only [← ofReal_norm, Complex.norm_exp, hre] at h1
  have h2 := h1.trans (h (∑ i ∈ s, (z i).re • β i))
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h2

/-- **Coordinate Gaussian domination of a cochain law** ([M] Theorem 9.2, [Q] Theorem 3.5,
abstract form). Let `F` be a random `k`-cochain on a finite product `∀ i, A i` and `w ≥ 0` a
weight with `0 < Z(0) < ∞` and `Z(β) < ∞`, `Z` the shifted partition function. If the slice
Hölder inequality holds in the distinct directions of a list `l` with `k + |l| > d` — for
instance by `pow_le_prod_timeSlice_of_trace_eq` from a transfer-operator trace in each time
direction — then the law `e^{-‖F‖²/2} w / Z(0)` of `F` is Gaussian dominated with constant
`1/2`. -/
theorem isGaussianDominated_of_forall_mem_pow_le_prod_timeSlice {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {k : ℕ} {ν : Measure Ω} {F : Ω → CubicalCell (∀ i, A i) ι k → ℝ}
    (hF : Measurable F) {w : Ω → ℝ} (hw : Measurable w)
    (hfin : ∀ β, shiftedPartition ν F w β ≠ ∞) (hpos : shiftedPartition ν F w 0 ≠ 0)
    {l : List ι} (hl : l.Nodup) (hk : Fintype.card ι < k + l.length)
    (hslice : ∀ μ ∈ l, ∀ β, (shiftedPartition ν F w β).toReal ^ Fintype.card (A μ) ≤
      ∏ t, (shiftedPartition ν F w (timeSlice μ t β)).toReal) :
    IsGaussianDominated (1 / 2) ((ν.withDensity fun x ↦
      ENNReal.ofReal (Real.exp (-(∑ s, F x s ^ 2) / 2) * w x /
        (shiftedPartition ν F w 0).toReal)).map F) := by
  refine isGaussianDominated_map_withDensity hF hw
    (ENNReal.toReal_pos hpos (hfin 0)) fun β ↦ ?_
  rw [← ENNReal.ofReal_toReal (hfin β)]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_mem_pow_le_prod_timeSlice
    (fun _ ↦ ENNReal.toReal_nonneg) hl hk hslice β)

end RandomField
