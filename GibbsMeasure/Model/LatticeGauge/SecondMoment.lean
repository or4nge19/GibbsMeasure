/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ConstantCurvature

/-!
# Second moments of a bond kernel read on constant curvature fields

Let `K` be a finitely supported kernel on the links of `ℤ^ι` (the Hessian at `U = 1` of a local
gauge-invariant functional, in the directions `t₀ δ_b`), supported in `S × S`, and
`a_f(b) = ½ ∑_κ f_{κμ} (x_b)_κ` for a link `b = (x_b, μ)` the symmetric-gauge field of the constant
curvature `f` (`affineField`; `affineField_eq_symGauge`: it is the gauge of `curvatureField`).
Two numbers are read off `K`:

* the **coefficient along the constant curvature field** `cf = ½ ∑_{b,b'} K(b,b') a_f(b) a_f(b')`
  (the coefficient of `f²` of the functional along `U_f`; `cfCoeff`);
* the **coupling-increment coefficient** `∑_u Π_{μν}(u) u_μ u_ν`, `μ ≠ ν`, of the
  translation-invariant kernel `Π_{μν}(u) = ∑_x K((x,μ),(x+u,ν))` of the sum of the translates of
  `K` (`incrementCoeff`).

* `cfCoeff_eq`: `cf = ⅛ ∑ f_{κμ} f_{λν} m_{μκ,νλ}`, `m` the array of second moments
  (`secondMoment`).
* `incrementCoeff_eq`: the coupling-increment coefficient is the second moment
  `∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_{b'} - x_b)_μ (x_{b'} - x_b)_ν`.
* `cfCoeff_eq_quarter_incrementCoeff_mul`: **if the zeroth moments `∑_{b' ∥ ν} K(b,b')` and
  `∑_{b ∥ μ} K(b,b')` vanish (the Hessian of a gauge-invariant functional annihilates the
  gradients of the linear functions) and the array `m` is isotropic,
  `m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`, then for `μ ≠ ν` the coupling-increment
  coefficient is `β` and `cf = ¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑_{κ,λ} f_{κλ}²`** (for antisymmetric
  `f` this is `½ β ∑_{κ<λ} f_{κλ}²`): the coefficient along the constant curvature field, in the
  normalisation `½ β ∑_{κ<λ} |F_{κλ}|²`, is the coupling-increment coefficient.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The symmetric-gauge field of a constant curvature** `a_f(x, μ) = ½ ∑_κ f_{κμ} x_κ`. -/
noncomputable def affineField (f : ι → ι → ℝ) (b : LatticeLink (ι → ℤ) ι) : ℝ :=
  1 / 2 * ∑ κ, f κ b.dir * (b.site κ : ℝ)

/-- The symmetric-gauge field is the gauge of the constant curvature background. -/
theorem affineField_eq_symGauge (f : ι → ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    affineField f b = symGauge f b := by
  simp only [affineField, symGauge, MagneticKernel.intPhase_apply, unitVec, Pi.single_apply]
  have h (κ : ι) : ∑ c, f κ c * (b.site κ : ℝ) * ((if c = b.dir then 1 else 0 : ℤ) : ℝ) =
      f κ b.dir * (b.site κ : ℝ) := by
    rw [Finset.sum_eq_single b.dir (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp
  simp only [h]
  ring

variable (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ)
  (S : Finset (LatticeLink (ι → ℤ) ι))

/-- **The coefficient along the constant curvature field** `½ ∑_{b,b'} K(b,b') a_f(b) a_f(b')`. -/
noncomputable def cfCoeff (f : ι → ι → ℝ) : ℝ :=
  1 / 2 * ∑ b ∈ S, ∑ b' ∈ S, K b b' * affineField f b * affineField f b'

/-- **The array of second moments** `m_{μκ,νλ} = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_b)_κ (x_{b'})_λ`. -/
noncomputable def secondMoment (μ κ ν l : ι) : ℝ :=
  ∑ b ∈ S, ∑ b' ∈ S,
    if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site κ : ℝ) * (b'.site l : ℝ) else 0

/-- The translation-invariant kernel `Π_{μν}(u) = ∑_x K((x,μ),(x+u,ν))` of the sum of the
translates of `K`. -/
noncomputable def transKernel (μ ν : ι) (u : ι → ℤ) : ℝ :=
  ∑ b ∈ S, ∑ b' ∈ S, if b.dir = μ ∧ b'.dir = ν ∧ b'.site - b.site = u then K b b' else 0

/-- **The coupling-increment coefficient** `∑_u Π_{μν}(u) u_μ u_ν`, the sum over the finitely many
differences `u` of the sites of `S`. -/
noncomputable def incrementCoeff (μ ν : ι) : ℝ :=
  ∑ u ∈ (S ×ˢ S).image (fun p ↦ p.2.site - p.1.site),
    transKernel K S μ ν u * (u μ : ℝ) * (u ν : ℝ)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_sum_sum_comm' {α β γ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β)
    (C : Finset γ) (F : α → β → γ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, F a b c :=
  calc ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, F a b c :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The terms of the contraction of the second moments. -/
noncomputable def momentTerm (f : ι → ι → ℝ) (b b' : LatticeLink (ι → ℤ) ι) (κ μ l ν : ι) :
    ℝ :=
  f κ μ * f l ν * (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site κ : ℝ) * (b'.site l : ℝ)
    else 0)

theorem mul_affineField_mul (f : ι → ι → ℝ) (b b' : LatticeLink (ι → ℤ) ι) :
    K b b' * affineField f b * affineField f b' =
      1 / 4 * ∑ κ, ∑ μ, ∑ l, ∑ ν, momentTerm K f b b' κ μ l ν := by
  simp only [momentTerm, mul_ite, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [affineField, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
  ring

/-- **The coefficient along the constant curvature field is a contraction of the second
moments**: `cf = ⅛ ∑ f_{κμ} f_{λν} m_{μκ,νλ}`. -/
theorem cfCoeff_eq (f : ι → ι → ℝ) :
    cfCoeff K S f = 1 / 8 * ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν * secondMoment K S μ κ ν l := by
  have h1 : ∑ b ∈ S, ∑ b' ∈ S, K b b' * affineField f b * affineField f b' =
      1 / 4 * ∑ b ∈ S, ∑ b' ∈ S, ∑ κ, ∑ μ, ∑ l, ∑ ν, momentTerm K f b b' κ μ l ν := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ ↦ mul_affineField_mul K f b b'
  have h2 : ∑ b ∈ S, ∑ b' ∈ S, ∑ κ, ∑ μ, ∑ l, ∑ ν, momentTerm K f b b' κ μ l ν =
      ∑ κ, ∑ μ, ∑ l, ∑ ν, ∑ b ∈ S, ∑ b' ∈ S, momentTerm K f b b' κ μ l ν := by
    rw [sum_sum_sum_comm' S S Finset.univ
      (fun b b' κ ↦ ∑ μ, ∑ l, ∑ ν, momentTerm K f b b' κ μ l ν)]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [sum_sum_sum_comm' S S Finset.univ (fun b b' μ ↦ ∑ l, ∑ ν, momentTerm K f b b' κ μ l ν)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sum_sum_sum_comm' S S Finset.univ (fun b b' l ↦ ∑ ν, momentTerm K f b b' κ μ l ν)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact sum_sum_sum_comm' S S Finset.univ (fun b b' ν ↦ momentTerm K f b b' κ μ l ν)
  rw [cfCoeff, h1, h2, ← mul_assoc]
  norm_num
  congr 1
  simp only [momentTerm, secondMoment, Finset.mul_sum]

/-- **The coupling-increment coefficient is a second moment**:
`∑_u Π_{μν}(u) u_μ u_ν = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_{b'} - x_b)_μ (x_{b'} - x_b)_ν`. -/
theorem incrementCoeff_eq (μ ν : ι) : incrementCoeff K S μ ν = ∑ b ∈ S, ∑ b' ∈ S,
    if b.dir = μ ∧ b'.dir = ν then K b b' * ((b'.site μ : ℝ) - b.site μ) *
      ((b'.site ν : ℝ) - b.site ν) else 0 := by
  simp only [incrementCoeff, transKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' hb' ↦ ?_
  have hmem : b'.site - b.site ∈ (S ×ˢ S).image
      (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦ p.2.site - p.1.site) :=
    Finset.mem_image.2 ⟨(b, b'), Finset.mem_product.2 ⟨hb, hb'⟩, rfl⟩
  by_cases h : b.dir = μ ∧ b'.dir = ν
  · simp only [h, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [hmem, ↓reduceIte, Pi.sub_apply, Int.cast_sub]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : ¬(b.dir = μ ∧ b'.dir = ν ∧ b'.site - b.site = u) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
    simp [hne]

omit [Fintype ι] in
theorem sum_sum_ite_mul_mul_eq_zero
    (h₁ : ∀ b ∈ S, ∀ ν, ∑ b' ∈ S, (if b'.dir = ν then K b b' else 0) = 0) (μ ν κ l : ι) :
    ∑ b ∈ S, ∑ b' ∈ S, (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site κ : ℝ) *
      (b.site l : ℝ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have := h₁ b hb ν
  by_cases h : b.dir = μ
  · simp only [h, true_and]
    calc ∑ b' ∈ S, (if b'.dir = ν then K b b' * (b.site κ : ℝ) * (b.site l : ℝ) else 0)
        = (∑ b' ∈ S, if b'.dir = ν then K b b' else 0) * ((b.site κ : ℝ) * (b.site l : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b' _ ↦ by split_ifs <;> ring
      _ = 0 := by rw [this, zero_mul]
  · simp [h]

omit [Fintype ι] in
theorem sum_sum_ite_mul_mul_eq_zero'
    (h₂ : ∀ b' ∈ S, ∀ μ, ∑ b ∈ S, (if b.dir = μ then K b b' else 0) = 0) (μ ν κ l : ι) :
    ∑ b ∈ S, ∑ b' ∈ S, (if b.dir = μ ∧ b'.dir = ν then K b b' * (b'.site κ : ℝ) *
      (b'.site l : ℝ) else 0) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b' hb' ↦ ?_
  have := h₂ b' hb' μ
  by_cases h : b'.dir = ν
  · simp only [h, and_true]
    calc ∑ b ∈ S, (if b.dir = μ then K b b' * (b'.site κ : ℝ) * (b'.site l : ℝ) else 0)
        = (∑ b ∈ S, if b.dir = μ then K b b' else 0) * ((b'.site κ : ℝ) * (b'.site l : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      _ = 0 := by rw [this, zero_mul]
  · simp [h]

/-- **The coefficient along the constant curvature field is the coupling-increment
coefficient**: if the zeroth moments of `K` vanish (the Hessian of a gauge-invariant functional
annihilates the gradients `dω` of the linear functions `ω(x) = x_ν`) and the second moments are
isotropic, `m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`, then for `μ ≠ ν` the
coupling-increment coefficient `∑_u Π_{μν}(u) u_μ u_ν` is `β`, and
`cf = ¼ β ∑_{κ,λ} f_{κλ}² = ½ β ∑_{κ<λ} f_{κλ}²` for antisymmetric `f`. -/
theorem cfCoeff_eq_quarter_incrementCoeff_mul {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (h₁ : ∀ b ∈ S, ∀ ν, ∑ b' ∈ S, (if b'.dir = ν then K b b' else 0) = 0)
    (h₂ : ∀ b' ∈ S, ∀ μ, ∑ b ∈ S, (if b.dir = μ then K b b' else 0) = 0) (β : ℝ)
    (hm : ∀ μ κ ν l, secondMoment K S μ κ ν l =
      β * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)))
    {μ ν : ι} (hμν : μ ≠ ν) :
    incrementCoeff K S μ ν = β ∧
      cfCoeff K S f = 1 / 4 * incrementCoeff K S μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  have hinc : incrementCoeff K S μ ν = β := by
    rw [incrementCoeff_eq]
    have hsplit : ∀ b b' : LatticeLink (ι → ℤ) ι, (if b.dir = μ ∧ b'.dir = ν then
        K b b' * ((b'.site μ : ℝ) - b.site μ) * ((b'.site ν : ℝ) - b.site ν) else 0) =
        (if b.dir = μ ∧ b'.dir = ν then K b b' * (b'.site μ : ℝ) * (b'.site ν : ℝ) else 0) -
          (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site ν : ℝ) * (b'.site μ : ℝ) else 0) -
          (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site μ : ℝ) * (b'.site ν : ℝ) else 0) +
          (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site μ : ℝ) * (b.site ν : ℝ) else 0) := by
      intro b b'
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_sum_ite_mul_mul_eq_zero K S h₁, sum_sum_ite_mul_mul_eq_zero' K S h₂]
    have e1 := hm μ ν ν μ
    have e2 := hm μ μ ν ν
    simp only [secondMoment] at e1 e2
    rw [e1, e2]
    simp [hμν, Ne.symm hμν]
  refine ⟨hinc, ?_⟩
  rw [hinc, cfCoeff_eq]
  simp only [hm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have h2 : ∑ κ, ∑ μ', f κ μ' * f μ' κ * β = -(β * ∑ κ, ∑ μ', f κ μ' ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [hf κ μ']
    ring
  have h1 : ∑ κ, ∑ μ', f κ μ' * f κ μ' * β = β * ∑ κ, ∑ μ', f κ μ' ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ' _ ↦ by ring
  rw [h1, h2]
  ring

end LatticeGauge
