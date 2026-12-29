/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsStencil
public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Mathlib.Algebra.Order.BigOperators.Group.SumCompInjective

/-!
# The plaquette sum of the Taylor remainder of the action in the norm (43)

T. Bałaban, CMP 102 (1985), 277, (31), (36)–(40), (43): the plaquette majorant
`∑_p (‖S_p‖ m_p² + ‖W(∂p) - 1‖ m_p³ + m_p⁴ e^{m_p})` of the remainder of order two of the Wilson
action, `S_p` the sum of the covariant generators of `Z` around `∂p` and `m_p` the sum of their
norms, is at most `C ‖Z‖ ∑_l ℓ(l)⁻² ‖Z(l)‖²` on the ball `‖Z‖ ≤ 1` of the norm (43), at a background
with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `α ≤ 1`, on domains separated by `ϱ ≥ 4 L`.

* `length_covPathGens`, `sum_map_norm_covPathGens_squareWord_le`: four generators, each at most
  the sum of the four values on `∂p`;
* `norm_sum_covPathGens_squareWord_le`: `‖S_p‖` by the two covariant differences at the base
  site and the holonomy defect (`covariantCurlC_sub_covariantExtCurl`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X]

/-- The covariant generators of a word are as many as its letters. -/
theorem length_covPathGens {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
    (e : ι → X) (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) : (covPathGens e W h x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp [covPathGens, ih]

/-- **The covariant generators of a plaquette** are four, each at most the sum `s_p` of the norms of
`h` on the four links of `∂p`, so their norms sum to at most `4 s_p`. -/
theorem sum_map_norm_covPathGens_squareWord_le [Nontrivial A] [LinearOrder ι] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ((covPathGens e W h p.site (squareWord p)).map (‖·‖)).sum ≤
      4 * (‖h ⟨p.site, p.dir1⟩‖ + ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ +
        ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖h ⟨p.site, p.dir2⟩‖) := by
  have h1 := norm_nonneg (h ⟨p.site, p.dir1⟩)
  have h2 := norm_nonneg (h ⟨p.site + e p.dir1, p.dir2⟩)
  have h3 := norm_nonneg (h ⟨p.site + e p.dir2, p.dir1⟩)
  have h4 := norm_nonneg (h ⟨p.site, p.dir2⟩)
  have hW : ∀ l ∈ pathLinks e p.site (squareWord p),
      ‖W l • (1 : A)‖ ≤ 1 ∧ ‖(W l)⁻¹ • (1 : A)‖ ≤ 1 := fun l _ ↦
    ⟨by rw [Submonoid.smul_def, smul_eq_mul, mul_one, CStarRing.norm_coe_unitary],
      by rw [Submonoid.smul_def, smul_eq_mul, mul_one, CStarRing.norm_coe_unitary]⟩
  have hh : ∀ l ∈ pathLinks e p.site (squareWord p), ‖h l‖ ≤
      ‖h ⟨p.site, p.dir1⟩‖ + ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ +
        ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖h ⟨p.site, p.dir2⟩‖ := fun l hl ↦ by
    rw [pathLinks_squareWord] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> linarith
  have hlet : ∀ g ∈ covPathGens e W h p.site (squareWord p), ‖g‖ ≤
      ‖h ⟨p.site, p.dir1⟩‖ + ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ +
        ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖h ⟨p.site, p.dir2⟩‖ := fun g hg ↦ by
    have := norm_le_of_mem_covPathGens e W h p.site (squareWord p) le_rfl hW hh hg
    rwa [one_pow, one_mul] at this
  have hs := List.sum_le_length_nsmul ((covPathGens e W h p.site (squareWord p)).map (‖·‖))
    (‖h ⟨p.site, p.dir1⟩‖ + ‖h ⟨p.site + e p.dir1, p.dir2⟩‖ +
      ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖h ⟨p.site, p.dir2⟩‖) (by simpa using hlet)
  rw [List.length_map, length_covPathGens, show (squareWord p).length = 4 from rfl,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  exact hs

/-- **The sum of the covariant generators of a plaquette** `p = (x; μ, ν)` is at most the two
covariant differences `∇_μ h_ν(x)`, `∇_ν h_μ(x)` plus `2 ‖W(∂p) - 1‖ (‖h(x, ν)‖ + ‖h(x + e ν, μ)‖)`:
the sum is the linearised holonomy `C_p`, and `C_p - T_p = (Ad_{W(∂p)} - 1) v`,
`‖v‖ ≤ ‖h(x, ν)‖ + ‖h(x + e ν, μ)‖`. -/
theorem norm_sum_covPathGens_squareWord_le [LinearOrder ι] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    ‖(covPathGens e W h p.site (squareWord p)).sum‖ ≤
      ‖unitaryConj (W ⟨p.site, p.dir1⟩) (h ⟨p.site + e p.dir1, p.dir2⟩) - h ⟨p.site, p.dir2⟩‖ +
      ‖unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩) - h ⟨p.site, p.dir1⟩‖ +
      2 * ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        (‖h ⟨p.site, p.dir2⟩‖ + ‖h ⟨p.site + e p.dir2, p.dir1⟩‖) := by
  have hC : (covPathGens e W h p.site (squareWord p)).sum = covariantCurlC e W h p :=
    sum_covPathGens e W h p.site (squareWord p)
  have hd := covariantCurlC_sub_covariantExtCurl e W h p
  rw [covariantExtCurl_apply, covariantSquareCurl_apply] at hd
  have hsplit : covariantCurlC e W h p =
      (unitaryConj (W ⟨p.site, p.dir1⟩) (h ⟨p.site + e p.dir1, p.dir2⟩) - h ⟨p.site, p.dir2⟩) -
        (unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩) - h ⟨p.site, p.dir1⟩) +
        (unitaryConj (plaquetteHolonomy e W p) (-(h ⟨p.site, p.dir2⟩ +
          unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩))) -
          -(h ⟨p.site, p.dir2⟩ +
            unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩))) := by
    rw [← hd]
    abel
  have hv : ‖-(h ⟨p.site, p.dir2⟩ +
      unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩))‖ ≤
      ‖h ⟨p.site, p.dir2⟩‖ + ‖h ⟨p.site + e p.dir2, p.dir1⟩‖ := by
    rw [norm_neg]
    exact (norm_add_le _ _).trans_eq (by rw [norm_unitaryConj_apply])
  have hP := (norm_unitaryConj_sub_le (plaquetteHolonomy e W p) (-(h ⟨p.site, p.dir2⟩ +
    unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩)))).trans
    (mul_le_mul_of_nonneg_left hv (mul_nonneg zero_le_two (norm_nonneg _)))
  rw [hC, hsplit]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hP)

/-- `(a + b + c + d)² ≤ 4 (a² + b² + c² + d²)`. -/
theorem sq_add_add_add_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
    sq_nonneg (b - d), sq_nonneg (c - d)]

/-- `a⁴ ≤ ζ (i² a²)` for `0 ≤ a ≤ ζ i`, `0 ≤ ζ ≤ 1`. -/
theorem pow_four_le_mul_sq_mul_sq {ζ a i : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (ha : 0 ≤ a)
    (hai : a ≤ ζ * i) : a ^ 4 ≤ ζ * (i ^ 2 * a ^ 2) := by
  have h1 : a ^ 2 ≤ ζ ^ 2 * i ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ha hai 2
  have h2 : ζ ^ 2 * i ^ 2 ≤ ζ * i ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hζ0 hζ1 two_ne_zero) (sq_nonneg i)
  calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
    _ ≤ (ζ * i ^ 2) * a ^ 2 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg a)
    _ = ζ * (i ^ 2 * a ^ 2) := by ring

/-- **The plaquette term of the remainder in lattice weights** (real inequality): for the four
values `aₖ ≤ ζ iₖ` on `∂p` (`iₖ ≤ 1` the inverse scales of their sites, `i₀` the base site's,
`i₀ ≤ L i₁`, `i₀ ≤ L i₂`), `m ≤ 4 ∑ aₖ`, the curl `G ≤ d₁ + d₂ + 2 P (a₄ + a₃)` with
`dⱼ ≤ ζ i₀²`, `P ≤ α i₀²`, and `ζ, α ≤ 1`:
`G m² + P m³ + m⁴ e^m ≤ (1408 L² + 16384 e¹⁶) ζ (i₀² a₁² + i₁² a₂² + i₂² a₃² + i₀² a₄²)`. -/
theorem mul_sq_add_mul_pow_three_add_pow_four_mul_exp_le
    {L ζ α i₀ i₁ i₂ a₁ a₂ a₃ a₄ d₁ d₂ G P m : ℝ}
    (hL : 1 ≤ L) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hα1 : α ≤ 1) (hi₀ : 0 ≤ i₀) (hi₀1 : i₀ ≤ 1)
    (hi₁1 : i₁ ≤ 1) (hi₂1 : i₂ ≤ 1) (hc₁ : i₀ ≤ L * i₁)
    (hc₂ : i₀ ≤ L * i₂) (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂) (ha₃0 : 0 ≤ a₃) (ha₄0 : 0 ≤ a₄)
    (ha₁ : a₁ ≤ ζ * i₀) (ha₂ : a₂ ≤ ζ * i₁) (ha₃ : a₃ ≤ ζ * i₂) (ha₄ : a₄ ≤ ζ * i₀)
    (hd₁ : d₁ ≤ ζ * i₀ ^ 2) (hd₂ : d₂ ≤ ζ * i₀ ^ 2) (hP : P ≤ α * i₀ ^ 2)
    (hG : G ≤ d₁ + d₂ + 2 * P * (a₄ + a₃)) (hm0 : 0 ≤ m)
    (hm : m ≤ 4 * (a₁ + a₂ + a₃ + a₄)) :
    G * m ^ 2 + P * m ^ 3 + m ^ 4 * Real.exp m ≤ (1408 * L ^ 2 + 16384 * Real.exp 16) * ζ *
      (i₀ ^ 2 * a₁ ^ 2 + i₁ ^ 2 * a₂ ^ 2 + i₂ ^ 2 * a₃ ^ 2 + i₀ ^ 2 * a₄ ^ 2) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = i₀ ^ 2 * a₁ ^ 2 + i₁ ^ 2 * a₂ ^ 2 + i₂ ^ 2 * a₃ ^ 2 + i₀ ^ 2 * a₄ ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = a₁ + a₂ + a₃ + a₄ := ⟨_, rfl⟩
  rw [← hQ]
  rw [← hs] at hm
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have e₁ : i₀ ^ 2 ≤ L ^ 2 * i₁ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hi₀ hc₁ 2
  have e₂ : i₀ ^ 2 ≤ L ^ 2 * i₂ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hi₀ hc₂ 2
  have hsq : s ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    rw [hs]
    exact sq_add_add_add_le a₁ a₂ a₃ a₄
  have k₁ : i₀ ^ 2 * a₁ ^ 2 ≤ L ^ 2 * (i₀ ^ 2 * a₁ ^ 2) :=
    le_mul_of_one_le_left (by positivity) hL2
  have k₂ : i₀ ^ 2 * a₂ ^ 2 ≤ L ^ 2 * (i₁ ^ 2 * a₂ ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e₁ (sq_nonneg _)
  have k₃ : i₀ ^ 2 * a₃ ^ 2 ≤ L ^ 2 * (i₂ ^ 2 * a₃ ^ 2) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e₂ (sq_nonneg _)
  have k₄ : i₀ ^ 2 * a₄ ^ 2 ≤ L ^ 2 * (i₀ ^ 2 * a₄ ^ 2) :=
    le_mul_of_one_le_left (by positivity) hL2
  have hiQ : i₀ ^ 2 * s ^ 2 ≤ 4 * L ^ 2 * Q := by
    calc i₀ ^ 2 * s ^ 2 ≤ i₀ ^ 2 * (4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg i₀)
      _ = 4 * (i₀ ^ 2 * a₁ ^ 2 + i₀ ^ 2 * a₂ ^ 2 + i₀ ^ 2 * a₃ ^ 2 + i₀ ^ 2 * a₄ ^ 2) := by
          ring
      _ ≤ 4 * (L ^ 2 * (i₀ ^ 2 * a₁ ^ 2) + L ^ 2 * (i₁ ^ 2 * a₂ ^ 2) +
          L ^ 2 * (i₂ ^ 2 * a₃ ^ 2) + L ^ 2 * (i₀ ^ 2 * a₄ ^ 2)) := by linarith
      _ = 4 * L ^ 2 * Q := by rw [hQ]; ring
  have z₀ : ζ * i₀ ≤ ζ := (mul_le_mul_of_nonneg_left hi₀1 hζ0).trans_eq (mul_one ζ)
  have z₁ : ζ * i₁ ≤ ζ := (mul_le_mul_of_nonneg_left hi₁1 hζ0).trans_eq (mul_one ζ)
  have z₂ : ζ * i₂ ≤ ζ := (mul_le_mul_of_nonneg_left hi₂1 hζ0).trans_eq (mul_one ζ)
  have hs4 : s ≤ 4 * ζ := by rw [hs]; linarith
  have hm16 : m ≤ 16 * ζ := by linarith
  have hP1 : P ≤ i₀ ^ 2 :=
    hP.trans ((mul_le_mul_of_nonneg_right hα1 (sq_nonneg i₀)).trans_eq (one_mul _))
  have hG6 : G ≤ 6 * ζ * i₀ ^ 2 := by
    have h43 : a₄ + a₃ ≤ 2 * ζ := by linarith
    have h1 : 2 * P * (a₄ + a₃) ≤ 2 * i₀ ^ 2 * (2 * ζ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP1 zero_le_two) h43 (by positivity)
        (by positivity)
    linarith
  have hm2 : m ^ 2 ≤ 16 * s ^ 2 :=
    (pow_le_pow_left₀ hm0 hm 2).trans_eq (by ring)
  have T1 : G * m ^ 2 ≤ 384 * L ^ 2 * ζ * Q :=
    calc G * m ^ 2 ≤ (6 * ζ * i₀ ^ 2) * (16 * s ^ 2) :=
          mul_le_mul hG6 hm2 (sq_nonneg _) (by positivity)
      _ = 96 * ζ * (i₀ ^ 2 * s ^ 2) := by ring
      _ ≤ 96 * ζ * (4 * L ^ 2 * Q) := mul_le_mul_of_nonneg_left hiQ (by positivity)
      _ = 384 * L ^ 2 * ζ * Q := by ring
  have T2 : P * m ^ 3 ≤ 1024 * L ^ 2 * ζ * Q :=
    calc P * m ^ 3 = P * (m * m ^ 2) := by ring
      _ ≤ i₀ ^ 2 * ((16 * ζ) * (16 * s ^ 2)) :=
          mul_le_mul hP1 (mul_le_mul hm16 hm2 (sq_nonneg _) (by positivity))
            (by positivity) (sq_nonneg _)
      _ = 256 * ζ * (i₀ ^ 2 * s ^ 2) := by ring
      _ ≤ 256 * ζ * (4 * L ^ 2 * Q) := mul_le_mul_of_nonneg_left hiQ (by positivity)
      _ = 1024 * L ^ 2 * ζ * Q := by ring
  have q₁ := pow_four_le_mul_sq_mul_sq hζ0 hζ1 ha₁0 ha₁
  have q₂ := pow_four_le_mul_sq_mul_sq hζ0 hζ1 ha₂0 ha₂
  have q₃ := pow_four_le_mul_sq_mul_sq hζ0 hζ1 ha₃0 ha₃
  have q₄ := pow_four_le_mul_sq_mul_sq hζ0 hζ1 ha₄0 ha₄
  have hsq2 : (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) ^ 2 ≤
      4 * (a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4 + a₄ ^ 4) := by
    have h := sq_add_add_add_le (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (a₄ ^ 2)
    have e : ∀ a : ℝ, (a ^ 2) ^ 2 = a ^ 4 := fun a ↦ by ring
    simp only [e] at h
    exact h
  have hs4' : s ^ 4 ≤ 64 * ζ * Q :=
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = 16 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) ^ 2 := by ring
      _ ≤ 16 * (4 * (a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4 + a₄ ^ 4)) :=
          mul_le_mul_of_nonneg_left hsq2 (by norm_num)
      _ ≤ 64 * (ζ * (i₀ ^ 2 * a₁ ^ 2) + ζ * (i₁ ^ 2 * a₂ ^ 2) + ζ * (i₂ ^ 2 * a₃ ^ 2) +
          ζ * (i₀ ^ 2 * a₄ ^ 2)) := by linarith
      _ = 64 * ζ * Q := by rw [hQ]; ring
  have hm4 : m ^ 4 ≤ 256 * s ^ 4 := (pow_le_pow_left₀ hm0 hm 4).trans_eq (by ring)
  have hexp : Real.exp m ≤ Real.exp 16 := Real.exp_le_exp.2 (by linarith)
  have T3 : m ^ 4 * Real.exp m ≤ 16384 * Real.exp 16 * ζ * Q :=
    calc m ^ 4 * Real.exp m ≤ (256 * (64 * ζ * Q)) * Real.exp 16 :=
          mul_le_mul (hm4.trans (mul_le_mul_of_nonneg_left hs4' (by norm_num))) hexp
            (Real.exp_pos _).le (by positivity)
      _ = 16384 * Real.exp 16 * ζ * Q := by ring
  have e : (1408 * L ^ 2 + 16384 * Real.exp 16) * ζ * Q =
      384 * L ^ 2 * ζ * Q + 1024 * L ^ 2 * ζ * Q + 16384 * Real.exp 16 * ζ * Q := by ring
  rw [e]
  linarith

/-- **The four links of the plaquettes**: a link is the `k`-th link of `∂p` for at most `card ι`
plaquettes `p`, so `∑_p ∑_{l ∈ ∂p} F l ≤ 4 card ι ∑_l F l` for `F ≥ 0`. -/
theorem sum_plaquette_links_le [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
    {F : LatticeLink X ι → ℝ} (hF : ∀ l, 0 ≤ F l) :
    ∑ p : LatticePlaquette X ι, (F ⟨p.site, p.dir1⟩ + F ⟨p.site + e p.dir1, p.dir2⟩ +
      F ⟨p.site + e p.dir2, p.dir1⟩ + F ⟨p.site, p.dir2⟩) ≤
      4 * Fintype.card ι * ∑ l, F l := by
  have h1 := Fintype.sum_comp_le_card_nsmul_sum
    (fun p : LatticePlaquette X ι ↦ (⟨p.site, p.dir1⟩ : LatticeLink X ι)) (fun p ↦ p.dir2)
    (fun p q h ↦ by
      simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
      exact LatticePlaquette.ext h.1.1 h.1.2 h.2) hF
  have h2 := Fintype.sum_comp_le_card_nsmul_sum
    (fun p : LatticePlaquette X ι ↦ (⟨p.site + e p.dir1, p.dir2⟩ : LatticeLink X ι))
    (fun p ↦ p.dir1)
    (fun p q h ↦ by
      simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
      have hs := h.1.1
      rw [h.2] at hs
      exact LatticePlaquette.ext (add_right_cancel hs) h.2 h.1.2) hF
  have h3 := Fintype.sum_comp_le_card_nsmul_sum
    (fun p : LatticePlaquette X ι ↦ (⟨p.site + e p.dir2, p.dir1⟩ : LatticeLink X ι))
    (fun p ↦ p.dir2)
    (fun p q h ↦ by
      simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
      have hs := h.1.1
      rw [h.2] at hs
      exact LatticePlaquette.ext (add_right_cancel hs) h.1.2 h.2) hF
  have h4 := Fintype.sum_comp_le_card_nsmul_sum
    (fun p : LatticePlaquette X ι ↦ (⟨p.site, p.dir2⟩ : LatticeLink X ι)) (fun p ↦ p.dir1)
    (fun p q h ↦ by
      simp only [Prod.mk.injEq, LatticeLink.mk.injEq] at h
      exact LatticePlaquette.ext h.1.1 h.2 h.1.2) hF
  simp only [nsmul_eq_mul] at h1 h2 h3 h4
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A]

/-- **The values in the layer scale**: on a scaled space whose link weights are at least `ℓ`,
`‖Z(l)‖ ≤ ‖Z‖ ℓ(l)⁻¹`. -/
theorem norm_toFun_le_mul_inv_layerScale {V P : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Fintype P] {L n k : ℕ} [NeZero L] [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P V}
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l) (Z : ScaledSup S)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖ScaledSup.toFun Z l‖ ≤ ‖Z‖ * (layerScale L k Ω l.site)⁻¹ := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) l.site
  have h := (mul_le_mul_of_nonneg_right (hS l) (norm_nonneg (ScaledSup.toFun Z l))).trans
    (ScaledSup.weight_mul_norm_le Z l)
  rw [← div_eq_mul_inv, le_div_iff₀ hℓ, mul_comm]
  exact h

omit [Nontrivial A] in
/-- **The covariant differences in the layer scale**: on the covariant jet scaling with derivative
weights at least `ℓ²`, `‖W(x, ν) Z(x + e ν, μ) W(x, ν)⋆ - Z(x, μ)‖ ≤ ‖Z‖ ℓ(x)⁻²`. -/
theorem norm_unitaryConj_sub_le_mul_inv_layerScale_sq {L n k : ℕ} [NeZero L] [NeZero n]
    {Ω : ℕ → Finset (ι → ZMod n)} (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {w : LatticeLink (ι → ZMod n) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod n) ι × ι → ℝ} (hw' : ∀ d, 0 ≤ w' d)
    (hw'' : ∀ d, layerScale L k Ω d.1.site ^ 2 ≤ w' d)
    (Z : ScaledSup (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W w hw w' hw'))
    (l : LatticeLink (ι → ZMod n) ι) (ν : ι) :
    ‖unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) -
      ScaledSup.toFun Z l‖ ≤ ‖Z‖ * (layerScale L k Ω l.site)⁻¹ ^ 2 := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) l.site
  have hd := derWeight_mul_norm_le_covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
    hw hw' (ScaledSup.toFun Z) l ν
  have h1 : layerScale L k Ω l.site ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩)
      (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) - ScaledSup.toFun Z l‖ ≤ ‖Z‖ :=
    (mul_le_mul_of_nonneg_right (hw'' (l, ν)) (norm_nonneg _)).trans hd
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2), mul_comm]
  exact h1

/-- **The plaquette term of the remainder in the norm (43)**: on domains separated by `ϱ ≥ 4 L`,
at a background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `α ≤ 1`, for `‖Z‖ ≤ 1` in the covariant jet norm
with the layer weights, `‖S_p‖ m_p² + ‖W(∂p) - 1‖ m_p³ + m_p⁴ e^{m_p}` is at most
`(1408 L² + 16384 e¹⁶) ‖Z‖` times the sum of `ℓ⁻² ‖Z‖²` over the four links of `∂p`, `ℓ` at the
site of each link. -/
theorem sum_covPathGens_squareWord_term_le {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {α : ℝ} (hα1 : α ≤ 1)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2)
    (Z : ScaledSup (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      W (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)))
    (hZ : ‖Z‖ ≤ 1) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    ‖(covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).sum‖ *
        ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
          (‖·‖)).sum ^ 2 +
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
        ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
          (‖·‖)).sum ^ 3 +
      ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
          (‖·‖)).sum ^ 4 *
        Real.exp ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
          (‖·‖)).sum ≤
    (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16) * ‖Z‖ *
      ((layerScale L K Ω p.site ^ 2)⁻¹ * ‖ScaledSup.toFun Z ⟨p.site, p.dir1⟩‖ ^ 2 +
        (layerScale L K Ω (p.site + Pi.single p.dir1 1) ^ 2)⁻¹ *
          ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩‖ ^ 2 +
        (layerScale L K Ω (p.site + Pi.single p.dir2 1) ^ 2)⁻¹ *
          ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩‖ ^ 2 +
        (layerScale L K Ω p.site ^ 2)⁻¹ * ‖ScaledSup.toFun Z ⟨p.site, p.dir2⟩‖ ^ 2) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 NeZero.one_le
  have hℓ : ∀ y, 0 < layerScale L K Ω y := fun y ↦ layerScale_pos (NeZero.pos L) y
  have hi : ∀ y, 0 ≤ (layerScale L K Ω y)⁻¹ := fun y ↦ inv_nonneg.2 (hℓ y).le
  have hi1 : ∀ y, (layerScale L K Ω y)⁻¹ ≤ 1 := fun y ↦
    inv_le_one_of_one_le₀ (one_le_layerScale NeZero.one_le y)
  have hcmp : ∀ μ : ι, (layerScale L K Ω p.site)⁻¹ ≤
      L * (layerScale L K Ω (p.site + Pi.single μ 1))⁻¹ := fun μ ↦
    inv_le_mul_inv_of_le_mul (hℓ _) (hℓ _) (layerScale_le_mul_of_torusDist_le_two
      NeZero.one_le hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ
      (by rw [torusDist_comm]; exact (torusDist_add_single_le _ _).trans one_le_two))
  have ha : ∀ l, ‖ScaledSup.toFun Z l‖ ≤ ‖Z‖ * (layerScale L K Ω l.site)⁻¹ :=
    norm_toFun_le_mul_inv_layerScale (fun l ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l) Z
  have hd : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι),
      ‖unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun Z ⟨l.site + Pi.single ν 1, l.dir⟩) -
        ScaledSup.toFun Z l‖ ≤ ‖Z‖ * (layerScale L K Ω l.site)⁻¹ ^ 2 :=
    norm_unitaryConj_sub_le_mul_inv_layerScale_sq W _ _
      (fun d ↦ pow_le_pow_left₀ (hℓ _).le (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω d.1) 2)
      Z
  have hP : ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      α * (layerScale L K Ω p.site)⁻¹ ^ 2 :=
    (hW p).trans_eq (by rw [inv_pow, div_eq_mul_inv])
  have hm0 : 0 ≤ ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site
      (squareWord p)).map (‖·‖)).sum :=
    List.sum_nonneg (by simp)
  have key := mul_sq_add_mul_pow_three_add_pow_four_mul_exp_le
    (L := (L : ℝ)) (ζ := ‖Z‖) (α := α) (i₀ := (layerScale L K Ω p.site)⁻¹)
    (i₁ := (layerScale L K Ω (p.site + Pi.single p.dir1 1))⁻¹)
    (i₂ := (layerScale L K Ω (p.site + Pi.single p.dir2 1))⁻¹)
    (a₁ := ‖ScaledSup.toFun Z ⟨p.site, p.dir1⟩‖)
    (a₂ := ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩‖)
    (a₃ := ‖ScaledSup.toFun Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩‖)
    (a₄ := ‖ScaledSup.toFun Z ⟨p.site, p.dir2⟩‖)
    hL1 (norm_nonneg Z) hZ hα1 (hi _) (hi1 _) (hi1 _) (hi1 _) (hcmp p.dir1)
    (hcmp p.dir2) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (ha ⟨p.site, p.dir1⟩) (ha ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    (ha ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (ha ⟨p.site, p.dir2⟩)
    (hd ⟨p.site, p.dir2⟩ p.dir1) (hd ⟨p.site, p.dir1⟩ p.dir2) hP
    (norm_sum_covPathGens_squareWord_le (Pi.single · 1) W (ScaledSup.toFun Z) p)
    hm0 (sum_map_norm_covPathGens_squareWord_le (Pi.single · 1) W (ScaledSup.toFun Z) p)
  simp only [inv_pow] at key
  exact key

/-- **The plaquette sum of the remainder in the norm (43)**: under the hypotheses of
`sum_covPathGens_squareWord_term_le`, `∑_p (‖S_p‖ m_p² + ‖W(∂p) - 1‖ m_p³ + m_p⁴ e^{m_p})` is at
most `4 |ι| (1408 L² + 16384 e¹⁶) ‖Z‖ ∑_l ℓ(l)⁻² ‖Z(l)‖²`. -/
theorem sum_covPathGens_squareWord_terms_le {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {α : ℝ} (hα1 : α ≤ 1)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2)
    (Z : ScaledSup (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
      W (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)))
    (hZ : ‖Z‖ ≤ 1) :
    ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (‖(covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).sum‖ *
          ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
            (‖·‖)).sum ^ 2 +
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ *
          ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
            (‖·‖)).sum ^ 3 +
        ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site (squareWord p)).map
            (‖·‖)).sum ^ 4 *
          Real.exp ((covPathGens (Pi.single · 1) W (ScaledSup.toFun Z) p.site
            (squareWord p)).map (‖·‖)).sum) ≤
    4 * Fintype.card ι * (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16) * ‖Z‖ *
      ∑ l, (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun Z l‖ ^ 2 := by
  have hC : 0 ≤ (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16) * ‖Z‖ := by positivity
  have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
    sum_covPathGens_squareWord_term_le hΩ hϱ W hα1 hW Z hZ p
  rw [← Finset.mul_sum] at h1
  have h2 := sum_plaquette_links_le (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (F := fun l ↦ (layerScale L K Ω l.site ^ 2)⁻¹ * ‖ScaledSup.toFun Z l‖ ^ 2)
    (fun l ↦ by positivity)
  calc _ ≤ _ := h1
    _ ≤ (1408 * (L : ℝ) ^ 2 + 16384 * Real.exp 16) * ‖Z‖ *
        (4 * Fintype.card ι * ∑ l, (layerScale L K Ω l.site ^ 2)⁻¹ *
          ‖ScaledSup.toFun Z l‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hC
    _ = _ := by ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.length_covPathGens'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.length_covPathGens

/-- info:
'LatticeGauge.sum_map_norm_covPathGens_squareWord_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_map_norm_covPathGens_squareWord_le

/-- info:
'LatticeGauge.norm_sum_covPathGens_squareWord_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_covPathGens_squareWord_le

/-- info:
'LatticeGauge.sq_add_add_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sq_add_add_add_le

/-- info:
'LatticeGauge.pow_four_le_mul_sq_mul_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pow_four_le_mul_sq_mul_sq

/-- info:
'LatticeGauge.mul_sq_add_mul_pow_three_add_pow_four_mul_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mul_sq_add_mul_pow_three_add_pow_four_mul_exp_le

/-- info:
'LatticeGauge.sum_plaquette_links_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_plaquette_links_le

/-- info:
'LatticeGauge.Multiscale.norm_toFun_le_mul_inv_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_toFun_le_mul_inv_layerScale

/-- info:
'LatticeGauge.Multiscale.norm_unitaryConj_sub_le_mul_inv_layerScale_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_unitaryConj_sub_le_mul_inv_layerScale_sq

/-- info:
'LatticeGauge.Multiscale.sum_covPathGens_squareWord_term_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_covPathGens_squareWord_term_le

/-- info:
'LatticeGauge.Multiscale.sum_covPathGens_squareWord_terms_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_covPathGens_squareWord_terms_le
