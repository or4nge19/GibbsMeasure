/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.Analysis.Complex.Liouville

/-!
# The current remainder in the normalised Hilbert–Schmidt norm (rs19 (R6-17))

At `A = M_n(ℂ)` with the normalised Hilbert–Schmidt seminorm `|X|₂ = (n⁻¹ Re tr (Xᴴ X))^{1/2}`
and `π` the traceless part (`Matrix.tracelessPartCLM`), research note rs19 r6 §6, (R6-17), first
inequality: for an increment `Z = η A` with `ℓ |A|₂ ≤ a`, `ℓ² |∇_U A|₂ ≤ a` on the staples of the
link `b` (in the carrier's units `|Z|₂ ≤ (η/ℓ) a`, `η |∇^η Z|₂ ≤ (η/ℓ)² a`), staple transports
with `|U(∂p) - 1|₂ ≤ c η²/ℓ²`, `0 < η ≤ ℓ`, `a, c ∈ [0, 1]`,
`ℓ³ |F(b)|₂ ≤ C_{d,n} (c + a) a`, `C_{d,n} = 4 (d - 1) (17 n + 20 n^{3/2} + (32/3) n^{3/2} e^{4√n})`
(`sqrt_re_trace_currentRemainder_le_scaled`).

The proof is rs19 §6.2: `|X|₂ ≤ ‖X‖ ≤ √n |X|₂` (`Matrix.re_trace_conjTranspose_mul_self_le`,
`Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self`), `‖π‖ ≤ 2`
(`Matrix.norm_tracelessPartCLM_le`), and the unsimplified operator-norm estimate
`norm_currentRemainder_le` at `r = √n t a`, `γ = √n t² a`, `ε = √n c t²`, `t = η/ℓ`, whose constant
is at most `t³ (34 n + 40 n^{3/2} + (64/3) n^{3/2} e^{4√n}) (c + a) a`
(`currentRemainder_constant_le_sqrt`). No operator-norm bound proved on the unit ball is applied
on the `√n`-ball.

**(R6-17), second inequality** (`sqrt_re_trace_currentRemainder_sub_le_scaled`): for increments
`Z₁, Z₂` with the bounds of the first inequality at amplitude `a₀`, difference at amplitude `b`
(`|Z₂ - Z₁|₂ ≤ (η/ℓ) b`, `η |∇^η Z₂ - ∇^η Z₁|₂ ≤ (η/ℓ)² b`) and `2 a₀ + c ≤ 1`,
`ℓ³ |F(Z₂) - F(Z₁)|₂ ≤ 4 C_{d,n} (c + a₀) b`. Proof (rs19 §6.2): `|·|₂` is `n^{-1/2}` times the
norm of the separated GNS space of the trace (`PositiveLinearMap.normedAddCommGroupPreGNS` of
`Matrix.tracePositiveLinearMap`, faithful), in which `F` along the complex line through `Z₁, Z₂` is
holomorphic (`analyticAt_currentRemainder`); on the circles of radius `R` about the segment the
first inequality holds at amplitude `a₀ + R b ≤ 2 a₀ + c`
(`sqrt_re_trace_currentRemainder_sub_le_div`), and Cauchy's estimate along the segment
(`Complex.norm_sub_le_of_forall_mem_sphere_norm_le`) at `R = (a₀ + c) / min b (2 a₀)` gives the
bound.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace LatticeGauge

/-- The polynomial bound behind (R6-17): at `r = s t a`, `γ = s t² a`, `ε = s c t²` with `s ≥ 1`,
`0 < t ≤ 1` and `a, c ∈ [0, 1]`, the constant of `norm_currentRemainder_le` is at most
`t³ (34 s² + 40 s³ + (64/3) s³ e^{4s}) (c + a) a`. -/
theorem currentRemainder_constant_le_sqrt {s t a c : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (ht1 : t ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    64 / 3 * (s * t * a) ^ 3 * Real.exp (4 * (s * t * a)) +
        (8 * (s * t * a) + 16 * (s * t * a) ^ 2 * Real.exp (4 * (s * t * a))) * (s * c * t ^ 2) +
        2 * (s * t * a) * (s * t ^ 2 * a) +
        14 * (s * t * a) * (s * t ^ 2 * a + 2 * (s * c * t ^ 2) * (s * t * a)) +
        6 * (s * t ^ 2 * a + 2 * (s * c * t ^ 2) * (s * t * a)) ^ 2 +
        10 * (s * c * t ^ 2) * (s * t * a) ≤
      t ^ 3 * ((34 * s ^ 2 + 40 * s ^ 3 + 64 / 3 * s ^ 3 * Real.exp (4 * s)) * ((c + a) * a)) := by
  set E := Real.exp (4 * (s * t * a))
  set F := Real.exp (4 * s)
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hEF : E ≤ F :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul ht1 ha1 ha0 zero_le_one, mul_nonneg ht.le ha0])
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have ht43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
  have ha32 : a ^ 3 ≤ a ^ 2 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
  have ha21 : a ^ 2 ≤ a := by nlinarith
  have hca2 : c * a ^ 2 ≤ c * a := mul_le_mul_of_nonneg_left ha21 hc0
  have hca2' : c * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have hc2a2 : c ^ 2 * a ^ 2 ≤ c * a := by
    nlinarith [mul_nonneg hc0 ha0, mul_le_mul hc1 ha1 ha0 zero_le_one]
  have hF : 9 / 2 * s ≤ F := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * s)
    nlinarith
  -- the terms, each at most `t³` times a monomial
  have b1 : (s * t * a) ^ 3 * E ≤ t ^ 3 * (s ^ 3 * (a ^ 2 * F)) := by
    have e : (s * t * a) ^ 3 * E = t ^ 3 * (s ^ 3 * (a ^ 3 * E)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul ha32 hEF hE0 (sq_nonneg a)) (by positivity)) ht3
  have b3 : (s * t * a) ^ 2 * E * (s * c * t ^ 2) ≤ t ^ 3 * (s ^ 3 * (c * a * F)) := by
    have e : (s * t * a) ^ 2 * E * (s * c * t ^ 2) = t ^ 3 * (s ^ 3 * (t * (c * a ^ 2) * E)) := by
      ring
    rw [e]
    have h1 : t * (c * a ^ 2) ≤ c * a :=
      (mul_le_of_le_one_left (by positivity) ht1).trans hca2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hEF hE0 (by positivity)) (by positivity)) ht3
  have b5 : (s * t * a) * (2 * (s * c * t ^ 2) * (s * t * a)) ≤
      t ^ 3 * (2 * s ^ 3 * (c * a ^ 2)) := by
    have e : (s * t * a) * (2 * (s * c * t ^ 2) * (s * t * a)) =
        t ^ 4 * (2 * s ^ 3 * (c * a ^ 2)) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ht43 (by positivity)
  have b6 : (s * t ^ 2 * a + 2 * (s * c * t ^ 2) * (s * t * a)) ^ 2 ≤
      t ^ 3 * (s ^ 2 * a ^ 2 * (1 + 2 * (s * c)) ^ 2) := by
    have e : (s * t ^ 2 * a + 2 * (s * c * t ^ 2) * (s * t * a)) ^ 2 =
        t ^ 4 * (s ^ 2 * a ^ 2 * (1 + 2 * (s * c * t)) ^ 2) := by ring
    rw [e]
    have h1 : (1 + 2 * (s * c * t)) ^ 2 ≤ (1 + 2 * (s * c)) ^ 2 := by
      have : s * c * t ≤ s * c := mul_le_of_le_one_right (by positivity) ht1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc t ^ 4 * (s ^ 2 * a ^ 2 * (1 + 2 * (s * c * t)) ^ 2)
        ≤ t ^ 3 * (s ^ 2 * a ^ 2 * (1 + 2 * (s * c * t)) ^ 2) :=
          mul_le_mul_of_nonneg_right ht43 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) ht3
  -- the monomials, against the printed constant
  have k1 : 24 * s ^ 4 * (c ^ 2 * a ^ 2) ≤ 16 / 3 * s ^ 3 * F * (c * a) := by
    have h1 : 24 * s ^ 4 * (c ^ 2 * a ^ 2) ≤ 24 * s ^ 4 * (c * a) :=
      mul_le_mul_of_nonneg_left hc2a2 (by positivity)
    have h2 : 24 * s ^ 4 * (c * a) ≤ 16 / 3 * s ^ 3 * F * (c * a) := by
      have : 24 * s ^ 4 = s ^ 3 * (16 / 3 * (9 / 2 * s)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hs0 3])
        (mul_nonneg hc0 ha0)
    linarith
  have k2 : s ^ 3 * (c * a ^ 2) ≤ s ^ 3 * (c * a) :=
    mul_le_mul_of_nonneg_left hca2 (by positivity)
  have k3 : s ^ 3 * (c * a ^ 2) ≤ s ^ 3 * a ^ 2 :=
    mul_le_mul_of_nonneg_left hca2' (by positivity)
  have hinner : 64 / 3 * (s ^ 3 * (a ^ 2 * F)) + 8 * s ^ 2 * (c * a) +
      16 * (s ^ 3 * (c * a * F)) + 2 * s ^ 2 * a ^ 2 + 14 * s ^ 2 * a ^ 2 +
      14 * (2 * s ^ 3 * (c * a ^ 2)) + 6 * (s ^ 2 * a ^ 2 * (1 + 2 * (s * c)) ^ 2) +
      10 * s ^ 2 * (c * a) ≤
      (34 * s ^ 2 + 40 * s ^ 3 + 64 / 3 * s ^ 3 * F) * ((c + a) * a) := by
    linarith [mul_nonneg (pow_nonneg hs0 2) (mul_nonneg hc0 ha0), mul_nonneg (pow_nonneg hs0 2)
      (sq_nonneg a), mul_nonneg (pow_nonneg hs0 3) (sq_nonneg a)]
  have e2 : 8 * (s * t * a) * (s * c * t ^ 2) = t ^ 3 * (8 * s ^ 2 * (c * a)) := by ring
  have e4 : 2 * (s * t * a) * (s * t ^ 2 * a) = t ^ 3 * (2 * s ^ 2 * a ^ 2) := by ring
  have e5 : 14 * (s * t * a) * (s * t ^ 2 * a + 2 * (s * c * t ^ 2) * (s * t * a)) =
      t ^ 3 * (14 * s ^ 2 * a ^ 2) +
        14 * ((s * t * a) * (2 * (s * c * t ^ 2) * (s * t * a))) := by
    ring
  have e7 : 10 * (s * c * t ^ 2) * (s * t * a) = t ^ 3 * (10 * s ^ 2 * (c * a)) := by ring
  have hfin := mul_le_mul_of_nonneg_left hinner ht3
  linarith [b1, b3, b5, b6, e2, e4, e5, e7, hfin]

variable {X ι m : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι] [LinearOrder ι] [Fintype m]
  [DecidableEq m] (W : LatticeLink X ι → unitary (Matrix m m ℂ))

/-- **(R6-17), first inequality** (rs19 r6 §6, the normalised Hilbert–Schmidt form of (J13)): at
`A = M_n(ℂ)`, `π` the traceless part and `|X|₂ = (n⁻¹ Re tr (Xᴴ X))^{1/2}`, for an increment `Z`
fixed by `π` near `l` with `|Z|₂ ≤ (η/ℓ) a`, `η |∇^η Z|₂ ≤ (η/ℓ)² a` on the staples of `l`, staple
transports of `W` with `|W(∂p) - 1|₂ ≤ c (η/ℓ)²`, `0 < η ≤ ℓ` and `a, c ∈ [0, 1]`:
`ℓ³ |F(W, Z)(l)|₂ ≤ C_{d,n} (c + a) a`,
`C_{d,n} = 4 (d - 1) (17 n + 20 n^{3/2} + (32/3) n^{3/2} e^{4√n})`. -/
theorem sqrt_re_trace_currentRemainder_le_scaled [Nonempty m] {η ℓ : ℝ} (hη : 0 < η)
    (hηℓ : η ≤ ℓ) (Z : LatticeLink X ι → Matrix m m ℂ) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → Matrix.tracelessPartCLM m (Z l') = Z l')
    {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z l')ᴴ * Z l').trace.re / Fintype.card m) ≤ η / ℓ * a)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z ν l')ᴴ * covariantGrad e η W Z ν l').trace.re /
        Fintype.card m) ≤ (η / ℓ) ^ 2 * a)
    (hS : ∀ ν b, √(((((pathHolonomy e W l.site (stapleWord l.dir ν b) :
        unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)ᴴ * (((pathHolonomy e W l.site
          (stapleWord l.dir ν b) : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)).trace.re /
        Fintype.card m) ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * √(((currentRemainder e (Matrix.tracelessPartCLM m) W η Z l)ᴴ *
        currentRemainder e (Matrix.tracelessPartCLM m) W η Z l).trace.re / Fintype.card m) ≤
      4 * (Fintype.card ι - 1) * (17 * Fintype.card m + 20 * (Fintype.card m * √(Fintype.card m))
        + 32 / 3 * (Fintype.card m * √(Fintype.card m)) * Real.exp (4 * √(Fintype.card m))) *
        ((c + a) * a) := by
  set n : ℝ := (Fintype.card m : ℝ) with hndef
  have hn : 1 ≤ n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  set s := √n with hsdef
  have hs : 1 ≤ s := Real.one_le_sqrt.2 hn
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hsn : s ^ 2 = n := Real.sq_sqrt hn0.le
  -- `|X|₂ ≤ ‖X‖ ≤ √n |X|₂`
  have hup (M : Matrix m m ℂ) : ‖M‖ ≤ s * √((Mᴴ * M).trace.re / n) := by
    have h := Matrix.l2_opNorm_sq_le_re_trace_conjTranspose_mul_self M
    rw [RCLike.re_to_complex] at h
    rw [hsdef, ← Real.sqrt_mul hn0.le, mul_div_cancel₀ _ hn0.ne']
    exact Real.le_sqrt_of_sq_le h
  have hdown (M : Matrix m m ℂ) : √((Mᴴ * M).trace.re / n) ≤ ‖M‖ := by
    have h := Matrix.re_trace_conjTranspose_mul_self_le M
    rw [RCLike.re_to_complex] at h
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [div_le_iff₀ hn0]
    linarith
  set t := η / ℓ with htdef
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have ht : 0 < t := div_pos hη hℓ
  have ht1 : t ≤ 1 := (div_le_one hℓ).2 hηℓ
  have hd : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast this
    linarith
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have h := norm_currentRemainder_le e (Matrix.tracelessPartCLM m) W
    Matrix.tracelessPartCLM_unitary_conj hη.ne' Z l hΞ hπ (r := s * t * a) (γ := s * t ^ 2 * a)
    (ε := s * c * t ^ 2)
    (fun l' hl' ↦ (hup _).trans (by nlinarith [hY l' hl', hs0]))
    (fun ν l' hl' ↦ by
      rw [abs_of_pos hη]
      have h1 := mul_le_mul_of_nonneg_left (hup (covariantGrad e η W Z ν l')) hη.le
      nlinarith [hg ν l' hl', hs0])
    (fun ν b ↦ (hup _).trans (by nlinarith [hS ν b, hs0]))
  have hK := currentRemainder_constant_le_sqrt hs ht ht1 ha0 ha1 hc0 hc1
  have hℓt : ℓ ^ 3 * |η ^ 3|⁻¹ = (t ^ 3)⁻¹ := by
    rw [abs_of_pos (pow_pos hη 3), htdef, div_pow, inv_div]
    field_simp
  have hB : 0 ≤ (34 * s ^ 2 + 40 * s ^ 3 + 64 / 3 * s ^ 3 * Real.exp (4 * s)) *
      ((c + a) * a) := by positivity
  have hπ2 := Matrix.norm_tracelessPartCLM_le m
  calc ℓ ^ 3 * √(((currentRemainder e (Matrix.tracelessPartCLM m) W η Z l)ᴴ *
        currentRemainder e (Matrix.tracelessPartCLM m) W η Z l).trace.re / n)
      ≤ ℓ ^ 3 * ‖currentRemainder e (Matrix.tracelessPartCLM m) W η Z l‖ :=
        mul_le_mul_of_nonneg_left (hdown _) (by positivity)
    _ ≤ (t ^ 3)⁻¹ * (‖Matrix.tracelessPartCLM m‖ * ((Fintype.card ι - 1) *
          (t ^ 3 * ((34 * s ^ 2 + 40 * s ^ 3 + 64 / 3 * s ^ 3 * Real.exp (4 * s)) *
            ((c + a) * a))))) := by
        have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ℓ ^ 3)
        rw [← mul_assoc, hℓt] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hK hd) (norm_nonneg _)) (by positivity))
    _ ≤ (t ^ 3)⁻¹ * (2 * ((Fintype.card ι - 1) *
          (t ^ 3 * ((34 * s ^ 2 + 40 * s ^ 3 + 64 / 3 * s ^ 3 * Real.exp (4 * s)) *
            ((c + a) * a))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ2
          (mul_nonneg hd (mul_nonneg (by positivity) hB))) (by positivity)
    _ = _ := by
        have hs3 : s ^ 3 = n * s := by rw [pow_succ, hsn]
        rw [hs3, hsn]
        field_simp
        ring

open scoped MatrixOrder in
/-- **The Cauchy step of (R6-17), second inequality**, in `|X|₂ = (n⁻¹ Re tr (Xᴴ X))^{1/2}`: for
increments `Z₁, Z₂` with the bounds of the first inequality at amplitude `a₀`, difference at
amplitude `b`, `2 a₀ + c ≤ 1` and any `R > 0` with `R b ≤ a₀ + c`,
`ℓ³ |F(Z₂) - F(Z₁)|₂ ≤ C_{d,n} (2 a₀ + 2 c) (2 a₀ + c) / R`. Cauchy's estimate along the segment in
the separated GNS space of the trace (`|·|₂ = n^{-1/2} ‖·‖`), whose circles of radius `R` stay in
the ball of amplitude `2 a₀ + c` of `sqrt_re_trace_currentRemainder_le_scaled`. -/
theorem sqrt_re_trace_currentRemainder_sub_le_div [Finite X] [Nonempty m] {η ℓ : ℝ}
    (hη : 0 < η) (hηℓ : η ≤ ℓ) (Z₁ Z₂ : LatticeLink X ι → Matrix m m ℂ) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → Matrix.tracelessPartCLM m (Z₁ l') = Z₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → Matrix.tracelessPartCLM m (Z₂ l') = Z₂ l')
    {a₀ b c R : ℝ} (ha₀ : 0 ≤ a₀) (hc0 : 0 ≤ c) (h2 : 2 * a₀ + c ≤ 1) (hR : 0 < R)
    (hRb : R * b ≤ a₀ + c)
    (hY₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₁ l')ᴴ * Z₁ l').trace.re / Fintype.card m) ≤ η / ℓ * a₀)
    (hY₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₂ l')ᴴ * Z₂ l').trace.re / Fintype.card m) ≤ η / ℓ * a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₁ ν l')ᴴ * covariantGrad e η W Z₁ ν l').trace.re /
        Fintype.card m) ≤ (η / ℓ) ^ 2 * a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₂ ν l')ᴴ * covariantGrad e η W Z₂ ν l').trace.re /
        Fintype.card m) ≤ (η / ℓ) ^ 2 * a₀)
    (hYd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₂ l' - Z₁ l')ᴴ * (Z₂ l' - Z₁ l')).trace.re / Fintype.card m) ≤ η / ℓ * b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')ᴴ *
        (covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')).trace.re /
          Fintype.card m) ≤ (η / ℓ) ^ 2 * b)
    (hS : ∀ ν b, √(((((pathHolonomy e W l.site (stapleWord l.dir ν b) :
        unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)ᴴ * (((pathHolonomy e W l.site
          (stapleWord l.dir ν b) : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)).trace.re /
        Fintype.card m) ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * √(((currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l -
        currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l)ᴴ *
        (currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l -
          currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l)).trace.re / Fintype.card m) ≤
      4 * (Fintype.card ι - 1) * (17 * Fintype.card m + 20 * (Fintype.card m * √(Fintype.card m))
        + 32 / 3 * (Fintype.card m * √(Fintype.card m)) * Real.exp (4 * √(Fintype.card m))) *
        ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / R := by
  have := Fintype.ofFinite X
  set n : ℝ := (Fintype.card m : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast Fintype.card_pos
  set s := √n with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hn0
  set K := 4 * (Fintype.card ι - 1) * (17 * n + 20 * (n * s) + 32 / 3 * (n * s) *
    Real.exp (4 * s)) with hKdef
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : 0 ≤ (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  let f := Matrix.tracePositiveLinearMap m ℂ ℂ
  let _ : NormedAddCommGroup f.PreGNS := f.normedAddCommGroupPreGNS fun a h ↦
    Matrix.eq_zero_of_tracePositiveLinearMap_star_mul_self h
  have _ : FiniteDimensional ℂ f.PreGNS := inferInstanceAs (FiniteDimensional ℂ (Matrix m m ℂ))
  let T : Matrix m m ℂ →L[ℂ] f.PreGNS := LinearMap.toContinuousLinearMap f.toPreGNS.toLinearMap
  -- `|X|₂ = ‖T X‖ / √n`
  have hT (M : Matrix m m ℂ) : √((Mᴴ * M).trace.re / n) = ‖T M‖ / s := by
    rw [Real.sqrt_div' _ hn0.le]; rfl
  have hT' {M : Matrix m m ℂ} {r : ℝ} (h : √((Mᴴ * M).trace.re / n) ≤ r) : ‖T M‖ ≤ s * r := by
    rw [hT, div_le_iff₀ hs] at h; linarith
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have hηℓ' : 0 < η / ℓ := div_pos hη hℓ
  have hb : 0 ≤ b := by
    have h := (Real.sqrt_nonneg _).trans (hYd l (hΞ l.dir).1)
    exact nonneg_of_mul_nonneg_right (by linarith) hηℓ'
  set ψ : ℂ → Matrix m m ℂ := fun w ↦
    currentRemainder e (Matrix.tracelessPartCLM m) W η (Z₁ + w • (Z₂ - Z₁)) l
  have hψd : Differentiable ℂ ψ := fun w ↦
    (analyticAt_currentRemainder e W (Matrix.tracelessPartCLM m) η l _).differentiableAt.comp w
      ((differentiableAt_const _).add (differentiableAt_id.smul_const (Z₂ - Z₁)))
  have hφd : Differentiable ℂ (fun w ↦ T (ψ w)) := T.differentiable.comp hψd
  have hK : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w ∈ Metric.sphere (t : ℂ) R,
      ‖T (ψ w)‖ ≤ s * (K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / ℓ ^ 3) := by
    intro t ht0 ht1 w hw
    rw [mem_sphere_iff_norm] at hw
    have haR0 : 0 ≤ a₀ + R * b := by positivity
    have haR1 : a₀ + R * b ≤ 2 * a₀ + c := by linarith
    have hP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        √((((Z₁ + w • (Z₂ - Z₁)) l')ᴴ * (Z₁ + w • (Z₂ - Z₁)) l').trace.re / n) ≤
          η / ℓ * (a₀ + R * b) := fun l' hl' ↦ by
      have hd : ‖T (Z₂ l') - T (Z₁ l')‖ ≤ s * (η / ℓ * b) := by
        rw [← map_sub]; exact hT' (hYd l' hl')
      have h := norm_add_smul_sub_le (T (Z₁ l')) (T (Z₂ l')) ht0 ht1 (hT' (hY₁ l' hl'))
        (hT' (hY₂ l' hl')) hd hw
      rw [hT, div_le_iff₀ hs]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub]
      exact h.trans (le_of_eq (by ring))
    have hgP : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
        η * √(((covariantGrad e η W (Z₁ + w • (Z₂ - Z₁)) ν l')ᴴ *
          covariantGrad e η W (Z₁ + w • (Z₂ - Z₁)) ν l').trace.re / n) ≤
            (η / ℓ) ^ 2 * (a₀ + R * b) := by
      intro ν l' hl'
      rw [covariantGrad_add_smul_sub, hT, mul_div_assoc', div_le_iff₀ hs]
      have k (M : Matrix m m ℂ) {r : ℝ} (h : η * √((Mᴴ * M).trace.re / n) ≤ (η / ℓ) ^ 2 * r) :
          ‖T M‖ ≤ s * ((η / ℓ) ^ 2 * r / η) := by
        refine hT' ?_
        rw [le_div_iff₀ hη, mul_comm]; exact h
      have hd : ‖T (covariantGrad e η W Z₂ ν l') - T (covariantGrad e η W Z₁ ν l')‖ ≤
          s * ((η / ℓ) ^ 2 * b / η) := by
        rw [← map_sub]; exact k _ (hgd ν l' hl')
      have h := norm_add_smul_sub_le _ _ ht0 ht1 (k _ (hg₁ ν l' hl')) (k _ (hg₂ ν l' hl')) hd hw
      simp only [map_add, map_smul, map_sub]
      have h' := mul_le_mul_of_nonneg_left h hη.le
      refine h'.trans (le_of_eq ?_)
      field_simp
    have hπP : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
        Matrix.tracelessPartCLM m ((Z₁ + w • (Z₂ - Z₁)) l') = (Z₁ + w • (Z₂ - Z₁)) l' :=
      fun l' hl' ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, map_smul, map_sub,
          hπ₁ l' hl', hπ₂ l' hl']
    have hJ := sqrt_re_trace_currentRemainder_le_scaled e W hη hηℓ _ l hΞ hπP haR0
      (haR1.trans h2) hc0 (by linarith) hP hgP hS
    have hmono : (c + (a₀ + R * b)) * (a₀ + R * b) ≤ (c + (2 * a₀ + c)) * (2 * a₀ + c) := by
      gcongr
    rw [← hndef, ← hsdef, ← hKdef, hT, mul_div_assoc', div_le_iff₀ hs] at hJ
    change ℓ ^ 3 * ‖T (ψ w)‖ ≤ _ at hJ
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hK0) hs.le
    linarith
  have hψ1 : ψ 1 = currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l := by simp [ψ]
  have hψ0 : ψ 0 = currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l := by simp [ψ]
  have hc := Complex.norm_sub_le_of_forall_mem_sphere_norm_le hφd hR hK
  simp only [hψ1, hψ0, ← map_sub] at hc
  rw [hT]
  calc ℓ ^ 3 * (‖T (currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l -
        currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l)‖ / s)
      ≤ ℓ ^ 3 * (s * (K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / ℓ ^ 3) / R / s) := by gcongr
    _ = K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) / R := by field_simp

open scoped MatrixOrder in
/-- **(R6-17), second inequality** (rs19 r6 §6.2, the Lipschitz form of (J14) in the normalised
Hilbert–Schmidt norm): with `π`, `|·|₂` and the background as in
`sqrt_re_trace_currentRemainder_le_scaled`, for increments `Z₁, Z₂` fixed by `π` near `l` with
`|Zᵢ|₂ ≤ (η/ℓ) a₀`, `η |∇^η Zᵢ|₂ ≤ (η/ℓ)² a₀`, difference at amplitude `b` (`|Z₂ - Z₁|₂ ≤ (η/ℓ) b`,
`η |∇^η Z₂ - ∇^η Z₁|₂ ≤ (η/ℓ)² b`; rs19's `a(A₂ - A₁) ≤ b`) and `2 a₀ + c ≤ 1`:
`ℓ³ |F(Z₂)(l) - F(Z₁)(l)|₂ ≤ 4 C_{d,n} (c + a₀) b`. Proof: Cauchy circles of radius
`(a₀ + c) / min b (2 a₀)` (`sqrt_re_trace_currentRemainder_sub_le_div`). -/
theorem sqrt_re_trace_currentRemainder_sub_le_scaled [Finite X] [Nonempty m] {η ℓ : ℝ}
    (hη : 0 < η) (hηℓ : η ≤ ℓ) (Z₁ Z₂ : LatticeLink X ι → Matrix m m ℂ) (l : LatticeLink X ι)
    {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → Matrix.tracelessPartCLM m (Z₁ l') = Z₁ l')
    (hπ₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → Matrix.tracelessPartCLM m (Z₂ l') = Z₂ l')
    {a₀ b c : ℝ} (ha₀ : 0 ≤ a₀) (hc0 : 0 ≤ c) (h2 : 2 * a₀ + c ≤ 1)
    (hY₁ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₁ l')ᴴ * Z₁ l').trace.re / Fintype.card m) ≤ η / ℓ * a₀)
    (hY₂ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₂ l')ᴴ * Z₂ l').trace.re / Fintype.card m) ≤ η / ℓ * a₀)
    (hg₁ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₁ ν l')ᴴ * covariantGrad e η W Z₁ ν l').trace.re /
        Fintype.card m) ≤ (η / ℓ) ^ 2 * a₀)
    (hg₂ : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₂ ν l')ᴴ * covariantGrad e η W Z₂ ν l').trace.re /
        Fintype.card m) ≤ (η / ℓ) ^ 2 * a₀)
    (hYd : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₂ l' - Z₁ l')ᴴ * (Z₂ l' - Z₁ l')).trace.re / Fintype.card m) ≤ η / ℓ * b)
    (hgd : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')ᴴ *
        (covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')).trace.re /
          Fintype.card m) ≤ (η / ℓ) ^ 2 * b)
    (hS : ∀ ν b, √(((((pathHolonomy e W l.site (stapleWord l.dir ν b) :
        unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)ᴴ * (((pathHolonomy e W l.site
          (stapleWord l.dir ν b) : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1)).trace.re /
        Fintype.card m) ≤ c * (η / ℓ) ^ 2) :
    ℓ ^ 3 * √(((currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l -
        currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l)ᴴ *
        (currentRemainder e (Matrix.tracelessPartCLM m) W η Z₂ l -
          currentRemainder e (Matrix.tracelessPartCLM m) W η Z₁ l)).trace.re / Fintype.card m) ≤
      4 * (4 * (Fintype.card ι - 1) * (17 * Fintype.card m +
        20 * (Fintype.card m * √(Fintype.card m)) + 32 / 3 * (Fintype.card m *
          √(Fintype.card m)) * Real.exp (4 * √(Fintype.card m)))) * ((c + a₀) * b) := by
  have hn0 : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have htri (M N : Matrix m m ℂ) : √(((M - N)ᴴ * (M - N)).trace.re / Fintype.card m) ≤
      √((Mᴴ * M).trace.re / Fintype.card m) + √((Nᴴ * N).trace.re / Fintype.card m) := by
    rw [Real.sqrt_div' _ hn0.le, Real.sqrt_div' _ hn0.le, Real.sqrt_div' _ hn0.le, ← add_div]
    exact div_le_div_of_nonneg_right
      ((Matrix.tracePositiveLinearMap m ℂ ℂ).sqrt_re_map_star_sub_mul_sub_le M N)
      (Real.sqrt_nonneg _)
  have hℓ : 0 < ℓ := hη.trans_le hηℓ
  have hηℓ' : 0 < η / ℓ := div_pos hη hℓ
  have hb : 0 ≤ b := by
    have h := (Real.sqrt_nonneg _).trans (hYd l (hΞ l.dir).1)
    exact nonneg_of_mul_nonneg_right (by linarith) hηℓ'
  set b' := min b (2 * a₀) with hb'def
  have hb'0 : 0 ≤ b' := le_min hb (by positivity)
  have hb'a : b' ≤ 2 * a₀ := min_le_right _ _
  have hYd' : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ →
      √(((Z₂ l' - Z₁ l')ᴴ * (Z₂ l' - Z₁ l')).trace.re / Fintype.card m) ≤ η / ℓ * b' := by
    intro l' hl'
    rw [hb'def, mul_min_of_nonneg _ _ hηℓ'.le]
    refine le_min (hYd l' hl') ((htri _ _).trans ?_)
    linarith [hY₁ l' hl', hY₂ l' hl']
  have hgd' : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      η * √(((covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')ᴴ *
        (covariantGrad e η W Z₂ ν l' - covariantGrad e η W Z₁ ν l')).trace.re /
          Fintype.card m) ≤ (η / ℓ) ^ 2 * b' := by
    intro ν l' hl'
    rw [hb'def, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (hgd ν l' hl') ((mul_le_mul_of_nonneg_left (htri _ _) hη.le).trans ?_)
    linarith [hg₁ ν l' hl', hg₂ ν l' hl']
  have hcore (R : ℝ) (hR : 0 < R) (hRb : R * b' ≤ a₀ + c) :=
    sqrt_re_trace_currentRemainder_sub_le_div e W hη hηℓ Z₁ Z₂ l hΞ hπ₁ hπ₂ ha₀ hc0 h2 hR hRb
      hY₁ hY₂ hg₁ hg₂ hYd' hgd' hS
  set K := 4 * ((Fintype.card ι : ℝ) - 1) * (17 * Fintype.card m +
    20 * (Fintype.card m * √(Fintype.card m)) + 32 / 3 * (Fintype.card m *
      √(Fintype.card m)) * Real.exp (4 * √(Fintype.card m))) with hKdef
  have hK0 : 0 ≤ K := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    have : 0 ≤ (Fintype.card ι : ℝ) - 1 := by linarith
    positivity
  have hM0 : 0 ≤ K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) := by positivity
  have hrhs : 0 ≤ 4 * K * ((c + a₀) * b) := by positivity
  rcases hb'0.eq_or_lt with h0 | hpos
  · refine (le_zero_of_forall_le_div hM0 fun R hR ↦ ?_).trans hrhs
    exact hcore R hR (by rw [← h0, mul_zero]; positivity)
  · have ha₀' : 0 < a₀ + c := by linarith
    have hR : 0 < (a₀ + c) / b' := div_pos ha₀' hpos
    refine (hcore _ hR (le_of_eq (div_mul_cancel₀ _ hpos.ne'))).trans ?_
    rw [div_div_eq_mul_div, div_le_iff₀ ha₀']
    calc K * ((c + (2 * a₀ + c)) * (2 * a₀ + c)) * b' =
          (2 * K * (a₀ + c)) * ((2 * a₀ + c) * b') := by ring
      _ ≤ (2 * K * (a₀ + c)) * ((2 * (a₀ + c)) * b) := by
          gcongr
          · linarith
          · exact min_le_left _ _
      _ = 4 * K * ((c + a₀) * b) * (a₀ + c) := by ring

end LatticeGauge
