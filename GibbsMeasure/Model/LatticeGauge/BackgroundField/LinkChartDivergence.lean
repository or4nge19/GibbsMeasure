/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinkChartRemainder

/-!
# The divergence of the link chart at a gauge transformation

T. Bałaban, CMP 99 (1985) 75, (1.88) writes the divergence of the link chart of a gauge transform
`e^{iλ}` of `e^{iηA}`: with `D` and `D*` the lattice derivative and its adjoint at spacing `η`,
`D*((iη)⁻¹ log U^{u⁻¹})(x) = e^{-i ad λ(x)} (D*A)(x) + g(i ad λ(x)) (D*Dλ)(x) + 𝔉₃(λ(x), Dλ, A)`,
and (1.89) asserts `|𝔉₃| ≤ O(1) |Dλ| |A|`. On the carrier the link variable is
`η⁻¹ linkChart (-λ(b)) (η A(b)) (-λ(b + e))` on the link `b` (CMP 99a (1.84),
`LinkChartRemainder`) and `D*` is `η⁻¹ divergence`.

* `eventually_linkChart_ne_neg_linkChart`: at `λ = t σ₃`, `w = √3 t σ₁`, for small `t > 0` the
  pure-gauge charts `linkChart (-λ) 0 (-(λ ± w))` are not opposite (their exponentials would give
  `e^{-iλ} e^{i(λ+w)} e^{-iλ} e^{i(λ-w)} = 1`, `im_pauliProduct_zero_zero`).
* `not_exists_norm_divergence_linkChart_sub_le`: **(1.89) as printed is false** (Divergences
  CMP99a-1.89, research note rs34 §4): on every torus `(ℤ/m)^ι`, `m ≥ 3`, at every spacing, no
  radius, constant and `ℝ`-linear maps `g(λ)` make it hold on `𝔰𝔲(2)`. At `A = 0` the right side
  vanishes; a field `λ` equal to `t σ₃` off one slice and `t σ₃ ± w` on it forces the two charts at
  `λ ± w` to be opposite. The printed bound omits the pure-gauge term quadratic in `Dλ`, as in
  (1.85) (`not_exists_norm_linkChart_sub_le`).
* `exists_norm_divergence_linkChart_remainder_le`: **the corrected (1.89)**,
  `‖𝔉₃‖ ≤ C |ι| (‖A‖ ‖Dλ‖ + ‖Dλ‖²)` on every lattice, uniformly in `η`, in every C⋆-algebra
  (rs34 §4.1 with an unspecified `C`): the corrected (1.85) on the `2|ι|` links of the star and
  the local Lipschitz bounds of `λ ↦ e^{iλ}` and `λ ↦ g(λ)` (`C¹` at `0`).
-/

@[expose] public section

open Complex NormedSpace Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The pure-gauge link charts at `λ ± w` are not opposite** at `λ = t σ₃`, `w = √3 t σ₁`, for
all small `t > 0`. -/
theorem eventually_linkChart_ne_neg_linkChart :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      linkChart (-((t : ℂ) • pauli 2)) 0
          (-((t : ℂ) • pauli 2 + -(((√3 * t : ℝ) : ℂ) • pauli 0))) ≠
        -linkChart (-((t : ℂ) • pauli 2)) 0
          (-((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0)) := by
  have hcont (s : ℝ) : Continuous fun t : ℝ ↦ ((-((t : ℂ) • pauli 2),
      (0 : Matrix (Fin 2) (Fin 2) ℂ), -((t : ℂ) • pauli 2 + ((s * t : ℝ) : ℂ) • pauli 0)) :
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) := by
    fun_prop
  have h0 (s : ℝ) : ((-(((0 : ℝ) : ℂ) • pauli 2), (0 : Matrix (Fin 2) (Fin 2) ℂ),
      -(((0 : ℝ) : ℂ) • pauli 2 + ((s * 0 : ℝ) : ℂ) • pauli 0)) :
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    simp
  have hev (s : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      exp (I • linkChart (-((t : ℂ) • pauli 2)) 0
        (-((t : ℂ) • pauli 2 + ((s * t : ℝ) : ℂ) • pauli 0))) =
      conjExp (-((t : ℂ) • pauli 2)) 0 (-((t : ℂ) • pauli 2 + ((s * t : ℝ) : ℂ) • pauli 0)) :=
    nhdsWithin_le_nhds (((hcont s).tendsto' 0 0 (h0 s)).eventually
      (eventually_exp_linkChart (A := Matrix (Fin 2) (Fin 2) ℂ)))
  filter_upwards [hev (√3), hev (-√3), Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with
    t Pp Pm ht hEq
  have hm : ((-√3 * t : ℝ) : ℂ) • pauli 0 = -(((√3 * t : ℝ) : ℂ) • pauli 0) := by
    rw [neg_mul, Complex.ofReal_neg, neg_smul]
  rw [hm, hEq, smul_neg] at Pm
  have hprod := congrArg₂ (· * ·) Pp Pm
  rw [exp_mul_exp_neg_cstar] at hprod
  simp only [conjExp, smul_zero, NormedSpace.exp_zero, mul_one] at hprod
  have hA : I • -((t : ℂ) • pauli 2) =
      I • (((-t : ℝ) : ℂ) • pauli 2 + ((0 : ℝ) : ℂ) • pauli 0) := by
    simp
  have hB : -(I • -((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0)) =
      I • ((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0) := by rw [smul_neg, neg_neg]
  have hC : -(I • -((t : ℂ) • pauli 2 + -(((√3 * t : ℝ) : ℂ) • pauli 0))) =
      I • ((t : ℂ) • pauli 2 + ((-(√3 * t) : ℝ) : ℂ) • pauli 0) := by
    rw [smul_neg, neg_neg, Complex.ofReal_neg, neg_smul]
  rw [hA, hB, hC] at hprod
  have him := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hprod
  simp only [im_pauliProduct_zero_zero ht.1.ne', one_apply_eq, Complex.one_im] at him
  have ht2 : t < Real.pi / 2 := by linarith [Real.one_le_pi_div_two, ht.2]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht2⟩
  have : 0 < 2 * Real.sin t ^ 3 * Real.cos t ^ 3 := by positivity
  linarith

/-- **CMP 99a (1.89) as printed is false** (T. Bałaban, CMP 99 (1985) 75, (1.88)–(1.89);
Divergences CMP99a-1.89; research note rs34 §4): on every torus `(ℤ/m)^ι`, `m ≥ 3`, at every
spacing `η > 0`, there are no radius `ρ > 0`, constant `C` and `ℝ`-linear maps `g(λ)` such that
for all fields `λ` on the sites and `A` on the links in `𝔰𝔲(2)` (Hermitian, traceless) with
`‖λ‖, η‖Dλ‖, η‖A‖ ≤ ρ` the remainder `𝔉₃` of (1.88),
`D*(η⁻¹ linkChart (-λ) (ηA) (-λ(· + e)))(x) - Ad(e^{-iλ(x)}) (D*A)(x) - g(λ(x)) (D*Dλ)(x)`, with
`D = η⁻¹ (λ(b + e) - λ(b))` and `D* = η⁻¹ divergence`, obeys `‖𝔉₃(x)‖ ≤ C ‖Dλ‖ ‖A‖` (sup norms).
At `A = 0` and `λ = t σ₃ + [x_μ = 1] s`, the divergence at `0` reads the one link `⟨0, μ⟩`, and the
bound forces `linkChart (-tσ₃) 0 (-(tσ₃ + s)) = g(tσ₃) s` for `s = ±√3 t σ₁`, against
`eventually_linkChart_ne_neg_linkChart`. -/
theorem not_exists_norm_divergence_linkChart_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {m : ℕ} [NeZero m] (hm : 3 ≤ m) {η : ℝ} (hη : 0 < η) :
    ¬ ∃ ρ > 0, ∃ C : ℝ, ∃ g : Matrix (Fin 2) (Fin 2) ℂ →
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ (lam : (ι → ZMod m) → Matrix (Fin 2) (Fin 2) ℂ)
        (a : LatticeLink (ι → ZMod m) ι → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x, (lam x).IsHermitian ∧ (lam x).trace = 0 ∧ ‖lam x‖ ≤ ρ) →
        (∀ b, (a b).IsHermitian ∧ (a b).trace = 0 ∧ η * ‖a b‖ ≤ ρ) →
        (∀ b : LatticeLink (ι → ZMod m) ι, ‖lam (b.site + Pi.single b.dir 1) - lam b.site‖ ≤ ρ) →
        ∀ x, ‖(η : ℂ)⁻¹ • divergence (Pi.single · 1) (fun b ↦ (η : ℂ)⁻¹ •
              linkChart (-lam b.site) ((η : ℂ) • a b) (-lam (b.site + Pi.single b.dir 1))) x -
            exp (-(I • lam x)) * ((η : ℂ)⁻¹ • divergence (Pi.single · 1) a x) *
              exp (I • lam x) -
            g (lam x) ((η : ℂ)⁻¹ • divergence (Pi.single · 1)
              (fun b ↦ (η : ℂ)⁻¹ • (lam (b.site + Pi.single b.dir 1) - lam b.site)) x)‖ ≤
          C * (‖fun b : LatticeLink (ι → ZMod m) ι ↦
            (η : ℂ)⁻¹ • (lam (b.site + Pi.single b.dir 1) - lam b.site)‖ * ‖a‖) := by
  rintro ⟨ρ, hρ, C, g, h⟩
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  have : Fact (1 < m) := ⟨by omega⟩
  have hsa (r : ℝ) : IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal r
  set K : ℝ := ‖pauli 2‖ + 2 * ‖pauli 0‖ with hK
  have hZ := norm_nonneg (pauli 2)
  have hX := norm_nonneg (pauli 0)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * K < ρ :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds hρ))
  obtain ⟨t, htρ, hne, ht⟩ :=
    (hsmall.and (eventually_linkChart_ne_neg_linkChart.and self_mem_nhdsWithin)).exists
  have ht : 0 < t := ht
  have hnorm (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖(r : ℂ) • M‖ = |r| * ‖M‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq two_pos.le]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hTH : ((t : ℂ) • pauli 2).IsHermitian := (isHermitian_pauli 2).smul (hsa t)
  have hTt : ((t : ℂ) • pauli 2).trace = 0 := by rw [trace_smul, trace_pauli, smul_zero]
  have hTN : ‖(t : ℂ) • pauli 2‖ = t * ‖pauli 2‖ := by rw [hnorm, abs_of_pos ht]
  have hne1 (c : ZMod m) (hc : c = 0 ∨ c = -1) : c ≠ 1 := by
    rintro rfl
    rcases hc with hc | hc
    · exact one_ne_zero hc
    · have h2 : ((2 : ℕ) : ZMod m) = 0 := by
        push_cast
        linear_combination hc
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 m).1 h2)
      omega
  -- the bound at `A = 0` and `λ = tσ₃ + [x_μ₀ = 1] s`
  have key (s : Matrix (Fin 2) (Fin 2) ℂ) (hs : s.IsHermitian) (hst : s.trace = 0)
      (hsN : ‖s‖ ≤ 2 * t * ‖pauli 0‖) :
      (η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • linkChart (-((t : ℂ) • pauli 2)) 0 (-((t : ℂ) • pauli 2 + s))) =
        g ((t : ℂ) • pauli 2) ((η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • s)) := by
    obtain ⟨lam, hlam⟩ : ∃ lam : (ι → ZMod m) → Matrix (Fin 2) (Fin 2) ℂ,
        lam = fun y ↦ if y μ₀ = 1 then (t : ℂ) • pauli 2 + s else (t : ℂ) • pauli 2 := ⟨_, rfl⟩
    have hl0 (y : ι → ZMod m) (hy : y μ₀ ≠ 1) : lam y = (t : ℂ) • pauli 2 := by
      rw [hlam]; exact ite_eq_right hy
    have hl1 (y : ι → ZMod m) (hy : y μ₀ = 1) : lam y = (t : ℂ) • pauli 2 + s := by
      rw [hlam]; exact ite_eq_left hy
    have hsK : ‖s‖ ≤ ρ := by nlinarith
    have hlN (y : ι → ZMod m) : ‖lam y‖ ≤ ρ := by
      by_cases hy : y μ₀ = 1
      · rw [hl1 y hy]
        refine (norm_add_le _ _).trans ?_
        rw [hTN]
        nlinarith
      · rw [hl0 y hy, hTN]
        nlinarith
    have hdN (y y' : ι → ZMod m) : ‖lam y - lam y'‖ ≤ ρ := by
      by_cases hy : y μ₀ = 1 <;> by_cases hy' : y' μ₀ = 1 <;>
        simp only [hl0, hl1, hy, hy', ne_eq, not_false_eq_true, sub_self, norm_zero,
          add_sub_cancel_left, sub_add_cancel_left, norm_neg] <;> linarith
    have hdiv (Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
        (hΦ : ∀ u, Φ u u = 0) :
        divergence (Pi.single · 1) (fun b : LatticeLink (ι → ZMod m) ι ↦
          Φ (lam b.site) (lam (b.site + Pi.single b.dir 1))) 0 =
          -Φ ((t : ℂ) • pauli 2) ((t : ℂ) • pauli 2 + s) := by
      have hb (j : ι) : Φ (lam (0 - Pi.single j 1)) (lam (0 - Pi.single j 1 + Pi.single j 1)) =
          0 := by
        rw [sub_add_cancel, hl0 (0 - Pi.single j 1), hl0 0, hΦ]
        · exact hne1 _ (Or.inl rfl)
        · refine hne1 _ ?_
          by_cases hj : μ₀ = j
          · subst hj; simp
          · simp [hj]
      rw [divergence_apply, Finset.sum_eq_single μ₀]
      · rw [hb, zero_sub, zero_add, hl0 0 (hne1 _ (Or.inl rfl)), hl1 _ (by simp)]
      · intro j _ hj
        rw [hb, zero_add, hl0 0 (hne1 _ (Or.inl rfl)), hl0 _ (hne1 _ (Or.inl (by
          simp [Ne.symm hj]))), hΦ, sub_self]
      · simp
    have hE := h lam 0 (fun x ↦ ⟨?_, ?_, hlN x⟩) (fun _ ↦ ⟨isHermitian_zero, trace_zero _ _,
      by simp [hρ.le]⟩) (fun b ↦ hdN _ _) 0
    · simp only [Pi.zero_apply, smul_zero, map_zero, norm_zero, mul_zero, zero_mul,
        sub_zero] at hE
      have hF := hdiv (fun u v ↦ (η : ℂ)⁻¹ • linkChart (-u) 0 (-v)) (fun u ↦ by
        simp [linkChart_self_zero])
      have hG := hdiv (fun u v ↦ (η : ℂ)⁻¹ • (v - u)) (fun u ↦ by simp)
      simp only [add_sub_cancel_left] at hG
      rw [hF, hG, hl0 0 (hne1 _ (Or.inl rfl))] at hE
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hE)
    · by_cases hy : x μ₀ = 1
      · rw [hl1 x hy]; exact hTH.add hs
      · rw [hl0 x hy]; exact hTH
    · by_cases hy : x μ₀ = 1
      · rw [hl1 x hy, trace_add, hTt, hst, add_zero]
      · rw [hl0 x hy, hTt]
  have hwN : ‖((√3 * t : ℝ) : ℂ) • pauli 0‖ ≤ 2 * t * ‖pauli 0‖ := by
    rw [hnorm, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hX
  have hw := (isHermitian_pauli 0).smul (hsa (√3 * t))
  have hwt : trace (((√3 * t : ℝ) : ℂ) • pauli 0) = 0 := by
    rw [trace_smul, trace_pauli, smul_zero]
  have Ep := key _ hw hwt hwN
  have Em := key _ hw.neg (by rw [trace_neg, hwt, neg_zero]) (by rwa [norm_neg])
  have hw' : (η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • -(((√3 * t : ℝ) : ℂ) • pauli 0)) =
      -((η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • (((√3 * t : ℝ) : ℂ) • pauli 0))) := by
    simp only [smul_neg, neg_neg]
  rw [hw', map_neg, ← Ep] at Em
  have hc : (η : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')
  have hinj (A B : Matrix (Fin 2) (Fin 2) ℂ)
      (hAB : (η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • A) = -((η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • B))) : A = -B := by
    have h' : (η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • A) = (η : ℂ)⁻¹ • -((η : ℂ)⁻¹ • -B) := by
      rw [hAB]
      simp only [smul_neg, neg_neg]
    exact smul_right_injective _ hc (neg_injective (smul_right_injective _ hc h'))
  exact hne (hinj _ _ Em)

/-! ### The corrected (1.89) -/

section Corrected

variable {A : Type*} [CStarAlgebra A]

/-- **The corrected CMP 99a (1.89)** (T. Bałaban, CMP 99 (1985) 75, (1.88)–(1.89) with the
pure-gauge quadratic term; Divergences CMP99a-1.89; rs34 §4.1): there are `ρ > 0` and `C`,
depending on `A` only, such that on every lattice `X` with directions `e : ι → X`, at every spacing
`η > 0`, for fields `λ` on the sites and `A` on the links with `‖λ‖ ≤ ρ`, `‖A‖ ≤ α`, `‖Dλ‖ ≤ V`
(`D = η⁻¹ (λ(b + e) - λ(b))`) and `ηα, ηV ≤ ρ`, the remainder `𝔉₃` of (1.88),
`D*(η⁻¹ linkChart (-λ) (ηA) (-λ(· + e)))(x) - Ad(e^{-iλ(x)}) (D*A)(x) - g(λ(x)) (D*Dλ)(x)`
(`D* = η⁻¹ divergence`, `g(λ) = D_h linkChart (-λ) 0 (-(λ + h))` at `h = 0`) obeys
`‖𝔉₃‖ ≤ C |ι| (α V + V²)`. Proof: the corrected (1.85) on each link of the star of `x`
(`exists_norm_linkChart_remainder_le`), the local Lipschitz bounds of `λ ↦ e^{iλ}` and `λ ↦ g(λ)`
(both `C¹` at `0`) for the change of base point `λ(x - e_j) → λ(x)`, `‖λ(x) - λ(x - e_j)‖ ≤ ηV`.
The printed bound without `V²` is false (`not_exists_norm_divergence_linkChart_sub_le`). -/
theorem exists_norm_divergence_linkChart_remainder_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {X ι : Type*} [AddCommGroup X] [Fintype ι] (e : ι → X) (η : ℝ), 0 < η →
    ∀ (lam : X → A) (a : LatticeLink X ι → A) (α V : ℝ), (∀ y, ‖lam y‖ ≤ ρ) →
      (∀ b, ‖a b‖ ≤ α) →
      (∀ b : LatticeLink X ι, ‖(η : ℂ)⁻¹ • (lam (b.site + e b.dir) - lam b.site)‖ ≤ V) →
      η * α ≤ ρ → η * V ≤ ρ → ∀ x,
        ‖(η : ℂ)⁻¹ • divergence e (fun b ↦ (η : ℂ)⁻¹ •
              linkChart (-lam b.site) ((η : ℂ) • a b) (-lam (b.site + e b.dir))) x -
            exp (-(I • lam x)) * ((η : ℂ)⁻¹ • divergence e a x) * exp (I • lam x) -
            fderiv ℂ (fun h ↦ linkChart (-lam x) 0 (-(lam x + h))) 0 ((η : ℂ)⁻¹ •
              divergence e (fun b ↦ (η : ℂ)⁻¹ • (lam (b.site + e b.dir) - lam b.site)) x)‖ ≤
          C * Fintype.card ι * (α * V + V ^ 2) := by
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, h₂⟩ := exists_norm_linkChart_remainder_le (A := A)
  -- `λ ↦ e^{iλ}` is Lipschitz near `0`
  have hE : ContDiffAt ℂ 1 (fun l : A ↦ exp (I • l)) 0 :=
    ((exp_analytic (𝕂 := ℂ) _).comp ((I • ContinuousLinearMap.id ℂ A).analyticAt 0)).contDiffAt
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ := hE.exists_lipschitzOnWith
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 ht₁
  -- `λ ↦ g(λ)` is Lipschitz near `0`
  have hΦ : AnalyticAt ℂ (fun p : A × A ↦ linkChart (-p.1) 0 (-(p.1 + p.2))) 0 := by
    have hL : AnalyticAt ℂ (fun p : A × A ↦ ((-p.1, 0, -(p.1 + p.2)) : A × A × A)) 0 :=
      ((-(ContinuousLinearMap.fst ℂ A A)).prod ((0 : A × A →L[ℂ] A).prod
        (-(ContinuousLinearMap.fst ℂ A A + ContinuousLinearMap.snd ℂ A A)))).analyticAt 0
    exact (analyticAt_linkChart (A := A)).comp_of_eq hL (by simp)
  have hG : ContDiffAt ℂ 1 (fun l : A ↦ fderiv ℂ (fun h ↦ linkChart (-l) 0 (-(l + h))) 0) 0 :=
    ContDiffAt.fderiv (f := fun l h : A ↦ linkChart (-l) 0 (-(l + h))) (g := fun _ ↦ 0)
      (n := 2) (hΦ.contDiffAt) contDiffAt_const (by norm_num)
  obtain ⟨K₂, t₂, ht₂, hK₂⟩ := hG.exists_lipschitzOnWith
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 ht₂
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    nontriviality A
    rw [CStarRing.norm_one]
  have hball (ε : ℝ) (L : A) (hε : 0 < ε) (hl : ‖L‖ ≤ ε / 2) : L ∈ Metric.ball (0 : A) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hEl (l l' : A) (hl : ‖l‖ ≤ ε₁ / 2) (hl' : ‖l'‖ ≤ ε₁ / 2) :
      ‖exp (I • l) - exp (I • l')‖ ≤ K₁ * ‖l - l'‖ := by
    have := hK₁.dist_le_mul l (hb₁ (hball _ _ hε₁ hl)) l' (hb₁ (hball _ _ hε₁ hl'))
    rwa [dist_eq_norm, dist_eq_norm] at this
  set B : ℝ := 1 + K₁ * ε₁ with hB
  have hEb (l : A) (hl : ‖l‖ ≤ ε₁ / 2) : ‖exp (I • l)‖ ≤ B := by
    have h := hEl l 0 hl (by rw [norm_zero]; linarith)
    rw [smul_zero, NormedSpace.exp_zero, sub_zero] at h
    have hK : 0 ≤ (K₁ : ℝ) := K₁.2
    calc ‖exp (I • l)‖ ≤ ‖exp (I • l) - 1‖ + ‖(1 : A)‖ := norm_le_norm_sub_add _ _
      _ ≤ K₁ * ‖l‖ + 1 := add_le_add h h1
      _ ≤ B := by rw [hB]; nlinarith
  have hAd (l l' M : A) (hl : ‖l‖ ≤ ε₁ / 2) (hl' : ‖l'‖ ≤ ε₁ / 2) :
      ‖exp (-(I • l)) * M * exp (I • l) - exp (-(I • l')) * M * exp (I • l')‖ ≤
        2 * K₁ * B * ‖l - l'‖ * ‖M‖ := by
    have hn : ‖-l‖ ≤ ε₁ / 2 := by rwa [norm_neg]
    have hn' : ‖-l'‖ ≤ ε₁ / 2 := by rwa [norm_neg]
    rw [← smul_neg, ← smul_neg]
    have e : exp (I • -l) * M * exp (I • l) - exp (I • -l') * M * exp (I • l') =
        (exp (I • -l) - exp (I • -l')) * M * exp (I • l) +
          exp (I • -l') * M * (exp (I • l) - exp (I • l')) := by noncomm_ring
    rw [e]
    have hK : 0 ≤ (K₁ : ℝ) := K₁.2
    have h₁ := hEl (-l) (-l') hn hn'
    rw [show -l - -l' = -(l - l') by abel, norm_neg] at h₁
    have h₂ := hEl l l' hl hl'
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hEb 0 (by rw [norm_zero]; linarith))
    calc _ ≤ ‖(exp (I • -l) - exp (I • -l')) * M * exp (I • l)‖ +
          ‖exp (I • -l') * M * (exp (I • l) - exp (I • l'))‖ := norm_add_le _ _
      _ ≤ K₁ * ‖l - l'‖ * ‖M‖ * B + B * ‖M‖ * (K₁ * ‖l - l'‖) := by
          gcongr
          · exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (hEb l hl)
              (norm_nonneg _) (by positivity)) |>.trans (by gcongr)
          · exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₂ (norm_nonneg _)
              (by positivity)) |>.trans (by gcongr; exact hEb _ hn')
      _ = 2 * K₁ * B * ‖l - l'‖ * ‖M‖ := by ring
  have hGl (l l' v : A) (hl : ‖l‖ ≤ ε₂ / 2) (hl' : ‖l'‖ ≤ ε₂ / 2) :
      ‖fderiv ℂ (fun h ↦ linkChart (-l) 0 (-(l + h))) 0 v -
          fderiv ℂ (fun h ↦ linkChart (-l') 0 (-(l' + h))) 0 v‖ ≤ K₂ * ‖l - l'‖ * ‖v‖ := by
    have := hK₂.dist_le_mul l (hb₂ (hball _ _ hε₂ hl)) l' (hb₂ (hball _ _ hε₂ hl'))
    rw [dist_eq_norm, dist_eq_norm] at this
    rw [← _root_.sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  refine ⟨min ρ₂ (min (ε₁ / 2) (ε₂ / 2)), lt_min hρ₂ (lt_min (by positivity) (by positivity)),
    2 * C₂ + 2 * K₁ * B + K₂, by
      have := K₁.2; have := K₂.2
      have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hEb 0 (by rw [norm_zero]; linarith))
      positivity, ?_⟩
  intro X ι _ _ e η hη lam a α V hlam ha hD hηα hηV x
  have hρ₂' : min ρ₂ (min (ε₁ / 2) (ε₂ / 2)) ≤ ρ₂ := min_le_left _ _
  have hρ₁' : min ρ₂ (min (ε₁ / 2) (ε₂ / 2)) ≤ ε₁ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρ₃' : min ρ₂ (min (ε₁ / 2) (ε₂ / 2)) ≤ ε₂ / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hn (y : A) : ‖(η : ℂ)⁻¹ • y‖ = η⁻¹ * ‖y‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  obtain ⟨D, hDdef⟩ : ∃ D : LatticeLink X ι → A,
      ∀ b, D b = (η : ℂ)⁻¹ • (lam (b.site + e b.dir) - lam b.site) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : LatticeLink X ι → A, ∀ b, F b = (η : ℂ)⁻¹ •
      linkChart (-lam b.site) ((η : ℂ) • a b) (-lam (b.site + e b.dir)) := ⟨_, fun _ ↦ rfl⟩
  have hDf : (fun b : LatticeLink X ι ↦ (η : ℂ)⁻¹ • (lam (b.site + e b.dir) - lam b.site)) = D :=
    funext fun b ↦ (hDdef b).symm
  have hFf : (fun b : LatticeLink X ι ↦ (η : ℂ)⁻¹ •
      linkChart (-lam b.site) ((η : ℂ) • a b) (-lam (b.site + e b.dir))) = F :=
    funext fun b ↦ (hFdef b).symm
  rw [hDf, hFf]
  have hD' (b : LatticeLink X ι) : ‖D b‖ ≤ V := by rw [hDdef]; exact hD b
  -- the corrected (1.85) on every link, at its own base point
  have hR (b : LatticeLink X ι) : ‖F b - exp (-(I • lam b.site)) * a b * exp (I • lam b.site) -
      fderiv ℂ (fun h ↦ linkChart (-lam b.site) 0 (-(lam b.site + h))) 0 (D b)‖ ≤
        η * (C₂ * (α * V + V ^ 2)) := by
    have hDb := hD' b
    have hab := ha b
    have hv : η * ‖D b‖ ≤ ρ₂ := by nlinarith
    have ha' : η * ‖a b‖ ≤ ρ₂ := by nlinarith
    have h := h₂ η hη (lam b.site) (D b) (a b) ((hlam _).trans hρ₂') hv ha'
    have htgt : lam b.site + (η : ℂ) • D b = lam (b.site + e b.dir) := by
      rw [hDdef, smul_smul, mul_inv_cancel₀ hηc, one_smul, add_sub_cancel]
    rw [htgt, ← hFdef] at h
    have hα : 0 ≤ α := (norm_nonneg _).trans hab
    have hS : ‖a b‖ * ‖D b‖ + ‖D b‖ ^ 2 ≤ α * V + V ^ 2 :=
      add_le_add (mul_le_mul hab hDb (norm_nonneg _) hα) (pow_le_pow_left₀ (norm_nonneg _) hDb 2)
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hC₂) hη.le)
  -- the divergence as a sum over the star of `x`
  obtain ⟨Gx, hGx⟩ : ∃ Gx : A →L[ℂ] A,
      Gx = fderiv ℂ (fun h ↦ linkChart (-lam x) 0 (-(lam x + h))) 0 := ⟨_, rfl⟩
  rw [← hGx]
  have hid : (η : ℂ)⁻¹ • divergence e F x -
      exp (-(I • lam x)) * ((η : ℂ)⁻¹ • divergence e a x) * exp (I • lam x) -
      Gx ((η : ℂ)⁻¹ • divergence e D x) =
      ∑ j, (η : ℂ)⁻¹ • ((F ⟨x - e j, j⟩ -
        exp (-(I • lam x)) * a ⟨x - e j, j⟩ * exp (I • lam x) - Gx (D ⟨x - e j, j⟩)) -
        (F ⟨x, j⟩ - exp (-(I • lam x)) * a ⟨x, j⟩ * exp (I • lam x) - Gx (D ⟨x, j⟩))) := by
    simp only [divergence_apply, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, map_sub, smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    abel
  rw [hid]
  have hK1 : 0 ≤ (K₁ : ℝ) := K₁.2
  have hK2 : 0 ≤ (K₂ : ℝ) := K₂.2
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hEb 0 (by rw [norm_zero]; linarith))
  have hj (j : ι) : ‖(η : ℂ)⁻¹ • ((F ⟨x - e j, j⟩ -
        exp (-(I • lam x)) * a ⟨x - e j, j⟩ * exp (I • lam x) - Gx (D ⟨x - e j, j⟩)) -
        (F ⟨x, j⟩ - exp (-(I • lam x)) * a ⟨x, j⟩ * exp (I • lam x) - Gx (D ⟨x, j⟩)))‖ ≤
      (2 * C₂ + 2 * K₁ * B + K₂) * (α * V + V ^ 2) := by
    have hα : 0 ≤ α := (norm_nonneg _).trans (ha ⟨x, j⟩)
    have hV : 0 ≤ V := (norm_nonneg _).trans (hD' ⟨x, j⟩)
    have hbt : (x - e j) + e j = x := sub_add_cancel x (e j)
    have hsx : ‖lam (x - e j) - lam x‖ ≤ η * V := by
      have h := hD' ⟨x - e j, j⟩
      rw [hDdef] at h
      simp only at h
      rw [hbt, hn, norm_sub_rev, inv_mul_le_iff₀ hη] at h
      exact h
    have hQ := hR ⟨x, j⟩
    have hP := hR ⟨x - e j, j⟩
    have hA := hAd (lam (x - e j)) (lam x) (a ⟨x - e j, j⟩) ((hlam _).trans hρ₁')
      ((hlam _).trans hρ₁')
    have hG' := hGl (lam (x - e j)) (lam x) (D ⟨x - e j, j⟩) ((hlam _).trans hρ₃')
      ((hlam _).trans hρ₃')
    rw [← hGx] at hG'
    simp only at hP hQ
    rw [← hGx] at hQ
    have hab := ha ⟨x - e j, j⟩
    have hDb := hD' ⟨x - e j, j⟩
    set P₀ := F ⟨x - e j, j⟩ - exp (-(I • lam (x - e j))) * a ⟨x - e j, j⟩ *
      exp (I • lam (x - e j)) - fderiv ℂ (fun h ↦ linkChart (-lam (x - e j)) 0
        (-(lam (x - e j) + h))) 0 (D ⟨x - e j, j⟩) with hP₀
    have e₁ : F ⟨x - e j, j⟩ - exp (-(I • lam x)) * a ⟨x - e j, j⟩ * exp (I • lam x) -
        Gx (D ⟨x - e j, j⟩) = P₀ + (exp (-(I • lam (x - e j))) * a ⟨x - e j, j⟩ *
          exp (I • lam (x - e j)) - exp (-(I • lam x)) * a ⟨x - e j, j⟩ * exp (I • lam x)) +
        (fderiv ℂ (fun h ↦ linkChart (-lam (x - e j)) 0 (-(lam (x - e j) + h))) 0
          (D ⟨x - e j, j⟩) - Gx (D ⟨x - e j, j⟩)) := by
      rw [hP₀]; abel
    rw [e₁, hn]
    have hsum : ‖P₀ + (exp (-(I • lam (x - e j))) * a ⟨x - e j, j⟩ * exp (I • lam (x - e j)) -
          exp (-(I • lam x)) * a ⟨x - e j, j⟩ * exp (I • lam x)) +
        (fderiv ℂ (fun h ↦ linkChart (-lam (x - e j)) 0 (-(lam (x - e j) + h))) 0
          (D ⟨x - e j, j⟩) - Gx (D ⟨x - e j, j⟩)) -
        (F ⟨x, j⟩ - exp (-(I • lam x)) * a ⟨x, j⟩ * exp (I • lam x) - Gx (D ⟨x, j⟩))‖ ≤
        η * ((2 * C₂ + 2 * K₁ * B + K₂) * (α * V + V ^ 2)) := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_add₃_le) hQ).trans ?_
      have hKB : 0 ≤ 2 * (K₁ : ℝ) * B := mul_nonneg (mul_nonneg zero_le_two hK1) hB0
      have h₁ : 2 * K₁ * B * ‖lam (x - e j) - lam x‖ * ‖a ⟨x - e j, j⟩‖ ≤
          2 * K₁ * B * (η * V) * α :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsx hKB) hab (norm_nonneg _)
          (mul_nonneg hKB (mul_nonneg hη.le hV))
      have h₂ : K₂ * ‖lam (x - e j) - lam x‖ * ‖D ⟨x - e j, j⟩‖ ≤ K₂ * (η * V) * V :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsx hK2) hDb (norm_nonneg _)
          (mul_nonneg hK2 (mul_nonneg hη.le hV))
      nlinarith [hA, hG', hP, mul_nonneg (mul_nonneg hη.le hKB) (sq_nonneg V),
        mul_nonneg (mul_nonneg hη.le hK2) (mul_nonneg hα hV)]
    calc η⁻¹ * ‖_‖ ≤ η⁻¹ * (η * ((2 * C₂ + 2 * K₁ * B + K₂) * (α * V + V ^ 2))) := by gcongr
      _ = _ := by field_simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Corrected

end LatticeGauge
