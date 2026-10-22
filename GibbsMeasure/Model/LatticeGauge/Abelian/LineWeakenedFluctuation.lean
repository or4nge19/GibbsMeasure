/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCovariance

/-!
# The weakened covariance root and the weakened fluctuation field

The second weakened family of MBM1 §5 and the fluctuation field of the domain theorem (MBM1
(photon-domain-preservation)), for one block step of odd side `L` on the unit torus `(ℤ/L N)^ι`,
with parameter cubes of half-side `L M` (unit lattice), corners `c ∈ (ℤ/K)^ι`, `N = M K`.

* **The parameters of a root entry** `P''(l, l')` (`rootParams`): the parameter cubes met by the
  ends of `l` and `l'` and the rectilinear path between their initial sites; there are at most
  `n_R (1 + d(l, l') / (L M))` of them, `n_R = 4^{d+1} (d + 1)` (`card_rootParams_le`).
* **The weakened root** `C^{1/2}(s)(l, l') = C^{1/2}(l, l') ∏_{a ∈ P''(l, l')} s_a`
  (`weakenedSliceCovarianceRoot`): at `s = 1` it is the covariance root
  (`weakenedSliceCovarianceRoot_one`); on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
  `n_R log R ≤ γ L M / 2`, it decays at half the rate with the loss `R^{n_R}`, uniformly in the
  level and the torus (`exists_norm_weakenedSliceCovarianceRoot_le`; MBM1
  (photon-weakened-root-decay)).
* **Sup bounds** (the kernel sums of MBM1 §6): a kernel decaying like `A e^{-γ d(x, ·)}` maps
  `‖v‖_∞ ≤ V` to at most `A d T(γ) V`, `T` the torus exponential sum
  (`norm_sum_mul_le_of_exp`). Hence the weakened minimiser, its first differences and its Hölder
  differences map bounded coarse fields to fine fields of size `O(n⁻¹ R^{n_P})`
  (`exists_norm_weakenedLineMinimizer_mulVec_le`), the weakened root maps bounded coordinates to
  fields of size `O(R^{n_R})` (`exists_norm_weakenedSliceCovarianceRoot_mulVec_le`), and the slice
  coordinate is bounded on the sup norm (`exists_norm_sliceCoordinate_mulVec_le`).
* **The diagonal family at level zero** `H_0(s)(b, b') = δ_{b b'} ∏_{a ∋ b} s_a`
  (`weakenedDiagonal`): the identity at `s = 1` (`weakenedDiagonal_one`), at most `R^{4^d}` on the
  diagonal (`norm_weakenedDiagonal_apply_le`; MBM1 (photon-weakened-level-zero)).
* **The weakened fluctuation field** `𝒵(s, s') = H(s) C C^{1/2}(s')` (`weakenedFluctuation`):
  `n` times it, its `n`-scaled first differences and their `θ`-Hölder differences over one coarse
  unit are `O(R^{n_P + n_R} ‖ζ‖_∞)`, uniformly in the odd side, the level and the torus
  (`exists_norm_weakenedFluctuation_mulVec_le`): the fluctuation bound of MBM1
  (photon-domain-preservation), before the charge-dependent choice of the box and the radius.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Kernel sums -/

section KernelSum

/-- **Exponential sums over the links** are at most `d T(γ)`, uniformly in the torus. -/
theorem sum_exp_neg_mul_torusDist_site_le {m : ℕ} [NeZero m] (x : ι → ZMod m) {γ : ℝ}
    (hγ : 0 < γ) :
    ∑ l : LatticeLink (ι → ZMod m) ι, Real.exp (-(γ * torusDist x l.site)) ≤
      Fintype.card ι * torusExpSum (Fintype.card ι) γ := by
  rw [sum_latticeLink_eq (fun l : LatticeLink (ι → ZMod m) ι ↦
    Real.exp (-(γ * torusDist x l.site)))]
  calc ∑ _μ : ι, ∑ y : ι → ZMod m, Real.exp (-(γ * torusDist x y))
      ≤ ∑ _μ : ι, torusExpSum (Fintype.card ι) γ :=
        sum_le_sum fun _ _ ↦ sum_exp_neg_mul_torusDist_le x hγ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **A decaying kernel against a bounded field**: if `‖K(l)‖ ≤ A e^{-γ d(x, l)}` and
`‖v‖_∞ ≤ V`, then `‖∑_l K(l) v(l)‖ ≤ A d T(γ) V`. -/
theorem norm_sum_mul_le_of_exp {m : ℕ} [NeZero m] (x : ι → ZMod m)
    {K v : LatticeLink (ι → ZMod m) ι → ℂ} {A γ V : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hV : 0 ≤ V)
    (hK : ∀ l, ‖K l‖ ≤ A * Real.exp (-(γ * torusDist x l.site))) (hv : ∀ l, ‖v l‖ ≤ V) :
    ‖∑ l, K l * v l‖ ≤ A * (Fintype.card ι * torusExpSum (Fintype.card ι) γ) * V := by
  calc ‖∑ l, K l * v l‖ ≤ ∑ l, ‖K l‖ * ‖v l‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ l : LatticeLink (ι → ZMod m) ι, A * Real.exp (-(γ * torusDist x l.site)) * V :=
        sum_le_sum fun l _ ↦ mul_le_mul (hK l) (hv l) (norm_nonneg _) (by positivity)
    _ = A * (∑ l : LatticeLink (ι → ZMod m) ι, Real.exp (-(γ * torusDist x l.site))) * V := by
        rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr; exact sum_exp_neg_mul_torusDist_site_le x hγ

end KernelSum

/-! ### The weakened covariance root -/

section Root

variable {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K]

variable (L M K) in
/-- **The parameters of a root entry** `P''(l, l')`: the parameter cubes of half-side `L M` met by
the ends of the links `l`, `l'` and the rectilinear path between their initial sites. -/
noncomputable def rootParams (l l' : LatticeLink (ι → ZMod (L * N)) ι) : Finset (ι → ZMod K) :=
  paramCubesMeeting (L * M) K
    ({l.site, l.site + Pi.single l.dir 1, l'.site, l'.site + Pi.single l'.dir 1} ∪
      rectilinearPath l.site (fun ν ↦ (l'.site ν - l.site ν).valMinAbs))

variable (ι) in
/-- The root parameter count `n_R = 4^{d+1} (d + 1)`. -/
def rootParamCount : ℕ := 4 ^ (Fintype.card ι + 1) * (Fintype.card ι + 1)

/-- **Few parameters per root entry**: at most `n_R (1 + d(l, l') / (L M))`. -/
theorem card_rootParams_le (hN : M * K = N) (hM : 0 < M)
    (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
    (#(rootParams L M K l l') : ℝ) ≤
      rootParamCount ι * (1 + torusDist l.site l'.site / (L * M)) := by
  have hn : (L * M) * K = L * N := by rw [mul_assoc, hN]
  have hs : 0 < L * M := Nat.mul_pos (NeZero.pos L) hM
  have hLM : (0 : ℝ) < L * M := by exact_mod_cast hs
  set d := Fintype.card ι
  set D := torusDist l.site l'.site
  have hD : 0 ≤ D := torusDist_nonneg' _ _
  have hS : #({l.site, l.site + Pi.single l.dir 1, l'.site, l'.site + Pi.single l'.dir 1} :
      Finset (ι → ZMod (L * N))) ≤ 4 := by
    have h1 := card_insert_le l.site
      ({l.site + Pi.single l.dir 1, l'.site, l'.site + Pi.single l'.dir 1} :
        Finset (ι → ZMod (L * N)))
    have h2 := card_insert_le (l.site + Pi.single l.dir 1)
      ({l'.site, l'.site + Pi.single l'.dir 1} : Finset (ι → ZMod (L * N)))
    have h3 := card_insert_le l'.site
      ({l'.site + Pi.single l'.dir 1} : Finset (ι → ZMod (L * N)))
    rw [card_singleton] at h3
    omega
  set S : Finset (ι → ZMod (L * N)) :=
    {l.site, l.site + Pi.single l.dir 1, l'.site, l'.site + Pi.single l'.dir 1}
  have h1 : (#(paramCubesMeeting (L * M) K S) : ℝ) ≤ 4 * 4 ^ d := by
    have := card_paramCubesMeeting_le hn hs S
    have h' : #(paramCubesMeeting (L * M) K S) ≤ 4 * 4 ^ d :=
      this.trans (Nat.mul_le_mul_right _ hS)
    exact_mod_cast h'
  have h2 := card_paramCubesMeeting_rectilinearPath_le hn hs l.site
    (fun ν ↦ (l'.site ν - l.site ν).valMinAbs)
  rw [sum_abs_valMinAbs_eq_torusDist, torusDist_comm] at h2
  have hsplit := card_union_le (paramCubesMeeting (L * M) K S)
    (paramCubesMeeting (L * M) K
      (rectilinearPath l.site (fun ν ↦ (l'.site ν - l.site ν).valMinAbs)))
  rw [← paramCubesMeeting_union] at hsplit
  have hsplit' : (#(rootParams L M K l l') : ℝ) ≤ 4 * 4 ^ d +
      4 ^ (d - 1) * (D / ((L * M : ℕ) : ℝ) + 4 * d) := by
    have := (Nat.cast_le (α := ℝ)).2 hsplit
    push_cast at this
    exact this.trans (add_le_add h1 h2)
  have h4 : (4 : ℝ) ^ (d - 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
  have h4' : (4 : ℝ) ^ (d - 1) * 4 ≤ 4 ^ (d + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h4 (by norm_num)
  have hDLM : 0 ≤ D / (L * M) := div_nonneg hD hLM.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h4d : (0 : ℝ) ≤ 4 ^ (d - 1) := by positivity
  push_cast at hsplit'
  refine hsplit'.trans ?_
  simp only [rootParamCount]
  push_cast
  have e4 : (4 : ℝ) ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ]; ring
  have h5 : (4 : ℝ) ^ (d - 1) * (D / (L * M)) ≤ 4 ^ (d + 1) * (D / (L * M)) := by
    have : (4 : ℝ) ^ (d - 1) ≤ 4 ^ (d + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right this hDLM
  have h6 : (4 : ℝ) ^ (d - 1) * (4 * d) ≤ 4 ^ (d + 1) * d := by
    have := mul_le_mul_of_nonneg_right h4' hd0
    linarith
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ (d + 1)) (mul_nonneg hd0 hDLM)]

variable (L M K) in
/-- **The weakened covariance root** `C^{1/2}(s)(l, l') = C^{1/2}(l, l') ∏_{a ∈ P''(l, l')} s_a`
(MBM1 (photon-weakened-definitions)). -/
noncomputable def weakenedSliceCovarianceRoot (k : ℕ) (s : (ι → ZMod K) → ℂ) :
    Matrix (LatticeLink (ι → ZMod (L * N)) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℂ :=
  fun l l' ↦ (sliceCovarianceRoot ι L N k l l' : ℂ) * ∏ a ∈ rootParams L M K l l', s a

/-- At `s = 1` the weakened root is the covariance root. -/
theorem weakenedSliceCovarianceRoot_one (k : ℕ) (l l' : LatticeLink (ι → ZMod (L * N)) ι) :
    weakenedSliceCovarianceRoot L M K k 1 l l' = (sliceCovarianceRoot ι L N k l l' : ℂ) := by
  simp [weakenedSliceCovarianceRoot]

/-- **The weakened root decays, uniformly in the level and the torus** (MBM1
(photon-weakened-root-decay)): on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `n_R log R ≤ γ L M / 2`,
`‖C^{1/2}(s)(l, l')‖ ≤ C R^{n_R} e^{-γ d(l, l') / 2}`. -/
theorem exists_norm_weakenedSliceCovarianceRoot_le (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 0 < M →
      ∀ R : ℝ, 1 ≤ R → rootParamCount ι * Real.log R ≤ γ / 2 * (L * M) →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) → ∀ l l' : LatticeLink (ι → ZMod (L * N)) ι,
        ‖weakenedSliceCovarianceRoot L M K k s l l'‖ ≤
          C * R ^ rootParamCount ι * Real.exp (-(γ / 2 * torusDist l.site l'.site)) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  refine ⟨C, γ, hC, hγ, fun k N M K _ _ hN hM R hR hRγ s hs l l' ↦ ?_⟩
  have hLM : 0 < L * M := Nat.mul_pos (NeZero.pos L) hM
  set D := torusDist l.site l'.site
  have hD : 0 ≤ D := torusDist_nonneg' _ _
  have hprod := norm_prod_le_pow_mul_exp (M := L * M) (P := rootParams L M K l l') hR
    (fun a _ ↦ hs a) hLM hD (by push_cast; exact hRγ)
    (by push_cast; exact card_rootParams_le hN hM l l')
  have hroot := h k N l l'
  rw [weakenedSliceCovarianceRoot, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |sliceCovarianceRoot ι L N k l l'| * ‖∏ a ∈ rootParams L M K l l', s a‖
      ≤ (C * Real.exp (-(γ * D))) * (R ^ rootParamCount ι * Real.exp (γ / 2 * D)) :=
        mul_le_mul hroot hprod (norm_nonneg _) (by positivity)
    _ = C * R ^ rootParamCount ι * (Real.exp (-(γ * D)) * Real.exp (γ / 2 * D)) := by ring
    _ = C * R ^ rootParamCount ι * Real.exp (-(γ / 2 * D)) := by
        rw [← Real.exp_add]; congr 2; ring

end Root

/-! ### Sup bounds -/

section Sup

/-- **The weakened minimiser on bounded fields**, uniformly in the odd side and the torus: for a
coarse field `‖v‖_∞ ≤ V`, `n H(s) v`, its `n`-scaled first differences and their `θ`-Hölder
differences over one coarse unit are at most `C R^{n_P} V`, resp. `C (|r| / n)^θ R^{n_P} V`. -/
theorem exists_norm_weakenedLineMinimizer_mulVec_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n →
      M * K = N → 9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (v : LatticeLink (ι → ZMod N) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖v l‖ ≤ V) →
      (∀ b, ‖(n : ℂ) * (weakenedLineMinimizer n M K s *ᵥ v) b‖ ≤
          C * R ^ minimizerParamCount ι * V) ∧
      (∀ (y : ι → ZMod (n * N)) (μ α : ι),
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v) ⟨y + Pi.single α 1, μ⟩ -
          (weakenedLineMinimizer n M K s *ᵥ v) ⟨y, μ⟩))‖ ≤ C * R ^ minimizerParamCount ι * V) ∧
      (∀ (y : ι → ZMod (n * N)) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n → ∀ μ α : ι,
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v)
              ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ -
            (weakenedLineMinimizer n M K s *ᵥ v) ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩) -
          (n : ℂ) * ((weakenedLineMinimizer n M K s *ᵥ v) ⟨y + Pi.single α 1, μ⟩ -
            (weakenedLineMinimizer n M K s *ᵥ v) ⟨y, μ⟩))‖ ≤
          C * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ * R ^ minimizerParamCount ι * V) := by
  obtain ⟨C₀, γ₀, hγ₀, h₀⟩ := exists_norm_weakenedLineMinimizer_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, h₁⟩ := exists_norm_mul_sub_weakenedLineMinimizer_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, h₂⟩ := exists_norm_sub_mul_sub_weakenedLineMinimizer_le (ι := ι) hθ0 hθ1
  set d := Fintype.card ι
  set T : ℝ → ℝ := fun γ ↦ d * torusExpSum d (γ / 2)
  have hT : ∀ γ, 0 < γ → 0 ≤ T γ := fun γ hγ ↦
    mul_nonneg (Nat.cast_nonneg _) (torusExpSum_nonneg _ (half_pos hγ))
  set γ := min γ₀ (min γ₁ γ₂)
  have hγ : 0 < γ := lt_min hγ₀ (lt_min hγ₁ hγ₂)
  refine ⟨max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂, γ,
    by have := hT γ₀ hγ₀; have := hT γ₁ hγ₁; have := hT γ₂ hγ₂; positivity, hγ,
    fun n N M K _ _ _ hn hN h9 hK R hR hRγ s hs v V hV hv ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hR0 : 0 ≤ R := by linarith
  have hRP : 0 ≤ R ^ minimizerParamCount ι := pow_nonneg hR0 _
  have hRγ' : ∀ γ', γ ≤ γ' → minimizerParamCount ι * Real.log R ≤ γ' / 2 * M := fun γ' h ↦
    hRγ.trans (by gcongr)
  have hle₀ : max C₀ 0 * T γ₀ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₁ hγ₁; have := hT γ₂ hγ₂
    have : 0 ≤ max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by positivity
    linarith
  have hle₁ : max C₁ 0 * T γ₁ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₀ hγ₀; have := hT γ₂ hγ₂
    have : 0 ≤ max C₀ 0 * T γ₀ := by positivity
    have : 0 ≤ max C₂ 0 * T γ₂ := by positivity
    linarith
  have hle₂ : max C₂ 0 * T γ₂ ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ + max C₂ 0 * T γ₂ := by
    have := hT γ₀ hγ₀; have := hT γ₁ hγ₁
    have : 0 ≤ max C₀ 0 * T γ₀ + max C₁ 0 * T γ₁ := by positivity
    linarith
  set H := weakenedLineMinimizer (N := N) n M K s
  have happly : ∀ b, (H *ᵥ v) b = ∑ b', H b b' * v b' := fun b ↦ rfl
  refine ⟨fun b ↦ ?_, fun y μ α ↦ ?_, fun y r hr μ α ↦ ?_⟩
  · rw [happly, mul_sum]
    simp only [← mul_assoc]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N b.site)
      (A := max C₀ 0 * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₀) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₀ n N M K hn hN (Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9) hK R hR
        (hRγ' γ₀ (min_le_left _ _)) s hs b b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖H b b'‖ ≤ n * (C₀ * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₀ / 2 * torusDist (torusBlockIndex n N b.site) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₀ 0 * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₀ / 2 * torusDist (torusBlockIndex n N b.site) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₀ 0 * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₀ / 2)) * V
          = max C₀ 0 * T γ₀ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr
  · rw [happly, happly, ← sum_sub_distrib, mul_sum, mul_sum]
    have e : ∀ b', (n : ℂ) * ((n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y, μ⟩ b' * v b')) =
        (n : ℂ) * ((n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')) * v b' :=
      fun b' ↦ by ring
    simp only [e]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N y)
      (A := max C₁ 0 * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₁) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₁ n N M K hn hN h9 hK R hR (hRγ' γ₁ ((min_le_right _ _).trans (min_le_left _ _)))
        s hs y μ α b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖(n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')‖
          ≤ n * (C₁ * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₁ / 2 * torusDist (torusBlockIndex n N y) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₁ 0 * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₁ / 2 * torusDist (torusBlockIndex n N y) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₁ 0 * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₁ / 2)) * V
          = max C₁ 0 * T γ₁ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr
  · set rZ : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N))
    set ρ := ((∑ σ, |(r σ : ℝ)|) / n) ^ θ
    have hρ : 0 ≤ ρ := by positivity
    rw [happly, happly, happly, happly, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum,
      ← sum_sub_distrib, mul_sum]
    have e : ∀ b', (n : ℂ) * ((n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y + rZ, μ⟩ b' * v b') - (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' * v b' -
        H ⟨y, μ⟩ b' * v b')) =
        (n : ℂ) * ((n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' - H ⟨y + rZ, μ⟩ b') -
          (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')) * v b' :=
      fun b' ↦ by ring
    simp only [e]
    refine (norm_sum_mul_le_of_exp (torusBlockIndex n N y)
      (A := max C₂ 0 * ρ * R ^ minimizerParamCount ι) (by positivity) (half_pos hγ₂) hV
      (fun b' ↦ ?_) hv).trans ?_
    · have h := h₂ n N M K hn hN h9 hK R hR
        (hRγ' γ₂ ((min_le_right _ _).trans (min_le_right _ _))) s hs y r hr μ α b'
      rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖(n : ℂ) * (H ⟨y + rZ + Pi.single α 1, μ⟩ b' - H ⟨y + rZ, μ⟩ b') -
            (n : ℂ) * (H ⟨y + Pi.single α 1, μ⟩ b' - H ⟨y, μ⟩ b')‖
          ≤ n * (C₂ * (n : ℝ)⁻¹ * ρ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₂ / 2 * torusDist (torusBlockIndex n N y) b'.site))) :=
            mul_le_mul_of_nonneg_left h hnR.le
        _ ≤ n * (max C₂ 0 * (n : ℝ)⁻¹ * ρ * R ^ minimizerParamCount ι *
            Real.exp (-(γ₂ / 2 * torusDist (torusBlockIndex n N y) b'.site))) := by
            gcongr; exact le_max_left _ _
        _ = _ := by field_simp
    · calc max C₂ 0 * ρ * R ^ minimizerParamCount ι * (d * torusExpSum d (γ₂ / 2)) * V
          = max C₂ 0 * T γ₂ * ρ * R ^ minimizerParamCount ι * V := by simp only [T]; ring
        _ ≤ _ := by gcongr

/-- **The weakened root on bounded coordinates**, uniformly in the level and the torus:
`‖C^{1/2}(s) ζ‖_∞ ≤ C R^{n_R} ‖ζ‖_∞`. -/
theorem exists_norm_weakenedSliceCovarianceRoot_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 0 < M →
      ∀ R : ℝ, 1 ≤ R → rootParamCount ι * Real.log R ≤ γ / 2 * (L * M) →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖ζ l‖ ≤ V) →
      ∀ l, ‖(weakenedSliceCovarianceRoot L M K k s *ᵥ ζ) l‖ ≤ C * R ^ rootParamCount ι * V := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_norm_weakenedSliceCovarianceRoot_le (ι := ι) L hL
  refine ⟨C * (Fintype.card ι * torusExpSum (Fintype.card ι) (γ / 2)),
    γ, by have := torusExpSum_nonneg (Fintype.card ι) (half_pos hγ); positivity, hγ,
    fun k N M K _ _ hN hM R hR hRγ s hs ζ V hV hζ l ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  refine (norm_sum_mul_le_of_exp l.site (A := C * R ^ rootParamCount ι) (by positivity)
    (half_pos hγ) hV (fun l' ↦ h k N M K hN hM R hR hRγ s hs l l') hζ).trans (le_of_eq ?_)
  ring

/-- **The slice coordinate on bounded fields**: `‖C u‖_∞ ≤ c_C ‖u‖_∞`, uniformly in the torus. -/
theorem exists_norm_sliceCoordinate_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (u : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ),
      0 ≤ V → (∀ l, ‖u l‖ ≤ V) →
      ∀ l, ‖((sliceCoordinate ι L N).map ((↑) : ℝ → ℂ) *ᵥ u) l‖ ≤ C * V := by
  set a := (1 + (L : ℝ) ^ Fintype.card ι / L) * Real.exp (Fintype.card ι * L + 2 * L)
  have ha : 0 ≤ a := by positivity
  refine ⟨a * (Fintype.card ι * torusExpSum (Fintype.card ι) 1),
    by have := torusExpSum_nonneg (Fintype.card ι) one_pos; positivity,
    fun N _ u V hV hu l ↦ ?_⟩
  refine norm_sum_mul_le_of_exp l.site ha one_pos hV (fun l' ↦ ?_) hu
  rw [map_apply, Complex.norm_real, Real.norm_eq_abs]
  exact isExpLocal_sliceCoordinate hL l l'

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']

variable (n L M K M' K') in
/-- **The weakened fluctuation field** `𝒵(s, s') = H(s) C C^{1/2}(s')` (MBM1
(photon-domain-preservation)): the straight-line minimiser of odd side `n` from the unit torus
`(ℤ/L N)^ι`, weakened on the parameter cubes of half-side `n M` (`s`), applied to the slice
coordinates of the covariance root weakened on the cubes of half-side `L M'` (`s'`). -/
noncomputable def weakenedFluctuation (k : ℕ) (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ) :
    Matrix (LatticeLink (ι → ZMod (n * (L * N))) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℂ :=
  weakenedLineMinimizer n M K s * (sliceCoordinate ι L N).map ((↑) : ℝ → ℂ) *
    weakenedSliceCovarianceRoot L M' K' k s'

/-- **The weakened fluctuation field is bounded**, uniformly in the odd side, the level and the
torus (MBM1 (photon-domain-preservation), the fluctuation bound): for coordinates
`‖ζ‖_∞ ≤ V`, on the polydiscs `‖s_a‖, ‖s'_a‖ ≤ R`, `R ≥ 1`, with `n_P log R ≤ γ M / 2` and
`n_R log R ≤ γ L M' / 2`, the field `n 𝒵 ζ`, its `n`-scaled first differences and their
`θ`-Hölder differences over one coarse unit are at most `C R^{n_P + n_R} V`, resp.
`C (|r| / n)^θ R^{n_P + n_R} V`. -/
theorem exists_norm_weakenedFluctuation_mulVec_le (L : ℕ) [NeZero L] (hL : Odd L) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], Odd n → M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 0 < M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) →
      ∀ (ζ : LatticeLink (ι → ZMod (L * N)) ι → ℂ) (V : ℝ), 0 ≤ V → (∀ l, ‖ζ l‖ ≤ V) →
      (∀ b, ‖(n : ℂ) * (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ) b‖ ≤
          C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) ∧
      (∀ (y : ι → ZMod (n * (L * N))) (μ α : ι),
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ)
            ⟨y + Pi.single α 1, μ⟩ - (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ) ⟨y, μ⟩))‖ ≤
          C * R ^ (minimizerParamCount ι + rootParamCount ι) * V) ∧
      (∀ (y : ι → ZMod (n * (L * N))) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n → ∀ μ α : ι,
        ‖(n : ℂ) * ((n : ℂ) * ((weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ)
              ⟨y + (fun σ ↦ (r σ : ZMod (n * (L * N)))) + Pi.single α 1, μ⟩ -
            (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ)
              ⟨y + fun σ ↦ (r σ : ZMod (n * (L * N))), μ⟩) -
          (n : ℂ) * ((weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ) ⟨y + Pi.single α 1, μ⟩ -
            (weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ) ⟨y, μ⟩))‖ ≤
          C * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ *
            R ^ (minimizerParamCount ι + rootParamCount ι) * V) := by
  obtain ⟨CH, γH, hCH, hγH, hH⟩ := exists_norm_weakenedLineMinimizer_mulVec_le (ι := ι) hθ0 hθ1
  obtain ⟨CR, γR, hCR, hγR, hRt⟩ := exists_norm_weakenedSliceCovarianceRoot_mulVec_le (ι := ι) L hL
  obtain ⟨Cc, hCc, hc⟩ := exists_norm_sliceCoordinate_mulVec_le (ι := ι) L hL
  refine ⟨CH * (Cc * CR), min γH γR, by positivity, lt_min hγH hγR,
    fun n N M K M' K' k _ _ _ _ hn hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs' ζ V hV hζ ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  set u := weakenedSliceCovarianceRoot L M' K' k s' *ᵥ ζ
  have hu : ∀ l, ‖u l‖ ≤ CR * R ^ rootParamCount ι * V :=
    hRt k N M' K' hN' hM' R hR (hRγ'.trans (by gcongr; exact min_le_right _ _)) s' hs' ζ V hV hζ
  set v := (sliceCoordinate ι L N).map ((↑) : ℝ → ℂ) *ᵥ u
  have hv : ∀ l, ‖v l‖ ≤ Cc * (CR * R ^ rootParamCount ι * V) :=
    hc N u _ (by positivity) hu
  have hZ : weakenedFluctuation n L M K M' K' k s s' *ᵥ ζ =
      weakenedLineMinimizer n M K s *ᵥ v := by
    simp only [weakenedFluctuation, v, u, mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨h0, h1, h2⟩ := hH n (L * N) M K hn hN h9 hK R hR
    (hRγ.trans (by gcongr; exact min_le_left _ _)) s hs v _ (by positivity) hv
  have e : ∀ x : ℝ, CH * R ^ minimizerParamCount ι * (Cc * (CR * R ^ rootParamCount ι * V)) * x =
      CH * (Cc * CR) * x * R ^ (minimizerParamCount ι + rootParamCount ι) * V := fun x ↦ by
    rw [pow_add]; ring
  refine ⟨fun b ↦ ?_, fun y μ α ↦ ?_, fun y r hr μ α ↦ ?_⟩
  · rw [hZ]
    refine (h0 b).trans (le_of_eq ?_)
    have := e 1
    simp only [mul_one] at this
    exact this
  · rw [hZ]
    refine (h1 y μ α).trans (le_of_eq ?_)
    have := e 1
    simp only [mul_one] at this
    exact this
  · rw [hZ]
    refine (h2 y r hr μ α).trans (le_of_eq ?_)
    have := e (((∑ σ, |(r σ : ℝ)|) / n) ^ θ)
    rw [← this]
    ring

end Sup

/-! ### The diagonal family at level zero -/

section Diagonal

variable {N M K : ℕ} [NeZero N] [NeZero K]

variable (M K) in
/-- **The parameter cubes containing a link**: the cubes of half-side `M` containing both ends. -/
noncomputable def linkParams (b : LatticeLink (ι → ZMod N) ι) : Finset (ι → ZMod K) :=
  univ.filter fun c ↦ InParamCube M c b.site ∧ InParamCube M c (b.site + Pi.single b.dir 1)

/-- A link lies in at most `4^d` parameter cubes. -/
theorem card_linkParams_le (hN : M * K = N) (hM : 0 < M) (b : LatticeLink (ι → ZMod N) ι) :
    #(linkParams M K b) ≤ 4 ^ Fintype.card ι := by
  refine (card_le_card fun c hc ↦ ?_).trans (card_paramCubesMeeting_singleton_le hN hM b.site)
  rw [linkParams, mem_filter] at hc
  exact mem_paramCubesMeeting.2 ⟨b.site, mem_singleton_self _, hc.2.1⟩

variable (M K) in
/-- **The weakened diagonal family at level zero** (MBM1 (photon-weakened-level-zero)):
`H_0(s)(b, b') = δ_{b b'} ∏_{a ∋ b} s_a`, the product over the parameter cubes containing `b`. -/
noncomputable def weakenedDiagonal (s : (ι → ZMod K) → ℂ) :
    Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℂ :=
  Matrix.diagonal fun b ↦ ∏ a ∈ linkParams M K b, s a

omit [NeZero N] in
/-- At `s = 1` the diagonal family is the identity, `H_0 = 1`. -/
theorem weakenedDiagonal_one : weakenedDiagonal (N := N) (ι := ι) M K 1 = 1 := by
  simp [weakenedDiagonal, Matrix.diagonal_one]

/-- **The diagonal family on the polydisc**: its entries vanish off the diagonal and are at most
`R^{4^d}` on it, `‖s_a‖ ≤ R`, `R ≥ 1`. -/
theorem norm_weakenedDiagonal_apply_le (hN : M * K = N) (hM : 0 < M) {R : ℝ} (hR : 1 ≤ R)
    {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R) (b b' : LatticeLink (ι → ZMod N) ι) :
    ‖weakenedDiagonal M K s b b'‖ ≤ if b = b' then R ^ 4 ^ Fintype.card ι else 0 := by
  rw [weakenedDiagonal, Matrix.diagonal_apply]
  split_ifs with h
  · rw [norm_prod]
    calc ∏ a ∈ linkParams M K b, ‖s a‖ ≤ R ^ #(linkParams M K b) :=
          (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hs a).trans (le_of_eq (prod_const R))
      _ ≤ R ^ 4 ^ Fintype.card ι := pow_le_pow_right₀ hR (card_linkParams_le hN hM b)
  · rw [norm_zero]

end Diagonal

end LatticeGauge.Abelian
