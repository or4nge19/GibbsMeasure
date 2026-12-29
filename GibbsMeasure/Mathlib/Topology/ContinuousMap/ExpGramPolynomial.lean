/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.OrthogonalFeatureLimit
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.MatrixExpSkew
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.FirstOrderPerturbation

/-!
# Antisymmetric polynomial kernels in the exponential Gram features

Let `S : X → ℝ^J` be continuous and injective on a compact Hausdorff space `X`, and `β > 0`. The
low-degree exponential Gram features `q = (√(β^m/m!) S^α)_{|α| ≤ N₀}`
(`MeasureTheory.expGramFeature`) span, as kernels `⟨q x, D q y⟩` on `X × X`, a dense set of
continuous functions; and an antisymmetric continuous `F` (`F(x, y) = -F(y, x)`) is uniformly
approximated by `⟨q x, D q y⟩` with `D` real skew-symmetric
(`MeasureTheory.exists_skew_dotProduct_mulVec_expGramFeature_sub_lt`).

This is YM4/LP L839–845 (`YM4/LP/YM4_LP.tex`, upstream `58f1e2e`): "approximate `Y C_𝓑` uniformly
by real matrix-coordinate polynomials … take its antisymmetric part", together with L818–826:
the coefficient matrix of an antisymmetric polynomial kernel is real skew-adjoint. The polynomials
are those in the real coordinates `S` of `x` and of `y` (Stone–Weierstrass); every such polynomial
is a kernel `⟨q x, D q y⟩` (`MeasureTheory.exists_dotProduct_mulVec_expGramFeature_eq`, `β > 0`).

For such `D` the perturbed kernel `k_t = C - ⟨q, q⟩ + ⟨q, e^{tD} q⟩` of
`MeasureTheory.hasOrthogonalFeatureLimit_expGram`, `C = e^{β ⟨S x, S y⟩}`, satisfies
`log (k_t / C) / t → ⟨q, D q⟩ / C` uniformly as `t → 0`
(`MeasureTheory.tendstoUniformly_log_div_expGram_div`): LP L833–835,
"`φ_{Ξ_ε} = εY + O_K(ε²)` uniformly", in its first-order form, `Y = K / C`. Hence, for every
probability `ν` and every measurable reading `r : Ω → X × X` of the two arrays, `ν(φ_t ∘ r) ≤ 0`
for all small `t ≠ 0` forces `ν(Y ∘ r) = 0`
(`MeasureTheory.integral_div_expGram_eq_zero_of_integral_log_le_zero`, LP L835–837). This is the
interface to the pressure comparison of LP L803 (`ν(φ_Ξ) ≤ 0`,
`LatticeGauge.integral_transportedPair_le_zero`); the two together give LP's
(eq:lp-adjacent-antisymmetry) (`LatticeGauge.integral_transportedPair_eq_zero_of_antisymm`,
Model/LatticeGauge/AdjacentAntisymmetry).
-/

@[expose] public section

noncomputable section

open Filter Matrix

namespace MeasureTheory

variable {X : Type*} {J : Type} [Fintype J]

/-- **The polynomials in the coordinates of `x` and `y` are kernels in the features**: a finite
sum `∑ᵢ cᵢ S(x)^{αᵢ} S(y)^{α'ᵢ}` of products of monomials is `⟨q x, D q y⟩` for the features of
degree `≤ N₀` and a real matrix `D` (`β > 0`). -/
theorem exists_dotProduct_mulVec_expGramFeature_eq {β : ℝ} (hβ : 0 < β) (S : X → J → ℝ)
    {I : Type} [Fintype I] (m₁ m₂ : I → ℕ) (w₁ : ∀ i, Fin (m₁ i) → J) (w₂ : ∀ i, Fin (m₂ i) → J)
    (c : I → ℝ) :
    ∃ N₀ : ℕ, ∃ D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
        (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ, ∀ x y,
      expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y) =
        ∑ i, c i * (∏ k, S x (w₁ i k)) * ∏ k, S y (w₂ i k) := by
  classical
  set N₀ := Finset.univ.sup fun i ↦ max (m₁ i) (m₂ i) with hN₀
  have hsup : ∀ i, max (m₁ i) (m₂ i) ≤ N₀ := fun i ↦
    Finset.le_sup (f := fun i ↦ max (m₁ i) (m₂ i)) (Finset.mem_univ i)
  have h₁ : ∀ i, m₁ i < N₀ + 1 := fun i ↦ Nat.lt_succ_of_le ((le_max_left _ _).trans (hsup i))
  have h₂ : ∀ i, m₂ i < N₀ + 1 := fun i ↦ Nat.lt_succ_of_le ((le_max_right _ _).trans (hsup i))
  set e₁ : I → expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ) := fun i ↦ ⟨⟨m₁ i, h₁ i⟩, w₁ i⟩
  set e₂ : I → expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ) := fun i ↦ ⟨⟨m₂ i, h₂ i⟩, w₂ i⟩
  set wt : ℕ → ℝ := fun m ↦ √(β ^ m / m.factorial) with hwt
  have hwt0 : ∀ m, wt m ≠ 0 := fun m ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  set a : I → ℝ := fun i ↦ c i / (wt (m₁ i) * wt (m₂ i)) with ha
  refine ⟨N₀, ∑ i, Matrix.single (e₁ i) (e₂ i) (a i), fun x y ↦ ?_⟩
  have hq₁ : ∀ (z : X) i, expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) z (e₁ i) =
      wt (m₁ i) * ∏ k, S z (w₁ i k) := fun z i ↦ rfl
  have hq₂ : ∀ (z : X) i, expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) z (e₂ i) =
      wt (m₂ i) * ∏ k, S z (w₂ i k) := fun z i ↦ rfl
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
  calc q x ⬝ᵥ ((∑ i, Matrix.single (e₁ i) (e₂ i) (a i)) *ᵥ q y)
      = ∑ i, q x ⬝ᵥ (Matrix.single (e₁ i) (e₂ i) (a i) *ᵥ q y) := by
        rw [sum_mulVec, dotProduct_sum]
    _ = ∑ i, a i * (q x (e₁ i) * q y (e₂ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [single_mulVec_eq, dotProduct_smul, dotProduct_single, smul_eq_mul]
        ring
    _ = ∑ i, c i * (∏ k, S x (w₁ i k)) * ∏ k, S y (w₂ i k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hq₁, hq₂, ha, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (hwt0 _) (hwt0 _))]
        ring

omit [Fintype J] in
/-- The coordinate polynomials on `X × X`: every element of the algebra generated by the
coordinates `S(x)_j`, `S(y)_j` is a finite sum `∑ᵢ cᵢ S(x)^{αᵢ} S(y)^{α'ᵢ}`. -/
theorem exists_sum_monomial_of_mem_adjoin [TopologicalSpace X] {S : X → J → ℝ}
    (hSc : ∀ j, Continuous fun x ↦ S x j) {f : C(X × X, ℝ)}
    (hf : f ∈ Algebra.adjoin ℝ (Set.range (fun j ↦ (⟨fun p ↦ S p.1 j,
      (hSc j).comp continuous_fst⟩ : C(X × X, ℝ))) ∪ Set.range (fun j ↦ (⟨fun p ↦ S p.2 j,
        (hSc j).comp continuous_snd⟩ : C(X × X, ℝ))))) :
    ∃ (I : Type) (_ : Fintype I) (m₁ m₂ : I → ℕ) (w₁ : ∀ i, Fin (m₁ i) → J)
      (w₂ : ∀ i, Fin (m₂ i) → J) (c : I → ℝ), ∀ x y,
        f (x, y) = ∑ i, c i * (∏ k, S x (w₁ i k)) * ∏ k, S y (w₂ i k) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ j, fun _ k ↦ Fin.elim0 k,
        fun _ ↦ 1, fun x y ↦ by simp⟩
    · exact ⟨Unit, inferInstance, fun _ ↦ 0, fun _ ↦ 1, fun _ k ↦ Fin.elim0 k, fun _ _ ↦ j,
        fun _ ↦ 1, fun x y ↦ by simp⟩
  | algebraMap r =>
    exact ⟨Unit, inferInstance, fun _ ↦ 0, fun _ ↦ 0, fun _ k ↦ Fin.elim0 k,
      fun _ k ↦ Fin.elim0 k, fun _ ↦ r, fun x y ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨I, _, m₁, m₂, w₁, w₂, c, hc⟩ := hf
    obtain ⟨I', _, m₁', m₂', w₁', w₂', c', hc'⟩ := hg
    refine ⟨I ⊕ I', inferInstance, Sum.elim m₁ m₁', Sum.elim m₂ m₂',
      fun i ↦ match i with | .inl i => w₁ i | .inr i => w₁' i,
      fun i ↦ match i with | .inl i => w₂ i | .inr i => w₂' i, Sum.elim c c', fun x y ↦ ?_⟩
    rw [ContinuousMap.add_apply, hc, hc', Fintype.sum_sum_type]
    rfl
  | mul f g _ _ hf hg =>
    obtain ⟨I, _, m₁, m₂, w₁, w₂, c, hc⟩ := hf
    obtain ⟨I', _, m₁', m₂', w₁', w₂', c', hc'⟩ := hg
    refine ⟨I × I', inferInstance, fun i ↦ m₁ i.1 + m₁' i.2, fun i ↦ m₂ i.1 + m₂' i.2,
      fun i ↦ Fin.append (w₁ i.1) (w₁' i.2), fun i ↦ Fin.append (w₂ i.1) (w₂' i.2),
      fun i ↦ c i.1 * c' i.2, fun x y ↦ ?_⟩
    rw [ContinuousMap.mul_apply, hc, hc', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    ring

/-- **Antisymmetric continuous kernels are uniform limits of skew feature kernels** (YM4/LP
L839–845 and L818–826): for `X` compact Hausdorff, `S` continuous and injective, `β > 0`, a
continuous `F` on `X × X` with `F(x, y) = -F(y, x)` and `ε > 0`, there are `N₀` and a real
skew-symmetric `D` with `|⟨q x, D q y⟩ - F(x, y)| < ε` everywhere. -/
theorem exists_skew_dotProduct_mulVec_expGramFeature_sub_lt [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {S : X → J → ℝ} (hSc : ∀ j, Continuous fun x ↦ S x j)
    (hSi : Function.Injective S) {β : ℝ} (hβ : 0 < β) (F : C(X × X, ℝ))
    (hF : ∀ x y, F (x, y) = -F (y, x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
        (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ, Dᵀ = -D ∧ ∀ x y,
      |expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) x ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) y) - F (x, y)| < ε := by
  set A := Algebra.adjoin ℝ (Set.range (fun j ↦ (⟨fun p ↦ S p.1 j,
      (hSc j).comp continuous_fst⟩ : C(X × X, ℝ))) ∪ Set.range (fun j ↦ (⟨fun p ↦ S p.2 j,
        (hSc j).comp continuous_snd⟩ : C(X × X, ℝ)))) with hA
  -- the coordinates separate the points of `X × X`
  have hsep : A.SeparatesPoints := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hne
    by_cases hx : x = x'
    · subst hx
      have hy : S y ≠ S y' := fun h ↦ hne (by rw [hSi h])
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
      exact ⟨_, ⟨⟨fun p ↦ S p.2 j, (hSc j).comp continuous_snd⟩,
        Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩), rfl⟩, hj⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h ↦ hx (hSi h)
      exact ⟨_, ⟨⟨fun p ↦ S p.1 j, (hSc j).comp continuous_fst⟩,
        Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩), rfl⟩, hj⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hFc : F ∈ closure (A : Set C(X × X, ℝ)) := by
    have : F ∈ A.topologicalClosure := by rw [hdense]; exact Algebra.mem_top
    exact this
  obtain ⟨f, hfA, hfF⟩ := Metric.mem_closure_iff.1 hFc ε hε
  have hfF' : ∀ p, |f p - F p| < ε := fun p ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist p).trans_lt hfF
  obtain ⟨I, _, m₁, m₂, w₁, w₂, c, hc⟩ := exists_sum_monomial_of_mem_adjoin hSc hfA
  obtain ⟨N₀, D, hD⟩ := exists_dotProduct_mulVec_expGramFeature_eq hβ S m₁ m₂ w₁ w₂ c
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
  refine ⟨N₀, (1 / 2 : ℝ) • (D - Dᵀ), ?_, fun x y ↦ ?_⟩
  · rw [transpose_smul, transpose_sub, transpose_transpose, ← neg_sub, smul_neg]
  -- `⟨q x, Dᵀ q y⟩ = ⟨q y, D q x⟩`
  have hT : q x ⬝ᵥ (Dᵀ *ᵥ q y) = q y ⬝ᵥ (D *ᵥ q x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hval : q x ⬝ᵥ (((1 / 2 : ℝ) • (D - Dᵀ)) *ᵥ q y) = (f (x, y) - f (y, x)) / 2 := by
    rw [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, hT, hD, hD, ← hc, ← hc,
      smul_eq_mul]
    ring
  rw [hval]
  have h1 := hfF' (x, y)
  have h2 := hfF' (y, x)
  rw [abs_lt] at h1 h2 ⊢
  rw [hF y x] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The perturbation of the exponential Gram kernel is `t Y + o(t)` uniformly** (YM4/LP
L833–835): for `|S| ≤ 1`, `β ≥ 0` and a matrix `D` on the features of degree `≤ N₀`,
`log (k_t / C) / t → ⟨q, D q⟩ / C` uniformly on `X × X` as `t → 0`, where
`C = e^{β ⟨S x, S y⟩}` and `k_t = C - ⟨q, q⟩ + ⟨q, e^{tD} q⟩`. -/
theorem tendstoUniformly_log_div_expGram_div [DecidableEq J] {S : X → J → ℝ}
    (hS1 : ∀ x j, |S x j| ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ}
    (D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ) :
    TendstoUniformly (fun t (p : X × X) ↦ Real.log ((Real.exp (β * (S p.1 ⬝ᵥ S p.2)) -
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2 +
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          (NormedSpace.exp (t • D) *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2)) /
          Real.exp (β * (S p.1 ⬝ᵥ S p.2))) / t)
      (fun p ↦ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) p.2) /
        Real.exp (β * (S p.1 ⬝ᵥ S p.2))) (nhdsWithin 0 {0}ᶜ) := by
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
  set C : X × X → ℝ := fun p ↦ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) with hCdef
  set c₀ := Real.exp (-(β * Fintype.card J)) with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  have hC : ∀ p, c₀ ≤ C p := fun p ↦ by
    refine Real.exp_le_exp.2 ?_
    have h := abs_sum_mul_le_card (s := fun j x ↦ S x j) (fun j x ↦ hS1 x j) p.1 p.2
    have h' : -(Fintype.card J : ℝ) ≤ S p.1 ⬝ᵥ S p.2 := (abs_le.1 h).1
    nlinarith
  have hCpos : ∀ p, 0 < C p := fun p ↦ hc₀pos.trans_le (hC p)
  have hq : ∀ (x : X) i, |q x i| ≤ √(Real.exp β) := fun x i ↦ abs_expGramFeature_le hβ hS1 _ x i
  have hA := Matrix.tendstoUniformly_dotProduct_slope_exp_smul (a := fun p : X × X ↦ q p.1)
    (b := fun p : X × X ↦ q p.2) (fun p i ↦ hq p.1 i) (fun p i ↦ hq p.2 i) D
  set K : X × X → ℝ := fun p ↦ q p.1 ⬝ᵥ (D *ᵥ q p.2) with hK
  set B := √(Real.exp β) * √(Real.exp β) * ∑ i, ∑ j, |D i j| with hB
  have hKb : ∀ p, |K p| ≤ B := fun p ↦
    Matrix.abs_dotProduct_mulVec_le (fun i ↦ hq p.1 i) (fun j ↦ hq p.2 j) D
  set g : ℝ → X × X → ℝ := fun t p ↦
    (q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2) - q p.1 ⬝ᵥ q p.2) / C p with hg
  -- `g_t / t → K / C`
  have hgt : TendstoUniformly (fun t p ↦ g t p / t) (fun p ↦ K p / C p)
      (nhdsWithin 0 {0}ᶜ) := by
    rw [Metric.tendstoUniformly_iff] at hA ⊢
    intro ε hε
    filter_upwards [hA (ε * c₀) (by positivity)] with t ht p
    have e := ht p
    rw [Real.dist_eq] at e ⊢
    have hid : K p / C p - g t p / t = (K p - (q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2) -
        q p.1 ⬝ᵥ q p.2) / t) / C p := by
      simp only [hg]; ring
    rw [hid, abs_div, abs_of_pos (hCpos p), div_lt_iff₀ (hCpos p)]
    calc _ < ε * c₀ := e
      _ ≤ ε * C p := by gcongr; exact hC p
  have hhb : ∀ p, |K p / C p| ≤ B / c₀ := fun p ↦ by
    rw [abs_div, abs_of_pos (hCpos p)]
    exact div_le_div₀ ((abs_nonneg _).trans (hKb p)) (hKb p) hc₀pos (hC p)
  -- `g_t → 0`
  have hg0 : TendstoUniformly g (fun _ ↦ 0) (nhdsWithin 0 {0}ᶜ) := by
    rw [Metric.tendstoUniformly_iff] at hgt ⊢
    intro ε hε
    have hδ : 0 < ε / (|B / c₀| + 1) := by positivity
    have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, |t| < ε / (|B / c₀| + 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      filter_upwards [(Metric.tendsto_nhds.1 h0) _ hδ] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [hgt 1 one_pos, hsmall, self_mem_nhdsWithin] with t h1 h2 htne p
    have e := h1 p
    rw [Real.dist_eq] at e
    rw [Real.dist_eq, zero_sub, abs_neg]
    have htne' : t ≠ 0 := htne
    have hgt_le : |g t p / t| ≤ |B / c₀| + 1 := by
      have : |g t p / t| ≤ |K p / C p| + |K p / C p - g t p / t| := by
        calc |g t p / t| = |K p / C p - (K p / C p - g t p / t)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith [hhb p, le_abs_self (B / c₀)]
    have hgt' : g t p = t * (g t p / t) := by field_simp
    calc |g t p| = |t| * |g t p / t| := by
          conv_lhs => rw [hgt']
          rw [abs_mul]
      _ ≤ |t| * (|B / c₀| + 1) := by gcongr
      _ < ε / (|B / c₀| + 1) * (|B / c₀| + 1) := by gcongr
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have key := hg0.log_one_add_div hgt hhb
  have e : (fun t (p : X × X) ↦ Real.log ((Real.exp (β * (S p.1 ⬝ᵥ S p.2)) - q p.1 ⬝ᵥ q p.2 +
      q p.1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q p.2)) / Real.exp (β * (S p.1 ⬝ᵥ S p.2))) / t) =
      fun t p ↦ Real.log (1 + g t p) / t := by
    funext t p
    have hne : Real.exp (β * (S p.1 ⬝ᵥ S p.2)) ≠ 0 := (Real.exp_pos _).ne'
    congr 2
    simp only [hg, hCdef]
    field_simp
    ring
  rw [e]
  exact key

/-- **YM4/LP L835–837, the conclusion `ν(Y) = 0` from the pressure comparison**: for a probability
`ν`, a measurable reading `r` of the two arrays, `|S| ≤ 1`, `β ≥ 0` and a matrix `D` on the
features of degree `≤ N₀`, if `ν(log (k_t / C) ∘ r) ≤ 0` for all small `t ≠ 0`
(`k_t = C - ⟨q, q⟩ + ⟨q, e^{tD} q⟩`, `C = e^{β ⟨S x, S y⟩}`), then `ν((⟨q, D q⟩ / C) ∘ r) = 0`. -/
theorem integral_div_expGram_eq_zero_of_integral_log_le_zero [DecidableEq J] {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {S : X → J → ℝ}
    (hS1 : ∀ x j, |S x j| ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ}
    (D : Matrix (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ))
      (expGramIndex J (Fin.val : Fin (N₀ + 1) → ℕ)) ℝ) (r : Ω → X × X)
    (hφm : ∀ t : ℝ, Measurable fun ω ↦ Real.log ((Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)) -
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2 +
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          (NormedSpace.exp (t • D) *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2)) /
          Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2))))
    (hYm : Measurable fun ω ↦ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2) /
        Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)))
    (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ∫ ω, Real.log ((Real.exp (β * (S (r ω).1 ⬝ᵥ
        S (r ω).2)) - expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2 +
        expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          (NormedSpace.exp (t • D) *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2)) /
          Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2))) ∂ν ≤ 0) :
    ∫ ω, expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).1 ⬝ᵥ
          (D *ᵥ expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ) (r ω).2) /
        Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)) ∂ν = 0 := by
  set q := expGramFeature β S (Fin.val : Fin (N₀ + 1) → ℕ)
  have hconv := (tendstoUniformly_log_div_expGram_div hS1 hβ D).comp r
  -- the limit is bounded
  set c₀ := Real.exp (-(β * Fintype.card J))
  have hC : ∀ p : X × X, c₀ ≤ Real.exp (β * (S p.1 ⬝ᵥ S p.2)) := fun p ↦ by
    refine Real.exp_le_exp.2 ?_
    have h := abs_sum_mul_le_card (s := fun j x ↦ S x j) (fun j x ↦ hS1 x j) p.1 p.2
    have h' : -(Fintype.card J : ℝ) ≤ S p.1 ⬝ᵥ S p.2 := (abs_le.1 h).1
    nlinarith
  set B := √(Real.exp β) * √(Real.exp β) * ∑ i, ∑ j, |D i j|
  have hYb : ∀ p : X × X, |q p.1 ⬝ᵥ (D *ᵥ q p.2) / Real.exp (β * (S p.1 ⬝ᵥ S p.2))| ≤ B / c₀ :=
    fun p ↦ by
      have hK := Matrix.abs_dotProduct_mulVec_le (fun i ↦ abs_expGramFeature_le hβ hS1 _ p.1 i)
        (fun j ↦ abs_expGramFeature_le hβ hS1 _ p.2 j) D
      rw [abs_div, abs_of_pos (Real.exp_pos _)]
      exact div_le_div₀ ((abs_nonneg _).trans hK) hK (Real.exp_pos _) (hC p)
  have hYi : Integrable (fun ω ↦ q (r ω).1 ⬝ᵥ (D *ᵥ q (r ω).2) /
      Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2))) ν :=
    Integrable.of_bound hYm.aestronglyMeasurable (B / c₀)
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hYb (r ω)))
  -- the perturbations are eventually bounded, hence integrable
  have hφi : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, Integrable (fun ω ↦ Real.log ((Real.exp
      (β * (S (r ω).1 ⬝ᵥ S (r ω).2)) - q (r ω).1 ⬝ᵥ q (r ω).2 +
      q (r ω).1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q (r ω).2)) /
        Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)))) ν := by
    have hev := Metric.tendstoUniformly_iff.1 hconv 1 one_pos
    have h0 : Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [hev, (Metric.tendsto_nhds.1 h0) 1 one_pos, self_mem_nhdsWithin] with t ht
      ht1 htne
    have htne' : t ≠ 0 := htne
    rw [Real.dist_eq, sub_zero] at ht1
    refine Integrable.of_bound (hφm t).aestronglyMeasurable (|B / c₀| + 1)
      (ae_of_all _ fun ω ↦ ?_)
    have e := ht ω
    simp only [Function.comp_apply] at e
    rw [Real.dist_eq] at e
    rw [Real.norm_eq_abs]
    set φ := Real.log ((Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)) - q (r ω).1 ⬝ᵥ q (r ω).2 +
      q (r ω).1 ⬝ᵥ (NormedSpace.exp (t • D) *ᵥ q (r ω).2)) /
        Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2)))
    set Yv := q (r ω).1 ⬝ᵥ (D *ᵥ q (r ω).2) / Real.exp (β * (S (r ω).1 ⬝ᵥ S (r ω).2))
    have h1 : |φ / t| ≤ |B / c₀| + 1 := by
      have : |φ / t| ≤ |Yv| + |Yv - φ / t| := by
        calc |φ / t| = |Yv - (Yv - φ / t)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith [hYb (r ω), le_abs_self (B / c₀)]
    have hφt : φ = t * (φ / t) := by field_simp
    calc |φ| = |t| * |φ / t| := by
          conv_lhs => rw [hφt]
          rw [abs_mul]
      _ ≤ 1 * (|B / c₀| + 1) := by gcongr
      _ = |B / c₀| + 1 := one_mul _
  exact integral_eq_zero_of_integral_le_zero_of_tendstoUniformly hYi hφi hconv hle

end MeasureTheory
