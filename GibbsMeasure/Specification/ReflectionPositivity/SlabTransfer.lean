/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity.TraceHolder
public import GibbsMeasure.Mathlib.Analysis.Convex.SeparatelyConvex

/-!
# Reflected folds, the chessboard comparison through straightenings, and the pressure

A torus functional with a transfer-operator representation — a closing trace
`Z_𝕋[G₁ ⋯ G_r] = Tr(W 𝔖[G_r] ⋯ 𝔖[G₁])` of slab operators with a unitary closing factor `W` — is
compared with the functional of the straightened torus `𝕋⁰`, on which the reflected fold of each
slab content is a positive trace `Tr((𝔖[G]⋆ 𝔖[G])^k)`. This file collects the parts of that
argument which do not depend on the lattice: the telescoping of the reflected copies of a slab
operator, the iteration of the one-direction comparison over the directions of a frame, and the
pressure of a model whose partition functions are traces of powers.

## Main results

* `prod_ofFn_reflectedCopies` ([M] Proposition 8.3, the fold identity (8.2)): in a monoid, the
  `2k` reflected and translated copies `V_s Y V_s⁻¹`, `V_{s+1} Y⋆ V_s⁻¹` of one slab operator
  multiply in trace order to `V_k (Y⋆ Y)^k V_0⁻¹`.
* The Hölder inequality with a closing twist ([M] (8.3)) is the operator inequality
  `ContinuousLinearMap.norm_tsum_inner_unitary_mul_prod_ofFn_comp_pow_le`: with the closing trace
  (7.21) and the fold identity (8.2) it reads `|Z_𝕋[G₁ ⋯ G_{2k}]| ≤ ∏ⱼ Z_{𝕋⁰}[fold Gⱼ]^{1/(2k)}`.
* `pow_le_iteratedFold` ([M] Theorem 8.7, the three-direction iteration, in any number of steps):
  one-direction comparisons `|Z_a(𝔊)|^{m_a} ≤ ∏ⱼ |Z_{a+1}(R_a^j 𝔊)|` iterate to
  `|Z_0(𝔊)|^{m_0 ⋯ m_{s-1}} ≤ ∏_{j_0, …, j_{s-1}} |Z_s(R_{s-1}^{j_{s-1}} ⋯ R_0^{j_0} 𝔊)|`.
* `mul_log_trace_pow_le`, `mul_log_trace_pow_le_add` ([M] Proposition 8.9): for a positive
  operator `T` of trace class with `Tr T^s > 0`, `s ↦ log Tr T^s` is convex and
  `(log Tr T^s)/s` non-increasing; with `SeparatelyConvex` this gives the pressure
  ([M] Lemma 8.8, `tendsto_div_prod_add_atTop`).
* `pressureError` ([M] Theorem 8.10): a chain `Z₁ ≤ Z₂ ≤ Z₃ ≤ Z₄` between the cubic torus and the
  elongated coordinate torus of the same volume has `0 ≤ Δ ≤ f(n/2, n/2, n/2) - f_∞`, and every
  logarithmic ratio in the chain is at most `n³ Δ`.
* `log_trace_pow_div_le`, `le_of_forall_update_le`, `tendsto_iInf_of_forall_update_le`
  ([LP] Proposition 4.4, first part): with the pressure trace `Z = Tr (Y⋆ Y)^{n₁}` (75) in each
  side, the pressure `f = log Z / (n₁ n₂ n₃)` does not increase in any side, hence on the box
  `n ≥ a`, and converges to its infimum as all sides tend to infinity.

## Owed for the lattice instances

The closing trace (7.21), the slab rules (7.18)–(7.20) and the Hilbert–Schmidt property of the
slab operators are [M] Theorem 7.17, on the mirror Hilbert spaces `L²(𝒴_c, μ_c)` of §7.5; the
straightening geometry (closing vectors, cell representatives, box embeddings) is [M] Lemma 8.2,
Proposition 8.6 and the proof of Theorem 8.7. They are not formalized here.

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`, the
  current source): (64) Schatten's inequality, Proposition 4.2 (66) the fold identity and the
  Hölder inequality with a closing twist, Proposition 4.3 (69)–(72) the chessboard estimates
  through the straightenings (72), Proposition 4.4 (73)–(75) the partition chain, the pressure
  error and the pressure trace.
* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host (the earlier
  source): Lemma 8.1 = [LP] (64), Proposition 8.3 = [LP] Proposition 4.2, Theorem 8.7 =
  [LP] Proposition 4.3, Lemma 8.8 and Proposition 8.9 = [LP] Proposition 4.4 (monotonicity and
  convexity in the sides), Theorem 8.10 = [LP] Proposition 4.4 (chain and error).
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*,
  Proposition 3.2, Theorem 3.3, Proposition 3.4.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.GibbsMeasure

/-! ### The reflected copies of a slab operator -/

/-- **The fold identity** ([M] (8.2), [Q] Proposition 3.2): in a monoid, with `V' s * V s = 1`,
the product in trace order (later copies on the left) of the copies `V s Y V' s` (slab `2s`)
and `V (s+1) Y' V' s` (slab `2s+1`), `s < k`, is `V k (Y' Y)^k V' 0`. With `Y` the slab operator,
`Y'` its adjoint and `V` the translations, the closing translation `V_{g⁰}⁻¹ = V' k` then leaves
`Tr (Y⋆ Y)^k`. -/
theorem prod_ofFn_reflectedCopies {M : Type*} [Monoid M] (V V' : ℕ → M)
    (hV : ∀ s, V' s * V s = 1) (Y Y' : M) (k : ℕ) :
    (List.ofFn fun i : Fin k ↦ (V (k - 1 - i + 1) * Y' * V' (k - 1 - i)) *
      (V (k - 1 - i) * Y * V' (k - 1 - i))).prod * V 0 = V k * (Y' * Y) ^ k := by
  set f : ℕ → M := fun s ↦ (V (s + 1) * Y' * V' s) * (V s * Y * V' s) with hf
  change (List.ofFn fun i : Fin k ↦ f (k - 1 - i)).prod * V 0 = V k * (Y' * Y) ^ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, show (List.ofFn fun i : Fin k ↦
      f (k + 1 - 1 - (i.succ : ℕ))) = List.ofFn fun i : Fin k ↦ f (k - 1 - i) from
        List.ofFn_inj.2 (funext fun i ↦ by simp only [Fin.val_succ]; congr 1; omega), ih]
    simp only [hf, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, pow_succ']
    have h := hV k
    calc V (k + 1) * Y' * V' k * (V k * Y * V' k) * (V k * (Y' * Y) ^ k)
        = V (k + 1) * Y' * (V' k * V k) * Y * (V' k * V k) * (Y' * Y) ^ k := by
          simp only [mul_assoc]
      _ = V (k + 1) * (Y' * Y * (Y' * Y) ^ k) := by rw [h, mul_one, mul_one]; simp only [mul_assoc]

/-! ### The iteration over the directions of a frame -/

section Iteration

variable {C : Type*} (Z : ℕ → C → ℝ) (m : ℕ → ℕ) (R : (a : ℕ) → Fin (m a) → C → C)

/-- **The iterated folds**: `iteratedFold s a 𝔊` is the product, over all choices
`j_a, …, j_{a+s-1}` of layers, of `|Z_{a+s}|` at the array obtained by copying layer `j_a` in
direction `a`, then layer `j_{a+1}` in direction `a + 1`, and so on. -/
noncomputable def iteratedFold : ℕ → ℕ → C → ℝ
  | 0, a, G => |Z a G|
  | s + 1, a, G => ∏ j : Fin (m a), iteratedFold s (a + 1) (R a j G)

/-- The number of factors of an iterated fold: `m_a ⋯ m_{a+s-1}`. -/
def iteratedCard : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, a => m a * iteratedCard s (a + 1)

theorem iteratedFold_nonneg : ∀ s a G, 0 ≤ iteratedFold Z m R s a G
  | 0, _, _ => abs_nonneg _
  | s + 1, a, G => Finset.prod_nonneg fun j _ ↦ iteratedFold_nonneg s (a + 1) (R a j G)

/-- **The chessboard comparison through successive straightenings** ([M] Theorem 8.7, the
iteration; [Q] Theorem 3.3): if in each direction `a` the comparison
`|Z_a(𝔊)|^{m_a} ≤ ∏ⱼ |Z_{a+1}(R_a^j 𝔊)|` holds (the Hölder inequality with a closing twist,
applied to the layers of `𝔊` perpendicular to direction `a`, with `R_a^j` copying layer `j` by
reflections through the straightened torus), then
`|Z_a(𝔊)|^{m_a ⋯ m_{a+s-1}} ≤ iteratedFold s a 𝔊`. After the directions of a frame each final
array is the complete fold of one original cell content. -/
theorem pow_le_iteratedFold
    (hstep : ∀ a G, |Z a G| ^ m a ≤ ∏ j : Fin (m a), |Z (a + 1) (R a j G)|) :
    ∀ s a G, |Z a G| ^ iteratedCard m s a ≤ iteratedFold Z m R s a G
  | 0, a, G => by simp [iteratedCard, iteratedFold]
  | s + 1, a, G => by
    rw [iteratedCard, pow_mul, iteratedFold]
    calc (|Z a G| ^ m a) ^ iteratedCard m s (a + 1)
        ≤ (∏ j : Fin (m a), |Z (a + 1) (R a j G)|) ^ iteratedCard m s (a + 1) :=
          pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) (hstep a G) _
      _ = ∏ j : Fin (m a), |Z (a + 1) (R a j G)| ^ iteratedCard m s (a + 1) :=
          (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ j : Fin (m a), iteratedFold Z m R s (a + 1) (R a j G) :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (abs_nonneg _) _)
            fun j _ ↦ pow_le_iteratedFold hstep s (a + 1) _

end Iteration

/-! ### Traces of powers and the pressure -/

section Pressure

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}

/-- **The ratio bound for the logarithms of the traces of powers** ([M] Proposition 8.9): for a
positive `T` and `1 ≤ p ≤ q` with `0 < Tr T^p, Tr T^q < ∞`, `p log Tr T^q ≤ q log Tr T^p`. -/
theorem mul_log_trace_pow_le (hT : 0 ≤ T) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hfin : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ∞)
    (hpos : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0) :
    (p : ℝ) * Real.log (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal ≤
      q * Real.log (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ).toReal := by
  have h := ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le b hT (by omega) hpq
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top (hfin p hp)) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_pow] at h'
  have hq0 : 0 < (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal :=
    ENNReal.toReal_pos (hpos q (by omega)) (hfin q (by omega))
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hq0 _) h'

/-- **Convexity of the logarithms of the traces of powers** ([M] Proposition 8.9): for a positive
`T` and `1 ≤ p ≤ m ≤ q` with positive finite traces,
`(q - p) log Tr T^m ≤ (q - m) log Tr T^p + (m - p) log Tr T^q`. -/
theorem mul_log_trace_pow_le_add (hT : 0 ≤ T) {p m q : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    (hmq : m ≤ q) (hfin : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ∞)
    (hpos : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0) :
    ((q : ℝ) - p) * Real.log (∑' i, ‖⟪b i, (T ^ m) (b i)⟫_ℂ‖ₑ).toReal ≤
      ((q : ℝ) - m) * Real.log (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ).toReal +
        ((m : ℝ) - p) * Real.log (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal := by
  have h := ContinuousLinearMap.tsum_enorm_inner_pow_apply_pow_le_mul b hT hp hpm hmq
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (hfin p hp))
    (ENNReal.pow_ne_top (hfin q (by omega)))) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow] at h'
  have hpos' : ∀ k, 1 ≤ k → 0 < (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ).toReal := fun k hk ↦
    ENNReal.toReal_pos (hpos k hk) (hfin k hk)
  have hl := Real.log_le_log (pow_pos (hpos' m (by omega)) _) h'
  rw [Real.log_mul (pow_pos (hpos' p hp) _).ne' (pow_pos (hpos' q (by omega)) _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hl
  rw [Nat.cast_sub (by omega : p ≤ q), Nat.cast_sub hmq, Nat.cast_sub hpm] at hl
  exact hl

/-- **The pressure is non-increasing in a side** ([LP] Proposition 4.4, from the pressure trace
(75)): for a positive `T` with positive finite traces of powers,
`(log Tr T^q) / q ≤ (log Tr T^p) / p` for `1 ≤ p ≤ q` (Schatten norms decrease in the exponent). -/
theorem log_trace_pow_div_le (hT : 0 ≤ T) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hfin : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ ∞)
    (hpos : ∀ k, 1 ≤ k → (∑' i, ‖⟪b i, (T ^ k) (b i)⟫_ℂ‖ₑ) ≠ 0) :
    Real.log (∑' i, ‖⟪b i, (T ^ q) (b i)⟫_ℂ‖ₑ).toReal / q ≤
      Real.log (∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ).toReal / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (hp.trans hpq)
  rw [div_le_div_iff₀ hq0 hp0, mul_comm _ (p : ℝ), mul_comm _ (q : ℝ)]
  exact mul_log_trace_pow_le b hT hp hpq hfin hpos

end Pressure

/-! ### Side monotonicity and the infinite-volume pressure -/

section SideMonotone

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- **Monotonicity in each side gives monotonicity on the box**: if `f` does not increase when a
single side `μ` of `n ≥ a` is increased, then `f n' ≤ f n` for `a ≤ n ≤ n'`. -/
theorem le_of_forall_update_le {f : (ι → ℕ) → ℝ} {a : ι → ℕ}
    (h : ∀ n, a ≤ n → ∀ μ m, n μ ≤ m → f (Function.update n μ m) ≤ f n) :
    ∀ n n', a ≤ n → n ≤ n' → f n' ≤ f n := by
  have := Fintype.ofFinite ι
  suffices H : ∀ D : ℕ, ∀ n n', a ≤ n → n ≤ n' → ∑ μ, (n' μ - n μ) = D → f n' ≤ f n from
    fun n n' han hnn' ↦ H _ n n' han hnn' rfl
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro n n' han hnn' hD
    by_cases hEq : n = n'
    · rw [hEq]
    obtain ⟨μ, hμ⟩ : ∃ μ, n μ < n' μ := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      exact hEq (funext fun μ ↦ le_antisymm (hnn' μ) (hne μ))
    set n'' := Function.update n' μ (n μ) with hn''
    have hnn'' : n ≤ n'' := fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν; simp [hn'']
      · simp [hn'', Function.update_of_ne hν, hnn' ν]
    have hn''n' : n'' ≤ n' := fun ν ↦ by
      by_cases hν : ν = μ
      · subst hν; simp [hn'', hμ.le]
      · simp [hn'', Function.update_of_ne hν]
    have h1 : f n' ≤ f n'' := by
      have := h n'' (han.trans hnn'') μ (n' μ) (by simp [hn'', hμ.le])
      rwa [hn'', Function.update_idem, Function.update_eq_self] at this
    have hD' : ∑ ν, (n'' ν - n ν) < D := by
      rw [← hD]
      refine Finset.sum_lt_sum (fun ν _ ↦ Nat.sub_le_sub_right (hn''n' ν) _)
        ⟨μ, Finset.mem_univ _, ?_⟩
      simp only [hn'', Function.update_self, Nat.sub_self]
      omega
    exact h1.trans (ih _ hD' n n'' han hnn'' rfl)

/-- **The infinite-volume pressure** ([LP] Proposition 4.4): a function of the sides that does
not increase in any side on the box `n ≥ a` and is bounded below there converges, as all sides
tend to infinity, to its infimum over the box. -/
theorem tendsto_iInf_of_forall_update_le {f : (ι → ℕ) → ℝ} {a : ι → ℕ}
    (h : ∀ n, a ≤ n → ∀ μ m, n μ ≤ m → f (Function.update n μ m) ≤ f n) {B : ℝ}
    (hB : ∀ n, a ≤ n → B ≤ f n) :
    Tendsto f atTop (𝓝 (⨅ n : ι → ℕ, f (n ⊔ a))) := by
  have hanti : Antitone fun n : ι → ℕ ↦ f (n ⊔ a) := fun n n' hnn' ↦
    le_of_forall_update_le h _ _ le_sup_right (sup_le_sup_right hnn' a)
  have hbdd : BddBelow (Set.range fun n : ι → ℕ ↦ f (n ⊔ a)) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact hB _ le_sup_right⟩
  refine (tendsto_atTop_ciInf hanti hbdd).congr' ?_
  filter_upwards [eventually_ge_atTop a] with n hn
  rw [sup_eq_left.2 hn]

end SideMonotone

/-- **[M] Theorem 8.10, [Q] Proposition 3.4, the pressure error.** Let `f` be the pressure of the
coordinate tori, non-increasing in each side on the box `n ≥ a` and bounded below there by `fInf`.
For a chain `Z₁ ≤ Z₂ ≤ Z₃ ≤ Z₄` of positive partition functions with `log Z₁ = V f(n, n, n)` and
`log Z₄ = V f(n/2, 2n, n)` (the cubic and the elongated coordinate torus, both of volume `V`),
the error `Δ = f(n/2, 2n, n) - f(n, n, n)` satisfies `0 ≤ Δ ≤ f(n/2, n/2, n/2) - fInf`, and every
logarithmic ratio in the chain is at most `V Δ`. The chain itself is the Hölder inequality with a
closing twist applied to constant contents along the straightenings
`C(n) → D'(n/2, n, n) → D(n/2, n, n) → C(n/2, 2n, n)`. -/
theorem pressureError {f : (Fin 3 → ℕ) → ℝ} {a : Fin 3 → ℕ}
    (hf : ∀ n n', a ≤ n → n ≤ n' → f n' ≤ f n) {fInf : ℝ} (hinf : ∀ n, a ≤ n → fInf ≤ f n)
    {n : ℕ} (hn : a ≤ ![n / 2, n / 2, n / 2]) {V : ℝ} (hV : 0 < V) {Z₁ Z₂ Z₃ Z₄ : ℝ}
    (hZ₁ : 0 < Z₁) (h₁₂ : Z₁ ≤ Z₂) (h₂₃ : Z₂ ≤ Z₃) (h₃₄ : Z₃ ≤ Z₄)
    (hlog₁ : Real.log Z₁ = V * f ![n, n, n]) (hlog₄ : Real.log Z₄ = V * f ![n / 2, 2 * n, n]) :
    0 ≤ f ![n / 2, 2 * n, n] - f ![n, n, n] ∧
      f ![n / 2, 2 * n, n] - f ![n, n, n] ≤ f ![n / 2, n / 2, n / 2] - fInf ∧
      ∀ X ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ), ∀ Y ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ),
        |Real.log X - Real.log Y| ≤ V * (f ![n / 2, 2 * n, n] - f ![n, n, n]) := by
  have hle : ∀ x, x ∈ ({Z₁, Z₂, Z₃, Z₄} : Set ℝ) →
      Real.log Z₁ ≤ Real.log x ∧ Real.log x ≤ Real.log Z₄ := by
    have hZ₂ := hZ₁.trans_le h₁₂
    have hZ₃ := hZ₂.trans_le h₂₃
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨le_rfl, Real.log_le_log hZ₁ (h₁₂.trans (h₂₃.trans h₃₄))⟩
    · exact ⟨Real.log_le_log hZ₁ h₁₂, Real.log_le_log hZ₂ (h₂₃.trans h₃₄)⟩
    · exact ⟨Real.log_le_log hZ₁ (h₁₂.trans h₂₃), Real.log_le_log hZ₃ h₃₄⟩
    · exact ⟨Real.log_le_log hZ₁ (h₁₂.trans (h₂₃.trans h₃₄)), le_rfl⟩
  have h14 : V * (f ![n / 2, 2 * n, n] - f ![n, n, n]) = Real.log Z₄ - Real.log Z₁ := by
    rw [hlog₁, hlog₄]; ring
  have hΔ : 0 ≤ f ![n / 2, 2 * n, n] - f ![n, n, n] := by
    have := (hle Z₄ (by simp)).1
    nlinarith
  refine ⟨hΔ, ?_, fun X hX Y hY ↦ ?_⟩
  · have h1 : f ![n / 2, 2 * n, n] ≤ f ![n / 2, n / 2, n / 2] := hf _ _ hn (fun i ↦ by
      fin_cases i <;> simp <;> omega)
    have h2 : fInf ≤ f ![n, n, n] := hinf _ (hn.trans fun i ↦ by fin_cases i <;> simp <;> omega)
    linarith
  · rw [h14, abs_le]
    obtain ⟨hX1, hX4⟩ := hle X hX
    obtain ⟨hY1, hY4⟩ := hle Y hY
    constructor <;> linarith

end MeasureTheory.GibbsMeasure
