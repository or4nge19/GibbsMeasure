/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Bounds on iterated derivatives: affine substitutions, compact sets, power weights

* `iteratedFDeriv_comp_add_continuousLinearMap`: if `F` is `Cᵏ` on an open set containing
  `a + L x`, then `Dᵏ(y ↦ F(a + L y))(x) = Dᵏ F(a + L x) ∘ (L, …, L)`;
  `norm_iteratedFDeriv_comp_add_continuousLinearMap_le`: its norm is at most
  `‖Dᵏ F(a + L x)‖ ‖L‖ᵏ`. This bounds partial derivatives (`L` an inclusion) and derivatives in
  rescaled variables by the full derivative.
* `IsCompact.exists_bound_iteratedFDeriv`: the derivatives of order `≤ N` of a function `C^N` on
  an open set `W` are bounded on every compact subset of `W`.
* `norm_iteratedFDeriv_add_le`, `norm_iteratedFDeriv_sub_le`, `norm_iteratedFDeriv_neg`: the
  triangle inequality for iterated derivatives at a point.
* `norm_iteratedFDeriv_mul_le_of_le_zpow`: Leibniz with power weights. If
  `‖Dⁱ f(x)‖ ≤ C_f t^(α - i)` and `‖Dⁱ g(x)‖ ≤ C_g t^(β - i)` for `i ≤ N`, then
  `‖Dⁿ(f g)(x)‖ ≤ 2ⁿ C_f C_g t^(α + β - n)`: orders of singularity add under products.

Searched (pin `d13f23b7`): `ContinuousLinearMap.iteratedFDeriv_comp_right` (global `ContDiff`
only), `iteratedFDeriv_comp_add_left`, `norm_iteratedFDerivWithin_mul_le` (unweighted).
-/

@[expose] public section

open Set Nat

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {D : Type*} [NormedAddCommGroup D]
  [NormedSpace 𝕜 D] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Affine substitution**: if `F` is `Cᵏ` on an open set `W ∋ a + L x`, then
`Dᵏ(y ↦ F(a + L y))(x) = Dᵏ F(a + L x) ∘ (L, …, L)`. -/
theorem iteratedFDeriv_comp_add_continuousLinearMap {F : E → G} {W : Set E} (hW : IsOpen W)
    {N : WithTop ℕ∞} (hF : ContDiffOn 𝕜 N F W) (a : E) (L : D →L[𝕜] E) {x : D}
    (hx : a + L x ∈ W) {k : ℕ} (hk : k ≤ N) :
    iteratedFDeriv 𝕜 k (fun y ↦ F (a + L y)) x =
      (iteratedFDeriv 𝕜 k F (a + L x)).compContinuousLinearMap fun _ ↦ L := by
  set F' : E → G := fun y ↦ F (a + y)
  set W' : Set E := (fun y ↦ a + y) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (continuous_const.add continuous_id)
  have hF' : ContDiffOn 𝕜 N F' W' :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hy ↦ hy
  have hpre : IsOpen (L ⁻¹' W') := hW'.preimage L.continuous
  have hxL : L x ∈ W' := hx
  change iteratedFDeriv 𝕜 k (F' ∘ L) x = _
  rw [← iteratedFDerivWithin_of_isOpen k hpre hxL,
    L.iteratedFDerivWithin_comp_right hF' hW'.uniqueDiffOn hpre.uniqueDiffOn hxL hk,
    iteratedFDerivWithin_of_isOpen k hW' hxL, iteratedFDeriv_comp_add_left]

/-- **Affine substitution, norm bound**: `‖Dᵏ(y ↦ F(a + L y))(x)‖ ≤ ‖Dᵏ F(a + L x)‖ ‖L‖ᵏ`. -/
theorem norm_iteratedFDeriv_comp_add_continuousLinearMap_le {F : E → G} {W : Set E}
    (hW : IsOpen W) {N : WithTop ℕ∞} (hF : ContDiffOn 𝕜 N F W) (a : E) (L : D →L[𝕜] E) {x : D}
    (hx : a + L x ∈ W) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv 𝕜 k (fun y ↦ F (a + L y)) x‖ ≤ ‖iteratedFDeriv 𝕜 k F (a + L x)‖ * ‖L‖ ^ k := by
  rw [iteratedFDeriv_comp_add_continuousLinearMap hW hF a L hx hk]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Derivatives are bounded on compact sets**: if `F` is `C^N` on the open set `W`, there is
`C` with `‖Dⁱ F(y)‖ ≤ C` for `i ≤ N` and `y` in a compact `K ⊆ W`. -/
theorem IsCompact.exists_bound_iteratedFDeriv {F : E → G} {W K : Set E} (hW : IsOpen W) {N : ℕ}
    (hF : ContDiffOn 𝕜 N F W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C, ∀ i ≤ N, ∀ y ∈ K, ‖iteratedFDeriv 𝕜 i F y‖ ≤ C := by
  have h : ∀ i, ∃ C : ℝ, i ≤ N → ∀ y ∈ K, ‖iteratedFDeriv 𝕜 i F y‖ ≤ C := by
    intro i
    by_cases hi : i ≤ N
    · have hc := (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi)
        hW.uniqueDiffOn).mono hKW
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
      exact ⟨C, fun _ y hy ↦ by rw [← iteratedFDerivWithin_of_isOpen i hW (hKW hy)]; exact hC y hy⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (N + 1), |C i|, fun i hi y hy ↦ (hC i hi y hy).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

/-- `‖Dⁿ(f + g)(x)‖ ≤ ‖Dⁿ f(x)‖ + ‖Dⁿ g(x)‖` for `f`, `g` that are `Cⁿ` at `x`. -/
theorem norm_iteratedFDeriv_add_le {f g : E → G} {x : E} {n : ℕ} (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ f y + g y) x‖ ≤
      ‖iteratedFDeriv 𝕜 n f x‖ + ‖iteratedFDeriv 𝕜 n g x‖ := by
  change ‖iteratedFDeriv 𝕜 n (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply hf hg]
  exact norm_add_le _ _

/-- `‖Dⁿ(f - g)(x)‖ ≤ ‖Dⁿ f(x)‖ + ‖Dⁿ g(x)‖` for `f`, `g` that are `Cⁿ` at `x`. -/
theorem norm_iteratedFDeriv_sub_le {f g : E → G} {x : E} {n : ℕ} (hf : ContDiffAt 𝕜 n f x)
    (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ f y - g y) x‖ ≤
      ‖iteratedFDeriv 𝕜 n f x‖ + ‖iteratedFDeriv 𝕜 n g x‖ := by
  change ‖iteratedFDeriv 𝕜 n (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hf hg]
  exact norm_sub_le _ _

theorem norm_iteratedFDeriv_neg {f : E → G} {x : E} {n : ℕ} :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ -f y) x‖ = ‖iteratedFDeriv 𝕜 n f x‖ := by
  change ‖iteratedFDeriv 𝕜 n (-f) x‖ = _
  rw [iteratedFDeriv_neg_apply, norm_neg]

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Leibniz with power weights**: if `‖Dⁱ f(x)‖ ≤ C_f t^(α - i)` and `‖Dⁱ g(x)‖ ≤ C_g t^(β - i)`
for `i ≤ n`, `t > 0`, then `‖Dⁿ(f g)(x)‖ ≤ 2ⁿ C_f C_g t^(α + β - n)`. -/
theorem norm_iteratedFDeriv_mul_le_of_le_zpow {f g : E → A} {W : Set E} (hW : IsOpen W)
    {N : WithTop ℕ∞} (hf : ContDiffOn 𝕜 N f W) (hg : ContDiffOn 𝕜 N g W) {x : E} (hx : x ∈ W)
    {n : ℕ} (hn : n ≤ N) {t Cf Cg : ℝ} (ht : 0 < t) {α β : ℤ}
    (hf' : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ Cf * t ^ (α - i))
    (hg' : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i g x‖ ≤ Cg * t ^ (β - i)) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ f y * g y) x‖ ≤ 2 ^ n * (Cf * Cg) * t ^ (α + β - n) := by
  rw [← iteratedFDerivWithin_of_isOpen n hW hx]
  refine (norm_iteratedFDerivWithin_mul_le hf hg hW.uniqueDiffOn hx hn).trans ?_
  have hw : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDerivWithin 𝕜 i f W x‖ * ‖iteratedFDerivWithin 𝕜 (n - i) g W x‖ ≤
        n.choose i * (Cf * Cg * t ^ (α + β - n)) := by
    intro i hi
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [iteratedFDerivWithin_of_isOpen i hW hx, iteratedFDerivWithin_of_isOpen (n - i) hW hx,
      mul_assoc]
    have hz : t ^ (α - i) * t ^ (β - ((n - i : ℕ) : ℤ)) = t ^ (α + β - n) := by
      rw [← zpow_add₀ ht.ne', Nat.cast_sub hi']
      ring_nf
    have h1 := hf' i hi'
    have h2 := hg' (n - i) (Nat.sub_le n i)
    have hCf : 0 ≤ Cf * t ^ (α - i) := (norm_nonneg _).trans h1
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖iteratedFDeriv 𝕜 i f x‖ * ‖iteratedFDeriv 𝕜 (n - i) g x‖
        ≤ (Cf * t ^ (α - i)) * (Cg * t ^ (β - ((n - i : ℕ) : ℤ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) hCf
      _ = Cf * Cg * t ^ (α + β - n) := by rw [← hz]; ring
  refine (Finset.sum_le_sum hw).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring
