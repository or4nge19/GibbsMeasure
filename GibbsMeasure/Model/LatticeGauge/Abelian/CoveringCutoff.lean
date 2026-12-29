/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.QuadraticCutoff
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition

/-!
# Cutoffs and Taylor remainders of bond fields on the covering lattice

Discrete calculus for the global representatives of [RN1, prop:rg-small-polymer-representatives],
on the covering lattice `ℤ^ι` of the fine torus `(ℤ/m)^ι` at scale `n` (`n` sites per unit, a
field carrying `n⁻¹` times the physical field, as in `IsLocallyRegular`).

* `IsCoverRegular`: the three norms of `IsLocallyRegular` (supremum, first differences, Hölder
  differences over the sup distance) for bond fields `F x μ` of `ℤ^ι`, on a set of sites; additive
  and monotone.
* Chains (`norm_sub_le_chain`, `norm_sub_le_unit_chain`, `norm_sub_le_chain'`,
  `norm_sub_le_sup_chain`): in a coordinate-convex set (`IsCoordConvex`, e.g. the boxes
  `coverBox ρ`), a displacement `s` is a chain of `∑_σ ⌈|s_σ| / p⌉` coordinate steps of length at
  most `p`, and of `k` simultaneous steps of sup length at most `p` when `|s_σ| ≤ k p`.
* The chart around a site `c` (`coverSite`, `coverLift`, `coverPush`, `torusOffset_add_of_mem`):
  lifting preserves local regularity (`IsLocallyRegular.isCoverRegular_coverLift`); a field
  supported in a box which does not reach the seam pushes to a torus field with the same global
  bounds (`IsCoverRegular.isLocallyRegular_coverPush`, `norm_coverPush_sub_le`).
* The cutoff multiplier `χ(x, μ) = ∏_σ f((x_σ + δ_{σμ}/2) / R)` with the quadratic cutoff `f`
  (`cutoffMul`, `cutoffField`): `|χ| ≤ 1`, Lipschitz bound `2 |s|₁ / R`, bound `4 |s|₁ / R²` on the
  change of its first differences, support in the box of radius `2R + 1`, and `χ = 1` on the bonds
  with both ends in the box of radius `R`.
* **The cutoff estimate** ([RN1, eq:rg-cutoff-estimate]): `isCoverRegular_cutoffField`, with the
  bounds `B₀`, `B₁ + 2 B₀ / r`, `B_α + 4 d B₁ / r + 4 d B₀ / r²` for `R = n r`, `d = #ι`;
  `cutoffField_sup_diff` for the first two.
* **Taylor remainders** (`coverSlope`, `coverRem`, `IsCoverRegular.isCoverRegular_coverRem`):
  `rem[b] = b - b(0) - Lin[b]` with the Hölder chain bound of its first differences.
* **The real quadratic gauge** ([RN1, eq:rg-real-quadratic-gauge]): `quadraticGauge`,
  `quadraticGauge_add_single_sub`, and the local identity `local_taylor_gauge`
  ([RN1, eq:rg-local-taylor-gauge]); the linear fields `linField` and their bounds.
* **Mean-zero fields on the torus** (`norm_le_of_sum_eq_zero`): a function of mean zero whose
  coordinate steps of length at most `p` change it by at most `B` is bounded by
  `d (m / (3p) + 1) B`, from the average `∑_k |k| ≤ m² / 3` on `ℤ/m` (`sum_abs_valMinAbs_le`).

The Hölder seminorm here is that of `IsLocallyRegular` and of [RN1]: displacements of sup length at
most one unit, measured in the sup distance.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2 (eq:connection-domains) and the proof of Proposition 5.1
  (`prop:rg-small-polymer-representatives`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Regularity on the covering lattice -/

section Regular

/-- **Local regularity on the covering lattice** `ℤ^ι` at scale `n`, on a set `S` of sites, with
Hölder exponent `θ` and bounds `t₁, t₂, t₃`: the conditions of `IsLocallyRegular` (the Hölder
seminorm over the displacements of sup norm `‖r‖ ≤ n`) for a bond field `F x μ` (the value on the
bond `x → x + e_μ`) of `ℤ^ι`, on the bonds with both endpoints in `S` (the convention of
`IsLocallyRegular`, [RN1, RNM1.tex:352]). -/
def IsCoverRegular (n : ℕ) (S : Set (ι → ℤ)) (θ t₁ t₂ t₃ : ℝ) (F : (ι → ℤ) → ι → ℂ) : Prop :=
  (∀ x ∈ S, ∀ μ, x + Pi.single μ 1 ∈ S → (n : ℝ) * ‖F x μ‖ ≤ t₁) ∧
  (∀ x ∈ S, ∀ α, x + Pi.single α 1 ∈ S → ∀ μ, x + Pi.single μ 1 ∈ S →
    x + Pi.single α 1 + Pi.single μ 1 ∈ S →
    (n : ℝ) * ‖(n : ℂ) * (F (x + Pi.single α 1) μ - F x μ)‖ ≤ t₂) ∧
  (∀ (x r : ι → ℤ) (α μ : ι), ‖r‖ ≤ n → x ∈ S → x + Pi.single α 1 ∈ S →
    x + r ∈ S → x + r + Pi.single α 1 ∈ S → x + Pi.single μ 1 ∈ S →
    x + Pi.single α 1 + Pi.single μ 1 ∈ S → x + r + Pi.single μ 1 ∈ S →
    x + r + Pi.single α 1 + Pi.single μ 1 ∈ S →
    (n : ℝ) * ‖(n : ℂ) * (F (x + r + Pi.single α 1) μ - F (x + r) μ) -
      (n : ℂ) * (F (x + Pi.single α 1) μ - F x μ)‖ ≤ t₃ * (‖r‖ / n) ^ θ)

variable {n : ℕ} {S S' : Set (ι → ℤ)} {θ t₁ t₂ t₃ t₁' t₂' t₃' : ℝ} {F F' : (ι → ℤ) → ι → ℂ}

theorem IsCoverRegular.mono (h : IsCoverRegular n S θ t₁ t₂ t₃ F) (hS : S' ⊆ S)
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') (h₃ : t₃ ≤ t₃') : IsCoverRegular n S' θ t₁' t₂' t₃' F := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx μ hxμ ↦ (h1 x (hS hx) μ (hS hxμ)).trans h₁,
    fun x hx α hxα μ hxμ hxαμ ↦ (h2 x (hS hx) α (hS hxα) μ (hS hxμ) (hS hxαμ)).trans h₂,
    fun x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ ↦
      (h3 x r α μ hr (hS hx) (hS hxα) (hS hxr) (hS hxrα) (hS hxμ) (hS hxαμ) (hS hxrμ)
        (hS hxrαμ)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg (div_nonneg (norm_nonneg _)
    (Nat.cast_nonneg _)) _)

theorem IsCoverRegular.add (h : IsCoverRegular n S θ t₁ t₂ t₃ F)
    (h' : IsCoverRegular n S θ t₁' t₂' t₃' F') :
    IsCoverRegular n S θ (t₁ + t₁') (t₂ + t₂') (t₃ + t₃') (F + F') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine ⟨fun x hx μ hxμ ↦ ?_, fun x hx α hxα μ hxμ hxαμ ↦ ?_,
    fun x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ ↦ ?_⟩
  · calc (n : ℝ) * ‖(F + F') x μ‖ ≤ n * ‖F x μ‖ + n * ‖F' x μ‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hn
      _ ≤ t₁ + t₁' := add_le_add (h1 x hx μ hxμ) (h1' x hx μ hxμ)
  · have e : (n : ℂ) * ((F + F') (x + Pi.single α 1) μ - (F + F') x μ) =
        (n : ℂ) * (F (x + Pi.single α 1) μ - F x μ) +
          (n : ℂ) * (F' (x + Pi.single α 1) μ - F' x μ) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn).trans ?_
    rw [mul_add]
    exact add_le_add (h2 x hx α hxα μ hxμ hxαμ) (h2' x hx α hxα μ hxμ hxαμ)
  · have e : (n : ℂ) * ((F + F') (x + r + Pi.single α 1) μ - (F + F') (x + r) μ) -
        (n : ℂ) * ((F + F') (x + Pi.single α 1) μ - (F + F') x μ) =
        ((n : ℂ) * (F (x + r + Pi.single α 1) μ - F (x + r) μ) -
          (n : ℂ) * (F (x + Pi.single α 1) μ - F x μ)) +
        ((n : ℂ) * (F' (x + r + Pi.single α 1) μ - F' (x + r) μ) -
          (n : ℂ) * (F' (x + Pi.single α 1) μ - F' x μ)) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn).trans ?_
    rw [mul_add, add_mul]
    exact add_le_add (h3 x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ)
      (h3' x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ)

end Regular

/-! ### Chains of steps in coordinate-convex sets -/

section Chain

/-- A set of sites of `ℤ^ι` is **coordinate-convex** if it contains every site lying,
coordinate by coordinate, between two of its sites (a product of intervals). -/
def IsCoordConvex (K : Set (ι → ℤ)) : Prop :=
  ∀ x ∈ K, ∀ z ∈ K, ∀ w : ι → ℤ, (∀ σ, w σ ∈ Set.uIcc (x σ) (z σ)) → w ∈ K

/-- The box `|x_σ| ≤ ρ` of the covering lattice. -/
def coverBox (ρ : ℝ) : Set (ι → ℤ) := {x | ∀ σ, |(x σ : ℝ)| ≤ ρ}

omit [Fintype ι] [LinearOrder ι] in
theorem isCoordConvex_univ : IsCoordConvex (Set.univ : Set (ι → ℤ)) :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

omit [Fintype ι] [LinearOrder ι] in
theorem isCoordConvex_coverBox (ρ : ℝ) : IsCoordConvex (coverBox (ι := ι) ρ) := by
  intro x hx z hz w hw σ
  have h := hw σ
  rw [Set.mem_uIcc] at h
  have hx' := abs_le.1 (hx σ)
  have hz' := abs_le.1 (hz σ)
  rw [abs_le]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (x σ : ℝ) ≤ w σ := by exact_mod_cast h1
    have h2' : (w σ : ℝ) ≤ z σ := by exact_mod_cast h2
    constructor <;> linarith
  · have h1' : (z σ : ℝ) ≤ w σ := by exact_mod_cast h1
    have h2' : (w σ : ℝ) ≤ x σ := by exact_mod_cast h2
    constructor <;> linarith

omit [Fintype ι] [LinearOrder ι] in
theorem mem_coverBox_zero {ρ : ℝ} (hρ : 0 ≤ ρ) : (0 : ι → ℤ) ∈ coverBox ρ := fun σ ↦ by simpa

omit [Fintype ι] in
/-- The sites of `K` whose translate by `e_α` also lies in `K`. -/
theorem IsCoordConvex.inter_add_single {K : Set (ι → ℤ)} (hK : IsCoordConvex K) (α : ι) :
    IsCoordConvex {y | y ∈ K ∧ y + Pi.single α 1 ∈ K} := by
  intro x hx z hz w hw
  refine ⟨hK x hx.1 z hz.1 w hw, hK _ hx.2 _ hz.2 _ fun σ ↦ ?_⟩
  have h := hw σ
  simp only [Pi.add_apply]
  rw [Set.mem_uIcc] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

omit [Fintype ι] in
theorem single_mem_uIcc (x : ι → ℤ) (σ τ : ι) {a b : ℤ} (h : a ∈ Set.uIcc 0 b) :
    (x + Pi.single σ a : ι → ℤ) τ ∈ Set.uIcc (x τ) ((x + Pi.single σ b : ι → ℤ) τ) := by
  by_cases hτ : τ = σ
  · subst hτ
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [Set.mem_uIcc] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · simp [hτ]

variable {E : Type*} [SeminormedAddCommGroup E]

omit [Fintype ι] in
/-- **A chain along a coordinate line**: if every forward step of length at most `p` in the
direction `σ` inside `K` changes `g` by at most `B`, then a forward displacement `k` inside `K`
changes it by at most `⌈k / p⌉ B`. -/
theorem norm_sub_le_line_chain {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B) (σ : ι)
    (hstep : ∀ y ∈ K, ∀ j : ℕ, 0 < j → j ≤ p → y + Pi.single σ (j : ℤ) ∈ K →
      ‖g (y + Pi.single σ (j : ℤ)) - g y‖ ≤ B) :
    ∀ (k : ℕ) (x : ι → ℤ), x ∈ K → x + Pi.single σ (k : ℤ) ∈ K →
      ‖g (x + Pi.single σ (k : ℤ)) - g x‖ ≤ ((k + p - 1) / p : ℕ) * B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hxk
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      simp only [Nat.cast_zero, Pi.single_zero, add_zero, sub_self, norm_zero]
      positivity
    by_cases hkp : k ≤ p
    · have hdiv : (k + p - 1) / p = 1 := by
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, Nat.cast_one, one_mul]
      exact hstep x hx k hk0 hkp hxk
    · push Not at hkp
      set x' := x + Pi.single σ ((k - p : ℕ) : ℤ) with hx'
      have hx'K : x' ∈ K := hK x hx _ hxk x' fun τ ↦
        single_mem_uIcc x σ τ (by rw [Set.mem_uIcc]; left; constructor <;> omega)
      have hsum : x' + Pi.single σ (p : ℤ) = x + Pi.single σ (k : ℤ) := by
        rw [hx', add_assoc, ← Pi.single_add]
        congr 2
        push_cast [Nat.cast_sub hkp.le]
        ring
      have h1 := hstep x' hx'K p hp le_rfl (hsum ▸ hxk)
      have h2 := ih (k - p) (by omega) x hx hx'K
      rw [hsum] at h1
      have hdiv : (k + p - 1) / p = (k - p + p - 1) / p + 1 := by
        rw [← Nat.add_div_right _ hp]
        congr 1
        omega
      calc ‖g (x + Pi.single σ (k : ℤ)) - g x‖
          ≤ ‖g (x + Pi.single σ (k : ℤ)) - g x'‖ + ‖g x' - g x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + ((k - p + p - 1) / p : ℕ) * B := add_le_add h1 h2
        _ = ((k + p - 1) / p : ℕ) * B := by rw [hdiv]; push_cast; ring

omit [Fintype ι] in
/-- The chain along a coordinate line in both directions. -/
theorem norm_sub_le_line_chain_int {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B) (σ : ι)
    (hstep : ∀ y ∈ K, ∀ j : ℕ, 0 < j → j ≤ p → y + Pi.single σ (j : ℤ) ∈ K →
      ‖g (y + Pi.single σ (j : ℤ)) - g y‖ ≤ B)
    (k : ℤ) (x : ι → ℤ) (hx : x ∈ K) (hxk : x + Pi.single σ k ∈ K) :
    ‖g (x + Pi.single σ k) - g x‖ ≤ ((k.natAbs + p - 1) / p : ℕ) * B := by
  rcases le_or_gt 0 k with hk | hk
  · have hk' : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk
    have := norm_sub_le_line_chain hK hp hB σ hstep k.natAbs x hx (by rwa [hk'])
    rwa [hk'] at this
  · set x' := x + Pi.single σ k with hx'
    have hk' : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    have hback : x' + Pi.single σ ((k.natAbs : ℕ) : ℤ) = x := by
      rw [hx', hk', add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]
    have := norm_sub_le_line_chain hK hp hB σ hstep k.natAbs x' hxk (by rwa [hback])
    rw [hback, norm_sub_rev] at this
    exact this

/-- **A chain of coordinate steps**: if every forward coordinate step of length at most `p`
inside the coordinate-convex set `K` changes `g` by at most `B`, then for sites `x, x + s` of
`K`, `‖g(x + s) - g(x)‖ ≤ ∑_σ ⌈|s_σ| / p⌉ B`. -/
theorem norm_sub_le_chain {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ σ, ∀ y ∈ K, ∀ j : ℕ, 0 < j → j ≤ p → y + Pi.single σ (j : ℤ) ∈ K →
      ‖g (y + Pi.single σ (j : ℤ)) - g y‖ ≤ B)
    {x s : ι → ℤ} (hx : x ∈ K) (hxs : x + s ∈ K) :
    ‖g (x + s) - g x‖ ≤ (∑ σ, (((s σ).natAbs + p - 1) / p : ℕ) : ℝ) * B := by
  have hmem (T : Finset ι) : x + (fun σ ↦ if σ ∈ T then s σ else 0) ∈ K :=
    hK x hx _ hxs _ fun σ ↦ by
      by_cases hσ : σ ∈ T
      · simp only [Pi.add_apply, hσ, ite_true]; exact Set.right_mem_uIcc
      · simp only [Pi.add_apply, hσ, ite_false, add_zero]; exact Set.left_mem_uIcc
  have key : ∀ T : Finset ι, ‖g (x + fun σ ↦ if σ ∈ T then s σ else 0) - g x‖ ≤
      (∑ σ ∈ T, (((s σ).natAbs + p - 1) / p : ℕ) : ℝ) * B := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : (fun σ : ι ↦ if σ ∈ (∅ : Finset ι) then s σ else 0) = 0 := by
        funext σ; simp
      rw [h0, add_zero, sub_self, norm_zero, sum_empty, zero_mul]
    | insert τ T hτ ih =>
      rw [restrict_insert_eq s hτ, sum_insert hτ, add_mul, ← add_assoc]
      have h1 := norm_sub_le_line_chain_int hK hp hB τ (hstep τ) (s τ) _ (hmem T)
        (by rw [add_assoc, ← restrict_insert_eq s hτ]; exact hmem _)
      calc ‖g (x + (fun σ ↦ if σ ∈ T then s σ else 0) + Pi.single τ (s τ)) - g x‖
          ≤ ‖g (x + (fun σ ↦ if σ ∈ T then s σ else 0) + Pi.single τ (s τ)) -
              g (x + fun σ ↦ if σ ∈ T then s σ else 0)‖ +
            ‖g (x + fun σ ↦ if σ ∈ T then s σ else 0) - g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h1 ih
  have h := key univ
  simp only [mem_univ, ite_true] at h
  exact h

/-- **Unit steps**: `‖g(x + s) - g(x)‖ ≤ (∑_σ |s_σ|) B` when unit coordinate steps inside `K`
change `g` by at most `B`. -/
theorem norm_sub_le_unit_chain {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ σ, ∀ y ∈ K, y + Pi.single σ 1 ∈ K → ‖g (y + Pi.single σ 1) - g y‖ ≤ B)
    {x s : ι → ℤ} (hx : x ∈ K) (hxs : x + s ∈ K) :
    ‖g (x + s) - g x‖ ≤ (∑ σ, |(s σ : ℝ)|) * B := by
  have h := norm_sub_le_chain hK one_pos hB (fun σ y hy j hj0 hj1 hyj ↦ by
    have hj : j = 1 := by omega
    subst hj
    exact hstep σ y hy hyj) hx hxs
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Nat.div_one, Nat.cast_natAbs, Int.cast_abs]

theorem natCeil_div_le {a p : ℕ} (hp : 0 < p) : (((a + p - 1) / p : ℕ) : ℝ) ≤ a / p + 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (((a + p - 1) / p : ℕ) : ℝ) ≤ ((a + p - 1 : ℕ) : ℝ) / p := Nat.cast_div_le
  have h2 : ((a + p - 1 : ℕ) : ℝ) ≤ a + p := by
    have : a + p - 1 ≤ a + p := Nat.sub_le _ _
    exact_mod_cast this
  calc (((a + p - 1) / p : ℕ) : ℝ) ≤ (a + p) / p :=
        h1.trans (div_le_div_of_nonneg_right h2 hpR.le)
    _ = a / p + 1 := by field_simp

/-- **Steps of length `p`**: `‖g(x + s) - g(x)‖ ≤ ∑_σ (|s_σ| / p + 1) B`. -/
theorem norm_sub_le_chain' {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {p : ℕ} (hp : 0 < p) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ σ, ∀ y ∈ K, ∀ j : ℕ, 0 < j → j ≤ p → y + Pi.single σ (j : ℤ) ∈ K →
      ‖g (y + Pi.single σ (j : ℤ)) - g y‖ ≤ B)
    {x s : ι → ℤ} (hx : x ∈ K) (hxs : x + s ∈ K) :
    ‖g (x + s) - g x‖ ≤ (∑ σ, (|(s σ : ℝ)| / p + 1)) * B := by
  refine (norm_sub_le_chain hK hp hB hstep hx hxs).trans (mul_le_mul_of_nonneg_right ?_ hB)
  refine sum_le_sum fun σ _ ↦ ?_
  have := natCeil_div_le (a := (s σ).natAbs) hp
  rwa [Nat.cast_natAbs, Int.cast_abs] at this

omit [Fintype ι] [LinearOrder ι] in
/-- **A chain of simultaneous steps**: if every displacement `c` with `|c_σ| ≤ p` for all `σ`
between two sites of the coordinate-convex set `K` changes `g` by at most `B`, then for sites
`x, x + s` of `K` with `|s_σ| ≤ k p` for all `σ`, `‖g(x + s) - g(x)‖ ≤ k B`. -/
theorem norm_sub_le_sup_chain {K : Set (ι → ℤ)} (hK : IsCoordConvex K) {g : (ι → ℤ) → E}
    {p : ℕ} {B : ℝ}
    (hstep : ∀ y ∈ K, ∀ c : ι → ℤ, (∀ σ, |c σ| ≤ p) → y + c ∈ K → ‖g (y + c) - g y‖ ≤ B) :
    ∀ (k : ℕ) {x s : ι → ℤ}, (∀ σ, |s σ| ≤ k * p) → x ∈ K → x + s ∈ K →
      ‖g (x + s) - g x‖ ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro x s hs _ _
    have h0 : s = 0 := funext fun σ ↦ by
      have := hs σ
      simp only [CharP.cast_eq_zero, zero_mul] at this
      exact abs_nonpos_iff.1 this
    subst h0
    simp
  | succ k ih =>
    intro x s hs hx hxs
    set c : ι → ℤ := fun σ ↦ max (-(p : ℤ)) (min p (s σ)) with hc
    have hP : (0 : ℤ) ≤ k * p := by positivity
    have hs' (σ : ι) : -((k : ℤ) * p + p) ≤ s σ ∧ s σ ≤ (k : ℤ) * p + p := by
      have := hs σ
      push_cast at this
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
    have hmid : x + (s - c) ∈ K := hK x hx _ hxs _ fun σ ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, hc]
      rw [Set.mem_uIcc]
      omega
    have h1 := ih (x := x) (s := s - c) (fun σ ↦ by
      have := hs' σ
      simp only [Pi.sub_apply, hc]
      rw [abs_le]
      constructor <;> omega) hx hmid
    have e : x + (s - c) + c = x + s := by abel
    have h2 := hstep _ hmid c (fun σ ↦ by
      simp only [hc]
      rw [abs_le]
      constructor <;> omega) (by rw [e]; exact hxs)
    rw [e] at h2
    calc ‖g (x + s) - g x‖ ≤ ‖g (x + s) - g (x + (s - c))‖ + ‖g (x + (s - c)) - g x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B + k * B := add_le_add h2 h1
      _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring

end Chain

/-! ### The covering chart around a site of the torus -/

section Chart

variable {m : ℕ}

/-- **The covering chart** `x ↦ c + x` from `ℤ^ι` to the torus `(ℤ/m)^ι` around `c`. -/
def coverSite (c : ι → ZMod m) (x : ι → ℤ) : ι → ZMod m := c + fun σ ↦ (x σ : ZMod m)

/-- **The lift** of a torus bond field to the covering lattice around `c`. -/
def coverLift (c : ι → ZMod m) (B : LatticeLink (ι → ZMod m) ι → ℂ) : (ι → ℤ) → ι → ℂ :=
  fun x μ ↦ B ⟨coverSite c x, μ⟩

/-- **The push** of a bond field of the covering lattice to the torus, read through the offsets
`torusOffset c` around `c`. -/
def coverPush (c : ι → ZMod m) (F : (ι → ℤ) → ι → ℂ) : LatticeLink (ι → ZMod m) ι → ℂ :=
  fun l ↦ F (torusOffset c l.site) l.dir

omit [Fintype ι] [LinearOrder ι] in
theorem coverSite_add (c : ι → ZMod m) (x s : ι → ℤ) :
    coverSite c (x + s) = coverSite c x + fun σ ↦ (s σ : ZMod m) := by
  funext σ
  simp only [coverSite, Pi.add_apply, Int.cast_add]
  ring

omit [Fintype ι] in
theorem intCast_single (α : ι) :
    (fun σ ↦ ((Pi.single α (1 : ℤ) : ι → ℤ) σ : ZMod m)) = Pi.single α 1 := by
  funext σ
  by_cases h : σ = α
  · subst h; simp
  · simp [h]

omit [Fintype ι] in
theorem coverSite_add_single (c : ι → ZMod m) (x : ι → ℤ) (α : ι) :
    coverSite c (x + Pi.single α 1) = coverSite c x + Pi.single α 1 := by
  rw [coverSite_add, intCast_single]

omit [Fintype ι] [LinearOrder ι] in
theorem coverSite_zero (c : ι → ZMod m) : coverSite c 0 = c := by
  funext σ
  simp [coverSite]

omit [Fintype ι] [LinearOrder ι] in
theorem coverSite_torusOffset (c y : ι → ZMod m) : coverSite c (torusOffset c y) = y := by
  funext σ
  simp only [coverSite, torusOffset, Pi.add_apply, ZMod.coe_valMinAbs]
  ring

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart is inverted by the offsets** on the sites with `-m < 2 x_σ ≤ m`. -/
theorem torusOffset_coverSite [NeZero m] (c : ι → ZMod m) {x : ι → ℤ}
    (hx : ∀ σ, -(m : ℤ) < x σ * 2 ∧ x σ * 2 ≤ m) : torusOffset c (coverSite c x) = x := by
  funext σ
  simp only [torusOffset, coverSite, Pi.add_apply, add_sub_cancel_left]
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, hx σ⟩

omit [Fintype ι] [LinearOrder ι] in
theorem torusOffset_coverSite_of_mem [NeZero m] (c : ι → ZMod m) {ρ : ℝ} (hρ : 2 * ρ < m)
    {x : ι → ℤ} (hx : x ∈ coverBox ρ) : torusOffset c (coverSite c x) = x := by
  refine torusOffset_coverSite c fun σ ↦ ?_
  have h := abs_le.1 (hx σ)
  constructor
  · have : (-(m : ℝ)) < (x σ : ℝ) * 2 := by linarith
    exact_mod_cast this
  · have : (x σ : ℝ) * 2 ≤ m := by linarith
    exact_mod_cast this

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart is additive near the centre**: if the offset of `y` lies in the box of radius
`ρ` and `|s_σ| ≤ k` with `2 (ρ + k) < m`, the offset of `y + s` is that of `y` plus `s`. -/
theorem torusOffset_add_of_mem [NeZero m] (c : ι → ZMod m) {ρ k : ℝ} (hm : 2 * (ρ + k) < m)
    {y : ι → ZMod m} (hy : torusOffset c y ∈ coverBox ρ) {s : ι → ℤ}
    (hs : ∀ σ, |(s σ : ℝ)| ≤ k) :
    torusOffset c (y + fun σ ↦ (s σ : ZMod m)) = torusOffset c y + s := by
  have e : y + (fun σ ↦ (s σ : ZMod m)) = coverSite c (torusOffset c y + s) := by
    rw [coverSite_add, coverSite_torusOffset]
  rw [e]
  refine torusOffset_coverSite_of_mem c hm fun σ ↦ ?_
  simp only [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hy σ) (hs σ))

omit [Fintype ι] [LinearOrder ι] in
/-- **Offsets of a cluster of sites**: if one site `y + s₀` of a cluster `y + s` (`s ∈ D`) has
its offset in the box of radius `ρ`, and the displacements differ by at most `k` with
`2 (ρ + k) < m`, the offsets of the cluster are `x₀ + s` for one `x₀`. -/
theorem exists_torusOffset_eq_add [NeZero m] (c : ι → ZMod m) {ρ k : ℝ} (hm : 2 * (ρ + k) < m)
    (y : ι → ZMod m) {D : Set (ι → ℤ)}
    (hD : ∀ s ∈ D, ∀ s' ∈ D, ∀ σ, |((s σ - s' σ : ℤ) : ℝ)| ≤ k)
    {s₀ : ι → ℤ} (hs₀ : s₀ ∈ D)
    (h₀ : torusOffset c (y + fun σ ↦ (s₀ σ : ZMod m)) ∈ coverBox ρ) :
    ∃ x₀ : ι → ℤ, ∀ s ∈ D, torusOffset c (y + fun σ ↦ (s σ : ZMod m)) = x₀ + s := by
  refine ⟨torusOffset c (y + fun σ ↦ (s₀ σ : ZMod m)) - s₀, fun s hs ↦ ?_⟩
  have e : (y + fun σ ↦ (s σ : ZMod m)) =
      (y + fun σ ↦ (s₀ σ : ZMod m)) + fun σ ↦ ((s - s₀) σ : ZMod m) := by
    funext σ
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  rw [e, torusOffset_add_of_mem c hm h₀ fun σ ↦ by simpa using hD s hs s₀ hs₀ σ]
  abel

variable {n : ℕ} {S : Set (ι → ZMod m)} {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ}

/-- **Lifting regularity**: a torus field regular on `S` lifts to a field of the covering lattice
regular on the preimage of `S` under the chart. -/
theorem IsLocallyRegular.isCoverRegular_coverLift (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (c : ι → ZMod m) : IsCoverRegular n {x | coverSite c x ∈ S} θ t₁ t₂ t₃ (coverLift c B) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx μ hxμ ↦ ?_, fun x hx α hxα μ hxμ hxαμ ↦ ?_,
    fun x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, coverSite_add_single] at hxμ
    exact h1 _ hx μ hxμ
  · simp only [Set.mem_ofPred_eq, coverSite_add_single] at hxα hxμ hxαμ
    simp only [coverLift, coverSite_add_single]
    exact h2 _ hx α hxα μ hxμ hxαμ
  · simp only [Set.mem_ofPred_eq, coverSite_add_single] at hxα hxrα hxμ hxαμ hxrμ hxrαμ
    simp only [Set.mem_ofPred_eq, coverSite_add] at hxr hxrα hxrμ hxrαμ
    simp only [coverLift, coverSite_add_single]
    simp only [coverSite_add]
    exact h3 _ r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ

variable {F : (ι → ℤ) → ι → ℂ}

omit [Fintype ι] [LinearOrder ι] in
theorem coverPush_apply (c : ι → ZMod m) (y : ι → ZMod m) (μ : ι) :
    coverPush c F ⟨y, μ⟩ = F (torusOffset c y) μ := rfl

omit [Fintype ι] in
/-- **The differences of a push**: a field of the covering lattice supported in the box of radius
`ρ`, with `2 (ρ + 1) < m` and fine differences bounded by `t₂` everywhere, pushes to a torus field
with fine differences bounded by `t₂`. -/
theorem norm_coverPush_sub_le [NeZero m] {ρ : ℝ} (hsupp : ∀ x μ, F x μ ≠ 0 → x ∈ coverBox ρ)
    (hm : 2 * (ρ + 1) < m)
    (h2 : ∀ x α μ, (n : ℝ) * ‖(n : ℂ) * (F (x + Pi.single α 1) μ - F x μ)‖ ≤ t₂) (ht₂ : 0 ≤ t₂)
    (c y : ι → ZMod m) (α μ : ι) :
    (n : ℝ) * ‖(n : ℂ) * (coverPush c F ⟨y + Pi.single α 1, μ⟩ - coverPush c F ⟨y, μ⟩)‖ ≤
      t₂ := by
  set D : Set (ι → ℤ) := {0, Pi.single α 1}
  have hD : ∀ s ∈ D, ∀ s' ∈ D, ∀ σ, |((s σ - s' σ : ℤ) : ℝ)| ≤ 1 := by
    intro s hs s' hs' σ
    have hb (t : ι → ℤ) (ht : t ∈ D) : 0 ≤ (t σ : ℝ) ∧ (t σ : ℝ) ≤ 1 := by
      rcases ht with h | h <;> rw [h]
      · simp
      · by_cases hσ : σ = α
        · subst hσ; simp
        · simp [hσ]
    have h1 := hb s hs
    have h2 := hb s' hs'
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have e0 : (y + fun σ ↦ (((0 : ι → ℤ) σ : ℤ) : ZMod m)) = y := by funext σ; simp
  have e1 : (y + fun σ ↦ ((Pi.single α (1 : ℤ) : ι → ℤ) σ : ZMod m)) = y + Pi.single α 1 := by
    rw [intCast_single]
  simp only [coverPush_apply]
  by_cases hz : F (torusOffset c y) μ = 0 ∧ F (torusOffset c (y + Pi.single α 1)) μ = 0
  · rw [hz.1, hz.2, sub_self, mul_zero, norm_zero, mul_zero]
    exact ht₂
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ℤ, ∀ s ∈ D,
        torusOffset c (y + fun σ ↦ (s σ : ZMod m)) = x₀ + s := by
      rw [not_and_or] at hz
      rcases hz with hz | hz
      · exact exists_torusOffset_eq_add c hm y hD (Set.mem_insert _ _)
          (by rw [e0]; exact hsupp _ _ hz)
      · exact exists_torusOffset_eq_add c hm y hD (Set.mem_insert_of_mem _ rfl)
          (by rw [e1]; exact hsupp _ _ hz)
    have hy0 := hx₀ 0 (Set.mem_insert _ _)
    have hy1 := hx₀ _ (Set.mem_insert_of_mem _ rfl)
    rw [e0, add_zero] at hy0
    rw [e1] at hy1
    rw [hy0, hy1]
    exact h2 x₀ α μ

/-- **Pushing regularity**: a field of the covering lattice regular on all of `ℤ^ι` and supported
in the box of radius `ρ`, with `2 (ρ + 2 (n + 1)) < m`, pushes to a torus field regular on the
whole torus with the same bounds. -/
theorem IsCoverRegular.isLocallyRegular_coverPush [NeZero m]
    (h : IsCoverRegular n Set.univ θ t₁ t₂ t₃ F) {ρ : ℝ}
    (hsupp : ∀ x μ, F x μ ≠ 0 → x ∈ coverBox ρ) (hm : 2 * (ρ + 2 * (n + 1)) < m)
    (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (c : ι → ZMod m) :
    IsLocallyRegular n Set.univ θ t₁ t₂ t₃ (coverPush c F) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨fun y _ μ _ ↦ h1 _ trivial μ trivial, fun y _ α _ μ _ _ ↦ ?_,
    fun y r α μ hr _ _ _ _ _ _ _ _ ↦ ?_⟩
  · exact norm_coverPush_sub_le hsupp (by linarith)
      (fun x α μ ↦ h2 x trivial α trivial μ trivial trivial) ht₂ c y α μ
  · -- the cluster `{0, e_α, r, r + e_α}`
    set D : Set (ι → ℤ) := {0, Pi.single α 1, r, r + Pi.single α 1}
    have hrσ (σ : ι) : |(r σ : ℝ)| ≤ n := by
      have := norm_le_pi_norm r σ
      rw [Int.norm_eq_abs] at this
      exact this.trans hr
    have hD : ∀ s ∈ D, ∀ s' ∈ D, ∀ σ, |((s σ - s' σ : ℤ) : ℝ)| ≤ 2 * (n + 1) := by
      intro s hs s' hs' σ
      have hs1 : |((Pi.single α (1 : ℤ) : ι → ℤ) σ : ℝ)| ≤ 1 := by
        by_cases hσ : σ = α
        · subst hσ; simp
        · simp [hσ]
      have hb (t : ι → ℤ) (ht : t ∈ D) : |(t σ : ℝ)| ≤ n + 1 := by
        rcases ht with h | h | h | h <;> rw [h]
        · simp only [Pi.zero_apply, Int.cast_zero, abs_zero]; linarith
        · linarith
        · linarith [hrσ σ]
        · simp only [Pi.add_apply, Int.cast_add]
          exact (abs_add_le _ _).trans (add_le_add (hrσ σ) hs1)
      push_cast
      calc |(s σ : ℝ) - s' σ| ≤ |(s σ : ℝ)| + |(s' σ : ℝ)| := abs_sub _ _
        _ ≤ (n + 1) + (n + 1) := add_le_add (hb s hs) (hb s' hs')
        _ = 2 * (n + 1) := by ring
    have e0 : (y + fun σ ↦ (((0 : ι → ℤ) σ : ℤ) : ZMod m)) = y := by funext σ; simp
    have e1 : (y + fun σ ↦ ((Pi.single α (1 : ℤ) : ι → ℤ) σ : ZMod m)) =
        y + Pi.single α 1 := by
      rw [intCast_single]
    have e3 : (y + fun σ ↦ ((r + Pi.single α (1 : ℤ) : ι → ℤ) σ : ZMod m)) =
        (y + fun σ ↦ (r σ : ZMod m)) + Pi.single α 1 := by
      rw [← intCast_single (m := m) α]
      funext σ
      simp only [Pi.add_apply, Int.cast_add]
      ring
    simp only [coverPush_apply]
    by_cases hz : F (torusOffset c y) μ = 0 ∧ F (torusOffset c (y + Pi.single α 1)) μ = 0 ∧
        F (torusOffset c (y + fun σ ↦ (r σ : ZMod m))) μ = 0 ∧
        F (torusOffset c ((y + fun σ ↦ (r σ : ZMod m)) + Pi.single α 1)) μ = 0
    · rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
      simp only [sub_self, mul_zero, norm_zero]
      exact mul_nonneg ht₃ (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hn) _)
    · have m0 : (0 : ι → ℤ) ∈ D := Set.mem_insert _ _
      have m1 : Pi.single α 1 ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have m2 : r ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have m3 : r + Pi.single α 1 ∈ D :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ℤ, ∀ s ∈ D,
          torusOffset c (y + fun σ ↦ (s σ : ZMod m)) = x₀ + s := by
        simp only [not_and_or] at hz
        rcases hz with hz | hz | hz | hz
        · exact exists_torusOffset_eq_add c hm y hD m0 (by rw [e0]; exact hsupp _ _ hz)
        · exact exists_torusOffset_eq_add c hm y hD m1 (by rw [e1]; exact hsupp _ _ hz)
        · exact exists_torusOffset_eq_add c hm y hD m2 (hsupp _ _ hz)
        · exact exists_torusOffset_eq_add c hm y hD m3 (by rw [e3]; exact hsupp _ _ hz)
      have hy0 := hx₀ 0 m0
      have hy1 := hx₀ _ m1
      have hy2 := hx₀ r m2
      have hy3 := hx₀ _ m3
      rw [e0, add_zero] at hy0
      rw [e1] at hy1
      rw [e3] at hy3
      rw [hy0, hy1, hy2, hy3, ← add_assoc]
      exact h3 x₀ r α μ hr trivial trivial trivial trivial trivial trivial trivial trivial

end Chart

/-! ### The cutoff multiplier -/

section Cutoff

open Real

/-- The argument `(x_σ + δ_{σμ}/2) / R` of the cutoff on the bond `x → x + e_μ`: the coordinate
`σ` of its midpoint in units of `R`. -/
noncomputable def cutoffArg (R : ℝ) (x : ι → ℤ) (μ σ : ι) : ℝ :=
  ((x σ : ℝ) + if σ = μ then 1 / 2 else 0) / R

/-- **The cutoff multiplier** of the bond `x → x + e_μ` at radius `R` (in lattice units) around
the origin: `∏_σ f((x_σ + δ_{σμ}/2) / R)` with the quadratic cutoff `f`
(`Real.quadraticCutoff`), the product cutoff at the midpoint of the bond. -/
noncomputable def cutoffMul (R : ℝ) (x : ι → ℤ) (μ : ι) : ℝ :=
  ∏ σ, quadraticCutoff (cutoffArg R x μ σ)

/-- **The cut-off field** `cut_R b`: the bond field `b` times the cutoff multiplier. -/
noncomputable def cutoffField (R : ℝ) (b : (ι → ℤ) → ι → ℂ) : (ι → ℤ) → ι → ℂ :=
  fun x μ ↦ (cutoffMul R x μ : ℂ) * b x μ

variable {R : ℝ}

theorem cutoffMul_nonneg (R : ℝ) (x : ι → ℤ) (μ : ι) : 0 ≤ cutoffMul R x μ :=
  prod_nonneg fun _ _ ↦ quadraticCutoff_nonneg _

theorem cutoffMul_le_one (R : ℝ) (x : ι → ℤ) (μ : ι) : cutoffMul R x μ ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ quadraticCutoff_nonneg _) fun _ _ ↦ quadraticCutoff_le_one _

theorem abs_cutoffMul_le_one (R : ℝ) (x : ι → ℤ) (μ : ι) : |cutoffMul R x μ| ≤ 1 := by
  rw [abs_of_nonneg (cutoffMul_nonneg R x μ)]
  exact cutoffMul_le_one R x μ

omit [Fintype ι] in
theorem cutoffArg_add (R : ℝ) (x s : ι → ℤ) (μ σ : ι) :
    cutoffArg R (x + s) μ σ = cutoffArg R x μ σ + s σ / R := by
  simp only [cutoffArg, Pi.add_apply, Int.cast_add]
  ring

/-- **The multiplier is Lipschitz**: `|χ(x + s) - χ(x)| ≤ 2 ∑_σ |s_σ| / R`. -/
theorem abs_cutoffMul_add_sub_le (hR : 0 < R) (x s : ι → ℤ) (μ : ι) :
    |cutoffMul R (x + s) μ - cutoffMul R x μ| ≤ 2 * (∑ σ, |(s σ : ℝ)|) / R := by
  refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ quadraticCutoff_nonneg _)
    (fun _ _ ↦ quadraticCutoff_le_one _) (fun _ _ ↦ quadraticCutoff_nonneg _)
    (fun _ _ ↦ quadraticCutoff_le_one _)).trans ?_
  rw [mul_sum, sum_div]
  refine sum_le_sum fun σ _ ↦ ?_
  refine (abs_quadraticCutoff_sub_le _ _).trans (le_of_eq ?_)
  rw [cutoffArg_add, add_sub_cancel_left, abs_div, abs_of_pos hR]
  ring

omit [Fintype ι] in
theorem cutoffArg_add_single (R : ℝ) (x : ι → ℤ) (μ α σ : ι) :
    cutoffArg R (x + Pi.single α 1) μ σ = cutoffArg R x μ σ + if σ = α then 1 / R else 0 := by
  rw [cutoffArg_add]
  by_cases h : σ = α
  · subst h; simp
  · simp [h]

/-- **The difference of the multiplier along `e_α`**: only the factor `α` changes,
`χ(x + e_α) - χ(x) = (f(u_α + 1/R) - f(u_α)) ∏_{σ ≠ α} f(u_σ)`. -/
theorem cutoffMul_add_single_sub (R : ℝ) (x : ι → ℤ) (μ α : ι) :
    cutoffMul R (x + Pi.single α 1) μ - cutoffMul R x μ =
      (quadraticCutoff (cutoffArg R x μ α + 1 / R) - quadraticCutoff (cutoffArg R x μ α)) *
        ∏ σ ∈ univ.erase α, quadraticCutoff (cutoffArg R x μ σ) := by
  have h1 : cutoffMul R (x + Pi.single α 1) μ = quadraticCutoff (cutoffArg R x μ α + 1 / R) *
      ∏ σ ∈ univ.erase α, quadraticCutoff (cutoffArg R x μ σ) := by
    rw [cutoffMul, ← mul_prod_erase univ _ (mem_univ α), cutoffArg_add_single]
    simp only [↓reduceIte]
    congr 1
    refine prod_congr rfl fun σ hσ ↦ ?_
    simp only [cutoffArg_add_single, ne_of_mem_erase hσ, ↓reduceIte, add_zero]
  have h0 : cutoffMul R x μ = quadraticCutoff (cutoffArg R x μ α) *
      ∏ σ ∈ univ.erase α, quadraticCutoff (cutoffArg R x μ σ) := by
    rw [cutoffMul, ← mul_prod_erase univ _ (mem_univ α)]
  rw [h1, h0]
  ring

/-- **The difference of the multiplier is Lipschitz**:
`|δ_αχ(x + s) - δ_αχ(x)| ≤ 4 ∑_σ |s_σ| / R²`, `δ_αχ(y) = χ(y + e_α) - χ(y)`. -/
theorem abs_cutoffMul_sub_sub_le (hR : 0 < R) (x s : ι → ℤ) (μ α : ι) :
    |(cutoffMul R (x + s + Pi.single α 1) μ - cutoffMul R (x + s) μ) -
        (cutoffMul R (x + Pi.single α 1) μ - cutoffMul R x μ)| ≤
      4 * (∑ σ, |(s σ : ℝ)|) / R ^ 2 := by
  rw [cutoffMul_add_single_sub, cutoffMul_add_single_sub]
  set g : ℝ → ℝ := fun u ↦ quadraticCutoff (u + 1 / R) - quadraticCutoff u
  set P : (ι → ℤ) → ℝ := fun y ↦ ∏ σ ∈ univ.erase α, quadraticCutoff (cutoffArg R y μ σ)
  change |g (cutoffArg R (x + s) μ α) * P (x + s) - g (cutoffArg R x μ α) * P x| ≤ _
  have hP1 : |P (x + s)| ≤ 1 := by
    rw [abs_of_nonneg (prod_nonneg fun _ _ ↦ quadraticCutoff_nonneg _)]
    exact prod_le_one₀ (fun _ _ ↦ quadraticCutoff_nonneg _) fun _ _ ↦ quadraticCutoff_le_one _
  have hg : |g (cutoffArg R x μ α)| ≤ 2 / R := by
    refine (abs_quadraticCutoff_sub_le _ _).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    ring
  have hgg : |g (cutoffArg R (x + s) μ α) - g (cutoffArg R x μ α)| ≤
      4 * (1 / R) * (|(s α : ℝ)| / R) := by
    have := abs_quadraticCutoff_sub_sub_le (cutoffArg R x μ α + s α / R) (cutoffArg R x μ α)
      (1 / R)
    rw [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < 1 / R),
      abs_div, abs_of_pos hR] at this
    simp only [g, cutoffArg_add]
    exact this
  have hPP : |P (x + s) - P x| ≤ ∑ σ ∈ univ.erase α, 2 * (|(s σ : ℝ)| / R) := by
    refine (abs_prod_sub_prod_le_sum _ (fun _ _ ↦ quadraticCutoff_nonneg _)
      (fun _ _ ↦ quadraticCutoff_le_one _) (fun _ _ ↦ quadraticCutoff_nonneg _)
      (fun _ _ ↦ quadraticCutoff_le_one _)).trans (sum_le_sum fun σ _ ↦ ?_)
    refine (abs_quadraticCutoff_sub_le _ _).trans (le_of_eq ?_)
    rw [cutoffArg_add, add_sub_cancel_left, abs_div, abs_of_pos hR]
  have e : g (cutoffArg R (x + s) μ α) * P (x + s) - g (cutoffArg R x μ α) * P x =
      (g (cutoffArg R (x + s) μ α) - g (cutoffArg R x μ α)) * P (x + s) +
        g (cutoffArg R x μ α) * (P (x + s) - P x) := by ring
  rw [e]
  have hsum : ∑ σ, |(s σ : ℝ)| = |(s α : ℝ)| + ∑ σ ∈ univ.erase α, |(s σ : ℝ)| :=
    (add_sum_erase _ _ (mem_univ α)).symm
  calc |(g (cutoffArg R (x + s) μ α) - g (cutoffArg R x μ α)) * P (x + s) +
        g (cutoffArg R x μ α) * (P (x + s) - P x)|
      ≤ |g (cutoffArg R (x + s) μ α) - g (cutoffArg R x μ α)| * |P (x + s)| +
          |g (cutoffArg R x μ α)| * |P (x + s) - P x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 4 * (1 / R) * (|(s α : ℝ)| / R) * 1 +
          2 / R * ∑ σ ∈ univ.erase α, 2 * (|(s σ : ℝ)| / R) := by
        gcongr
    _ = 4 * (∑ σ, |(s σ : ℝ)|) / R ^ 2 := by
        rw [hsum, ← mul_sum, ← sum_div]
        field_simp
        ring

/-- **Support of the multiplier**: `χ(x) ≠ 0` only on the box `|x_σ| ≤ 2R + 1`. -/
theorem mem_coverBox_of_cutoffMul_ne_zero (hR : 0 < R) {x : ι → ℤ} {μ : ι}
    (h : cutoffMul R x μ ≠ 0) : x ∈ coverBox (2 * R + 1) := by
  intro σ
  by_contra hσ
  push Not at hσ
  refine h (prod_eq_zero (mem_univ σ) (quadraticCutoff_eq_zero ?_))
  rw [cutoffArg, abs_div, abs_of_pos hR, le_div_iff₀ hR]
  have h1 : |(x σ : ℝ)| - 1 / 2 ≤ |(x σ : ℝ) + if σ = μ then 1 / 2 else 0| := by
    have := abs_sub_abs_le_abs_sub (x σ : ℝ) (-(if σ = μ then 1 / 2 else 0))
    rw [sub_neg_eq_add, abs_neg] at this
    have h2 : |(if σ = μ then (1 : ℝ) / 2 else 0)| ≤ 1 / 2 := by split_ifs <;> norm_num
    linarith
  linarith

theorem cutoffField_eq_zero_of_not_mem (hR : 0 < R) (b : (ι → ℤ) → ι → ℂ) {x : ι → ℤ}
    (hx : x ∉ coverBox (2 * R + 1)) (μ : ι) : cutoffField R b x μ = 0 := by
  have : cutoffMul R x μ = 0 := by
    by_contra h
    exact hx (mem_coverBox_of_cutoffMul_ne_zero hR h)
  simp [cutoffField, this]

theorem mem_coverBox_of_cutoffField_ne_zero (hR : 0 < R) {b : (ι → ℤ) → ι → ℂ} {x : ι → ℤ}
    {μ : ι} (h : cutoffField R b x μ ≠ 0) : x ∈ coverBox (2 * R + 1) := by
  by_contra hx
  exact h (cutoffField_eq_zero_of_not_mem hR b hx μ)

/-- **The multiplier is one near the centre**: `χ(x) = 1` when `|x_σ| + 1 ≤ R` for all `σ`
(both ends of the bond lie in the box of radius `R`). -/
theorem cutoffMul_eq_one {x : ι → ℤ} (hR : 0 < R) (hx : ∀ σ, |(x σ : ℝ)| + 1 ≤ R) (μ : ι) :
    cutoffMul R x μ = 1 := by
  refine prod_eq_one fun σ _ ↦ quadraticCutoff_eq_one ?_
  rw [cutoffArg, abs_div, abs_of_pos hR, div_le_one hR]
  refine (abs_add_le _ _).trans ?_
  have h2 : |(if σ = μ then (1 : ℝ) / 2 else 0)| ≤ 1 / 2 := by split_ifs <;> norm_num
  linarith [hx σ]

theorem cutoffField_eq_self {b : (ι → ℤ) → ι → ℂ} {x : ι → ℤ} (hR : 0 < R)
    (hx : ∀ σ, |(x σ : ℝ)| + 1 ≤ R) (μ : ι) : cutoffField R b x μ = b x μ := by
  simp [cutoffField, cutoffMul_eq_one hR hx μ]

end Cutoff

/-! ### The cutoff estimate -/

section CutoffEstimate

open Real

omit [Fintype ι] [LinearOrder ι] in
theorem coverBox_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : coverBox (ι := ι) ρ ⊆ coverBox ρ' :=
  fun _ hx σ ↦ (hx σ).trans h

theorem sum_abs_single (α : ι) : ∑ σ, |((Pi.single α (1 : ℤ) : ι → ℤ) σ : ℝ)| = 1 := by
  rw [sum_eq_single α (fun σ _ hσ ↦ by simp [hσ]) (by simp)]
  simp

omit [Fintype ι] [LinearOrder ι] in
/-- A site within `ℓ^∞` distance `k` of a site of the box of radius `ρ` lies in the box of radius
`ρ + k`. -/
theorem mem_coverBox_of_near {ρ k : ℝ} {p q : ι → ℤ} (hp : p ∈ coverBox ρ)
    (hq : ∀ σ, |((q σ - p σ : ℤ) : ℝ)| ≤ k) : q ∈ coverBox (ρ + k) := by
  intro σ
  have h := hq σ
  push_cast at h
  calc |(q σ : ℝ)| = |(p σ : ℝ) + ((q σ : ℝ) - p σ)| := by ring_nf
    _ ≤ |(p σ : ℝ)| + |(q σ : ℝ) - p σ| := abs_add_le _ _
    _ ≤ ρ + k := add_le_add (hp σ) h

omit [Fintype ι] in
theorem abs_single_le_one (α σ : ι) : |((Pi.single α (1 : ℤ) : ι → ℤ) σ : ℝ)| ≤ 1 := by
  by_cases h : σ = α
  · subst h; simp
  · simp [h]

variable {n : ℕ} {θ B₀ B₁ Bα : ℝ} {b : (ι → ℤ) → ι → ℂ}

/-- **The cutoff estimate for the supremum and the first differences** ([RN1,
eq:rg-cutoff-estimate], first two lines): if `b` has the bounds `B₀, B₁` on a set `K` containing
the box of radius `2 n r + 2 n + 3`, then `cut_{n r} b` has, on all of `ℤ^ι`, the bounds `B₀` and
`B₁ + 2 B₀ / r`. -/
theorem cutoffField_sup_diff (hn : 0 < n) {r : ℝ} (hr : 0 < r) {K : Set (ι → ℤ)}
    (hKbox : coverBox (2 * (n * r) + 2 * n + 3) ⊆ K)
    (h1 : ∀ x ∈ K, ∀ μ, x + Pi.single μ 1 ∈ K → (n : ℝ) * ‖b x μ‖ ≤ B₀)
    (h2 : ∀ x ∈ K, ∀ α, x + Pi.single α 1 ∈ K → ∀ μ, x + Pi.single μ 1 ∈ K →
      x + Pi.single α 1 + Pi.single μ 1 ∈ K →
      (n : ℝ) * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ)‖ ≤ B₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    (∀ x μ, (n : ℝ) * ‖cutoffField (n * r) b x μ‖ ≤ B₀) ∧
    (∀ x α μ, (n : ℝ) * ‖(n : ℂ) * (cutoffField (n * r) b (x + Pi.single α 1) μ -
      cutoffField (n * r) b x μ)‖ ≤ B₁ + 2 * B₀ / r) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set R : ℝ := n * r with hRdef
  have hR : 0 < R := mul_pos hnR hr
  have hK1 (x : ι → ℤ) (hx : x ∈ coverBox (2 * R + 1 + (n + 1))) (q : ι → ℤ)
      (hq : ∀ σ, |((q σ - x σ : ℤ) : ℝ)| ≤ n + 1) : q ∈ K :=
    hKbox (coverBox_mono (by linarith) (mem_coverBox_of_near hx hq))
  have hnear (p x : ι → ℤ) (hp : p ∈ coverBox (2 * R + 1))
      (hpx : ∀ σ, |((x σ - p σ : ℤ) : ℝ)| ≤ n + 1) : x ∈ coverBox (2 * R + 1 + (n + 1)) :=
    mem_coverBox_of_near hp hpx
  have hd0 (x : ι → ℤ) : ∀ σ, |((x σ - x σ : ℤ) : ℝ)| ≤ n + 1 := fun σ ↦ by
    simp only [sub_self, Int.cast_zero, abs_zero]; linarith
  have hd1 (x : ι → ℤ) (α : ι) :
      ∀ σ, |(((x + Pi.single α 1 : ι → ℤ) σ - x σ : ℤ) : ℝ)| ≤ n + 1 :=
    fun σ ↦ by
      simp only [Pi.add_apply, add_sub_cancel_left]
      linarith [abs_single_le_one α σ]
  have hd1' (x : ι → ℤ) (α : ι) :
      ∀ σ, |((x σ - (x + Pi.single α 1 : ι → ℤ) σ : ℤ) : ℝ)| ≤ n + 1 :=
    fun σ ↦ by
      rw [← abs_neg]
      push_cast
      simp only [Pi.add_apply, Int.cast_add, neg_sub, add_sub_cancel_left]
      linarith [abs_single_le_one α σ]
  have hd2 (x : ι → ℤ) (α μ : ι) :
      ∀ σ, |(((x + Pi.single α 1 + Pi.single μ 1 : ι → ℤ) σ - x σ : ℤ) : ℝ)| ≤ n + 1 :=
    fun σ ↦ by
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      have hZ : |(x + Pi.single α 1 + Pi.single μ 1 : ι → ℤ) σ - x σ| ≤ (n : ℤ) + 1 := by
        simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> rw [abs_le] <;> omega
      exact_mod_cast hZ
  refine ⟨fun x μ ↦ ?_, fun x α μ ↦ ?_⟩
  · -- the supremum
    by_cases hc : cutoffMul R x μ = 0
    · simp only [cutoffField, hc, Complex.ofReal_zero, zero_mul, norm_zero, mul_zero]
      exact hB₀
    · have hx : x ∈ K := hK1 x (coverBox_mono (by linarith)
        (mem_coverBox_of_cutoffMul_ne_zero hR hc)) x (hd0 x)
      have hxμ : x + Pi.single μ 1 ∈ K := hK1 x (coverBox_mono (by linarith)
        (mem_coverBox_of_cutoffMul_ne_zero hR hc)) _ (hd1 x μ)
      simp only [cutoffField]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
      calc |cutoffMul R x μ| * (n * ‖b x μ‖) ≤ 1 * B₀ :=
            mul_le_mul (abs_cutoffMul_le_one R x μ) (h1 x hx μ hxμ) (by positivity)
              zero_le_one
        _ = B₀ := one_mul _
  · -- the first difference
    set c0 := cutoffMul R x μ with hcd0
    set c1 := cutoffMul R (x + Pi.single α 1) μ with hcd1
    by_cases hz : c0 = 0 ∧ c1 = 0
    · simp only [cutoffField, ← hcd0, ← hcd1]
      rw [hz.1, hz.2]
      simp only [Complex.ofReal_zero, zero_mul, sub_self, mul_zero, norm_zero]
      positivity
    · have hx : x ∈ coverBox (2 * R + 1 + (n + 1)) := by
        rw [not_and_or] at hz
        rcases hz with hz | hz
        · exact coverBox_mono (by linarith) (mem_coverBox_of_cutoffMul_ne_zero hR hz)
        · exact hnear _ x (mem_coverBox_of_cutoffMul_ne_zero hR hz) (hd1' x α)
      have m0 : x ∈ K := hK1 x hx x (hd0 x)
      have m1 : x + Pi.single α 1 ∈ K := hK1 x hx _ (hd1 x α)
      have m0μ : x + Pi.single μ 1 ∈ K := hK1 x hx _ (hd1 x μ)
      have m1μ : x + Pi.single α 1 + Pi.single μ 1 ∈ K := hK1 x hx _ (hd2 x α μ)
      have hc10 : |c1 - c0| ≤ 2 / R := by
        have := abs_cutoffMul_add_sub_le hR x (Pi.single α 1) μ
        rwa [sum_abs_single, mul_one] at this
      have e : (n : ℂ) * (cutoffField R b (x + Pi.single α 1) μ - cutoffField R b x μ) =
          (((n : ℝ) * (c1 - c0) : ℝ) : ℂ) * b (x + Pi.single α 1) μ +
            (c0 : ℂ) * ((n : ℂ) * (b (x + Pi.single α 1) μ - b x μ)) := by
        simp only [cutoffField, ← hcd0, ← hcd1]
        push_cast
        ring
      rw [e]
      have hb1 := h1 _ m1 μ m1μ
      have hd := h2 x m0 α m1 μ m0μ m1μ
      calc (n : ℝ) * ‖(((n : ℝ) * (c1 - c0) : ℝ) : ℂ) * b (x + Pi.single α 1) μ +
            (c0 : ℂ) * ((n : ℂ) * (b (x + Pi.single α 1) μ - b x μ))‖
          ≤ (n : ℝ) * (n * |c1 - c0| * ‖b (x + Pi.single α 1) μ‖ +
              |c0| * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ)‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hnR.le
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_mul, abs_of_pos hnR]
        _ = n * |c1 - c0| * (n * ‖b (x + Pi.single α 1) μ‖) +
              |c0| * (n * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ)‖) := by ring
        _ ≤ n * (2 / R) * B₀ + 1 * B₁ := by
            gcongr
            · exact abs_cutoffMul_le_one R x μ
        _ = B₁ + 2 * B₀ / r := by
            rw [hRdef]
            field_simp
            ring

/-- **The cutoff estimate** ([RN1, eq:rg-cutoff-estimate]): if `b` has the bounds `B₀, B₁, B_α`
on a coordinate-convex set `K` containing the box of radius `2 n r + 2 n + 3`, then `cut_{n r} b`
has, on all of `ℤ^ι`, the bounds `B₀`, `B₁ + 2 B₀ / r` and `B_α + 4 d B₁ / r + 4 d B₀ / r²`,
`d = #ι` (`12` for `d = 3`, as in [RN1]): the multiplier has oscillation `2 d |c - c'|_∞ / r` and
first-difference oscillation `4 d |c - c'|_∞ / r²`. -/
theorem isCoverRegular_cutoffField (hn : 0 < n) {r : ℝ} (hr : 0 < r) {K : Set (ι → ℤ)}
    (hK : IsCoordConvex K) (hKbox : coverBox (2 * (n * r) + 2 * n + 3) ⊆ K) (hθ : θ ≤ 1)
    (h : IsCoverRegular n K θ B₀ B₁ Bα b) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBα : 0 ≤ Bα) :
    IsCoverRegular n Set.univ θ B₀ (B₁ + 2 * B₀ / r)
      (Bα + 4 * Fintype.card ι * B₁ / r + 4 * Fintype.card ι * B₀ / r ^ 2)
      (cutoffField (n * r) b) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set R : ℝ := n * r with hRdef
  have hR : 0 < R := mul_pos hnR hr
  have hstep (μ σ : ι) (y : ι → ℤ) (hy : y ∈ K) (hyσ : y + Pi.single σ 1 ∈ K)
      (hyμ : y + Pi.single μ 1 ∈ K) (hyσμ : y + Pi.single σ 1 + Pi.single μ 1 ∈ K) :
      ‖b (y + Pi.single σ 1) μ - b y μ‖ ≤ B₁ / n ^ 2 := by
    have := h2 y hy σ hyσ μ hyμ hyσμ
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h12 := cutoffField_sup_diff hn hr hKbox h1 h2 hB₀ hB₁
  refine ⟨fun x _ μ _ ↦ h12.1 x μ, fun x _ α _ μ _ _ ↦ h12.2 x α μ,
    fun x r' α μ hr' _ _ _ _ _ _ _ _ ↦ ?_⟩
  · -- the Hölder difference
    set T := ∑ σ, |(r' σ : ℝ)| with hTdef
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ abs_nonneg _
    set t := T / n with htdef
    have ht0 : 0 ≤ t := div_nonneg hT0 hnR.le
    set u := ‖r'‖ / n with hudef
    have hu0 : 0 ≤ u := div_nonneg (norm_nonneg _) hnR.le
    have hu1 : u ≤ 1 := div_le_one_of_le₀ hr' hnR.le
    have hrσ' (σ : ι) : |(r' σ : ℝ)| ≤ ‖r'‖ := by
      have := norm_le_pi_norm r' σ
      rwa [Int.norm_eq_abs] at this
    have hrσ (σ : ι) : |(r' σ : ℝ)| ≤ n := (hrσ' σ).trans hr'
    have htu : t ≤ Fintype.card ι * u := by
      have hT : T ≤ Fintype.card ι * ‖r'‖ := by
        calc T ≤ ∑ _σ : ι, ‖r'‖ := sum_le_sum fun σ _ ↦ hrσ' σ
          _ = Fintype.card ι * ‖r'‖ := by rw [sum_const, card_univ, nsmul_eq_mul]
      rw [htdef, hudef, mul_div_assoc']
      exact div_le_div_of_nonneg_right hT hnR.le
    set c0 := cutoffMul R x μ with hcd0
    set c1 := cutoffMul R (x + Pi.single α 1) μ with hcd1
    set c2 := cutoffMul R (x + r') μ with hcd2
    set c3 := cutoffMul R (x + r' + Pi.single α 1) μ with hcd3
    have hRHS : 0 ≤ (Bα + 4 * Fintype.card ι * B₁ / r + 4 * Fintype.card ι * B₀ / r ^ 2) *
        u ^ θ := by positivity
    by_cases hz : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0
    · simp only [cutoffField, ← hcd0, ← hcd1, ← hcd2, ← hcd3]
      rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
      simp only [Complex.ofReal_zero, zero_mul, sub_self, mul_zero, norm_zero]
      exact hRHS
    · -- the cells of the bonds read below lie within `n + 2` of a site of the support of the
      -- multiplier, hence in `K`
      have hrZ (σ : ι) : |r' σ| ≤ (n : ℤ) := by exact_mod_cast hrσ σ
      have hull : ∀ q, q = x ∨ q = x + Pi.single α 1 ∨ q = x + r' ∨
          q = x + r' + Pi.single α 1 ∨ q = x + Pi.single μ 1 ∨
          q = x + Pi.single α 1 + Pi.single μ 1 ∨ q = x + r' + Pi.single μ 1 ∨
          q = x + r' + Pi.single α 1 + Pi.single μ 1 →
          ∀ σ, min (x σ) (x σ + r' σ) ≤ q σ ∧ q σ ≤ max (x σ) (x σ + r' σ) + 2 := by
        intro q hq σ
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [Pi.add_apply, Pi.single_apply]) <;> (try split_ifs) <;> omega
      obtain ⟨p, hp, hpH⟩ : ∃ p ∈ coverBox (2 * R + 1),
          ∀ σ, min (x σ) (x σ + r' σ) ≤ p σ ∧ p σ ≤ max (x σ) (x σ + r' σ) + 2 := by
        simp only [not_and_or] at hz
        rcases hz with hz | hz | hz | hz
        · exact ⟨_, mem_coverBox_of_cutoffMul_ne_zero hR hz, hull _ (by simp)⟩
        · exact ⟨_, mem_coverBox_of_cutoffMul_ne_zero hR hz, hull _ (by simp)⟩
        · exact ⟨_, mem_coverBox_of_cutoffMul_ne_zero hR hz, hull _ (by simp)⟩
        · exact ⟨_, mem_coverBox_of_cutoffMul_ne_zero hR hz, hull _ (by simp)⟩
      have hK2 (q : ι → ℤ)
          (hq : ∀ σ, min (x σ) (x σ + r' σ) ≤ q σ ∧ q σ ≤ max (x σ) (x σ + r' σ) + 2) :
          q ∈ K := by
        refine hKbox (coverBox_mono ?_ (mem_coverBox_of_near (k := n + 2) hp fun σ ↦ ?_))
        · linarith
        · have h1 := hpH σ
          have h2 := hq σ
          have h3 := abs_le.1 (hrZ σ)
          have hZ : |q σ - p σ| ≤ (n : ℤ) + 2 := abs_le.2 ⟨by omega, by omega⟩
          exact_mod_cast hZ
      have m0 : x ∈ K := hK2 _ (hull _ (by simp))
      have m1 : x + Pi.single α 1 ∈ K := hK2 _ (hull _ (by simp))
      have m2 : x + r' ∈ K := hK2 _ (hull _ (by simp))
      have m3 : x + r' + Pi.single α 1 ∈ K := hK2 _ (hull _ (by simp))
      have m0μ : x + Pi.single μ 1 ∈ K := hK2 _ (hull _ (by simp))
      have m1μ : x + Pi.single α 1 + Pi.single μ 1 ∈ K := hK2 _ (hull _ (by simp))
      have m2μ : x + r' + Pi.single μ 1 ∈ K := hK2 _ (hull _ (by simp))
      have m3μ : x + r' + Pi.single α 1 + Pi.single μ 1 ∈ K := hK2 _ (hull _ (by simp))
      -- the field bounds
      have hb3 := h1 _ m3 μ m3μ
      have hpath : ‖b (x + r' + Pi.single α 1) μ - b (x + Pi.single α 1) μ‖ ≤
          T * (B₁ / n ^ 2) := by
        have := norm_sub_le_unit_chain (hK.inter_add_single μ) (g := fun y ↦ b y μ)
          (B := B₁ / n ^ 2) (by positivity)
          (fun σ y hy hyσ ↦ hstep μ σ y hy.1 hyσ.1 hy.2 hyσ.2) ⟨m1, m1μ⟩ (s := r')
          (by rw [add_right_comm]; exact ⟨m3, m3μ⟩)
        rwa [add_right_comm] at this
      have hΔ2 : ‖b (x + r' + Pi.single α 1) μ - b (x + r') μ‖ ≤ B₁ / n ^ 2 :=
        hstep μ α _ m2 m3 m2μ m3μ
      have hH := h3 x r' α μ hr' m0 m1 m2 m3 m0μ m1μ m2μ m3μ
      -- the multiplier bounds
      have hc10 : |c1 - c0| ≤ 2 / R := by
        have := abs_cutoffMul_add_sub_le hR x (Pi.single α 1) μ
        rwa [sum_abs_single, mul_one] at this
      have hc20 : |c2 - c0| ≤ 2 * T / R := abs_cutoffMul_add_sub_le hR x r' μ
      have hc3 : |(c3 - c2) - (c1 - c0)| ≤ 4 * T / R ^ 2 := abs_cutoffMul_sub_sub_le hR x r' μ α
      have hc0 : |c0| ≤ 1 := abs_cutoffMul_le_one R x μ
      set b0 := b x μ
      set b1 := b (x + Pi.single α 1) μ
      set b2 := b (x + r') μ
      set b3 := b (x + r' + Pi.single α 1) μ
      have key : (n : ℂ) * (cutoffField R b (x + r' + Pi.single α 1) μ -
            cutoffField R b (x + r') μ) -
          (n : ℂ) * (cutoffField R b (x + Pi.single α 1) μ - cutoffField R b x μ) =
          (n : ℂ) * (((((c3 - c2) - (c1 - c0) : ℝ)) : ℂ) * b3 +
            ((c1 - c0 : ℝ) : ℂ) * (b3 - b1) + ((c2 - c0 : ℝ) : ℂ) * (b3 - b2)) +
          (c0 : ℂ) * ((n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0)) := by
        simp only [cutoffField, ← hcd0, ← hcd1, ← hcd2, ← hcd3]
        push_cast
        ring
      rw [key]
      have hA : (n : ℝ) * n * (|(c3 - c2) - (c1 - c0)| * ‖b3‖) ≤ 4 * B₀ / r ^ 2 * t := by
        calc (n : ℝ) * n * (|(c3 - c2) - (c1 - c0)| * ‖b3‖)
            ≤ n * n * (4 * T / R ^ 2 * ‖b3‖) := by gcongr
          _ = 4 / r ^ 2 * t * (n * ‖b3‖) := by
              rw [hRdef, htdef]; field_simp
          _ ≤ 4 / r ^ 2 * t * B₀ := by gcongr
          _ = 4 * B₀ / r ^ 2 * t := by ring
      have hB : (n : ℝ) * n * (|c1 - c0| * ‖b3 - b1‖) ≤ 2 * B₁ / r * t := by
        calc (n : ℝ) * n * (|c1 - c0| * ‖b3 - b1‖) ≤ n * n * (2 / R * (T * (B₁ / n ^ 2))) := by
              gcongr
          _ = 2 * B₁ / r * t := by rw [hRdef, htdef]; field_simp
      have hC : (n : ℝ) * n * (|c2 - c0| * ‖b3 - b2‖) ≤ 2 * B₁ / r * t := by
        calc (n : ℝ) * n * (|c2 - c0| * ‖b3 - b2‖) ≤ n * n * (2 * T / R * (B₁ / n ^ 2)) := by
              gcongr
          _ = 2 * B₁ / r * t := by rw [hRdef, htdef]; field_simp
      have hD : |c0| * ((n : ℝ) * ‖(n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0)‖) ≤
          Bα * u ^ θ := by
        calc |c0| * ((n : ℝ) * ‖(n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0)‖) ≤
              1 * (Bα * u ^ θ) :=
              mul_le_mul hc0 hH (by positivity) zero_le_one
          _ = Bα * u ^ θ := one_mul _
      have huθ : u ≤ u ^ θ := Real.self_le_rpow_of_le_one hu0 hu1 hθ
      calc (n : ℝ) * ‖(n : ℂ) * (((((c3 - c2) - (c1 - c0) : ℝ)) : ℂ) * b3 +
              ((c1 - c0 : ℝ) : ℂ) * (b3 - b1) + ((c2 - c0 : ℝ) : ℂ) * (b3 - b2)) +
            (c0 : ℂ) * ((n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0))‖
          ≤ (n : ℝ) * (n * (|(c3 - c2) - (c1 - c0)| * ‖b3‖ + |c1 - c0| * ‖b3 - b1‖ +
              |c2 - c0| * ‖b3 - b2‖) +
                |c0| * ‖(n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hnR.le
            refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
            · rw [norm_mul, Complex.norm_natCast]
              refine mul_le_mul_of_nonneg_left ?_ hnR.le
              refine (norm_add₃_le).trans (le_of_eq ?_)
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ = n * n * (|(c3 - c2) - (c1 - c0)| * ‖b3‖) + n * n * (|c1 - c0| * ‖b3 - b1‖) +
              n * n * (|c2 - c0| * ‖b3 - b2‖) +
              |c0| * ((n : ℝ) * ‖(n : ℂ) * (b3 - b2) - (n : ℂ) * (b1 - b0)‖) := by ring
        _ ≤ 4 * B₀ / r ^ 2 * t + 2 * B₁ / r * t + 2 * B₁ / r * t + Bα * u ^ θ := by
            gcongr
        _ = Bα * u ^ θ + (4 * B₁ / r + 4 * B₀ / r ^ 2) * t := by ring
        _ ≤ Bα * u ^ θ + (4 * B₁ / r + 4 * B₀ / r ^ 2) * (Fintype.card ι * u ^ θ) :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (htu.trans (mul_le_mul_of_nonneg_left huθ (Nat.cast_nonneg _))) (by positivity)) _
        _ = (Bα + 4 * Fintype.card ι * B₁ / r + 4 * Fintype.card ι * B₀ / r ^ 2) * u ^ θ := by
            ring

/-- **The deviation from the value at the origin** ([RN1, proof of
prop:rg-small-polymer-representatives], the external argument): if the first differences of `b`
are bounded by `t₂` everywhere, then `n ‖b(x) - b(0)‖ ≤ d (ρ / n) t₂` on the box of radius `ρ`. -/
theorem norm_sub_zero_le_of_diff {n : ℕ} (hn : 0 < n) {t₂ : ℝ} (ht₂ : 0 ≤ t₂)
    {b : (ι → ℤ) → ι → ℂ}
    (h2 : ∀ x α μ, (n : ℝ) * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ)‖ ≤ t₂) {ρ : ℝ}
    {x : ι → ℤ} (hx : x ∈ coverBox ρ) (μ : ι) :
    (n : ℝ) * ‖b x μ - b 0 μ‖ ≤ Fintype.card ι * (ρ / n) * t₂ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : ∀ σ, ∀ y ∈ (Set.univ : Set (ι → ℤ)), y + Pi.single σ 1 ∈ Set.univ →
      ‖b (y + Pi.single σ 1) μ - b y μ‖ ≤ t₂ / n ^ 2 := by
    intro σ y _ _
    have := h2 y σ μ
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc := norm_sub_le_unit_chain isCoordConvex_univ (g := fun y ↦ b y μ)
    (div_nonneg ht₂ (by positivity)) hstep (Set.mem_univ 0) (s := x) (Set.mem_univ _)
  simp only [zero_add] at hc
  have hx1 : ∑ σ, |(x σ : ℝ)| ≤ Fintype.card ι * ρ := by
    calc ∑ σ, |(x σ : ℝ)| ≤ ∑ _σ : ι, ρ := sum_le_sum fun σ _ ↦ hx σ
      _ = Fintype.card ι * ρ := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc (n : ℝ) * ‖b x μ - b 0 μ‖ ≤ n * ((∑ σ, |(x σ : ℝ)|) * (t₂ / n ^ 2)) :=
        mul_le_mul_of_nonneg_left hc hnR.le
    _ = (∑ σ, |(x σ : ℝ)|) / n * t₂ := by field_simp
    _ ≤ Fintype.card ι * ρ / n * t₂ := by gcongr
    _ = Fintype.card ι * (ρ / n) * t₂ := by ring

end CutoffEstimate

/-! ### Taylor remainders -/

section Taylor

/-- **The lattice slope** of a bond field at the origin, `W_{νμ} = b(e_ν, μ) - b(0, μ)`: the
derivative `∂_ν b_μ(0)` in lattice units. -/
def coverSlope (b : (ι → ℤ) → ι → ℂ) (ν μ : ι) : ℂ := b (Pi.single ν 1) μ - b 0 μ

/-- **The first-order Taylor remainder** `rem[b] = b - b(0) - Lin[b]` at the origin, with the
linear part `Lin[b]_μ(x) = ∑_ν W_{νμ} x_ν`
([RN1, proof of prop:rg-small-polymer-representatives]). -/
def coverRem (b : (ι → ℤ) → ι → ℂ) (x : ι → ℤ) (μ : ι) : ℂ :=
  b x μ - b 0 μ - ∑ ν, coverSlope b ν μ * (x ν : ℂ)

theorem sum_mul_single {R : Type*} [CommRing R] (f : ι → R) (α : ι) :
    ∑ ν, f ν * (((Pi.single α (1 : ℤ) : ι → ℤ) ν : ℤ) : R) = f α := by
  rw [sum_eq_single α (fun ν _ hν ↦ by simp [hν]) (by simp)]
  simp

theorem coverRem_zero (b : (ι → ℤ) → ι → ℂ) (μ : ι) : coverRem b 0 μ = 0 := by
  simp [coverRem]

/-- **The first difference of the remainder** is that of `b` minus its value at the origin. -/
theorem coverRem_add_single_sub (b : (ι → ℤ) → ι → ℂ) (x : ι → ℤ) (α μ : ι) :
    coverRem b (x + Pi.single α 1) μ - coverRem b x μ =
      (b (x + Pi.single α 1) μ - b x μ) - coverSlope b α μ := by
  have h : ∑ ν, coverSlope b ν μ * (((x + Pi.single α 1 : ι → ℤ) ν : ℤ) : ℂ) =
      ∑ ν, coverSlope b ν μ * (x ν : ℂ) + coverSlope b α μ := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, sum_mul_single]
  simp only [coverRem, h]
  ring

theorem coverRem_add_sub_sub (b : (ι → ℤ) → ι → ℂ) (x r : ι → ℤ) (α μ : ι) :
    (coverRem b (x + r + Pi.single α 1) μ - coverRem b (x + r) μ) -
        (coverRem b (x + Pi.single α 1) μ - coverRem b x μ) =
      (b (x + r + Pi.single α 1) μ - b (x + r) μ) - (b (x + Pi.single α 1) μ - b x μ) := by
  rw [coverRem_add_single_sub, coverRem_add_single_sub]
  ring

variable {n : ℕ} {θ t₁ t₂ t₃ : ℝ} {b : (ι → ℤ) → ι → ℂ}

/-- **The Hölder chain for the first differences** ([RN1, proof of
prop:rg-small-polymer-representatives]: the two sites are joined by simultaneous coordinate steps
of length at most one unit): on a coordinate-convex set containing the cells `0`, `e_α`, `x`,
`x + e_α` and their translates by `e_μ`, with `|x_σ| ≤ ρ`, the first difference at `x` differs
from that at the origin by at most `(ρ / n + 1) t₃`. -/
theorem IsCoverRegular.norm_diff_sub_diff_le {K : Set (ι → ℤ)}
    (h : IsCoverRegular n K θ t₁ t₂ t₃ b) (hK : IsCoordConvex K) (hn : 0 < n) (hθ : 0 ≤ θ)
    (ht₃ : 0 ≤ t₃) {α μ : ι} {x : ι → ℤ} {ρ : ℝ} (hxρ : ∀ σ, |(x σ : ℝ)| ≤ ρ)
    (h0 : (0 : ι → ℤ) ∈ K) (h0α : Pi.single α 1 ∈ K) (hx : x ∈ K)
    (hxα : x + Pi.single α 1 ∈ K) (h0μ : Pi.single μ 1 ∈ K)
    (h0αμ : Pi.single α 1 + Pi.single μ 1 ∈ K) (hxμ : x + Pi.single μ 1 ∈ K)
    (hxαμ : x + Pi.single α 1 + Pi.single μ 1 ∈ K) :
    (n : ℝ) * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ) -
        (n : ℂ) * (b (Pi.single α 1) μ - b 0 μ)‖ ≤ (ρ / n + 1) * t₃ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hxρ α)
  set g : (ι → ℤ) → ℂ := fun y ↦ (n : ℂ) * (b (y + Pi.single α 1) μ - b y μ)
  set K' : Set (ι → ℤ) := {y | (y ∈ K ∧ y + Pi.single μ 1 ∈ K) ∧
    (y + Pi.single α 1 ∈ K ∧ y + Pi.single α 1 + Pi.single μ 1 ∈ K)} with hK'
  have hK'c : IsCoordConvex K' := (hK.inter_add_single μ).inter_add_single α
  have hstep : ∀ y ∈ K', ∀ c : ι → ℤ, (∀ σ, |c σ| ≤ n) → y + c ∈ K' →
      ‖g (y + c) - g y‖ ≤ t₃ / n := by
    intro y hy c hc hyc
    have hcn : ‖c‖ ≤ n := (pi_norm_le_iff_of_nonneg hnR.le).2 fun σ ↦ by
      rw [Int.norm_eq_abs]
      exact_mod_cast hc σ
    have hH := h.2.2 y c α μ hcn hy.1.1 hy.2.1 hyc.1.1 hyc.2.1 hy.1.2 hy.2.2 hyc.1.2 hyc.2.2
    have hle : (‖c‖ / n) ^ θ ≤ 1 :=
      Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hcn hnR.le) hθ
    rw [le_div_iff₀ hnR, mul_comm]
    exact hH.trans (mul_le_of_le_one_right ht₃ hle)
  set k := ⌈ρ / n⌉₊ with hkdef
  have hk : ∀ σ, |x σ| ≤ (k : ℤ) * n := fun σ ↦ by
    have h1 : |(x σ : ℝ)| ≤ k * n :=
      (hxρ σ).trans (by rw [← div_le_iff₀ hnR]; exact Nat.le_ceil _)
    exact_mod_cast h1
  have hc := norm_sub_le_sup_chain hK'c hstep k
    (x := 0) (s := x) (by simpa using hk)
    ⟨⟨h0, by rwa [zero_add]⟩, by rwa [zero_add], by rwa [zero_add]⟩
    (by rw [zero_add]; exact ⟨⟨hx, hxμ⟩, hxα, hxαμ⟩)
  simp only [zero_add, g] at hc
  have hk1 : (k : ℝ) ≤ ρ / n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc (n : ℝ) * ‖(n : ℂ) * (b (x + Pi.single α 1) μ - b x μ) -
        (n : ℂ) * (b (Pi.single α 1) μ - b 0 μ)‖
      ≤ n * (k * (t₃ / n)) := mul_le_mul_of_nonneg_left hc hnR.le
    _ = k * t₃ := by field_simp
    _ ≤ (ρ / n + 1) * t₃ := mul_le_mul_of_nonneg_right hk1 ht₃

/-- **The remainder bounds** ([RN1, proof of prop:rg-small-polymer-representatives]): if `b` is
regular on the box of radius `ρ ≥ 2` with Hölder bound `t₃`, its remainder is regular there with
the bounds `d ρ / n · M`, `M = (ρ / n + 1) t₃`, and `t₃`, `d = #ι` (`ρ ≥ 2`: the slopes read the
bonds `0 → e_μ` and `e_ν → e_ν + e_μ`, whose cells lie in the box). -/
theorem IsCoverRegular.isCoverRegular_coverRem {ρ : ℝ}
    (h : IsCoverRegular n (coverBox ρ) θ t₁ t₂ t₃ b) (hn : 0 < n) (hθ : 0 ≤ θ) (ht₃ : 0 ≤ t₃)
    (hρ : 2 ≤ ρ) :
    IsCoverRegular n (coverBox ρ) θ (Fintype.card ι * (ρ / n) * ((ρ / n + 1) * t₃))
      ((ρ / n + 1) * t₃) t₃ (coverRem b) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hK := isCoordConvex_coverBox (ι := ι) ρ
  have h0 : (0 : ι → ℤ) ∈ coverBox ρ := mem_coverBox_zero (by linarith)
  have hsingle (α : ι) : Pi.single α (1 : ℤ) ∈ coverBox ρ := fun σ ↦
    (abs_single_le_one α σ).trans (by linarith)
  have hsingle2 (α μ : ι) : Pi.single α (1 : ℤ) + Pi.single μ 1 ∈ coverBox ρ := fun σ ↦ by
    have hZ : |(Pi.single α (1 : ℤ) + Pi.single μ 1 : ι → ℤ) σ| ≤ 2 := by
      simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
    have hR : |((Pi.single α (1 : ℤ) + Pi.single μ 1 : ι → ℤ) σ : ℝ)| ≤ 2 := by exact_mod_cast hZ
    exact hR.trans hρ
  set M := (ρ / n + 1) * t₃ with hM
  have hdiff (x : ι → ℤ) (hx : x ∈ coverBox ρ) (α μ : ι)
      (hxα : x + Pi.single α 1 ∈ coverBox ρ) (hxμ : x + Pi.single μ 1 ∈ coverBox ρ)
      (hxαμ : x + Pi.single α 1 + Pi.single μ 1 ∈ coverBox ρ) :
      (n : ℝ) * ‖(n : ℂ) * (coverRem b (x + Pi.single α 1) μ - coverRem b x μ)‖ ≤ M := by
    rw [coverRem_add_single_sub, coverSlope, mul_sub]
    exact h.norm_diff_sub_diff_le hK hn hθ ht₃ hx h0 (hsingle α) hx hxα (hsingle μ)
      (hsingle2 α μ) hxμ hxαμ
  have hM0 : 0 ≤ M := by
    rw [hM]; have : 0 ≤ ρ / n := div_nonneg (by linarith) hnR.le; positivity
  refine ⟨fun x hx μ hxμ ↦ ?_, fun x hx α hxα μ hxμ hxαμ ↦ hdiff x hx α μ hxα hxμ hxαμ,
    fun x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ ↦ ?_⟩
  · have hstep : ∀ σ, ∀ y ∈ {y | y ∈ coverBox ρ ∧ y + Pi.single μ 1 ∈ coverBox ρ},
        y + Pi.single σ 1 ∈ {y | y ∈ coverBox ρ ∧ y + Pi.single μ 1 ∈ coverBox ρ} →
        ‖coverRem b (y + Pi.single σ 1) μ - coverRem b y μ‖ ≤ M / n ^ 2 := by
      intro σ y hy hyσ
      have := hdiff y hy.1 σ μ hyσ.1 hy.2 hyσ.2
      rw [norm_mul, Complex.norm_natCast, ← mul_assoc] at this
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hc := norm_sub_le_unit_chain (hK.inter_add_single μ) (g := fun y ↦ coverRem b y μ)
      (div_nonneg hM0 (by positivity)) hstep ⟨h0, by rw [zero_add]; exact hsingle μ⟩ (s := x)
      (by rw [zero_add]; exact ⟨hx, hxμ⟩)
    simp only [zero_add, coverRem_zero, sub_zero] at hc
    have hx1 : ∑ σ, |(x σ : ℝ)| ≤ Fintype.card ι * ρ := by
      calc ∑ σ, |(x σ : ℝ)| ≤ ∑ _σ : ι, ρ := sum_le_sum fun σ _ ↦ hx σ
        _ = Fintype.card ι * ρ := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc (n : ℝ) * ‖coverRem b x μ‖ ≤ n * ((∑ σ, |(x σ : ℝ)|) * (M / n ^ 2)) :=
          mul_le_mul_of_nonneg_left hc hnR.le
      _ = (∑ σ, |(x σ : ℝ)|) / n * M := by field_simp
      _ ≤ Fintype.card ι * ρ / n * M := by gcongr
      _ = Fintype.card ι * (ρ / n) * M := by ring
  · have e : (n : ℂ) * (coverRem b (x + r + Pi.single α 1) μ - coverRem b (x + r) μ) -
        (n : ℂ) * (coverRem b (x + Pi.single α 1) μ - coverRem b x μ) =
        (n : ℂ) * (b (x + r + Pi.single α 1) μ - b (x + r) μ) -
          (n : ℂ) * (b (x + Pi.single α 1) μ - b x μ) := by
      rw [← mul_sub, ← mul_sub, coverRem_add_sub_sub]
    rw [e]
    exact h.2.2 x r α μ hr hx hxα hxr hxrα hxμ hxαμ hxrμ hxrαμ

end Taylor

/-! ### The real quadratic gauge -/

section Quadratic

/-- The lattice slope `W⁰_{νμ} = a(e_ν, μ) - a(0, μ)` of a real bond field. -/
def realSlope (a : (ι → ℤ) → ι → ℝ) (ν μ : ι) : ℝ := a (Pi.single ν 1) μ - a 0 μ

/-- Its symmetric part `Vˢ = (W⁰ + (W⁰)ᵀ)/2`. -/
noncomputable def symSlope (a : (ι → ℤ) → ι → ℝ) (ν μ : ι) : ℝ :=
  (realSlope a ν μ + realSlope a μ ν) / 2

/-- **The real quadratic gauge** ([RN1, eq:rg-real-quadratic-gauge], in lattice units):
`q(x) = ∑_μ (a(0, μ) - Vˢ_{μμ}/2) x_μ + ½ ∑_{ν,μ} Vˢ_{νμ} x_ν x_μ`. The mesh term `-Vˢ_{μμ}/2`
cancels the diagonal term of the difference of the quadratic polynomial. -/
noncomputable def quadraticGauge (a : (ι → ℤ) → ι → ℝ) (x : ι → ℤ) : ℝ :=
  ∑ μ, (a 0 μ - symSlope a μ μ / 2) * x μ + 1 / 2 * ∑ ν, ∑ μ, symSlope a ν μ * x ν * x μ

omit [Fintype ι] in
theorem symSlope_comm (a : (ι → ℤ) → ι → ℝ) (ν μ : ι) : symSlope a ν μ = symSlope a μ ν := by
  simp only [symSlope]; ring

/-- **The difference of the quadratic gauge** ([RN1, proof of
prop:rg-small-polymer-representatives]): `q(x + e_α) - q(x) = a(0, α) + ∑_ν Vˢ_{να} x_ν`. -/
theorem quadraticGauge_add_single_sub (a : (ι → ℤ) → ι → ℝ) (x : ι → ℤ) (α : ι) :
    quadraticGauge a (x + Pi.single α 1) - quadraticGauge a x =
      a 0 α + ∑ ν, symSlope a ν α * x ν := by
  set S := symSlope a with hS
  set δ : ι → ℝ := fun μ ↦ (((Pi.single α (1 : ℤ) : ι → ℤ) μ : ℤ) : ℝ) with hδdef
  have he (μ : ι) : (((x + Pi.single α 1 : ι → ℤ) μ : ℤ) : ℝ) = x μ + δ μ := by
    simp only [Pi.add_apply, Int.cast_add, δ]
  have hδ (f : ι → ℝ) : ∑ μ, f μ * δ μ = f α := sum_mul_single f α
  have hδ' (f : ι → ℝ) : ∑ μ, δ μ * f μ = f α := by
    simp_rw [mul_comm (δ _)]; exact hδ f
  simp only [quadraticGauge, he]
  have hlin : ∑ μ, (a 0 μ - S μ μ / 2) * ((x μ : ℝ) + δ μ) =
      ∑ μ, (a 0 μ - S μ μ / 2) * x μ + (a 0 α - S α α / 2) := by
    rw [← hδ (fun μ ↦ a 0 μ - S μ μ / 2), ← sum_add_distrib]
    exact sum_congr rfl fun μ _ ↦ by ring
  have h1 (ν : ι) : ∑ μ, S ν μ * ((x ν : ℝ) + δ ν) * ((x μ : ℝ) + δ μ) =
      ∑ μ, S ν μ * x ν * x μ + S ν α * x ν + δ ν * (∑ μ, S ν μ * x μ) + δ ν * S ν α := by
    have h2 := hδ (fun μ ↦ S ν μ * x ν)
    have h3 := hδ (fun μ ↦ S ν μ)
    calc ∑ μ, S ν μ * ((x ν : ℝ) + δ ν) * ((x μ : ℝ) + δ μ)
        = ∑ μ, (S ν μ * x ν * x μ + S ν μ * x ν * δ μ + δ ν * (S ν μ * x μ) +
            δ ν * (S ν μ * δ μ)) := sum_congr rfl fun μ _ ↦ by ring
      _ = ∑ μ, S ν μ * x ν * x μ + ∑ μ, S ν μ * x ν * δ μ + δ ν * ∑ μ, S ν μ * x μ +
            δ ν * ∑ μ, S ν μ * δ μ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
      _ = _ := by rw [h2, h3]
  have hq : ∑ ν, ∑ μ, S ν μ * ((x ν : ℝ) + δ ν) * ((x μ : ℝ) + δ μ) =
      ∑ ν, ∑ μ, S ν μ * x ν * x μ + 2 * ∑ ν, S ν α * x ν + S α α := by
    rw [sum_congr rfl fun ν _ ↦ h1 ν, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      hδ' (fun ν ↦ ∑ μ, S ν μ * x μ), hδ' (fun ν ↦ S ν α)]
    have hsym : ∑ μ, S α μ * (x μ : ℝ) = ∑ ν, S ν α * x ν :=
      sum_congr rfl fun μ _ ↦ by rw [hS, symSlope_comm]
    rw [hsym]
    ring
  rw [hlin, hq]
  ring

/-- **The linear part of the local identity**: the antisymmetric part of the real slope plus the
complex slope, `P_μ(x) = ∑_ν (½ (W⁰_{νμ} - W⁰_{μν}) + W¹_{νμ}) x_ν`. -/
noncomputable def linearPart (a : (ι → ℤ) → ι → ℝ) (b : (ι → ℤ) → ι → ℂ) :
    (ι → ℤ) → ι → ℂ :=
  fun x μ ↦ ∑ ν, ((((realSlope a ν μ - realSlope a μ ν) / 2 : ℝ) : ℂ) + coverSlope b ν μ) *
    (x ν : ℂ)

/-- **The local identity** ([RN1, eq:rg-local-taylor-gauge], on the covering lattice): for a real
field `a` and a complex field `b`, `a + b - ∇q = b(0) + P + rem[a] + rem[b]`, with the real
quadratic gauge `q` of `a`. -/
theorem local_taylor_gauge (a : (ι → ℤ) → ι → ℝ) (b : (ι → ℤ) → ι → ℂ) (x : ι → ℤ) (α : ι) :
    (a x α : ℂ) + b x α -
        ((quadraticGauge a (x + Pi.single α 1) - quadraticGauge a x : ℝ) : ℂ) =
      b 0 α + linearPart a b x α + coverRem (fun y μ ↦ (a y μ : ℂ)) x α + coverRem b x α := by
  rw [quadraticGauge_add_single_sub]
  have e1 : ∑ ν, ((((realSlope a ν α - realSlope a α ν) / 2 : ℝ) : ℂ) + coverSlope b ν α) *
      (x ν : ℂ) = ∑ ν, (((realSlope a ν α - realSlope a α ν) / 2 : ℝ) : ℂ) * (x ν : ℂ) +
        ∑ ν, coverSlope b ν α * (x ν : ℂ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ν _ ↦ by ring
  have e2 : ∑ ν, (((realSlope a ν α - realSlope a α ν) / 2 : ℝ) : ℂ) * (x ν : ℂ) =
      ∑ ν, ((realSlope a ν α : ℝ) : ℂ) * (x ν : ℂ) -
        ∑ ν, ((symSlope a ν α : ℝ) : ℂ) * (x ν : ℂ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [symSlope]
    push_cast
    ring
  have e3 : coverSlope (fun y μ ↦ (a y μ : ℂ)) = fun ν μ ↦ ((realSlope a ν μ : ℝ) : ℂ) := by
    funext ν μ
    simp [coverSlope, realSlope]
  simp only [linearPart, coverRem, e1, e2, e3]
  push_cast
  ring

/-- **The linear field** `x ↦ ∑_ν W_{νμ} x_ν` of a matrix of slopes. -/
def linField (W : ι → ι → ℂ) : (ι → ℤ) → ι → ℂ := fun x μ ↦ ∑ ν, W ν μ * (x ν : ℂ)

theorem linField_add_single_sub (W : ι → ι → ℂ) (x : ι → ℤ) (α μ : ι) :
    linField W (x + Pi.single α 1) μ - linField W x μ = W α μ := by
  simp only [linField, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, sum_mul_single]
  ring

/-- **The bounds of the linear field** ([RN1, proof of prop:rg-small-polymer-representatives]):
if `n² |W_{νμ}| ≤ s`, the linear field is regular on the box of radius `ρ` with the bounds
`d ρ s / n`, `s` and `0`. -/
theorem isCoverRegular_linField {n : ℕ} (hn : 0 < n) {θ : ℝ} {W : ι → ι → ℂ} {s : ℝ}
    (hW : ∀ ν μ, (n : ℝ) ^ 2 * ‖W ν μ‖ ≤ s) (ρ : ℝ) :
    IsCoverRegular n (coverBox ρ) θ (Fintype.card ι * ρ * s / n) s 0 (linField W) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun x hx μ _ ↦ ?_, fun x _ α _ μ _ _ ↦ ?_, fun x r α μ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  · have h1 : ‖linField W x μ‖ ≤ ∑ ν, ‖W ν μ‖ * |(x ν : ℝ)| := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun ν _ ↦ ?_))
      rw [norm_mul, Complex.norm_intCast]
    have h2 : ∑ ν, ‖W ν μ‖ * |(x ν : ℝ)| ≤ ∑ _ν : ι, s / n ^ 2 * ρ := by
      refine sum_le_sum fun ν _ ↦ ?_
      have hWν : ‖W ν μ‖ ≤ s / n ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith [hW ν μ]
      exact mul_le_mul hWν (hx ν) (abs_nonneg _) ((norm_nonneg _).trans hWν)
    rw [sum_const, card_univ, nsmul_eq_mul] at h2
    calc (n : ℝ) * ‖linField W x μ‖ ≤ n * (Fintype.card ι * (s / n ^ 2 * ρ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hnR.le
      _ = Fintype.card ι * ρ * s / n := by field_simp
  · rw [linField_add_single_sub, norm_mul, Complex.norm_natCast, ← mul_assoc, ← sq]
    exact hW α μ
  · rw [linField_add_single_sub, linField_add_single_sub, sub_self, norm_zero, mul_zero,
      zero_mul]

end Quadratic

/-! ### Mean-zero fields on the torus -/

section MeanZero

theorem sum_range_natCast (m : ℕ) : ∑ v ∈ range m, (v : ℝ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_mul_sub (m : ℕ) : ∑ v ∈ range m, (v : ℝ) * (m - v) = (m ^ 3 - m) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h : ∑ v ∈ range m, (v : ℝ) * (((m + 1 : ℕ) : ℝ) - v) =
        ∑ v ∈ range m, (v : ℝ) * (m - v) + ∑ v ∈ range m, (v : ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦ by push_cast; ring
    rw [h, ih, sum_range_natCast]
    push_cast
    ring

/-- **The mean distance to the origin on the cycle `ℤ/m`**: `∑_k |k| ≤ m² / 3`, `|k|` the
absolute value of the representative in `(-m/2, m/2]`. -/
theorem sum_abs_valMinAbs_le (m : ℕ) [NeZero m] :
    ∑ k : ZMod m, |((k.valMinAbs : ℤ) : ℝ)| ≤ (m : ℝ) ^ 2 / 3 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have h1 (k : ZMod m) : |((k.valMinAbs : ℤ) : ℝ)| ≤ 2 * ((k.val : ℝ) * (m - k.val)) / m := by
    have hk : k.val < m := ZMod.val_lt k
    have hkR : (k.val : ℝ) ≤ m := by exact_mod_cast hk.le
    rw [← Int.cast_abs, ← Int.natCast_natAbs, ZMod.valMinAbs_natAbs_eq_min, le_div_iff₀ hm]
    push_cast [Nat.cast_min, Nat.cast_sub hk.le]
    rcases le_total (k.val : ℝ) (m - k.val) with h | h
    · rw [min_eq_left h]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    · rw [min_eq_right h]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
  have h2 : ∑ k : ZMod m, (k.val : ℝ) * (m - k.val) = ∑ v ∈ range m, (v : ℝ) * (m - v) := by
    refine sum_nbij (fun k ↦ k.val) (fun k _ ↦ mem_range.2 (ZMod.val_lt k))
      (fun a _ b _ h ↦ ZMod.val_injective m h) (fun v hv ↦ ?_) (fun k _ ↦ rfl)
    refine ⟨(v : ZMod m), mem_coe.2 (mem_univ _), ?_⟩
    exact ZMod.val_cast_of_lt (mem_range.1 hv)
  calc ∑ k : ZMod m, |((k.valMinAbs : ℤ) : ℝ)| ≤
        ∑ k : ZMod m, 2 * ((k.val : ℝ) * (m - k.val)) / m :=
        sum_le_sum fun k _ ↦ h1 k
    _ = 2 / m * ∑ k : ZMod m, (k.val : ℝ) * (m - k.val) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    _ = 2 / m * ((m ^ 3 - m) / 6) := by rw [h2, sum_range_mul_sub]
    _ ≤ (m : ℝ) ^ 2 / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hm (by norm_num)]
        nlinarith

/-- **Sums of a function of one coordinate** over the torus `(ℤ/m)^ι`:
`∑_y φ(y_σ - a) = (#(ℤ/m)^ι / m) ∑_k φ(k)`. -/
theorem sum_comp_sub_apply {m : ℕ} [NeZero m] (σ : ι) (a : ZMod m) (φ : ZMod m → ℝ) :
    ∑ y : ι → ZMod m, φ (y σ - a) =
      Fintype.card (ι → ZMod m) / m * ∑ k : ZMod m, φ k := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hshift (a : ZMod m) : ∑ y : ι → ZMod m, φ (y σ - a) = ∑ y : ι → ZMod m, φ (y σ) := by
    refine Fintype.sum_equiv (Equiv.subRight (Pi.single σ a)) _ _ fun y ↦ ?_
    simp
  rw [hshift a]
  have h : (m : ℝ) * ∑ y : ι → ZMod m, φ (y σ) =
      Fintype.card (ι → ZMod m) * ∑ k : ZMod m, φ k := by
    calc (m : ℝ) * ∑ y : ι → ZMod m, φ (y σ) =
          ∑ _j : ZMod m, ∑ y : ι → ZMod m, φ (y σ) := by
          rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod m, ∑ y : ι → ZMod m, φ (y σ + j) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← hshift (-j)]
          simp
      _ = ∑ y : ι → ZMod m, ∑ j : ZMod m, φ (y σ + j) := sum_comm
      _ = ∑ _y : ι → ZMod m, ∑ k : ZMod m, φ k :=
          sum_congr rfl fun y _ ↦ Fintype.sum_equiv (Equiv.addLeft (y σ)) _ _ fun j ↦ rfl
      _ = Fintype.card (ι → ZMod m) * ∑ k : ZMod m, φ k := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp
  linarith [h]

omit [Fintype ι] in
theorem intCast_single_natCast {m : ℕ} (σ : ι) (j : ℕ) :
    (fun τ ↦ ((Pi.single σ (j : ℤ) : ι → ℤ) τ : ZMod m)) = Pi.single σ (j : ZMod m) := by
  funext τ
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

/-- **A mean-zero function on the torus is bounded by its oscillation** ([RN1, proof of
prop:rg-small-polymer-representatives], the bound by the side): if `∑_y g(y) = 0` and every
forward coordinate step of length at most `p` changes `g` by at most `B`, then
`‖g‖ ≤ d (m / (3 p) + 1) B`, `d = #ι`. -/
theorem norm_le_of_sum_eq_zero {m p : ℕ} [NeZero m] (hp : 0 < p) {g : (ι → ZMod m) → ℂ}
    (hg : ∑ y, g y = 0) {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ y σ (j : ℕ), 0 < j → j ≤ p → ‖g (y + Pi.single σ (j : ZMod m)) - g y‖ ≤ B)
    (y₀ : ι → ZMod m) : ‖g y₀‖ ≤ Fintype.card ι * (m / (3 * p) + 1) * B := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hT : (0 : ℝ) < Fintype.card (ι → ZMod m) := by exact_mod_cast Fintype.card_pos
  -- the chain from `y₀`
  have hchain (y : ι → ZMod m) : ‖g y - g y₀‖ ≤
      (∑ σ, (|((torusOffset y₀ y σ : ℤ) : ℝ)| / p + 1)) * B := by
    have h := norm_sub_le_chain' isCoordConvex_univ hp hB (g := fun x ↦ g (coverSite y₀ x))
      (fun σ x _ j hj0 hjp _ ↦ by
        rw [coverSite_add, intCast_single_natCast]
        exact hstep _ σ j hj0 hjp) (x := 0) (s := torusOffset y₀ y) trivial trivial
    rwa [zero_add, coverSite_torusOffset, coverSite_zero] at h
  -- average over the torus
  have hsum : (Fintype.card (ι → ZMod m) : ℂ) * g y₀ = ∑ y, (g y₀ - g y) := by
    rw [sum_sub_distrib, hg, sub_zero, sum_const, card_univ, nsmul_eq_mul]
  have hbound : (Fintype.card (ι → ZMod m) : ℝ) * ‖g y₀‖ ≤
      ∑ y : ι → ZMod m, (∑ σ, (|((torusOffset y₀ y σ : ℤ) : ℝ)| / p + 1)) * B := by
    have := congrArg norm hsum
    rw [norm_mul, Complex.norm_natCast] at this
    rw [this]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [norm_sub_rev]
    exact hchain y
  have hcoord (σ : ι) : ∑ y : ι → ZMod m, |((torusOffset y₀ y σ : ℤ) : ℝ)| ≤
      Fintype.card (ι → ZMod m) * (m / 3) := by
    have h := sum_comp_sub_apply σ (y₀ σ) (fun k : ZMod m ↦ |((k.valMinAbs : ℤ) : ℝ)|)
    calc ∑ y : ι → ZMod m, |((torusOffset y₀ y σ : ℤ) : ℝ)|
        = (Fintype.card (ι → ZMod m) : ℝ) / m * ∑ k : ZMod m, |((k.valMinAbs : ℤ) : ℝ)| := h
      _ ≤ Fintype.card (ι → ZMod m) / m * ((m : ℝ) ^ 2 / 3) := by
          gcongr; exact sum_abs_valMinAbs_le m
      _ = Fintype.card (ι → ZMod m) * (m / 3) := by field_simp
  have htotal : ∑ y : ι → ZMod m, (∑ σ, (|((torusOffset y₀ y σ : ℤ) : ℝ)| / p + 1)) * B ≤
      Fintype.card (ι → ZMod m) * (Fintype.card ι * (m / (3 * p) + 1) * B) := by
    rw [← sum_mul, sum_comm]
    have : ∑ σ, ∑ y : ι → ZMod m, (|((torusOffset y₀ y σ : ℤ) : ℝ)| / p + 1) ≤
        ∑ _σ : ι, (Fintype.card (ι → ZMod m) : ℝ) * ((m : ℝ) / (3 * p) + 1) := by
      refine sum_le_sum fun σ _ ↦ ?_
      rw [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have := hcoord σ
      calc (∑ y : ι → ZMod m, |((torusOffset y₀ y σ : ℤ) : ℝ)|) / p +
            Fintype.card (ι → ZMod m) ≤ Fintype.card (ι → ZMod m) * (m / 3) / p +
            Fintype.card (ι → ZMod m) := by gcongr
        _ = Fintype.card (ι → ZMod m) * (m / (3 * p) + 1) := by field_simp
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    calc (∑ σ, ∑ y : ι → ZMod m, (|((torusOffset y₀ y σ : ℤ) : ℝ)| / p + 1)) * B
        ≤ (Fintype.card ι * (Fintype.card (ι → ZMod m) * (m / (3 * p) + 1))) * B :=
          mul_le_mul_of_nonneg_right this hB
      _ = _ := by ring
  have := hbound.trans htotal
  exact le_of_mul_le_mul_left this hT

/-- **The sum of a first difference over the torus vanishes.** -/
theorem sum_add_single_sub {m : ℕ} [NeZero m] (f : (ι → ZMod m) → ℂ) (α : ι) :
    ∑ y, (f (y + Pi.single α 1) - f y) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single α 1)) _ _ fun y ↦ rfl

end MeanZero

end LatticeGauge.Abelian
