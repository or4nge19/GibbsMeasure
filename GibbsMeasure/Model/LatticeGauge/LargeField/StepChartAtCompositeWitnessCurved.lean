/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeCone
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.UniformReality
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair

/-!
# The composite T2-1′ along a curved tower: level plaquettes that are not `1`

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (127)–(133), (150) (extract D l.147–221, l.337), with
Proposition 2 ((51)–(52), as compiled in `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`).
The composite statements take as a hypothesis that the level backgrounds of `U` are `exp (i Y_m)`
with `Y_m` Hermitian, `‖Y_m‖ ≤ r₀` and plaquettes within `α_m` of `1`. Here the hypothesis is met
along a CURVED tower, at every depth: `U = exp (i X)` for a fine Hermitian field `X` with links at
most `η s` and curls at most `η² s`, `η = L^{-K}`; the level backgrounds are the print's chain of
coarse logarithms `Y_m = levelLogCN X m` (each level the constraint `coarseLogC` of the next), and
the level plaquette bounds are the print's `α_m = 2 α₀ (L^{K-m} η)²`, `α₀ = s + 16 s² > 0`.

* `exists_levelLogCN_levelHypothesis` — **the level supply**: the four clauses of the level
  hypothesis at every level `m ≤ K` and the loops of every level, from
  `exists_toUnits_levelFieldN_eq`, the chain bound `exists_norm_levelLogCN_le_level`,
  `exists_ball_coarseLogC_fieldStar` and Proposition 2.
* `exists_single_link_plaquetteHolonomy_ne_one` — a field of one link `t H` whose plaquette at
  that link is `exp (i t H) ≠ 1`: the data are not flat.
* `exists_norm_towerNewCoordC_le_of_levelLogCN`,
  `exists_norm_towerNewCoordC_apply_le_of_cone_of_levelLogCN` — `exists_norm_towerNewCoordC_le`
  and its cone form applied at these data, with `Λ_m = ∏ (L + 2 d C₁′ α_{l+1})`, `α > 0`.

NOT SHOWN HERE: that `C₁′ > 0` is needed (for a commutative algebra the step does not depend on
the background); plaquettes much smaller than the links (the single-link field has both of size
`t ‖H‖`); the regular-background tier.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- `L^{K-m} (L^K)⁻¹ ≤ 1` for `1 ≤ L`. -/
theorem pow_sub_mul_inv_pow_le_one {L : ℝ} (hL : 1 ≤ L) (K m : ℕ) :
    L ^ (K - m) * (L ^ K)⁻¹ ≤ 1 := by
  have hK : 0 < L ^ K := pow_pos (by linarith) K
  rw [mul_inv_le_iff₀ hK, one_mul]
  exact pow_le_pow_right₀ hL (Nat.sub_le K m)

/-- **Two smallness premises at an explicit radius**: for `ρ₁, c, d > 0` and `a, b ≥ 0` there is
`e ∈ (0, ρ₁ / 2]` with `a x ≤ c` and `b x ≤ d` for every `0 ≤ x ≤ e`. -/
theorem exists_pos_le_half_forall_mul_le {ρ₁ a b c d : ℝ} (hρ₁ : 0 < ρ₁) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    ∃ e > 0, e ≤ ρ₁ / 2 ∧ ∀ x, 0 ≤ x → x ≤ e → a * x ≤ c ∧ b * x ≤ d := by
  refine ⟨min (ρ₁ / 2) (min (c / (a + 1)) (d / (b + 1))),
    lt_min (by linarith) (lt_min (div_pos hc (by linarith)) (div_pos hd (by linarith))),
    min_le_left _ _, fun x hx0 hx ↦ ⟨?_, ?_⟩⟩
  · have h1 : x ≤ c / (a + 1) := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < a + 1)).1 h1
    nlinarith
  · have h1 : x ≤ d / (b + 1) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < b + 1)).1 h1
    nlinarith

omit [Fintype ι] in
/-- The plaquette of a unitary field read in the units has the same value in `A`. -/
theorem val_plaquetteHolonomy_toUnits_comp {X : Type*} [AddCommGroup X] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (Unitary.toUnits ∘ W) p : Aˣ) : A) =
      ((plaquetteHolonomy e W p : unitary A) : A) := by
  have h : plaquetteHolonomy e (Unitary.toUnits ∘ W) p =
      Unitary.toUnits (plaquetteHolonomy e W p) := by
    simp [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [h, Unitary.val_toUnits_apply]

omit [Fintype ι] in
/-- **The plaquette of an exponential field from its links and its curl** (CMP 99 (1.141) at
`U₀ = 1`, `norm_plaquetteHolonomy_expField_sub_one_le_curl`): if every link is at most `a`,
`4 a ≤ 1`, and the curl at `p` is at most `b`, then `‖exp (i Z)(∂p) − 1‖ ≤ b + 16 a²`. -/
theorem norm_plaquetteHolonomy_expField_sub_one_le_of_curlC_le {X : Type*} [AddCommGroup X]
    (e : ι → X) {Z : LatticeLink X ι → A} {a b : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ a) (ha : 4 * a ≤ 1)
    (p : LatticePlaquette X ι) (hp : ‖curlC e Z p‖ ≤ b) :
    ‖((plaquetteHolonomy e (expField Z) p : Aˣ) : A) - 1‖ ≤ b + 16 * a ^ 2 := by
  have h := norm_plaquetteHolonomy_expField_sub_one_le_curl e Z p
  rw [curlC_eq_sub] at hp
  have hS0 : 0 ≤ ‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
      ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖ := by positivity
  have hSa : ‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
      ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖ ≤ 4 * a := by
    linarith [hZ ⟨p.site, p.dir1⟩, hZ ⟨p.site + e p.dir1, p.dir2⟩,
      hZ ⟨p.site + e p.dir2, p.dir1⟩, hZ ⟨p.site, p.dir2⟩]
  have hS1 : |‖Z ⟨p.site, p.dir1⟩‖ + ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ +
      ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ + ‖Z ⟨p.site, p.dir2⟩‖| ≤ 1 := by
    rw [abs_of_nonneg hS0]
    linarith
  have hq := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hS1)
  have hsq := pow_le_pow_left₀ hS0 hSa 2
  nlinarith

/-- **The chain of the coarse logarithms of a Hermitian field is Hermitian**
(`exists_ball_coarseLogC_fieldStar` level by level): if `coarseLogC` commutes with the adjoint on
the ball of radius `R` of every torus and every level `j ≤ K` of `levelLogCN Z` lies in that ball,
then every level `m ≤ K` of a fine field with `Z⋆ = Z` is Hermitian. -/
theorem fieldStar_levelLogCN_of_norm_lt {L N K : ℕ} [NeZero L] [NeZero N] {R : ℝ}
    (hR : ∀ (M : ℕ) [NeZero M], ∀ W ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) R,
      coarseLogC L M (fieldStar W) = fieldStar (coarseLogC L M W))
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hZ : fieldStar Z = Z)
    (hb : ∀ j, j ≤ K → ‖levelLogCN A L N K Z j‖ < R) {m : ℕ} (hm : m ≤ K) :
    fieldStar (levelLogCN A L N K Z m) = levelLogCN A L N K Z m := by
  induction hm using Nat.decreasingInduction with
  | self => rw [levelLogCN_self]; exact hZ
  | of_succ m hmK ih =>
    rw [levelLogCN_of_lt Z hmK]
    have h := hR (towerSize L N m) (levelLogCN A L N K Z (m + 1))
      (mem_ball_zero_iff.2 (hb (m + 1) hmK))
    exact h.symm.trans (congrArg (coarseLogC L (towerSize L N m)) ih)

omit [Fintype ι] in
/-- **The sup bound of the links bounds the curl**: `‖curl Z (p)‖ ≤ 4 a` if every `‖Z l‖ ≤ a` (no
finiteness of the lattice). -/
theorem norm_curlC_le_four_mul_of_forall_norm_le {X : Type*} [AddCommGroup X] (e : ι → X)
    {Z : LatticeLink X ι → A} {a : ℝ} (hZ : ∀ l, ‖Z l‖ ≤ a) (p : LatticePlaquette X ι) :
    ‖curlC e Z p‖ ≤ 4 * a := by
  rw [curlC_eq_sub]
  have t1 := norm_sub_le (Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + e p.dir1, p.dir2⟩ -
    Z ⟨p.site + e p.dir2, p.dir1⟩) (Z ⟨p.site, p.dir2⟩)
  have t2 := norm_sub_le (Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + e p.dir1, p.dir2⟩)
    (Z ⟨p.site + e p.dir2, p.dir1⟩)
  have t3 := norm_add_le (Z ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩)
  linarith [hZ ⟨p.site, p.dir1⟩, hZ ⟨p.site + e p.dir1, p.dir2⟩,
    hZ ⟨p.site + e p.dir2, p.dir1⟩, hZ ⟨p.site, p.dir2⟩]

/-- **The loops of a level from its plaquettes** (`norm_pathHolonomy_blockLoopWord_sub_one_lt`):
if every plaquette of level `i + 1` of `U` is within `a₀ < ρ / (((d + 1) L)² + 1)` of `1`, the
loops read by the averages of level `i` are within `ρ` of `1`. -/
theorem norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_le {L N K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀)
    (hpl : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) p :
      unitary A) : A) - 1‖ ≤ a₀)
    {ρ : ℝ} (hρ : a₀ < ρ / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
        unitary A) : A) - 1‖ < ρ :=
  norm_pathHolonomy_blockLoopWord_sub_one_lt ha₀ hpl hρ _ _ ht

omit [Fintype ι] in
/-- **A field of one link whose plaquette at that link is not `1`**: on `(ℤ/M)^ι`, `M ≥ 2`, for
directions `μ < ν`, a Hermitian `H ≠ 0` and `0 < a ≤ 1`, the field `X` equal to `(a / ‖H‖) H` on
the link `⟨0, μ⟩` and to `0` elsewhere has links at most `a`, curls at most `4 a`, and the
plaquette `⟨0, μ, ν⟩` of `exp (i X)` is `exp (i (a / ‖H‖) H) ≠ 1` (`argSelfAdjoint_expUnitary`,
`‖(a / ‖H‖) H‖ = a < π`). The links of the field and its plaquette at `⟨0, μ⟩` are of the same
size `a`: this field does not show plaquettes much smaller than the links. -/
theorem exists_single_link_plaquetteHolonomy_ne_one {M : ℕ} [NeZero M] (hM : 2 ≤ M) {μ ν : ι}
    (hμν : μ < ν) {H : selfAdjoint A} (hH : H ≠ 0) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ X : LatticeLink (ι → ZMod M) ι → selfAdjoint A,
      (∀ l, ‖(X l : A)‖ ≤ a) ∧
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ 4 * a) ∧
      plaquetteHolonomy (Pi.single · 1) (expField (fun l ↦ (X l : A))) ⟨0, μ, ν, hμν⟩ ≠ 1 := by
  classical
  have hH0 : 0 < ‖(H : A)‖ := norm_pos_iff.2 fun h ↦ hH (Subtype.ext h)
  have ht0 : 0 < a / ‖(H : A)‖ := div_pos ha hH0
  have htH : a / ‖(H : A)‖ * ‖(H : A)‖ = a := div_mul_cancel₀ a hH0.ne'
  have hnorm : ‖(a / ‖(H : A)‖) • H‖ = a := by
    change ‖(((a / ‖(H : A)‖) • H : selfAdjoint A) : A)‖ = a
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg ht0.le, htH]
  obtain ⟨X, hX⟩ : ∃ X : LatticeLink (ι → ZMod M) ι → selfAdjoint A,
      X = Pi.single ⟨0, μ⟩ ((a / ‖(H : A)‖) • H) := ⟨_, rfl⟩
  have hX0 : X ⟨0, μ⟩ = (a / ‖(H : A)‖) • H := by rw [hX, Pi.single_eq_same]
  have hX1 : ∀ l, l ≠ ⟨0, μ⟩ → X l = 0 := fun l hl ↦ by rw [hX, Pi.single_eq_of_ne hl]
  have hXl : ∀ l, ‖(X l : A)‖ ≤ a := fun l ↦ by
    by_cases hl : l = ⟨0, μ⟩
    · rw [hl, hX0]
      exact le_of_eq hnorm
    · rw [hX1 l hl]
      simp [ha.le]
  refine ⟨X, hXl, fun p ↦ norm_curlC_le_four_mul_of_forall_norm_le _ hXl p, fun h1 ↦ ?_⟩
  have hne2 : (⟨0 + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod M) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have hne3 : (⟨0 + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod M) ι) ≠ ⟨0, μ⟩ := fun h ↦ by
    have h' := congrFun (congrArg LatticeLink.site h) ν
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.single_eq_same] at h'
    have := ZMod.one_eq_zero_iff.1 h'
    omega
  have hne4 : (⟨0, ν⟩ : LatticeLink (ι → ZMod M) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have hone : ∀ l, l ≠ (⟨0, μ⟩ : LatticeLink (ι → ZMod M) ι) →
      expField (fun l ↦ (X l : A)) l = 1 := fun l hl ↦
    Units.ext (by simp [hX1 l hl])
  simp only [plaquetteHolonomy, squareHolonomy] at h1
  rw [hone _ hne2, hone _ hne3, hone _ hne4] at h1
  simp only [inv_one, mul_one] at h1
  have h2 := congrArg Units.val h1
  simp only [coe_expField, hX0, Units.val_one] at h2
  have h3 : selfAdjoint.expUnitary ((a / ‖(H : A)‖) • H) = 1 :=
    Subtype.ext (by rw [selfAdjoint.expUnitary_coe]; exact h2)
  have harg := _root_.argSelfAdjoint_expUnitary
    (hnorm.trans_lt (by linarith [Real.pi_gt_three]))
  rw [h3, ← selfAdjoint.expUnitary_zero,
    _root_.argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)] at harg
  rw [← harg, norm_zero] at hnorm
  exact ha.ne hnorm

variable (A) in
/-- **The level supply along a curved tower** (CMP 98 (127), extract D l.147–149, with the chain of
coarse logarithms and Proposition 2, (51)–(52); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`,
`Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here the fine field is `exp (i X)` with `X` Hermitian, links at
most `η s` and curls at most `η² s`). WEAKER THAN THE PRINT: the fine field is the exponential of a
small Hermitian field (link-small at every level, not only the plaquette bound (52)); `C`, `ρ`,
`s₀` depend on `d`, `L` and `A` (a READING of "depend on d and L only"). BINDERS: `C`, `ρ`, `s₀`
first, then the torus `N`, the depth `K`, the field `X` and `s`: nothing depends on `N`, `K` or
`X`. For `2 ≤ L` and finite-dimensional `A`, with `η = L^{-K}`, `U = exp (i X)` and
`Y_m = levelLogCN X m` (each level the constraint `coarseLogC` of the next, `levelLogCN_of_lt`):
at every level `m ≤ K` the averaged field of `U` is `exp (i Y_m)`, `Y_m` is Hermitian with links at
most `L^{K-m} η C s`, and every plaquette of `exp (i Y_m)` is within the print's
`α_m = 2 (s + 16 s²) (L^{K-m} η)²` of `1`; and the loops read by every level `i < K` are within
`ρ` of `1`, a ball on which `log` is `i` times the argument (the premises `h0` and `hY` of the
composite statements, with `α_m > 0`). -/
theorem exists_levelLogCN_levelHypothesis [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ C ≥ 0, ∃ ρ > 0, (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) ∧
      ∃ s₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (s : ℝ), 0 < s →
      s ≤ s₀ → (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) →
      (∀ m, m ≤ K →
        Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m =
          expField (levelLogCN A L N K (fun l ↦ (X l : A)) m) ∧
        fieldStar (levelLogCN A L N K (fun l ↦ (X l : A)) m) =
          levelLogCN A L N K (fun l ↦ (X l : A)) m ∧
        (∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) m l‖ ≤
          (L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹ * (C * s)) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1)
            (expField (levelLogCN A L N K (fun l ↦ (X l : A)) m)) p : Aˣ) : A) - 1‖ ≤
            2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2) ∧
      ∀ i, i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
  obtain ⟨rC, hrC, C, hC, Hch⟩ := exists_norm_levelLogCN_le_level (ι := ι) A L hL
  obtain ⟨τB, hτB, HB⟩ := exists_toUnits_levelFieldN_eq (ι := ι) A L
  obtain ⟨Rs, hRs, HR⟩ := exists_ball_coarseLogC_fieldStar (ι := ι) (A := A) L
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ,
      q = 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ,
      ρ' = ρ / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨C, hC, ρ, hρ, fun u hu ↦ hball (u : A) (by rwa [Metric.mem_ball, dist_eq_norm]) u rfl,
    min (min rC (1 / 16)) (min (min (Rs / (2 * (C + 1))) (τB / (C + 1)))
      (min (1 / (6 * q + 1)) (ρ' / 8))),
    lt_min (lt_min hrC (by norm_num)) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))),
    fun N K _ hN X s hs hss hXl hXc ↦ ?_⟩
  have hs1 : s ≤ rC := hss.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs16 : s ≤ 1 / 16 := hss.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsR : s ≤ Rs / (2 * (C + 1)) :=
    hss.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hsτ : s ≤ τB / (C + 1) :=
    hss.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsq : s ≤ 1 / (6 * q + 1) :=
    hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsρ : s ≤ ρ' / 8 :=
    hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCsR : C * s < Rs := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 hsR
    nlinarith
  have hCsτ : C * s ≤ τB := by
    have h := (le_div_iff₀ hC1).1 hsτ
    nlinarith
  have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
  have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hch : ∀ j, j ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) j l‖ ≤
      (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ * (C * s) := fun j hj l ↦
    Hch N hN K _ hη0 (fun l ↦ (X l : A)) s hs hs1 hXl hXc j hj
      (pow_sub_mul_inv_pow_le_one hL1 K j) l
  have hchC : ∀ j, j ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) j l‖ ≤ C * s :=
    fun j hj l ↦ (hch j hj l).trans (mul_le_of_le_one_left (mul_nonneg hC hs.le)
      (pow_sub_mul_inv_pow_le_one hL1 K j))
  have hX : fieldStar (fun l ↦ (X l : A)) = fun l ↦ (X l : A) := by
    funext l
    simp only [fieldStar_apply, selfAdjoint.star_val_eq]
  have hherm : ∀ m, m ≤ K → fieldStar (levelLogCN A L N K (fun l ↦ (X l : A)) m) =
      levelLogCN A L N K (fun l ↦ (X l : A)) m := fun m hm ↦
    fieldStar_levelLogCN_of_norm_lt HR _ hX (fun j hj ↦
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hC hs.le)).2 (hchC j hj)).trans_lt hCsR) hm
  have hU : Unitary.toUnits ∘ (fun l ↦ selfAdjoint.expUnitary (X l)) =
      expField (fun l ↦ (X l : A)) := by
    funext l
    refine Units.ext ?_
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, selfAdjoint.expUnitary_coe,
      coe_expField]
  have hlev : ∀ m, m ≤ K →
      Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m =
        expField (levelLogCN A L N K (fun l ↦ (X l : A)) m) := fun m hm ↦
    HB N K (fun l ↦ selfAdjoint.expUnitary (X l)) (levelLogCN A L N K (fun l ↦ (X l : A)))
      (by rw [levelLogCN_self]; exact hU) 0 (fun j _ hj ↦ levelLogCN_of_lt _ hj)
      (fun j _ hj l ↦ (hchC j hj l).trans hCsτ) m (Nat.zero_le m) hm
  have hfine : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (X l)) p :
        unitary A) : A) - 1‖ ≤ (s + 16 * s ^ 2) * (((L : ℝ) ^ K)⁻¹) ^ 2 := fun p ↦ by
    have e1 := val_plaquetteHolonomy_toUnits_comp (A := A) (Pi.single · 1)
      (fun l ↦ selfAdjoint.expUnitary (X l)) p
    rw [hU] at e1
    rw [← e1]
    refine (norm_plaquetteHolonomy_expField_sub_one_le_of_curlC_le (Pi.single · 1) hXl ?_ p
      (hXc p)).trans (le_of_eq (by ring))
    nlinarith
  have hN2 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    have e : (2 * Fintype.card ι + 3) * L = coarsePlaquetteRadius ι L := by
      unfold coarsePlaquetteRadius
      ring
    rw [e]
    exact hN
  have h16 : s + 16 * s ^ 2 ≤ 2 * s := by nlinarith
  have hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      (s + 16 * s ^ 2) ≤ 1 / 3 := by
    rw [← hq]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * q + 1)).1 hsq
    have h2 : q * (s + 16 * s ^ 2) ≤ q * (2 * s) := mul_le_mul_of_nonneg_left h16 hq0
    nlinarith
  have hP : ∀ m, m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m) p : unitary A) : A) -
          1‖ ≤ 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2 :=
    fun m hm p ↦ norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN2 (by positivity)
      hκ hfine hm p
  refine ⟨fun m hm ↦ ⟨hlev m hm, hherm m hm, hch m hm, fun p ↦ ?_⟩, fun i hi c t ht ↦ ?_⟩
  · have e1 := val_plaquetteHolonomy_toUnits_comp (A := A) (Pi.single · 1)
      (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m) p
    rw [hlev m hm] at e1
    rw [e1]
    exact hP m hm p
  · have hsq1 : ((L : ℝ) ^ (K - (i + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_sub_mul_inv_pow_le_one hL1 K (i + 1))
    have h3 : (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - (i + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤
        s + 16 * s ^ 2 := mul_le_of_le_one_right (by positivity) hsq1
    refine norm_pathHolonomy_levelFieldN_sub_one_lt_of_plaquette_le _ (by positivity)
      (hP (i + 1) hi) ?_ c ht
    rw [← hρ']
    nlinarith

variable (A) in
/-- **The composite T2-1′ applied along a curved tower: level plaquettes that are not `1`** (CMP 98
(127)–(133), (150), extract D l.147–221, l.337, on the print's contours `contourFamily`, CMP 109
(0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed —
here the fine field is `exp (i X)`, `X` Hermitian with links at most `η s` and curls at most
`η² s`, `η = L^{-K}`). WEAKER THAN THE PRINT: as `exists_norm_towerNewCoordC_le`; the fine field
is the exponential of a small Hermitian field. A WITNESS of the level hypothesis of
`exists_norm_towerNewCoordC_le` with level plaquettes that are not `1`, which it applies: the level
backgrounds are the print's chain of coarse logarithms `Y_m = levelLogCN X m`, the level plaquette
bounds are the print's `α_m = 2 (s + 16 s²) (L^{K-m} η)² > 0` (Proposition 2), and for every pair
of directions `μ < ν` there is such an `X` whose plaquette `⟨0, μ, ν⟩` of the finest level is not
`1` (`exists_single_link_plaquetteHolonomy_ne_one`). BINDERS: `r, B, C₁′, C, s₀` before the
threshold `M₀`, the torus `N` and the depth `K`; then `s`, `X`, the level `j`, the radius `e₀` and
`Z`. DOES NOT SHOW: that `C₁′ > 0` is needed; plaquettes much smaller than the links; a
background outside the link-small tier. For finite-dimensional nontrivial `A` and `2 ≤ L`, at every
level `m ∈ [j, K]` and every `Z` with `‖Z‖ ≤ e₀` (one of them non-zero): the bridge (150) at
`Y_{m+1}` (for `m < K`), `‖z_m‖ ≤ 2 Λ_m ‖Z‖` ((131)) and `‖z_m − b_m‖ ≤ 2 (8 B / r²) Λ_m² ‖Z‖²`
for every chain `b` of the level linear parts ((130)), `Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`.
-/
theorem exists_norm_towerNewCoordC_le_of_levelLogCN [FiniteDimensional ℂ A] [Nontrivial A]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ C₁' ≥ 0, ∃ C ≥ 0, ∃ s₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
      (∀ μ ν : ι, ∀ hμν : μ < ν,
        ∃ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
          (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) ∧
          (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) ∧
          plaquetteHolonomy (Pi.single · 1) (expField (fun l ↦ (X l : A))) ⟨0, μ, ν, hμν⟩ ≠
            1) ∧
      ∀ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) →
      (∀ m, m ≤ K →
        Unitary.toUnits ∘ levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (X l)) m =
          expField (levelLogCN A L N K (fun l ↦ (X l : A)) m) ∧
        fieldStar (levelLogCN A L N K (fun l ↦ (X l : A)) m) =
          levelLogCN A L N K (fun l ↦ (X l : A)) m ∧
        (∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) m l‖ ≤
          (L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹ * (C * s)) ∧
        0 < 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2 ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1)
            (expField (levelLogCN A L N K (fun l ↦ (X l : A)) m)) p : Aˣ) : A) - 1‖ ≤
            2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2) ∧
      ∀ j : ℕ, ∃ e₀ > 0,
        (∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, Z ≠ 0 ∧ ‖Z‖ ≤ e₀) ∧
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ ≤ e₀ →
        ∀ m, j ≤ m → m ≤ K →
          (m < K → towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) m Z =
            stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m)
              (levelLogCN A L N K (fun l ↦ (X l : A)) (m + 1))
              (towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) (m + 1)
                Z)) ∧
          ‖towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) m Z‖ ≤
            2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * (s + 16 * s ^ 2) *
              ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2)))) * ‖Z‖ ∧
          ∀ b : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A, b K = Z →
            (∀ m', j ≤ m' → m' < K → b m' =
              fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m')
                (levelLogCN A L N K (fun l ↦ (X l : A)) (m' + 1))) 0 (b (m' + 1))) →
            ‖towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) m Z - b m‖ ≤
              2 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι *
                (C₁' * (2 * (s + 16 * s ^ 2) *
                  ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2)))) ^ 2 * ‖Z‖ ^ 2 := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, Hc⟩ :=
    exists_norm_towerNewCoordC_le (ι := ι) A hL
  obtain ⟨C, hC, ρ, hρ, harg, s₀, hs₀, Hlev⟩ := exists_levelLogCN_levelHypothesis (ι := ι) A hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨r, hr, B, hB, C₁', hC₁', C, hC, min s₀ (min (r₀ / (C + 1)) 1),
    lt_min hs₀ (lt_min (by positivity) one_pos),
    fun M₀ hM₀ hM₀4 N K _ hN s hs hss ↦ ⟨fun μ ν hμν ↦ ?_, fun X hXl hXc ↦ ?_⟩⟩
  · have hs1 : s ≤ 1 := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
    have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    have hη2 : ((L : ℝ) ^ K)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
    have hηη : ((L : ℝ) ^ K)⁻¹ * ((L : ℝ) ^ K)⁻¹ ≤ ((L : ℝ) ^ K)⁻¹ :=
      mul_le_of_le_one_left hη0.le hη1
    have hM2 : 2 ≤ towerSize L N K := by
      have h := Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
      rw [towerSize_eq]
      exact le_trans (by omega : 2 ≤ N) h
    have hone : (1 : selfAdjoint A) ≠ 0 := fun h ↦ by
      simpa using congrArg (fun x : selfAdjoint A ↦ (x : A)) h
    obtain ⟨X, hXa, hXc', hne⟩ := exists_single_link_plaquetteHolonomy_ne_one (A := A) hM2 hμν
      hone (a := ((L : ℝ) ^ K)⁻¹ ^ 2 * s / 4) (by positivity)
      (by nlinarith [mul_le_mul hη2 hs1 hs.le zero_le_one])
    refine ⟨X, fun l ↦ (hXa l).trans ?_, fun p ↦ (hXc' p).trans (le_of_eq (by ring)), hne⟩
    nlinarith [mul_le_mul_of_nonneg_right hηη hs.le]
  have hs0 : s ≤ s₀ := hss.trans (min_le_left _ _)
  have hsr : s ≤ r₀ / (C + 1) := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCs : C * s ≤ r₀ := by
    have h := (le_div_iff₀ hC1).1 hsr
    nlinarith
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  obtain ⟨hlevX, hloops⟩ := Hlev N K hN' X s hs hs0 hXl hXc
  have hαpos : ∀ m, 0 < 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2 :=
    fun m ↦ mul_pos (mul_pos two_pos (by positivity))
      (pow_pos (mul_pos (pow_pos hL0 _) (inv_pos.2 (pow_pos hL0 _))) 2)
  refine ⟨fun m hm ↦ ⟨(hlevX m hm).1, (hlevX m hm).2.1, (hlevX m hm).2.2.1, hαpos m,
    (hlevX m hm).2.2.2⟩, fun j ↦ ?_⟩
  have hYr : ∀ m, m ≤ K → ‖levelLogCN A L N K (fun l ↦ (X l : A)) m‖ ≤ r₀ := fun m hm ↦
    (pi_norm_le_iff_of_nonneg hr₀.le).2 fun l ↦ ((hlevX m hm).2.2.1 l).trans
      ((mul_le_of_le_one_left (mul_nonneg hC hs.le)
        (pow_sub_mul_inv_pow_le_one hL1 K m)).trans hCs)
  have hΛ : ∀ a : ℕ, 0 ≤ ∏ l ∈ Ico a K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' *
      (2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2))) :=
    fun a ↦ prod_nonneg fun l _ ↦ by positivity
  obtain ⟨e₀, he₀, he₀ρ, he₀m⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (hΛ j))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hΛ (j + 1))) (pow_pos hL0 2)
    (by positivity : (0 : ℝ) < r / 4)
  refine ⟨e₀, he₀, exists_field_ne_zero_norm_le (towerSize L N K) he₀,
    fun Z hZ m hjm hmK ↦ ?_⟩
  obtain ⟨h1, h2⟩ := he₀m ‖Z‖ (norm_nonneg Z) hZ
  have hZρ : ‖Z‖ < ρ₁ := by linarith
  exact Hc M₀ hM₀ hM₀4 N K hN (fun l ↦ selfAdjoint.expUnitary (X l)) ρ hρ harg j
    (fun i _ hi c t ht ↦ hloops i hi c t ht) (levelLogCN A L N K (fun l ↦ (X l : A)))
    (fun m ↦ 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2)
    (fun m _ hm ↦ ⟨(hlevX m hm).1, (hlevX m hm).2.1, hYr m hm, (hαpos m).le,
      (hlevX m hm).2.2.2⟩) Z ‖Z‖ le_rfl hZρ h1 h2 m hjm hmK

variable (A) in
/-- **The cone form of the composite T2-1′ applied along a curved tower** (CMP 98 (127)–(131),
(150), extract D l.147–197, l.337, on the print's contours `contourFamily`, CMP 109 (0.4); AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed — here the fine
field is `exp (i X)`, `X` Hermitian with links at most `η s` and curls at most `η² s`,
`η = L^{-K}`). WEAKER THAN THE PRINT: as `exists_norm_towerNewCoordC_apply_le_of_cone`; the bounds
of the data are global and read on the backward cone of `c₀`. A WITNESS of the level hypothesis
and of the cone plaquette premise of `exists_norm_towerNewCoordC_apply_le_of_cone`, which it
applies, at the data of `exists_norm_towerNewCoordC_le_of_levelLogCN` (whose first conjunct gives
such an `X` with a plaquette of the finest level `≠ 1`): `Y_m = levelLogCN X m`,
`α_m = 2 (s + 16 s²) (L^{K-m} η)² > 0`. BINDERS: `C₁′, s₀` before the threshold `M₀`, the torus
`N` and the depth `K`; then `s`, `X`, the level `j`, the link `c₀`, the radius `e₀` and `Z`. DOES
NOT SHOW: a background that is link-small only near the cone; that `C₁′ > 0` is needed. At every
link `c` of level `m ∈ [j, K]` of the backward cone of `c₀` and every `Z` with `‖Z‖ ≤ e₀`: the
bridge (150) at `c` (for `m < K`) and `‖z_m(c)‖ ≤ 2 Λ_m ‖Z‖` ((131)). -/
theorem exists_norm_towerNewCoordC_apply_le_of_cone_of_levelLogCN [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ C₁' ≥ 0, ∃ s₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι), ∃ e₀ > 0,
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ‖Z‖ ≤ e₀ →
        ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
          (m < K → towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) m Z c =
            stepChartAt (stepNewAverageUnits contourFamily L) (towerSize L N m)
              (levelLogCN A L N K (fun l ↦ (X l : A)) (m + 1))
              (towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) (m + 1) Z)
                c) ∧
          ‖towerNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l)) m Z c‖ ≤
            2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * (2 * (s + 16 * s ^ 2) *
              ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2)))) * ‖Z‖ := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, Hc⟩ :=
    exists_norm_towerNewCoordC_apply_le_of_cone (ι := ι) A hL
  obtain ⟨C, hC, ρ, hρ, harg, s₀, hs₀, Hlev⟩ := exists_levelLogCN_levelHypothesis (ι := ι) A hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg r)
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨C₁', hC₁', min s₀ (r₀ / (C + 1)), lt_min hs₀ (by positivity),
    fun M₀ hM₀ hM₀4 N K _ hN s hs hss X hXl hXc j c₀ ↦ ?_⟩
  have hs0 : s ≤ s₀ := hss.trans (min_le_left _ _)
  have hsr : s ≤ r₀ / (C + 1) := hss.trans (min_le_right _ _)
  have hCs : C * s ≤ r₀ := by
    have h := (le_div_iff₀ hC1).1 hsr
    nlinarith
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  obtain ⟨hlevX, hloops⟩ := Hlev N K hN' X s hs hs0 hXl hXc
  have hαpos : ∀ m, 0 < 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2 :=
    fun m ↦ mul_pos (mul_pos two_pos (by positivity))
      (pow_pos (mul_pos (pow_pos hL0 _) (inv_pos.2 (pow_pos hL0 _))) 2)
  have hYr : ∀ m, m ≤ K → ‖levelLogCN A L N K (fun l ↦ (X l : A)) m‖ ≤ r₀ := fun m hm ↦
    (pi_norm_le_iff_of_nonneg hr₀.le).2 fun l ↦ ((hlevX m hm).2.2.1 l).trans
      ((mul_le_of_le_one_left (mul_nonneg hC hs.le)
        (pow_sub_mul_inv_pow_le_one hL1 K m)).trans hCs)
  have hΛ : ∀ a : ℕ, 0 ≤ ∏ l ∈ Ico a K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' *
      (2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2))) :=
    fun a ↦ prod_nonneg fun l _ ↦ by positivity
  obtain ⟨e₀, he₀, he₀ρ, he₀m⟩ := exists_pos_le_half_forall_mul_le hρ₁
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (hΛ j))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hΛ (j + 1))) (pow_pos hL0 2)
    (by positivity : (0 : ℝ) < r / 4)
  refine ⟨e₀, he₀, fun Z hZ m hjm hmK c hc ↦ ?_⟩
  obtain ⟨h1, h2⟩ := he₀m ‖Z‖ (norm_nonneg Z) hZ
  have hZρ : ‖Z‖ < ρ₁ := by linarith
  exact Hc M₀ hM₀ hM₀4 N K hN (fun l ↦ selfAdjoint.expUnitary (X l)) ρ hρ harg j
    (fun i _ hi c t ht ↦ hloops i hi c t ht) (levelLogCN A L N K (fun l ↦ (X l : A)))
    (fun m ↦ 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2)
    (fun m _ hm ↦ ⟨(hlevX m hm).1, (hlevX m hm).2.1, hYr m hm, (hαpos m).le⟩) c₀
    (fun m _ hm p _ ↦ (hlevX m hm).2.2.2 p) Z ‖Z‖ (norm_nonneg Z)
    (fun l _ _ ↦ ⟨norm_le_pi_norm Z l, (norm_le_pi_norm Z l).trans_lt hZρ⟩) h1 h2 m hjm hmK c hc

end LatticeGauge
