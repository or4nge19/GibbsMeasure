/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage

/-!
# CMP 109 Theorem 3 on domains, at Bałaban's spaces

The statement that the large-field step consumes (T. Bałaban, CMP 109 (1987) 249, Theorem 3 and
(1.10)–(1.22), on the domain sequences of CMP 119 (1988) 243, (2.23)–(2.31), with the pointed
terms of (2.26)–(2.29) and [CA]'s printed constant): `SmallFieldStepOnDomains ι n`, one `Prop`
with no parameter. Its objects are in `GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep`
(the mixed fields, the small-field action on domains, the action on domains, the classes of the
boundary and `𝐑`-made terms, `domainConstant`), `…LargeField.StepNormalisation` (the pointing,
`IsPointing`) and `…LargeField.BalabanDomains` (the spaces `𝒰^c_j(X, α₀, α₁)`, `balabanDomains`);
the spaces at CMP 119's running radii are `runningBalabanDomains` (here).

**The statement.** In [CA]'s order of choice (Notation 2.3; (H2), (H3); Stages 0–8, the order of
`BalabanParameters`): the Stage-0 letters `p₀`, `q` (all sufficiently large, in this order) and
`κ_R ≥ 17` first, then every odd `L` above a threshold reading them ((H2)); then the barycentre
tolerances `r, ε` of [CA]'s `𝓜`, the separation `ϱ(M)` of the domain sequences, a width `w`, the
cube side `M₁` and separation `R₁ ≥ L` of the maximal domains of the tower condition (iv) (Stage 5),
`κ₀` and
`M(κ)`; for `κ ≥ κ₀`, `M ≥ M(κ)` the constants `c_S, c_G > 0` of (1.12) (Stage 6) and a
threshold `A₁`; for all `A₀ ≥ A₁`, all sufficiently large `C₀` and then `C₁` (the constants of
CMP 119 (2.28)), the constants `ε₀, ε₁, α₀, α₁, E₀, B₀, γ` (Stages 7–8), `γ < 1`, with the
running radii `α_{i,j} = g_j C_i (log g_j⁻²)^q` at most `α_i` for couplings in `]0, γ]`. The
minimal configurations of the small-field set on domains (at `ε₀`) lie in Bałaban's spaces at every
level and localisation domain inside `Ω_{j+1}` (CMP 109 pp. 262–263), and those in the small-field
set at the running thresholds `ε_j = g_j p₀(g_j)` (whose plaquette clauses are the support of CMP
119 (2.17)) lie in the spaces at the running radii (CMP 119 p. 259, (ii)). Then for every tower
and couplings `0 < g_k ≤ γ` there are data `D` of the inductive class on Bałaban's spaces
`balabanDomains … ε₀ R₁ M₁ c_S c_G` (CMP 109 (1.10)–(1.16): conditions (i)–(iii) with cubes of
side `c_S L M` and bound `c_G L M α₀`, and the tower condition (iv)), with the couplings `g_k`,
satisfying (0.20), and a pointing `E` of their terms (`IsPointing`, CMP 119 (2.26)–(2.29): sums,
(i)–(iv) on Bałaban's spaces at the running radii (2.28), covariance (2.29)), such that for every
domain sequence there are boundary data `B`
(`boundaryClass`, on the spaces of `D`) and `𝐑`-made terms `Rm` (`remainderClass`, CMP 119
(2.30)–(2.31), at the running radii) with: after every number `k ≤ K` of steps, at almost every
mixed field `Φ` and every minimal configuration `U` with data `Φ` in the small-field set at the
running thresholds, the action on domains (its windows around the critical configurations
`domainStepCritical`, CMP 119 (3.10)) is the real part of
`domainAction (D.mergeRemainder Rm) + boundaryAction B` plus the **printed constant**
`domainConstant D E Rm w Ω k = ∑_{j<k} E^{(j)}(Ω_{j+1}, Λ_{j+1})`
of [CA] (4.36:eq-label-energy-a), (4.36:eq-step-normalisation-1)–(-2), at the pointing `E`.

**Consequences proved here.** The form at one degree function (`exists_degree`), the form with
an unspecified constant (`exists_const`) and the density form (`smallFieldDensity`, a
fixed-skeleton representation with skeleton `mixedHaar`); real values from the Schwarz completion
are `SmallFieldStepOnDomains.exists_im_eq_zero` (`…LargeField.SchwarzStep`). At the never-large
label with no `𝐑`-made terms the constant is the source's `c_k^src` (`domainConstant_univ`).

**Status.** The statement is owed, not assumed: the consequences take it as a hypothesis (they
are reductions), and it is proved by CMP 109 with CMP 116 (W4.2–W4.7) and the integration identity
of rs20 F2 (R8.27), with the minimiser existence of rs20 §6.3. The β-functions are data of the
class: (0.20) pins `β_{k+1}(g_k)` only, and their definition (1.20)–(1.22) is owed
(`InductiveClass.lean`). This is the plan form (a)–(d) of HT-E: (a) the fluctuation integrals run
over the retained bonds; (b) the terms inside the domains are those of `D`, which does not depend
on `Ω` ([CA] Cor 4.4, localised independence), the rest are boundary terms; (c) the constants do
not depend on `Ω`, `k`, `N`, `K`; (d) the β-functions are those of `D` for every `Ω`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  [Nonempty n]

variable (ι n) in
/-- **Bałaban's spaces at the running radii** `𝒰^♭_j(X) = 𝒰^c_j(X, α_{0,j}, α_{1,j})` (T. Bałaban,
CMP 119 (1988) 243, (2.26)–(2.28), p. 259; [CA] Def. 5.1, raw_II l. 1761–1772): the spaces
`balabanDomains` of level `j` at the radii `α_{i,j} = g_j C_i (log g_j⁻²)^q` of CMP 119 (2.28),
`q₀ = q₁ = q` ([CA] Stage 0), for the couplings `g_j` of the levels. As a function of `g_j` the
radius `α_{i,j}` is `smallFieldThreshold C_i q`, the function `g ↦ g C (log g⁻²)^q` of the
thresholds `ε_j = g_j p₀(g_j)`. -/
noncomputable def runningBalabanDomains (L : ℕ) [NeZero L] (ε₀ ϱ : ℝ) (M₁ cS : ℕ)
    (cG C₀ C₁ : ℝ) (q : ℕ) (g : ℕ → ℝ) (N K M j : ℕ)
    (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) :=
  balabanDomains ι n L ε₀ ϱ M₁ cS cG N K M (smallFieldThreshold C₀ q (g j))
    (smallFieldThreshold C₁ q (g j)) j Xc

omit [DecidableEq ι] in
/-- **The flat pair lies in Bałaban's spaces at the running radii** (the witness of
`runningBalabanDomains`) at couplings `0 < g_j < 1`, positive `C₀, C₁, ε₀, c_G` and cubes, `L ≤ ϱ`
and `M₁ ∣ M L^j`: the pointed terms of `IsPointing` on these spaces are read at the flat pair by
`domainConstant`. -/
theorem one_mem_runningBalabanDomains {L N K : ℕ} [NeZero L] [NeZero N] {ε₀ ϱ cG C₀ C₁ : ℝ}
    {M₁ cS q M j : ℕ} {g : ℕ → ℝ} (hε₀ : 0 < ε₀) (hcG : 0 < cG) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hg : 0 < g j) (hg1 : g j < 1) (hM : 0 < M) (hϱ : (L : ℝ) ≤ ϱ) (hM₁ : M₁ ∣ M * L ^ j)
    (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      runningBalabanDomains ι n L ε₀ ϱ M₁ cS cG C₀ C₁ q g N K M j Xc := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hα₀ := smallFieldThreshold_pos hC₀ q hg hg1
  rw [runningBalabanDomains, balabanDomains_apply]
  exact one_mem_balabanSet hε₀ hα₀ (smallFieldThreshold_pos hC₁ q hg hg1) (by positivity) hϱ hM₁

omit [Nonempty n] in
/-- **The flat field lies in the evaluation set of CMP 119 (2.17)**, the small-field set at the
running plaquette thresholds `ε_j = g_j p₀(g_j)` and the link threshold `ε₀` on the current
`J = D⋆ ξ⁻² π Im ∂U` of CMP 109 (1.8) (the link clause `|J| < ε₀` of CMP 109's space (1.2); (2.17)
bounds plaquettes only), the witness of the support hypothesis of `SmallFieldStepOnDomains`, after
`k` steps, for `A₀ > 0`, `ε₀ > 0` and couplings `0 < g_j < 1` at the layers `j ≤ k`. -/
theorem one_mem_preimage_domainRegularSet_smallFieldThreshold {L N K : ℕ} [NeZero L] {A₀ ε₀ : ℝ}
    (hA₀ : 0 < A₀) (hε₀ : 0 < ε₀) (p₀ : ℕ) {g : ℕ → ℝ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (hg : ∀ j ≤ k, 0 < g j ∧ g j < 1) :
    (1 : LevelField ι n L N K) ∈
      ((domainRegularSet (Pi.single · 1)
          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦ smallFieldThreshold
          A₀ p₀ (g j)) (fun _ ↦ ε₀) Ω k Set.univ).preimage toUnitaryLevelField) :=
  one_mem_preimage_domainRegularSet (fun l ↦ current_one _ _ l) Ω k Set.univ
    (fun j hj ↦ smallFieldThreshold_pos hA₀ p₀ (hg j hj).1 (hg j hj).2) fun _ _ ↦ hε₀

/-- **The small-field threshold grows at most like the coupling**: for `A₀ ≥ 0`, `0 < g ≤ g' < 1`
and `g' ≤ C g`, `ε(g') ≤ C ε(g)`, `ε(g) = g p₀(g)` (`smallFieldThreshold`): `log g⁻²` decreases as
the coupling grows. -/
theorem smallFieldThreshold_le_mul_of_le {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (p : ℕ) {g g' C : ℝ}
    (hg : 0 < g) (hgg' : g ≤ g') (hg' : g' < 1) (hC : g' ≤ C * g) :
    smallFieldThreshold A₀ p g' ≤ C * smallFieldThreshold A₀ p g := by
  have hg'0 : 0 < g' := hg.trans_le hgg'
  have hlog0 : 0 ≤ Real.log (g' ^ 2)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ (by positivity)).2 (by nlinarith))
  have hlog : Real.log (g' ^ 2)⁻¹ ≤ Real.log (g ^ 2)⁻¹ :=
    Real.log_le_log (by positivity) (inv_anti₀ (by positivity) (pow_le_pow_left₀ hg.le hgg' 2))
  have hD : degreeFunction A₀ p g' ≤ degreeFunction A₀ p g :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog p) hA₀
  have hD0 : 0 ≤ degreeFunction A₀ p g' := mul_nonneg hA₀ (pow_nonneg hlog0 p)
  calc smallFieldThreshold A₀ p g' = g' * degreeFunction A₀ p g' := rfl
    _ ≤ (C * g) * degreeFunction A₀ p g := mul_le_mul hC hD hD0 (hg'0.le.trans hC)
    _ = C * smallFieldThreshold A₀ p g := by rw [smallFieldThreshold, mul_assoc]

/-- **The small-field threshold is non-decreasing below `e^{-p}`**: for `A₀ ≥ 0` and
`0 < g ≤ g' ≤ e^{-p}`, `ε(g) ≤ ε(g')`, `ε(g) = g p₀(g) = A₀ g (log g⁻²)^p` (`smallFieldThreshold`):
with `g' = g e^u`, `a = log g'⁻² ≥ 2p`, `(log g⁻²)^p = (a + 2u)^p ≤ (a (1 + u / p))^p ≤ e^u a^p`. -/
theorem smallFieldThreshold_le_of_le {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (p : ℕ) {g g' : ℝ} (hg : 0 < g)
    (hgg' : g ≤ g') (hg' : g' ≤ Real.exp (-p)) :
    smallFieldThreshold A₀ p g ≤ smallFieldThreshold A₀ p g' := by
  have hg'0 : 0 < g' := hg.trans_le hgg'
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log (g' / g) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log (g' ^ 2)⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ Real.log_nonneg ((one_le_div hg).2 hgg')
  have hg'eq : g' = g * Real.exp u := by
    rw [hu, Real.exp_log (div_pos hg'0 hg)]
    field_simp
  have ha2 : 2 * (p : ℝ) ≤ a := by
    have h := Real.log_le_log hg'0 hg'
    rw [Real.log_exp] at h
    rw [ha, Real.log_inv, Real.log_pow]
    push_cast
    linarith
  have hlog : Real.log (g ^ 2)⁻¹ = a + 2 * u := by
    rw [ha, hu, Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow,
      Real.log_div hg'0.ne' hg.ne']
    push_cast
    ring
  have key : (a + 2 * u) ^ p ≤ Real.exp u * a ^ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using Real.one_le_exp hu0
    · have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
      have ha0 : 0 < a := by linarith
      have h1 : a + 2 * u ≤ a * (u / p + 1) := by
        have h : 2 * u ≤ a * (u / p) := by
          rw [mul_div_assoc', le_div_iff₀ hp']
          nlinarith
        linarith
      have he : Real.exp (u / p) ^ p = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      calc (a + 2 * u) ^ p ≤ (a * (u / p + 1)) ^ p := pow_le_pow_left₀ (by positivity) h1 p
        _ ≤ (a * Real.exp (u / p)) ^ p := pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha0.le) p
        _ = Real.exp u * a ^ p := by rw [mul_pow, he, mul_comm]
  calc smallFieldThreshold A₀ p g = A₀ * (g * (a + 2 * u) ^ p) := by
        rw [smallFieldThreshold, degreeFunction, hlog]
        ring
    _ ≤ A₀ * (g * (Real.exp u * a ^ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hg.le) hA₀
    _ = smallFieldThreshold A₀ p g' := by
        rw [smallFieldThreshold, degreeFunction, ← ha, hg'eq]
        ring

/-- **Along a coupling flow with bounded increments of `g⁻²` the running plaquette thresholds
`ε_j L^{-2j}` are non-increasing up to the horizon `k`** (the witness of the plaquette hypothesis
of `mem_domainRegularSet_iff` after `k` steps at the evaluation set of CMP 119 (2.17),
`(fun j ↦ g_j p₀(g_j), fun _ ↦ ε₀)`): for `L ≥ 2`, `A₀ ≥ 0`, couplings `0 < g_j < 1` for
`j ≤ k` with `g_j⁻² = g_{j+1}⁻² + β_j` and `2 β_j g_j² ≤ 1` for `j < k` (a run of `k` steps of
Bałaban's flow `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)`; asked for every `j ∈ ℕ` these hypotheses are
contradictory once `β_j ≥ c > 0`, `g_j⁻²` turning negative, so the horizon is forced). A step
with `0 ≤ β_j` at most doubles the coupling, so
`g_{j+1} p₀(g_{j+1}) ≤ L² g_j p₀(g_j)`; a step with `β_j < 0` (the coupling decreases, as a
one-loop window `λ (j - i) - 2 c₂ ≤ g_i⁻² - g_j⁻²` with `λ < 2 c₂` allows) is covered when
`g_j ≤ e^{-p}`, below which the threshold is non-decreasing (`smallFieldThreshold_le_of_le`). -/
theorem antitoneOn_smallFieldThreshold_mul_levelSpacing_sq {L : ℕ} (hL : 2 ≤ L) {A₀ : ℝ}
    (hA₀ : 0 ≤ A₀) (p : ℕ) {k : ℕ} {g β : ℕ → ℝ} (hg : ∀ j ≤ k, 0 < g j)
    (hg1 : ∀ j ≤ k, g j < 1) (hflow : ∀ j < k, (g j ^ 2)⁻¹ = (g (j + 1) ^ 2)⁻¹ + β j)
    (hneg : ∀ j < k, β j < 0 → g j ≤ Real.exp (-p)) (hβg : ∀ j < k, 2 * β j * g j ^ 2 ≤ 1) :
    AntitoneOn (fun j ↦ smallFieldThreshold A₀ p (g j) * levelSpacing L j ^ 2) (Set.Iic k) := by
  refine antitoneOn_of_succ_le Set.ordConnected_Iic fun j _ _ hj1 ↦ ?_
  rw [Order.succ_eq_add_one] at hj1 ⊢
  have hjk : j < k := Set.mem_Iic.1 hj1
  have hgj := hg j hjk.le
  have hgj1 := hg (j + 1) hj1
  have hg1j := hg1 j hjk.le
  have hg1j1 := hg1 (j + 1) hj1
  have hflowj := hflow j hjk
  have hnegj := hneg j hjk
  have hβgj := hβg j hjk
  have ha : 0 < g j ^ 2 := by have := hgj; positivity
  have hb : 0 < g (j + 1) ^ 2 := by have := hgj1; positivity
  have hflow' : (g (j + 1) ^ 2)⁻¹ = (g j ^ 2)⁻¹ - β j := by linarith [hflowj]
  have hL2 : (2 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hε : smallFieldThreshold A₀ p (g (j + 1)) ≤
      (L : ℝ) ^ 2 * smallFieldThreshold A₀ p (g j) := by
    by_cases hβj : 0 ≤ β j
    · -- the coupling grows: `g_j ≤ g_{j+1}`
      have hle : g j ≤ g (j + 1) := by
        have h : (g (j + 1) ^ 2)⁻¹ ≤ (g j ^ 2)⁻¹ := by linarith
        have := (inv_le_inv₀ hb ha).1 h
        nlinarith [hgj, hgj1]
      -- and at most doubles: `g_{j+1}² ≤ 2 g_j²`
      have h2 : g (j + 1) ≤ 2 * g j := by
        have h1 : (g (j + 1) ^ 2)⁻¹ * g j ^ 2 = 1 - β j * g j ^ 2 := by
          rw [hflow', sub_mul, inv_mul_cancel₀ ha.ne']
        have h3 : 1 / 2 ≤ (g (j + 1) ^ 2)⁻¹ * g j ^ 2 := by rw [h1]; linarith [hβgj]
        have h4 : g (j + 1) ^ 2 * ((g (j + 1) ^ 2)⁻¹ * g j ^ 2) = g j ^ 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
        have hab : g (j + 1) ^ 2 ≤ 2 * g j ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left h3 hb.le]
        nlinarith [hgj, hgj1]
      exact smallFieldThreshold_le_mul_of_le hA₀ p (hgj) hle (hg1j1)
        (h2.trans (mul_le_mul_of_nonneg_right hL2 (hgj).le))
    · -- the coupling decreases, below `e^{-p}` where the threshold is non-decreasing
      have hlt : g (j + 1) ≤ g j := by
        have h : (g j ^ 2)⁻¹ ≤ (g (j + 1) ^ 2)⁻¹ := by linarith
        have := (inv_le_inv₀ ha hb).1 h
        nlinarith [hgj, hgj1]
      have hε0 : 0 ≤ smallFieldThreshold A₀ p (g j) :=
        mul_nonneg (hgj).le (mul_nonneg hA₀ (pow_nonneg (Real.log_nonneg
          ((one_le_inv₀ ha).2 (by nlinarith [hgj, hg1j]))) p))
      calc smallFieldThreshold A₀ p (g (j + 1)) ≤ smallFieldThreshold A₀ p (g j) :=
            smallFieldThreshold_le_of_le hA₀ p (hgj1) hlt (hnegj (lt_of_not_ge hβj))
        _ ≤ (L : ℝ) ^ 2 * smallFieldThreshold A₀ p (g j) :=
            le_mul_of_one_le_left hε0 (by linarith)
  have hL0 : (0 : ℝ) < L := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hη : levelSpacing L (j + 1) = levelSpacing L j * (L : ℝ)⁻¹ := by
    simp only [levelSpacing, pow_succ, mul_inv]
  have hη0 : 0 ≤ levelSpacing L j ^ 2 := by positivity
  rw [hη, mul_pow]
  calc smallFieldThreshold A₀ p (g (j + 1)) * (levelSpacing L j ^ 2 * (L : ℝ)⁻¹ ^ 2)
      = smallFieldThreshold A₀ p (g (j + 1)) * (L : ℝ)⁻¹ ^ 2 * levelSpacing L j ^ 2 := by ring
    _ ≤ smallFieldThreshold A₀ p (g j) * levelSpacing L j ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hη0
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [hε]

variable (ι n) in
/-- **CMP 109 Theorem 3 on domains, at Bałaban's spaces, with the printed constant** (the
statement the large-field step consumes; `G = SU(n)`, `d = #ι`), in [CA]'s order of choice ((H2),
(H3); Stages 0–8; a letter may read every earlier one, Def. `2.3:def-order-table`). For **all
sufficiently large** integers `p₀`, then **all sufficiently large** exponents `q = q₀ = q₁` of the
running radii (CMP 119 (2.28): "integers greater than 1"; [CA] Stage 0, floors such as
`q ≥ p₀ + 7r + 1`), and **every** exponent `κ_R ≥ 17` of CMP 119 (2.31) (Stage 0, chosen before
`L`: [CA] raw_I l. 1346–1367; "`κ₀` can be chosen arbitrarily large", CMP 119 p. 260) there is
`L₀` such that for **every odd** `L ≥ L₀` ((H2)) there are the barycentre
tolerances `r, ε` of the block average (CMP 109 (0.12)), with an admissible threshold, such that
for **every** admissible threshold `ω` of [CA]'s extended block average `𝓜` (`ω_M(L)`, fixed with
`L`: [CA] I:L808–811, `IsBarycentricThreshold`) there are a separation `ϱ(M)` of the domain
sequences, a width `w`, the cube side `M₁ > 0` and the separation `R₁ ≥ L` of the maximal domains
of the tower condition (iv) (CMP 109 p. 262, "`R = R₁`"; [CA] Stage 5), and `κ₀`, `M(κ)` of
Theorem 3, such that for `κ ≥ κ₀`, `M ≥ M(κ)` there are the constants `c_S, c_G > 0` of (1.12)
(cubes of side `c_S L M`, bound `c_G L M α₀`; [CA] Stage 6) and `A₁ > 0` such that for **all**
`A₀ ≥ A₁` (Stage 7), for **all sufficiently large** `C₀` and then **all sufficiently large** `C₁`
(the constants of CMP 119 (2.28), "sufficiently large positive numbers", [CA] Def. 5.1's
`C^{(2.28)}_i`, raw_II l. 1764–1782; chosen as in [CA] Stage 7, raw_I l. 1601–1611, `C₀` upward
with floors by multiples of `A₀, A₁`, then `C₁ > 2B₃²O(1)MC₀`) there are
`ε₀, ε₁, α₀, α₁` of Theorem 3, the energy constant `E₀`, a boundary constant `B₀` and a ceiling
`0 < γ < 1` with the following properties. **The running radii do not exceed the absolute ones**
([CA] Stage 8, raw_I l. 1665–1667, `sup_{x ≥ γ⁻²} C_i x^{-1/2} (log x)^q ≤ α_i`): at every coupling
`0 < g ≤ γ`, `α_i(g) = g C_i (log g⁻²)^q ≤ α_i`. **The minimal
configurations lie in the domains** (CMP 109 pp. 262–263, after (1.17): "the minimal
configurations `U_j` satisfying the bound `|∂U_j - 1| < ε₀ ξ²` with `ε₀` sufficiently small,
satisfy the above conditions"): on every tower and domain sequence, after `k` steps, for every
minimal configuration `U` of the small-field set on domains (at the constant thresholds `ε₀`, the
space `𝔘_k(ε₀)` of CMP 109 (1.2) with the current `J` of (1.8)) with mixed data `Φ` and every
level `j + 1 ≤ k`, the pair `(U, J_{j+1}(U))` (`realPair`) lies in `𝒰^c_{j+1}(X, α₀, α₁)` for
every localisation domain `X` lying `w` layers inside `Ω_{j+1}`: every pair at which
`domainAction` evaluates a term of `D` or `B` lies in that term's domain. **At the running
thresholds the minimal configurations lie in the spaces at the running radii** (CMP 119 p. 259,
(ii): the analytic function on `U_j(X, α_{0,j}, α_{1,j})` is an extension of the term, (I.1.9), so
the configurations of the density lie in that space): for couplings `0 < g_k ≤ γ`, if such a `U`
also lies in the evaluation set of CMP 119 (2.17), the small-field set at the running plaquette
thresholds `ε_j = g_j p₀(g_j)` of the layers and the link threshold `ε₀` (`domainRegularSet` at
`(fun j ↦ smallFieldThreshold A₀ p₀ (g j), fun _ ↦ ε₀)`; on the minimal configurations its
condition is the plaquette bound of (2.17) alone, `mem_domainRegularSet_iff_of_mem`), its
pairs lie in
`𝒰^♭_{j+1}(X) = 𝒰^c_{j+1}(X, α_{0,j+1}, α_{1,j+1})` (`runningBalabanDomains`): every pair at
which `domainAction` evaluates an `𝐑`-made term lies in that term's domain. Further, with the
degree function `p₀(g) = A₀ (log g⁻²)^{p₀}` ([CA] Notation `4.36:not-flow-thresholds`), whose
threshold `ε_j = g_j p₀(g_j)` (`smallFieldThreshold`, CMP 119 (2.4)) is the gauge-fixing cutoff
of the step `j`, for every tower over `(ℤ/N)^ι` with finest level `K` and couplings `0 < g_k ≤ γ`:
some data `D` of the inductive class on Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` (`balabanDomains`), with
the couplings `g_k`, satisfying (0.20), and a pointing `E` of their terms (`IsPointing`, CMP 119
(2.26)–(2.29), on Bałaban's spaces at the running radii `α_{i,j} = g_j C_i (log g_j⁻²)^q`,
`runningBalabanDomains`) have the following property for every domain sequence `Ω`
(`IsDomainSequence` with separation `ϱ(M)`): there are boundary data `B` in `boundaryClass` with the
couplings `g_k` and `𝐑`-made terms `Rm` in `remainderClass` (CMP 119 (2.30)–(2.31)) at the running
radii such that after `k ≤ K` steps, at almost every mixed field `Φ`, the small-field action on
domains of [CA]'s block average `𝓜` at `(r, ε, ω)` (`torusSpecialUnitaryExtendedBlockAverageMap`,
[CA] I:L815–842: its mixed data, its windows around the critical configurations
`domainStepCritical`, the `V^{(k)}` of CMP 119 (3.10), whose averaged contour variables are the
means (0.10) in `sl(n, ℂ)`, no tolerance) is the
real part of `domainAction
(D.mergeRemainder Rm) + boundaryAction B` plus the printed constant `domainConstant D E Rm w Ω k` at
every minimal configuration `U` with `𝓜`-data `Φ` in that evaluation set (CMP 119 (2.18) holds
where its characteristic functions (2.17) do not vanish; witness
`one_mem_preimage_domainRegularSet_smallFieldThreshold`). This clause carries [CA]'s printed
constant and reads [CA]'s `𝓜`; the two containment clauses are CMP 109's and CMP 119's and read
the double-contour average (0.4), which both admit (CMP 109 after (0.12): "both definitions are
equally good for our purposes"; CMP 119 Introduction: "any averaging operation"; Divergences
DEF-AVERAGE-BRANCH). The printed
floors on the free-upward letters `p₀`, `q`, `A₀`, `C₀`, `C₁` are absorbed by the thresholds `P₀`,
`Q₀`, `A₁`, `C₀'`, `C₁'`. Owed (see the module documentation); nothing here assumes
it.

**The (0.20) conjunct defines `β` only pointwise.** The β-functions of `inductiveClass` are data
(`C^∞` on `[0, γ]`, no defining relation), so `g_k⁻² = g_{k+1}⁻² + β_{k+1}(g_k)` only fixes
`β_{k+1}` at the point `g_k`: the statement is made for EVERY sequence `0 < g_k ≤ γ` and does not
pin Bałaban's coupling flow; under it `layerCoupling D j = g₀⁻²` at every layer
(`layerCoupling_eq_of_flow`), so the layer coefficients of `domainAction` carry no β. The flow is
(0.20) with `β_{k+1}` defined by (1.20)–(1.22), owed on a family of tori (`inductiveClass`;
Divergences DEF-B (B2)). The same holds of its forms `exists_degree`, `exists_const`,
`smallFieldDensity` and `exists_im_eq_zero`.

**The radii.** The pointing and the `𝐑`-made terms are read on the running radii, as in the
source: CMP 119 (2.26)–(2.28) (p. 259) for the pointed terms, (2.30)–(2.31) (p. 260, "the
properties (i)–(iii) formulated above") for the terms `R^{(j)}`; [CA] Def. 5.1 reads its marginal
families on `𝒰^♭_j` (raw_II l. 1758–1773, 1871–1872). The pointing enters the statement through
`domainConstant` at the flat pair, which lies in these spaces (`one_mem_runningBalabanDomains`).
The classes of `D` and `B` are read on `𝒰^c_j(X, α₀, α₁)` at the absolute radii `α₀, α₁` of
CMP 109 (1.11)–(1.18), those of [CA]'s class `𝔹_k` (raw_II l. 1891–1892). The minimal
configurations are those of CMP 109's space `𝔘_k(ε₀)` (1.2) at the one absolute `ε₀` (CMP 119
(2.12) minimises over CMP 102b's regular class (2), which bounds `D⋆∂U`, not `J`; Divergences
T1-J-BRIDGE: `mem_domainRegularSet_current_of_isDomainMinimiser`); the
identity is stated on the evaluation set of (2.17), the small-field set at the running plaquette
thresholds `ε_j = g_j p₀(g_j)` and the link threshold `ε₀`, where the second containment conjunct
puts the pairs in `𝒰^♭_j(X)`, so the `𝐑`-made terms are evaluated only where their class pins
them. (2.17) (p. 257) bounds plaquettes only; the current clauses `|J_{L^{-j}}(U)(b)| < ε₀` are
those of CMP 109 (1.2), (1.8), which every minimal configuration here satisfies, so on the minimal
configurations the set is the plaquette bound of (2.17) (`mem_domainRegularSet_iff_of_mem`).
CMP 119 reads (2.17) on the local backgrounds `U_{j,□}(V_j)` of the cubes of each annulus
`Ω_j ∖ Ω_{j+1}` (CMP 119 (2.16); CMP 122 (1.3)–(1.4)); the identity reads it on the global
minimal configuration `U` (owed: the local backgrounds as a carrier function, Divergences DEF-B
(2)).
[CA] Theorem 0 (i-a) (raw_I l. 2563–2567) asserts `U^c_j(X, α₀, α₁)` for **each** localised term
of CMP 119 (2.18), the `𝐑`-made terms included, which is more than CMP 119 (2.30) supplies
(Divergences DEF-B). -/
def SmallFieldStepOnDomains : Prop :=
  ∃ P₀ : ℕ, ∀ p₀ ≥ P₀, ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ κR ≥ (17 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, Odd L →
    ∀ [NeZero L],
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ (∃ ω, IsBarycentricThreshold ι n L r ε ω) ∧
    ∀ ω, IsBarycentricThreshold ι n L r ε ω →
    ∃ (ϱ : ℕ → ℝ) (w M₁ : ℕ) (R₁ κ₀ : ℝ) (Mκ : ℝ → ℕ),
      (∀ M, 0 ≤ ϱ M) ∧ 0 < M₁ ∧ (L : ℝ) ≤ R₁ ∧ 0 < κ₀ ∧
    ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∃ (cS : ℕ) (cG A₁ : ℝ), 0 < cS ∧ 0 < cG ∧ 0 < A₁ ∧ ∀ A₀ ≥ A₁,
    ∃ C₀' > (0 : ℝ), ∀ C₀ ≥ C₀', ∃ C₁' > (0 : ℝ), ∀ C₁ ≥ C₁',
    ∃ ε₀ ε₁ α₀ α₁ E₀ B₀ γ : ℝ, 0 < ε₀ ∧ 0 < ε₁ ∧ 0 < α₀ ∧ 0 < α₁ ∧ 0 < γ ∧ γ < 1 ∧
    (∀ x, 0 < x → x ≤ γ → smallFieldThreshold C₀ q x ≤ α₀ ∧ smallFieldThreshold C₁ q x ≤ α₁) ∧
    (∀ (N : ℕ) [NeZero N] (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M (ϱ M) Ω → ∀ k ≤ K,
      ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U : LevelField ι n L N K),
        IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω k))
          (((domainRegularSet (Pi.single · 1)
              (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
              ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)) Φ U →
        ∀ j < k, ∀ Xc, IsLocalizationDomain _ Xc → IsDomainInterior w (j + 1) Ω Xc →
          realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1)
            (toUnitaryLevelField U) ∈
              balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁ (j + 1) Xc) ∧
    (∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
      ∀ k ≤ K, ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U : LevelField ι n L N K),
        IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω k))
          (((domainRegularSet (Pi.single · 1)
              (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
              ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)) Φ U →
        U ∈ ((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
            smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
            Set.univ).preimage toUnitaryLevelField) →
        ∀ j < k, ∀ Xc, IsLocalizationDomain _ Xc → IsDomainInterior w (j + 1) Ω Xc →
          realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1)
            (toUnitaryLevelField U) ∈
              runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M (j + 1) Xc) ∧
    ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
      ∃ D ∈ inductiveClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
          (Matrix.tracelessPartCLM n) (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁)
          κ E₀ γ K,
        ∃ E : PointedTerms ι (Matrix n n ℂ) L N K M,
          IsPointing (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (Matrix.tracelessPartCLM n)
            (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κ E₀ γ E D ∧
        (∀ k ≤ K, D.coupling k = g k) ∧
        (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
        ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
        ∃ B ∈ boundaryClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁) κ B₀ γ K,
          (∀ k ≤ K, B.coupling k = g k) ∧
          ∃ Rm ∈ remainderClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κR κ γ K w Ω D,
          ∀ k ≤ K, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
            ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                (fun U i b ↦ mixedData (truncatedDomains Ω k) U i b
                  fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
                (((domainRegularSet (Pi.single · 1)
                    (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun
                    _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)) Φ U →
              U ∈ ((domainRegularSet (Pi.single · 1)
                  (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                  smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                  Set.univ).preimage toUnitaryLevelField) →
              domainSmallFieldAction ε₀ (smallFieldThreshold A₀ p₀) ε₁ g Ω k Φ
                (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
                (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
                    (D.mergeRemainder Rm) w Ω k (toUnitaryLevelField U) +
                  boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                    (toUnitaryLevelField U)).re + domainConstant D E Rm w Ω k : ℝ) : EReal)

/-- **The small-field step on domains at one degree function** ([CA]'s free letters at their
thresholds: `p₀ = P₀ + 1`, `κ_R = 17`, `A₀ = A₁`), for every odd `L ≥ L₀`. -/
theorem SmallFieldStepOnDomains.exists_degree (h : SmallFieldStepOnDomains ι n) :
    ∃ (p₀ q : ℕ) (κR : ℝ) (L₀ : ℕ), 0 < p₀ ∧ 1 < q ∧ 0 < κR ∧ ∀ L ≥ L₀, Odd L → ∀ [NeZero L],
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ (∃ ω, IsBarycentricThreshold ι n L r ε ω) ∧
    ∀ ω, IsBarycentricThreshold ι n L r ε ω →
    ∃ (ϱ : ℕ → ℝ) (w M₁ : ℕ) (R₁ κ₀ : ℝ) (Mκ : ℝ → ℕ),
      (∀ M, 0 ≤ ϱ M) ∧ 0 < M₁ ∧ (L : ℝ) ≤ R₁ ∧ 0 < κ₀ ∧
      ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∃ (cS : ℕ) (cG A₀ C₀ C₁ ε₀ ε₁ α₀ α₁ E₀ B₀ γ : ℝ), 0 < cS ∧
        0 < cG ∧ 0 < A₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧ 0 < α₀ ∧ 0 < α₁ ∧ 0 < γ ∧ γ < 1 ∧
      (∀ x, 0 < x → x ≤ γ → smallFieldThreshold C₀ q x ≤ α₀ ∧ smallFieldThreshold C₁ q x ≤ α₁) ∧
      (∀ (N : ℕ) [NeZero N] (K : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K M (ϱ M) Ω → ∀ k ≤ K,
        ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U : LevelField ι n L N K),
          IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω k))
            (((domainRegularSet (Pi.single · 1)
                (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
                ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)) Φ U →
          ∀ j < k, ∀ Xc, IsLocalizationDomain _ Xc → IsDomainInterior w (j + 1) Ω Xc →
            realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1)
              (toUnitaryLevelField U) ∈
                balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁ (j + 1) Xc) ∧
      (∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
        ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
        ∀ k ≤ K, ∀ (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U : LevelField ι n L N K),
          IsMinimalConfiguration levelWilsonAction (mixedData (truncatedDomains Ω k))
            (((domainRegularSet (Pi.single · 1)
                (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦
                ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)) Φ U →
          U ∈ ((domainRegularSet (Pi.single · 1)
              (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
              smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
              Set.univ).preimage toUnitaryLevelField) →
          ∀ j < k, ∀ Xc, IsLocalizationDomain _ Xc → IsDomainInterior w (j + 1) Ω Xc →
            realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1)
              (toUnitaryLevelField U) ∈
                runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M (j + 1) Xc) ∧
      ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
        ∃ D ∈ inductiveClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (Matrix.tracelessPartCLM n) (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁)
            κ E₀ γ K,
          ∃ E : PointedTerms ι (Matrix n n ℂ) L N K M,
            IsPointing (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (Matrix.tracelessPartCLM n)
              (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κ E₀ γ E D ∧
          (∀ k ≤ K, D.coupling k = g k) ∧
          (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
          ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
          ∃ B ∈ boundaryClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁) κ B₀ γ K,
            (∀ k ≤ K, B.coupling k = g k) ∧
            ∃ Rm ∈ remainderClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κR κ γ K w Ω D,
            ∀ k ≤ K, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
              ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                  (fun U i b ↦ mixedData (truncatedDomains Ω k) U i b
                    fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
                  (((domainRegularSet (Pi.single · 1)
                      (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀)
                      (fun _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField))
                      Φ U →
                U ∈ ((domainRegularSet (Pi.single · 1)
                    (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                    smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                    Set.univ).preimage toUnitaryLevelField)
                    →
                domainSmallFieldAction ε₀ (smallFieldThreshold A₀ p₀) ε₁ g Ω k Φ
                  (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
                  (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
                      (D.mergeRemainder Rm) w Ω k (toUnitaryLevelField U) +
                    boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                      (toUnitaryLevelField U)).re + domainConstant D E Rm w Ω k : ℝ) : EReal) := by
  obtain ⟨P₀, h⟩ := h
  obtain ⟨Q₀, h⟩ := h (P₀ + 1) (Nat.le_succ P₀)
  obtain ⟨L₀, h⟩ := h (Q₀ + 2) (by omega) 17 le_rfl
  refine ⟨P₀ + 1, Q₀ + 2, 17, L₀, Nat.succ_pos P₀, by omega, by norm_num, fun L hL hodd _ ↦ ?_⟩
  obtain ⟨r, ε, hr, hε, hω, h⟩ := h L hL hodd
  refine ⟨r, ε, hr, hε, hω, fun ω hω ↦ ?_⟩
  obtain ⟨ϱ, w, M₁, R₁, κ₀, Mκ, hϱ, hM₁, hR₁, hκ₀, h⟩ := h ω hω
  refine ⟨ϱ, w, M₁, R₁, κ₀, Mκ, hϱ, hM₁, hR₁, hκ₀, fun κ hκ M hM ↦ ?_⟩
  obtain ⟨cS, cG, A₁, hcS, hcG, hA₁, h⟩ := h κ hκ M hM
  obtain ⟨C₀, hC₀, h⟩ := h A₁ le_rfl
  obtain ⟨C₁, hC₁, h⟩ := h C₀ le_rfl
  obtain ⟨ε₀, ε₁, α₀, α₁, E₀, B₀, γ, h1, h2, h3, h4, h5, h⟩ := h C₁ le_rfl
  exact ⟨cS, cG, A₁, C₀, C₁, ε₀, ε₁, α₀, α₁, E₀, B₀, γ, hcS, hcG, hA₁, hC₀, hC₁, h1, h2, h3, h4,
    h5, h⟩

/-- **The small-field step on domains up to a constant** (the `∃ c` form of
`SmallFieldStepOnDomains.exists_degree`, with the pointing, the constant `domainConstant`, the
ceiling of the running radii and the two containments of the minimal configurations in the
domains forgotten). -/
theorem SmallFieldStepOnDomains.exists_const (h : SmallFieldStepOnDomains ι n) :
    ∃ (p₀ q : ℕ) (κR : ℝ) (L₀ : ℕ), 0 < p₀ ∧ 1 < q ∧ 0 < κR ∧ ∀ L ≥ L₀, Odd L → ∀ [NeZero L],
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ (∃ ω, IsBarycentricThreshold ι n L r ε ω) ∧
    ∀ ω, IsBarycentricThreshold ι n L r ε ω →
    ∃ (ϱ : ℕ → ℝ) (w M₁ : ℕ) (R₁ κ₀ : ℝ) (Mκ : ℝ → ℕ),
      (∀ M, 0 ≤ ϱ M) ∧ 0 < M₁ ∧ (L : ℝ) ≤ R₁ ∧ 0 < κ₀ ∧
      ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∃ (cS : ℕ) (cG A₀ C₀ C₁ ε₀ ε₁ α₀ α₁ E₀ B₀ γ : ℝ), 0 < cS ∧
        0 < cG ∧ 0 < A₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < ε₀ ∧ 0 < ε₁ ∧ 0 < α₀ ∧ 0 < α₁ ∧ 0 < γ ∧
      ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
        ∃ D ∈ inductiveClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (Matrix.tracelessPartCLM n) (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁)
            κ E₀ γ K,
          (∀ k ≤ K, D.coupling k = g k) ∧
          (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
          ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
          ∃ B ∈ boundaryClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁) κ B₀ γ K,
            (∀ k ≤ K, B.coupling k = g k) ∧
            ∃ Rm ∈ remainderClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κR κ γ K w Ω D,
            ∀ k ≤ K, ∃ c : ℝ, ∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
              ∀ U : LevelField ι n L N K, IsMinimalConfiguration levelWilsonAction
                  (fun U i b ↦ mixedData (truncatedDomains Ω k) U i b
                    fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
                  (((domainRegularSet (Pi.single · 1)
                      (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀)
                      (fun _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField))
                      Φ U →
                U ∈ ((domainRegularSet (Pi.single · 1)
                    (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                    smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                    Set.univ).preimage toUnitaryLevelField)
                    →
                domainSmallFieldAction ε₀ (smallFieldThreshold A₀ p₀) ε₁ g Ω k Φ
                  (fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) =
                  (((domainAction (Matrix.tracelessPartCLM n) (normalizedWilsonEnergy n)
                      (D.mergeRemainder Rm) w Ω k (toUnitaryLevelField U) +
                    boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                      (toUnitaryLevelField U)).re + c : ℝ) : EReal) := by
  obtain ⟨p₀, q, κR, L₀, hp₀, hq, hκR, h⟩ := h.exists_degree
  refine ⟨p₀, q, κR, L₀, hp₀, hq, hκR, fun L hL hodd _ ↦ ?_⟩
  obtain ⟨r, ε, h3, h4, hω, h⟩ := h L hL hodd
  refine ⟨r, ε, h3, h4, hω, fun ω hω ↦ ?_⟩
  obtain ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h5, hM₁, hR₁, h6, h⟩ := h ω hω
  refine ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h5, hM₁, hR₁, h6, fun κ hκ M hM ↦ ?_⟩
  obtain ⟨cS, cG, A₀, C₀, C₁, ε₀, ε₁, α₀, α₁, E₀, B₀, γ, hcS, hcG, hA, hC₀, hC₁, h1, h2, h3, h4,
    h5, -, -, -, -, h⟩ := h κ hκ M hM
  refine ⟨cS, cG, A₀, C₀, C₁, ε₀, ε₁, α₀, α₁, E₀, B₀, γ, hcS, hcG, hA, hC₀, hC₁, h1, h2, h3, h4,
    h5, fun N _ K g hg ↦ ?_⟩
  obtain ⟨D, hD, E, -, hDg, hβ, hΩ⟩ := h N K g hg
  refine ⟨D, hD, hDg, hβ, fun Ω hΩs ↦ ?_⟩
  obtain ⟨B, hB, hBg, Rm, hRm, hk⟩ := hΩ Ω hΩs
  exact ⟨B, hB, hBg, Rm, hRm, fun k hkK ↦ ⟨_, hk k hkK⟩⟩

/-- **The small-field half of the step in representation form** (HT-E from HT-D): the statement
`SmallFieldStepOnDomains` read as a density, in the same order of choice. For data `D` with a
pointing `E` of their terms, boundary data `B` and `𝐑`-made terms `Rm`, after `k ≤ K` steps and
for every selection `U(Φ)` of minimal configurations, the absolutely continuous part of the
small-field measure on domains, cut to the mixed fields `Φ` with `U(Φ)` in the small-field set at
the running thresholds `ε_j = g_j p₀(g_j)` (CMP 119 (2.17) on the plaquettes), is
`mixedHaar.withDensity (exp (Re (domainAction (D.mergeRemainder Rm) + boundaryAction B)(U(Φ))
+ domainConstant D E Rm w Ω k))` cut to the same fields: a fixed-skeleton representation with
skeleton `mixedHaar` and a positive weight, with the printed constant. -/
theorem SmallFieldStepOnDomains.smallFieldDensity (h𝒮 : SmallFieldStepOnDomains ι n) :
    ∃ P₀ : ℕ, ∀ p₀ ≥ P₀, ∃ Q₀ : ℕ, ∀ q ≥ Q₀, ∀ κR ≥ (17 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, Odd L →
      ∀ [NeZero L],
      ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ (∃ ω, IsBarycentricThreshold ι n L r ε ω) ∧
      ∀ ω, IsBarycentricThreshold ι n L r ε ω →
      ∃ (ϱ : ℕ → ℝ) (w M₁ : ℕ) (R₁ κ₀ : ℝ) (Mκ : ℝ → ℕ),
        (∀ M, 0 ≤ ϱ M) ∧ 0 < M₁ ∧ (L : ℝ) ≤ R₁ ∧ 0 < κ₀ ∧
      ∀ κ ≥ κ₀, ∀ M ≥ Mκ κ, ∃ (cS : ℕ) (cG A₁ : ℝ), 0 < cS ∧ 0 < cG ∧ 0 < A₁ ∧ ∀ A₀ ≥ A₁,
      ∃ C₀' > (0 : ℝ), ∀ C₀ ≥ C₀', ∃ C₁' > (0 : ℝ), ∀ C₁ ≥ C₁',
      ∃ ε₀ ε₁ α₀ α₁ E₀ B₀ γ : ℝ, 0 < ε₀ ∧ 0 < ε₁ ∧ 0 < α₀ ∧ 0 < α₁ ∧ 0 < γ ∧ γ < 1 ∧
      (∀ x, 0 < x → x ≤ γ → smallFieldThreshold C₀ q x ≤ α₀ ∧ smallFieldThreshold C₁ q x ≤ α₁) ∧
      ∀ (N : ℕ) [NeZero N] (K : ℕ) (g : ℕ → ℝ), (∀ k ≤ K, 0 < g k ∧ g k ≤ γ) →
        ∃ D ∈ inductiveClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
            (Matrix.tracelessPartCLM n) (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁)
            κ E₀ γ K,
          ∃ E : PointedTerms ι (Matrix n n ℂ) L N K M,
            IsPointing (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (Matrix.tracelessPartCLM n)
              (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κ E₀ γ E D ∧
          (∀ k ≤ K, D.coupling k = g k) ∧
          (∀ k < K, (g k ^ 2)⁻¹ = (g (k + 1) ^ 2)⁻¹ + D.beta (k + 1) (g k)) ∧
          ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K M (ϱ M) Ω →
          ∃ B ∈ boundaryClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (balabanDomains ι n L ε₀ R₁ M₁ cS cG N K M α₀ α₁) κ B₀ γ K,
            (∀ k ≤ K, B.coupling k = g k) ∧
            ∃ Rm ∈ remainderClass (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
              (runningBalabanDomains ι n L ε₀ R₁ M₁ cS cG C₀ C₁ q g N K M) κR κ γ K w Ω D,
            ∀ k ≤ K, ∀ U : MixedField ι n L N K (truncatedDomains Ω k) → LevelField ι n L N K,
              (∀ᵐ Φ ∂(mixedHaar ι n L N K (truncatedDomains Ω k)),
                IsMinimalConfiguration levelWilsonAction
                  (fun U i b ↦ mixedData (truncatedDomains Ω k) U i b
                    fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j))
                  (((domainRegularSet (Pi.single · 1)
                      (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀)
                      (fun _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField))
                  Φ (U Φ)) →
              (mixedHaar ι n L N K (truncatedDomains Ω k)).withDensity
                  ({Φ | U Φ ∈
                      ((domainRegularSet (Pi.single · 1)
                          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                          smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                          Set.univ).preimage toUnitaryLevelField)}.indicator
                  ((domainSmallFieldMeasure ε₀ (smallFieldThreshold A₀ p₀) ε₁ g Ω k
                      fun j ↦ torusSpecialUnitaryExtendedBlockAverageMap r ε ω L
                        (towerSize L N j)).rnDeriv
                    (mixedHaar ι n L N K (truncatedDomains Ω k)))) =
                (mixedHaar ι n L N K (truncatedDomains Ω k)).withDensity
                  ({Φ | U Φ ∈
                      ((domainRegularSet (Pi.single · 1)
                          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦
                          smallFieldThreshold A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
                          Set.univ).preimage toUnitaryLevelField)}.indicator fun Φ ↦
                  ENNReal.ofReal (Real.exp ((domainAction (Matrix.tracelessPartCLM n)
                      (normalizedWilsonEnergy n) (D.mergeRemainder Rm) w Ω k
                        (toUnitaryLevelField (U Φ)) +
                    boundaryAction (Matrix.tracelessPartCLM n) B w Ω k
                      (toUnitaryLevelField (U Φ))).re + domainConstant D E Rm w Ω k))) := by
  obtain ⟨P₀, h⟩ := h𝒮
  refine ⟨P₀, fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨Q₀, h⟩ := h p₀ hp₀
  refine ⟨Q₀, fun q hq κR hκR ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h q hq κR hκR
  refine ⟨L₀, fun L hL hodd _ ↦ ?_⟩
  obtain ⟨r, ε, h7, h8, hω, h⟩ := h L hL hodd
  refine ⟨r, ε, h7, h8, hω, fun ω hω ↦ ?_⟩
  obtain ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h9, hM₁, hR₁, hκ₀, h⟩ := h ω hω
  refine ⟨ϱ, w, M₁, R₁, κ₀, Mκ, h9, hM₁, hR₁, hκ₀, fun κ hκ M hM ↦ ?_⟩
  obtain ⟨cS, cG, A₁, hcS, hcG, hA₁, h⟩ := h κ hκ M hM
  refine ⟨cS, cG, A₁, hcS, hcG, hA₁, fun A₀ hA₀ ↦ ?_⟩
  obtain ⟨C₀', hC₀', h⟩ := h A₀ hA₀
  refine ⟨C₀', hC₀', fun C₀ hC₀ ↦ ?_⟩
  obtain ⟨C₁', hC₁', h⟩ := h C₀ hC₀
  refine ⟨C₁', hC₁', fun C₁ hC₁ ↦ ?_⟩
  obtain ⟨ε₀, ε₁, α₀, α₁, E₀, B₀, γ, h1, h2, h3, h4, h5, h6, h7, -, -, h⟩ := h C₁ hC₁
  refine ⟨ε₀, ε₁, α₀, α₁, E₀, B₀, γ, h1, h2, h3, h4, h5, h6, h7, fun N _ K g hg ↦ ?_⟩
  obtain ⟨D, hD, E, hE, hDg, hβ, hΩ⟩ := h N K g hg
  refine ⟨D, hD, E, hE, hDg, hβ, fun Ω hΩs ↦ ?_⟩
  obtain ⟨B, hB, hBg, Rm, hRm, hk⟩ := hΩ Ω hΩs
  refine ⟨B, hB, hBg, Rm, hRm, fun k hkK U hU ↦ ?_⟩
  refine withDensity_congr_ae ?_
  filter_upwards [hk k hkK, hU] with Φ hΦ hUΦ
  classical
  by_cases hS : U Φ ∈
      ((domainRegularSet (Pi.single · 1)
          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun j ↦ smallFieldThreshold
          A₀ p₀ (g j)) (fun _ ↦ ε₀) (truncatedDomains Ω k) k Set.univ).preimage toUnitaryLevelField)
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hS, ↓reduceIte]
    exact rnDeriv_eq_ofReal_exp_of_log_eq (hΦ (U Φ) hUΦ hS)
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hS, ↓reduceIte]

end LatticeGauge.LargeField
