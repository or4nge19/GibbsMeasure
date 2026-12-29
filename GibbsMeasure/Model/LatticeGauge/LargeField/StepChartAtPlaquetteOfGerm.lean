/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockPairGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.PairChartOfGerm

/-!
# The one-step hypotheses at a background from a germ at the flat field

T. Bałaban, CMP 98 (1985) 17, (109), (121)–(125), (139)–(140), Proposition 3. A one-step average
enters `IsStepChartAtPlaquette` through its values near the flat field on ONE torus `(ℤ/LN)^ι`,
`N ≥ 4`: at a background with small plaquettes on the double block the comb gauge brings the pair
of the background and the field near the flat pair, and the double block is read on the fixed torus.

* `exists_isStepChartAtPlaquette_of_germ`: a normalised step whose root average is, near such
  backgrounds, the exponential of a germ `g` in the comb gauge has the bundle, with constants fixed
  before the volume, the background and the coarse link.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology
open scoped Real

namespace LatticeGauge

local notation "𝐁[" L ", " μ "]" => integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
  (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : _ → ℤ) ν')

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The one-step hypotheses at backgrounds with small plaquettes, from a germ at the flat field**
(CMP 98 (109), (121)–(125), (139)–(140), Proposition 3). Let `g` be analytic at `0` on the fine
fields of one torus `N ≥ 4`, `g 0 = 0`, with linear part `linearAverageC`. There are `r`, `B`, `α₀`,
`C₁′` such that every step
`S(V₀, V)_c = exp (-ν(c₋)) R(V₀|_c, V|_c) exp (ν(c₊))` satisfies `IsStepChartAtPlaquette`, for every
threshold `M₀`. Here `ν` is the relative contour average (105) of `V` at `V₀`, `V|_c` is the field
on the double block of `c` read on the fixed torus and `1` off it, and the root `R` is any function
which, at unitary backgrounds `W₀` with plaquettes within `α₁` of `1` on the double block of
`(0, μ)` and at `W = e^{iz} W₀`, `‖z‖ < r₁`, is `h(c₋)⁻¹ exp (i g(X)) h(c₊)`, `h` the comb gauge of
`W₀` and `X = -i log W^h` on the double block, `0` off it. -/
theorem exists_isStepChartAtPlaquette_of_germ {N : ℕ} [NeZero N] (h4 : 4 ≤ N)
    {g : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hlin : ∀ w, fderiv ℂ g 0 w = linearAverageC L N w)
    {ρ : ι → (M : ℕ) → (ι → ZMod M) → LatticeLink (ι → ZMod (L * N)) ι →
      LatticeLink (ι → ZMod (L * M)) ι}
    (hρD : ∀ (μ : ι) (M : ℕ) [NeZero M] (z : ι → ZMod M),
      ∀ l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩,
        ρ μ M z l ∈ LargeField.doubleBlockLinks L M ⟨z, μ⟩)
    (hρ : ∀ (μ : ι) (M : ℕ) (z : ι → ZMod M) (v : ι → ℤ) (ν : ι), v ∈ 𝐁[L, μ] →
      v + Pi.single ν 1 ∈ 𝐁[L, μ] →
        ρ μ M z ⟨torusBlockCenter L N 0 + ZMod.torusCast (L * N) v, ν⟩ =
          ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) v, ν⟩)
    {r₁ α₁ : ℝ} (hr₁ : 0 < r₁) (hα₁ : 0 < α₁) :
    ∃ r B α₀ C₁' : ℝ, 0 ≤ B ∧ 0 ≤ C₁' ∧ ∀ (M₀ : ℕ)
      (R : ι → (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) →
        (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) → Aˣ),
      (∀ (μ : ι) (W₀ : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
        (h : (ι → ZMod (L * N)) → unitary A), h = combGauge (univ : Finset ι).toList
          (ZMod.torusCast (L * N) fun κ ↦ (L : ℤ) * ((0 : ι → ZMod N) κ).val) W₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = 0 ∨
            torusBlockIndex L N x = 0 + Pi.single μ 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) W₀ p : unitary A) : A) - 1‖ ≤ α₁) →
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) r₁,
          R μ (Unitary.toUnits ∘ W₀) (expField z * (Unitary.toUnits ∘ W₀)) =
            (Unitary.toUnits (h (torusBlockCenter L N 0)))⁻¹ *
              expUnit (I • g (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then
                -(I • localLog ℂ A ((gaugeTransform LatticeLink.site
                  (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
                  (expField z * (Unitary.toUnits ∘ W₀)) l : Aˣ) : A)) else 0) ⟨0, μ⟩) *
              Unitary.toUnits (h (torusBlockCenter L N (0 + Pi.single μ 1)))) →
      IsStepChartAtPlaquette L M₀ (fun M V₀ V c ↦
        expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
            (torusBlockCenter L M c.site)) *
          R c.dir (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
              V₀ (ρ c.dir M c.site l) else 1)
            (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
              V (ρ c.dir M c.site l) else 1) *
          expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
            (torusBlockCenter L M (c.target (Pi.single · 1))))) r B α₀ C₁' := by
  classical
  have h3 : 3 ≤ N := by omega
  obtain ⟨ρc, hρc, _C, -, hconj⟩ := exists_localLog_conj A
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ι → (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) → Aˣ, ∀ μ V₀ V, S₀ μ V₀ V =
      expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
          (torusBlockCenter L N (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι).site)) *
        expUnit (I • g (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, μ⟩ then
          -(I • localLog ℂ A (V l : A)) else 0) ⟨0, μ⟩) *
        expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
          (torusBlockCenter L N
            ((⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι).target (Pi.single · 1)))) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  choose T rT hrT hT hTan hTle hTcl hTder using fun μ ↦
    exists_pairChart_of_germ hg hg0 hlin ⟨0, μ⟩ (hS₀ μ) hρc
  obtain ⟨r₂, hr₂, hr₂T⟩ : ∃ r₂ > 0, ∀ μ, r₂ ≤ rT μ := by
    have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ μ, s < rT μ :=
      Filter.eventually_all.2 fun μ ↦ (eventually_lt_nhds (hrT μ)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨s, hs0, fun μ ↦ (hs μ).le⟩
  obtain ⟨r₃, hr₃, H3⟩ := exists_combGauge_pair_of_plaquette_le (ι := ι) A L
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (r₂ / 4) (min r₃ r₁) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min (by positivity) (lt_min hr₃ hr₁)
  have hrr₂ : r ≤ r₂ / 4 := hr ▸ min_le_left _ _
  have hrr₃ : r ≤ r₃ := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = min α₁ (r / (Kc + 1)) := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := hα₀ ▸ lt_min hα₁ (by positivity)
  have hKα : ∀ α : ℝ, 0 ≤ α → α ≤ α₀ → Kc * α ≤ r := fun α hα hαα₀ ↦ by
    have h1 : α * (Kc + 1) ≤ r := (le_div_iff₀ (by positivity)).1
      (hαα₀.trans (hα₀ ▸ min_le_right _ _))
    nlinarith
  have hL0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
    have := NeZero.pos L
    positivity
  refine ⟨r, 1, α₀, 8 * 1 / r₂ ^ 2 * Kc * (L : ℝ) ^ Fintype.card ι, zero_le_one, by positivity,
    fun M₀ R hR ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ,
      S = fun M V₀ V c ↦
        expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
            (torusBlockCenter L M c.site)) *
          R c.dir (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
              V₀ (ρ c.dir M c.site l) else 1)
            (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
              V (ρ c.dir M c.site l) else 1) *
          expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
            (torusBlockCenter L M (c.target (Pi.single · 1)))) := ⟨_, rfl⟩
  rw [← hS]
  -- the step at a background with small plaquettes is the pair chart in the comb gauge
  have key : ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (c : LatticeLink (ι → ZMod M) ι) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ (h : (ι → ZMod (L * N)) → unitary A) (Y : LatticeLink (ι → ZMod (L * N)) ι → A)
        (K : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * N)) ι → A)),
        (V₀ = 1 → h = 1) ∧ ‖Y‖ ≤ Kc * α ∧
        (∀ z l, K z l = if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          (h l.site : A) * z (ρ c.dir M c.site l) * ((star (h l.site) : unitary A) : A) else 0) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c =
            (Unitary.toUnits (h (torusBlockCenter L N 0)))⁻¹ *
              S₀ c.dir (expField Y) (expField (K z) * expField Y) *
              Unitary.toUnits (h (torusBlockCenter L N (0 + Pi.single c.dir 1))) := by
    intro M _ V₀ c α hα hαα₀ hp
    set D := LargeField.doubleBlockLinks L N (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι) with hD
    obtain ⟨W₀, hW₀⟩ : ∃ W₀ : LatticeLink (ι → ZMod (L * N)) ι → unitary A,
        ∀ l, W₀ l = if l ∈ D then V₀ (ρ c.dir M c.site l) else 1 := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (L * M)) ι → A) →
        LatticeLink (ι → ZMod (L * N)) ι → A,
        ∀ z l, P z l = if l ∈ D then z (ρ c.dir M c.site l) else 0 := ⟨_, fun _ _ ↦ rfl⟩
    have hrd₀ : (fun l ↦ if l ∈ D then (Unitary.toUnits ∘ V₀) (ρ c.dir M c.site l) else 1) =
        Unitary.toUnits ∘ W₀ := funext fun l ↦ by
      change _ = Unitary.toUnits (W₀ l)
      rw [hW₀]
      split_ifs
      · rfl
      · exact (map_one _).symm
    have hrd : ∀ z, (fun l ↦ if l ∈ D then
        (expField z * (Unitary.toUnits ∘ V₀)) (ρ c.dir M c.site l) else 1) =
        expField (P z) * (Unitary.toUnits ∘ W₀) := fun z ↦ by
      rw [← hrd₀]
      funext l
      change _ = expField (P z) l *
        (if l ∈ D then (Unitary.toUnits ∘ V₀) (ρ c.dir M c.site l) else 1)
      by_cases hl : l ∈ D
      · rw [ite_eq_left hl, ite_eq_left hl, Pi.mul_apply]
        congr 1
        exact Units.ext (by rw [coe_expField, coe_expField, hP, ite_eq_left hl])
      · rw [ite_eq_right hl, ite_eq_right hl, mul_one]
        exact Units.ext (by
          rw [coe_expField, hP, ite_eq_right hl, smul_zero, NormedSpace.exp_zero,
            Units.val_one])
    have hpN : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = 0 ∨
          torusBlockIndex L N x = 0 + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) W₀ p : unitary A) : A) - 1‖ ≤ α := fun p hpD ↦ by
      obtain ⟨q, hq, hpq⟩ := exists_plaquette_of_read h3 (hρ c.dir M c.site) (W := W₀) (V := V₀)
        (fun l hl ↦ (hW₀ l).trans (ite_eq_left hl)) p hpD
      rw [hpq]
      exact hp q hq
    obtain ⟨h, hh⟩ : ∃ h : (ι → ZMod (L * N)) → unitary A, h = combGauge (univ : Finset ι).toList
        (ZMod.torusCast (L * N) fun κ ↦ (L : ℤ) * ((0 : ι → ZMod N) κ).val) W₀ := ⟨_, rfl⟩
    have hKα' : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) = Kc * α := by
      rw [hKc, mul_assoc]
    obtain ⟨Y, -, hYn, hred⟩ := H3 N h4 ⟨0, c.dir⟩ W₀ h hh α hα
      (by rw [hKα']; exact (hKα α hα hαα₀).trans hrr₃) hpN
    obtain ⟨K, hK⟩ : ∃ K : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (L * N)) ι → A), ∀ z l, K z l = if l ∈ D then
          (h l.site : A) * z (ρ c.dir M c.site l) * ((star (h l.site) : unitary A) : A) else 0 :=
      ⟨ContinuousLinearMap.pi fun l ↦ if l ∈ D then
          ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
            ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
              (ContinuousLinearMap.proj (ρ c.dir M c.site l)) else 0, fun z l ↦ by
        by_cases hl : l ∈ D <;> simp [hl, mul_assoc]⟩
    refine ⟨h, Y, K, fun hV ↦ ?_, hKα' ▸ hYn, hK, fun z hz ↦ ?_⟩
    · have hW1 : W₀ = 1 := funext fun l ↦ by rw [hW₀, hV, Pi.one_apply, Pi.one_apply, ite_self]
      rw [hh, hW1]
      exact funext fun x ↦ pathHolonomy_one _ _ _
    have hPz : P z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) r := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hz))
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦ ?_
      rw [hP]
      split_ifs
      · exact norm_le_pi_norm z _
      · simp
    have hKz : (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
        (h l.site : A) * P z l * ((star (h l.site) : unitary A) : A)) = K z := funext fun l ↦ by
      rw [hK, hP]
      split_ifs
      · rfl
      · rw [mul_zero, zero_mul]
    obtain ⟨hgt, hνc⟩ := hred (P z) (ball_subset_ball hrr₃ hPz)
    rw [hKz] at hgt hνc
    have hνM := relativeLogAverageUnits_eq_of_box_pair (V := Unitary.toUnits ∘ V₀)
      (W := expField z * (Unitary.toUnits ∘ V₀)) (V' := Unitary.toUnits ∘ W₀)
      (W' := expField (P z) * (Unitary.toUnits ∘ W₀)) c (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι)
      rfl fun v ν hv hv' ↦ by
        have hl : (⟨torusBlockCenter L N 0 + ZMod.torusCast (L * N) v, ν⟩ :
            LatticeLink (ι → ZMod (L * N)) ι) ∈ D :=
          mem_doubleBlockLinks_torusBlockCenter_add 0 c.dir hv hv'
        rw [← hrd z, ← hrd₀]
        dsimp only
        rw [ite_eq_left hl, ite_eq_left hl, hρ c.dir M c.site v ν hv hv']
        exact ⟨rfl, rfl⟩
    have hα₁' : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = 0 ∨
          torusBlockIndex L N x = 0 + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) W₀ p : unitary A) : A) - 1‖ ≤ α₁ := fun p hpD ↦
      (hpN p hpD).trans (hαα₀.trans (hα₀ ▸ min_le_left _ _))
    have hRz := hR c.dir W₀ h hh hα₁' (P z) (ball_subset_ball hrr₁ hPz)
    have hcut : (fun l ↦ if l ∈ D then -(I • localLog ℂ A ((gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (expField (P z) * (Unitary.toUnits ∘ W₀)) l : Aˣ) : A)) else 0) =
        fun l ↦ if l ∈ D then -(I • localLog ℂ A ((expField (K z) * expField Y) l : A)) else 0 :=
      funext fun l ↦ by
        by_cases hl : l ∈ D
        · rw [ite_eq_left hl, ite_eq_left hl, hgt l hl]
        · rw [ite_eq_right hl, ite_eq_right hl]
    rw [hcut] at hRz
    rw [hS]
    dsimp only
    rw [hνM.1, hνM.2, hrd₀, hrd z, hRz, hνc _ (Or.inl rfl), hνc _ (Or.inr rfl), neg_units_conj,
      expUnit_units_conj, expUnit_units_conj, hS₀, ← hD]
    simp only [LatticeLink.target]
    group
  -- the chart at such a background
  have hchart : ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (c : LatticeLink (ι → ZMod M) ι) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ (h : (ι → ZMod (L * N)) → unitary A) (Y : LatticeLink (ι → ZMod (L * N)) ι → A)
        (K : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * N)) ι → A)),
        (V₀ = 1 → h = 1) ∧ ‖Y‖ ≤ Kc * α ∧
        (∀ z l, K z l = if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          (h l.site : A) * z (ρ c.dir M c.site l) * ((star (h l.site) : unitary A) : A) else 0) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          (Y, K z) ∈ ball (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
            (LatticeLink (ι → ZMod (L * N)) ι → A)) (rT c.dir) ∧
          ‖((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
            (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A) - 1‖ < ρc ∧
          -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
              (expField z * (Unitary.toUnits ∘ V₀)) c *
              (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
            ((star (h (torusBlockCenter L N 0)) : unitary A) : A) * T c.dir (Y, K z) *
              (h (torusBlockCenter L N 0) : A) := by
    intro M _ V₀ c α hα hαα₀ hp
    obtain ⟨h, Y, K, hh1, hYn, hK, hSz⟩ := key M V₀ c α hα hαα₀ hp
    refine ⟨h, Y, K, hh1, hYn, hK, fun z hz ↦ ?_⟩
    have hKn : ‖K z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun l ↦ by
      rw [hK]
      split_ifs
      · rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
        exact norm_le_pi_norm z _
      · simp
    have hmem : (Y, K z) ∈ ball (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)) (rT c.dir) := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      have hz' := mem_ball_zero_iff.1 hz
      have h1 := hr₂T c.dir
      have h2 := hYn.trans (hKα α hα hαα₀)
      constructor <;> dsimp only <;> linarith
    have h0 := hSz 0 (mem_ball_self hr0)
    rw [map_zero, expField_zero, expField_zero, one_mul, one_mul] at h0
    obtain ⟨u, hu⟩ : ∃ u : Aˣ, u = (Unitary.toUnits (h (torusBlockCenter L N 0)))⁻¹ := ⟨_, rfl⟩
    have hq : S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ =
        u * (S₀ c.dir (expField Y) (expField (K z) * expField Y) *
          (S₀ c.dir (expField Y) (expField Y))⁻¹) * u⁻¹ := by
      rw [hSz z hz, h0, hu]
      group
    have hucoe : (u : A) = ((star (h (torusBlockCenter L N 0)) : unitary A) : A) := by
      rw [hu, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv]
    have hucoe' : ((u⁻¹ : Aˣ) : A) = (h (torusBlockCenter L N 0) : A) := by
      rw [hu, inv_inv, Unitary.val_toUnits_apply]
    have hcl := hTcl c.dir (Y, K z) hmem
    have huu : ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1 := by
      rw [hu, ← map_inv]
      exact norm_toUnits_mul_norm_inv_le_one _
    refine ⟨hmem, ?_, ?_⟩
    · rw [hq]
      have e : ((u * (S₀ c.dir (expField Y) (expField (K z) * expField Y) *
          (S₀ c.dir (expField Y) (expField Y))⁻¹) * u⁻¹ : Aˣ) : A) - 1 =
          (u : A) * (((S₀ c.dir (expField Y) (expField (K z) * expField Y) *
            (S₀ c.dir (expField Y) (expField Y))⁻¹ : Aˣ) : A) - 1) * ((u⁻¹ : Aˣ) : A) := by
        rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
      rw [e, hucoe, hucoe', CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      exact hcl
    · rw [hq, Units.val_mul, Units.val_mul, (hconj _ hcl).2.2 u (lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) huu) hcl), hucoe, hucoe', hT]
      rw [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  have hKsup : ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι)
      (h : (ι → ZMod (L * N)) → unitary A) (w : LatticeLink (ι → ZMod (L * M)) ι → A)
      (Kw : LatticeLink (ι → ZMod (L * N)) ι → A),
      (∀ l, Kw l = if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
        (h l.site : A) * w (ρ c.dir M c.site l) * ((star (h l.site) : unitary A) : A) else 0) →
      ‖Kw‖ ≤ ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ ∧
      ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L N x = 0),
          ∑ t ∈ range L, ‖Kw ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ =
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ := by
    intro M _ c h w Kw hKw
    have hn : ∀ l ∈ LargeField.doubleBlockLinks L N (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι),
        ‖Kw l‖ = ‖w (ρ c.dir M c.site l)‖ := fun l hl ↦ by
      rw [hKw, ite_eq_left hl, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    refine ⟨(pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun l ↦ ?_, ?_⟩
    · by_cases hl : l ∈ LargeField.doubleBlockLinks L N
          (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι)
      · rw [hn l hl]
        exact single_le_sum (f := fun l ↦ ‖w l‖) (fun _ _ ↦ norm_nonneg _)
          (hρD c.dir M c.site l hl)
      · rw [hKw, ite_eq_right hl, norm_zero]
        exact sum_nonneg fun _ _ ↦ norm_nonneg _
    · have h := lineSum_eq_of_box (A := ℂ) (fun l ↦ ((‖Kw l‖ : ℝ) : ℂ))
        (fun l ↦ ((‖w l‖ : ℝ) : ℂ)) (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι) c rfl
        fun v ν hv hv' ↦ by
          rw [hn _ (mem_doubleBlockLinks_torusBlockCenter_add 0 c.dir hv hv'),
            hρ c.dir M c.site v ν hv hv']
      exact_mod_cast h
  have hprod : ∀ (Y y : LatticeLink (ι → ZMod (L * N)) ι → A),
      ((Y, y) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)) = (Y, 0) + (0, y) := fun Y y ↦ by simp
  have han : ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (c : LatticeLink (ι → ZMod M) ι),
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
      AnalyticOnNhd ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) (ball 0 r) := by
    intro M _ V₀ c hp z hz
    obtain ⟨h, Y, K, -, -, -, hQ⟩ := hchart M V₀ c α₀ hα₀0.le le_rfl hp
    have h1 : AnalyticAt ℂ (fun z' : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (Y, K z')) z :=
      analyticAt_const.prod (K.analyticAt z)
    have h2 : AnalyticAt ℂ (fun z' ↦ T c.dir (Y, K z')) z :=
      (hTan c.dir _ (hQ z hz).1).comp_of_eq h1 rfl
    have h3 : AnalyticAt ℂ (fun z' ↦
        ((star (h (torusBlockCenter L N 0)) : unitary A) : A) * T c.dir (Y, K z') *
          (h (torusBlockCenter L N 0) : A)) z := (analyticAt_const.mul h2).mul analyticAt_const
    refine h3.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using (hQ z' hz').2.2.symm
  have hle : ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (c : LatticeLink (ι → ZMod M) ι),
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        ‖-(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))‖ ≤ 1 := by
    intro M _ V₀ c hp z hz
    obtain ⟨h, Y, K, -, -, -, hQ⟩ := hchart M V₀ c α₀ hα₀0.le le_rfl hp
    rw [(hQ z hz).2.2, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hTle c.dir _ (hQ z hz).1
  have hexp : ∀ (M : ℕ) [NeZero M] (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (c : LatticeLink (ι → ZMod M) ι),
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α₀) →
      ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        NormedSpace.exp (localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
          (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
          ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
            (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A) := by
    intro M _ V₀ c hp z hz
    obtain ⟨h, Y, K, -, -, -, hQ⟩ := hchart M V₀ c α₀ hα₀0.le le_rfl hp
    exact (hconj _ (hQ z hz).2.1).1
  have hcg : ∀ (M : ℕ) [NeZero M] (V₀ V₀' V V' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
      (c : LatticeLink (ι → ZMod M) ι),
      (∀ l ∈ LargeField.doubleBlockLinks L M c, V₀ l = V₀' l ∧ V l = V' l) →
        S M V₀ V c = S M V₀' V' c := by
    intro M _ V₀ V₀' V V' c hc
    have hν := relativeLogAverageUnits_eq_of_box_pair (V := V₀) (W := V) (V' := V₀') (W' := V')
      c c rfl fun v ν hv hv' ↦
        hc _ (mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := M) c.site c.dir hv hv')
    have hrd : ∀ U U' : LatticeLink (ι → ZMod (L * M)) ι → Aˣ,
        (∀ l ∈ LargeField.doubleBlockLinks L M c, U l = U' l) →
        (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          U (ρ c.dir M c.site l) else 1) =
        fun l ↦ if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          U' (ρ c.dir M c.site l) else 1 := fun U U' hU ↦ funext fun l ↦ by
      by_cases hl : l ∈ LargeField.doubleBlockLinks L N
          (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι)
      · rw [ite_eq_left hl, ite_eq_left hl, hU _ (hρD c.dir M c.site l hl)]
      · rw [ite_eq_right hl, ite_eq_right hl]
    rw [hS]
    dsimp only
    rw [hν.1, hν.2, hrd V₀ V₀' fun l hl ↦ (hc l hl).1, hrd V V' fun l hl ↦ (hc l hl).2]
  -- the flat background
  have h1u : ∀ M : ℕ, Unitary.toUnits ∘
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) = 1 := fun M ↦
    funext fun _ ↦ map_one _
  have hp1 : ∀ (M : ℕ) (p : LatticePlaquette (ι → ZMod (L * M)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) p : unitary A) : A) - 1‖ ≤ 0 :=
    fun M p ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hflat : ∀ (M : ℕ) [NeZero M] (c : LatticeLink (ι → ZMod M) ι),
      S M 1 1 c = 1 ∧ ∃ K : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * N)) ι → A),
        (∀ z l, K z l = if l ∈ LargeField.doubleBlockLinks L N ⟨0, c.dir⟩ then
          z (ρ c.dir M c.site l) else 0) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
          -(I • localLog ℂ A (S M 1 (expField z) c : A)) = T c.dir (0, K z) := by
    intro M _ c
    obtain ⟨h, Y, K, hh, hYn, hK, hSz⟩ := key M 1 c 0 le_rfl hα₀0.le fun p _ ↦ hp1 M p
    have hh1 : h = 1 := hh rfl
    have hY0 : Y = 0 := norm_le_zero_iff.1 (hYn.trans_eq (mul_zero _))
    have hS₀1 : S₀ c.dir 1 1 = 1 := by
      have hz : (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦
          if l ∈ LargeField.doubleBlockLinks L N (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι) then
            -(I • localLog ℂ A
              (((1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) l : Aˣ) : A)) else 0) = 0 :=
        funext fun l ↦ by
          rw [Pi.one_apply, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero, neg_zero, ite_self,
            Pi.zero_apply]
      rw [hS₀, hz, hg0, relativeLogAverageUnits_self, relativeLogAverageUnits_self, neg_zero,
        Pi.zero_apply, smul_zero, expUnit_zero, mul_one, mul_one]
    have hSz' : ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
        S M 1 (expField z) c = S₀ c.dir 1 (expField (K z)) := fun z hz ↦ by
      have h2 := hSz z hz
      rw [h1u, mul_one, hh1, hY0, expField_zero, mul_one, Pi.one_apply, Pi.one_apply, map_one,
        inv_one, one_mul, mul_one] at h2
      exact h2
    have hS1 : S M 1 1 c = 1 := by
      have h2 := hSz' 0 (mem_ball_self hr0)
      rwa [map_zero, expField_zero, expField_zero, hS₀1] at h2
    refine ⟨hS1, K, fun z l ↦ by rw [hK, hh1]; simp, fun z hz ↦ ?_⟩
    rw [hSz' z hz, hT, expField_zero, mul_one, hS₀1, inv_one, mul_one]
  have hflatQ : ∀ (M : ℕ) [NeZero M] (z : LatticeLink (ι → ZMod (L * M)) ι → A)
      (c : LatticeLink (ι → ZMod M) ι),
      ((S M (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))
        (expField z * (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))) c *
          (S M (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A))
            (Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)) c)⁻¹ :
              Aˣ) : A) =
        S M 1 (expField z) c := fun M _ z c ↦ by
    rw [h1u, mul_one, (hflat M c).1, inv_one, mul_one]
  have hp1' : ∀ (M : ℕ) (p : LatticePlaquette (ι → ZMod (L * M)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) p : unitary A) : A) - 1‖ ≤ α₀ :=
    fun M p ↦ (hp1 M p).trans hα₀0.le
  refine
    { flat :=
        { pos := hr0
          analyticOnNhd := fun M _ _ z hz ↦ analyticAt_pi_iff.2 fun c ↦ ?_
          norm_le := fun M _ _ z hz ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ ?_
          map_zero := fun M _ _ ↦ funext fun c ↦ ?_
          exp_localLog := fun M _ _ z hz c ↦ ?_
          fderiv_zero := fun M _ _ z c ↦ ?_
          congr := fun M _ _ W W' c hW ↦ hcg M 1 1 W W' c fun l hl ↦ ⟨rfl, hW l hl⟩ }
      pos_α₀ := hα₀0
      analyticOnNhd := fun M _ _ V₀ c hp ↦ han M V₀ c hp
      norm_le := fun M _ _ V₀ c hp ↦ hle M V₀ c hp
      exp_localLog := fun M _ _ V₀ c hp ↦ hexp M V₀ c hp
      norm_fderiv_le := fun M _ _ V₀ c α hα hαα₀ hp w ↦ ?_
      congr := fun M _ _ V₀ V₀' V V' c hc ↦ hcg M V₀ V₀' V V' c hc }
  · have h := han M 1 c (fun p _ ↦ hp1' M p) z hz
    simpa only [hflatQ] using h
  · have h := hle M 1 c (fun p _ ↦ hp1' M p) z hz
    rwa [hflatQ] at h
  · rw [expField_zero, (hflat M c).1, Units.val_one, (localLog_spec ℂ A).2.1, smul_zero, neg_zero]
    rfl
  · have h := hexp M 1 c (fun p _ ↦ hp1' M p) z hz
    rwa [hflatQ] at h
  · -- the line sums at the flat background
    choose K hK hKT using fun c' : LatticeLink (ι → ZMod M) ι ↦ (hflat M c').2
    have hd : ∀ c' : LatticeLink (ι → ZMod M) ι, HasFDerivAt
        (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A (S M 1 (expField w) c' : A)))
        ((fderiv ℂ (T c'.dir) 0).comp ((ContinuousLinearMap.inr ℂ _ _).comp (K c'))) 0 := by
      intro c'
      have h1 : HasFDerivAt (T c'.dir) (fderiv ℂ (T c'.dir) 0)
          (((ContinuousLinearMap.inr ℂ (LatticeLink (ι → ZMod (L * N)) ι → A)
            (LatticeLink (ι → ZMod (L * N)) ι → A)).comp (K c')) 0) := by
        rw [map_zero]
        exact (hTan c'.dir 0 (mem_ball_self (hrT c'.dir))).differentiableAt.hasFDerivAt
      refine (h1.comp 0 (ContinuousLinearMap.hasFDerivAt _)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with w hw using hKT c' w hw
    rw [(hasFDerivAt_pi.2 hd).fderiv, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, hTder c.dir (K c z) fun l hl ↦ by
        rw [hK, ite_eq_right hl]]
    congr 1
    refine lineSum_eq_of_box (K c z) z (⟨0, c.dir⟩ : LatticeLink (ι → ZMod N) ι) c rfl
      fun v ν hv hv' ↦ ?_
    rw [hK, ite_eq_left (mem_doubleBlockLinks_torusBlockCenter_add 0 c.dir hv hv'),
      hρ c.dir M c.site v ν hv hv']
  · -- (139)–(140)
    obtain ⟨h, Y, K, -, hYn, hK, hQ⟩ := hchart M V₀ c α hα hαα₀ hp
    have hY4 : ‖(Y, (0 : LatticeLink (ι → ZMod (L * N)) ι → A))‖ ≤ r₂ / 4 := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hYn.trans ((hKα α hα hαα₀).trans hrr₂), by dsimp only; rw [norm_zero]; positivity⟩
    have hTan₂ : AnalyticOnNhd ℂ (T c.dir) (ball 0 r₂) :=
      (hTan c.dir).mono (ball_subset_ball (hr₂T c.dir))
    have hTY : HasFDerivAt (T c.dir) (fderiv ℂ (T c.dir) (Y, 0)) (Y, K 0) := by
      rw [map_zero]
      exact (hTan₂ _ (mem_ball_zero_iff.2 (lt_of_le_of_lt hY4 (by linarith)))
        ).differentiableAt.hasFDerivAt
    have hin : HasFDerivAt (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (Y, K z))
        ((ContinuousLinearMap.inr ℂ (LatticeLink (ι → ZMod (L * N)) ι → A)
          (LatticeLink (ι → ZMod (L * N)) ι → A)).comp K) 0 := by
      have h1 := (hasFDerivAt_const Y (0 : LatticeLink (ι → ZMod (L * M)) ι → A)).prodMk
        (K.hasFDerivAt (x := 0))
      refine h1.congr_fderiv ?_
      ext w <;> simp
    have hcomp := hTY.comp (0 : LatticeLink (ι → ZMod (L * M)) ι → A) hin
    have hQd : HasFDerivAt (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)))
        ((((ContinuousLinearMap.mul ℂ A
          ((star (h (torusBlockCenter L N 0)) : unitary A) : A)).comp
          ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L N 0) : A)))).comp
            ((fderiv ℂ (T c.dir) (Y, 0)).comp ((ContinuousLinearMap.inr ℂ _ _).comp K))) 0 := by
      refine (((ContinuousLinearMap.hasFDerivAt _).comp 0 hcomp)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with z hz
      rw [(hQ z hz).2.2]
      simp [mul_assoc]
    have hval : ‖fderiv ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 w‖ =
        ‖fderiv ℂ (T c.dir) (Y, 0) (0, K w)‖ := by
      rw [hQd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply]
      rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
    obtain ⟨hKs, hKl⟩ := hKsup M c h w (K w) (hK w)
    have hlip := norm_fderiv_sub_fderiv_le_of_ball_zero hr₂ hTan₂
      (fun p hp ↦ hTle c.dir p (ball_subset_ball (hr₂T c.dir) hp)) hY4
      (y := 0) (by rw [norm_zero]; positivity)
    have hYn' : ‖(Y, (0 : LatticeLink (ι → ZMod (L * N)) ι → A)) - 0‖ ≤ Kc * α := by
      rw [sub_zero, Prod.norm_def, max_le_iff]
      exact ⟨hYn, by dsimp only; rw [norm_zero]; positivity⟩
    have hKw2 : ‖((0 : LatticeLink (ι → ZMod (L * N)) ι → A), K w)‖ ≤
        ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨by dsimp only; rw [norm_zero]; exact sum_nonneg fun _ _ ↦ norm_nonneg _, hKs⟩
    have hdiff : ‖fderiv ℂ (T c.dir) (Y, 0) (0, K w) - fderiv ℂ (T c.dir) 0 (0, K w)‖ ≤
        8 * 1 / r₂ ^ 2 * (Kc * α) * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ := by
      rw [← _root_.sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul (hlip.trans ?_) hKw2 (norm_nonneg _) (by positivity)
      gcongr
    have hflatd : ‖fderiv ℂ (T c.dir) 0 (0, K w)‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ := by
      rw [hTder c.dir (K w) fun l hl ↦ by rw [hK, ite_eq_right hl], norm_smul, norm_inv, norm_pow,
        Complex.norm_natCast, ← hKl]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ norm_sum_le _ _)
    rw [hval]
    calc ‖fderiv ℂ (T c.dir) (Y, 0) (0, K w)‖
        ≤ ‖fderiv ℂ (T c.dir) 0 (0, K w)‖ +
          ‖fderiv ℂ (T c.dir) (Y, 0) (0, K w) - fderiv ℂ (T c.dir) 0 (0, K w)‖ :=
          norm_le_insert' _ _
      _ ≤ _ := add_le_add hflatd (hdiff.trans (le_of_eq (by
          field_simp)))

end LatticeGauge
