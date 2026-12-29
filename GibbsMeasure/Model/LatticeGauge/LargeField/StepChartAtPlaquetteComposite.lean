/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteLevel
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtComposite

/-!
# The growth (131) along the levels at root-average level backgrounds with the plaquette bound (109)

AT ROOT-AVERAGE LEVEL BACKGROUNDS WITH THE PLAQUETTE BOUND (109): T. Bałaban, CMP 98 (1985) 17, the
induction of Proposition 4, (127)–(131) (PDF pp. 37–38), whose bound of `C_j` enters the proof of
Proposition 5 in (154) (PDF p. 41), run along the levels of the continued chart `towerNewCoordC`
with the bridge (150) at the root averages `levelFieldN U (m + 1)` themselves
(`towerNewCoordC_eq_pairChart_levelFieldN_of_lt`) and one step with `IsStepChartAtPlaquette` per
level. No gauge, no logarithm of the backgrounds, no smallness of their links.

* `towerNewAverageUnits_mul_inv_eq_pairStep_levelFieldN_of_lt` — the value of a level of the twisted
  field as the quotient of one step at the root average of the level above.
* `IsStepChartAtPlaquette.norm_towerNewCoordC_le_of_plaquette` — the growth (131) and the bridge at
  every level, `exp ∘ log = id` kept by the induction.

Not here: the closeness (130)/(133), the column induction (149)–(155), the entry forms (156),
(157), the supply of the premises from (52) (Proposition 2 at the levels and the loops).
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- A THEOREM WITH TWO PREMISES, named first: `h0` — on the levels `j ≥ i` the new averages of `U`
taken at the background `U` are its root averages — and `hexp` — `exp ∘ log = id` at the values of
level `i + 1`.

**The value of a level of the twisted field is the quotient of one step at the root average
of the level above** (CMP 98 (120)–(121), (127), (150); the identity inside the proof of
`towerNewCoordC_eq_pairChart_levelFieldN_of_lt`, exported): under its premises `h0`, `hexp`, at a
level `i < K` and every coarse link `c`,
`Ū^{K-i}_{new}(e^{iZ} U)_c Ū^{K-i}(U)_c⁻¹ = S(V₀, e^{i z} V₀)_c S(V₀, V₀)_c⁻¹`,
`V₀ = levelFieldN U (i + 1)` (no logarithm of it), `z` the continued chart of level `i + 1`. -/
theorem towerNewAverageUnits_mul_inv_eq_pairStep_levelFieldN_of_lt {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    (h0 : ∀ j, i ≤ j → j ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) j =
      Unitary.toUnits ∘ levelFieldN A L N K U j)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (hexp : ∀ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) c : A) *
          (((levelFieldN A L N K U (i + 1) c)⁻¹ : unitary A) : A))
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
      (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) =
      ((stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (expField (towerNewCoordC F U (i + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) c *
        (stepNewAverageUnits F L (towerSize L N i)
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) c)⁻¹ : Aˣ) : A) := by
  have hW : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) =
      expField (towerNewCoordC F U (i + 1) Z) *
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) := by
    funext l
    refine Units.ext ?_
    have hz : I • towerNewCoordC F U (i + 1) Z l = localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l : A) *
          (((levelFieldN A L N K U (i + 1) l)⁻¹ : unitary A) : A)) := by
      simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
    rw [Pi.mul_apply, Units.val_mul, Function.comp_apply, Unitary.val_toUnits_apply,
      coe_expField, hz, hexp l, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, mul_one]
  have hS0 : stepNewAverageUnits F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) =
      Unitary.toUnits ∘ levelFieldN A L N K U i := by
    rw [← h0 i le_rfl hi.le, towerNewAverageUnits_of_lt F U _ hi, h0 (i + 1) (Nat.le_succ i) hi]
    rfl
  have hS1 : towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i =
      stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
        (expField (towerNewCoordC F U (i + 1) Z) *
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))) := by
    rw [towerNewAverageUnits_of_lt F U _ hi, hW]
  rw [hS1, hS0, Units.val_mul, Function.comp_apply, ← map_inv (Unitary.toUnits (R := A)),
    Unitary.val_toUnits_apply]

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
    (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}

/-- **One level of the growth (128), (131) at a level background with the plaquette bound (109)**
(CMP 98, PDF pp. 37–38). WEAKER THAN THE PRINT, said first: the print's `C₁ (L|A|)²` is
`(8 B / r²) x²` (Cauchy on the ball of (s1)); the plaquette premise is on the whole level torus.
For a step with the bundle and `0 ≤ C₁′`, a torus `M ≥ M₀`, a unitary `V₀` whose plaquettes are
within `0 ≤ α ≤ α₀` of `1`, and `‖a‖ ≤ x ≤ r / 4`,
`‖(c ↦ Q(V₀, a, c))‖ ≤ (L + 2 d C₁′ α) ‖a‖ + (8 B / r²) x²` (`norm_apply_le_of_lineSumKernelBound`
at `ε = C₁′ α`). -/
theorem norm_pairChart_le (hS : IsStepChartAtPlaquette L M₀ S r B α₀ C₁')
    (hC : 0 ≤ C₁') {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) {α : ℝ} (hα : 0 ≤ α) (hαα₀ : α ≤ α₀)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α)
    {a : LatticeLink (ι → ZMod (L * M)) ι → A} {x : ℝ} (ha : ‖a‖ ≤ x) (hx : x ≤ r / 4) :
    ‖(fun c : LatticeLink (ι → ZMod M) ι ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField a * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)))‖ ≤
      (L + 2 * Fintype.card ι * (C₁' * α)) * ‖a‖ + 8 * B / r ^ 2 * x ^ 2 := by
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le M hM)
  have hT0 : (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀) (expField z * (Unitary.toUnits ∘ V₀)) c *
        (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 = 0 := by
    funext c
    simp only [expField_zero, one_mul, mul_inv_cancel, Units.val_one, (localLog_spec ℂ A).2.1,
      smul_zero, neg_zero, Pi.zero_apply]
  have hTB : ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r,
      ‖(fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A ((S M (Unitary.toUnits ∘ V₀)
          (expField z * (Unitary.toUnits ∘ V₀)) c *
          (S M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z‖ ≤ B :=
    fun z hz ↦ (pi_norm_le_iff_of_nonneg hB0).2 fun c ↦
      hS.norm_le M hM V₀ c (fun p _ ↦ (hp p).trans hαα₀) z hz
  have h := norm_apply_le_of_lineSumKernelBound hr
    (hS.analyticOnNhd_pairChart hM V₀ hαα₀ hp) hTB hT0 (mul_nonneg hC hα) (fun w c ↦ by
      rw [hS.fderiv_pairChart_apply hM V₀ hαα₀ hp (mem_ball_self hr) w c]
      exact hS.norm_fderiv_le M hM V₀ c α hα hαα₀ (fun p _ ↦ hp p) w) ha hx
  exact h

/-- A THEOREM WITH PREMISES, named first: `hS` (the one-step bundle for `stepNewAverageUnits F L`,
at parameters `r, B, α₀, C₁′` — the instance supplies it at the contour family of the carrier with
its constants before `M₀`); `h0` (the new averages of `U` at the background `U` are its root
averages on the levels `m ≥ j`); `hα` (every plaquette of the root average of each level `m ∈ (j,
K]` within a free `α_m ≤ α₀` of `1`); and the smallness `h1`, `h2` of `e` against the product `Λ_j`.
In the print (PDF p. 37) the plaquette bounds follow from (52) by Proposition 2, with the value
`2α₀(Lʲη)²`, and `h0` is the definition. The conclusion `‖z_m‖ ≤ 2Λ_m e` is (131), '`|(1/(Lʲη))
Q_j(U₀, ηA)| < … < 2α₁`' (PDF p. 38), in the sup norm with `Λ_m = ∏_{m ≤ l < K}(L + 2dC₁′α_{l+1})`
for `Lʲ e^{O(1)α₀}`. DEPTH: with free `α_m ≤ α₀` the product is only `≤ (L + 2dC₁′α₀)^{K−m}`, and
`h1`, `h2` then ask `e` to shrink with the depth faster than `L^{−(K−j)}`; nothing here is uniform
in `K`. The closeness (130)/(133) is not here.

**CMP 98 (131) along the levels at ROOT-AVERAGE level backgrounds with the plaquette bound
(109)** (the growth of Proposition 4's induction, (127)–(131), PDF pp. 37–38, used by (154), PDF
p. 41, through the bound of `C_j`; along the bridge (150) at unitary level backgrounds,
`towerNewCoordC_eq_pairChart_levelFieldN_of_lt`). ON THE PRINT'S ROUTE: no gauge, no logarithm of
the backgrounds, no smallness of their links — every level `m > j` asks only that the plaquettes of
the root average `levelFieldN U m` (the print's `Ū₀^{K-m}`, single bar) are within `α_m ≤ α₀` of
`1`, the hypothesis (109) that Proposition 2 supplies (PDF p. 37).
THE SCALES (as `IsStepChartAt.norm_towerNewCoordC_le`): `Z` is the print's `ηA`, `e` is `ηα₁`, and
`Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`; the bounds are in the print's sup norm.
WEAKER THAN THE PRINT, said first: `α_m` is a free premise (the print's is `2 α₀ (L^j η)²`; at that
value `Σ α_m` is bounded independently of the depth, so `Λ_m ≤ L^{K-m} e^{O(1) α₀}`, by
`prod_add_le_pow_card_mul_exp` — not compiled here); the plaquette premise is on the whole level
torus; the new averages of `U` itself are its root averages on the levels `m ≥ j` (`h0`, a
premise here: its supply from (52) through the loops is not in this file); the constants depend on
`L` and the algebra; the carrier's new average (CMP 109 (0.4) with the mean over its contour
family, where CMP 98 has (15) and one contour per block point). For the step
`S = stepNewAverageUnits F L` with `IsStepChartAtPlaquette`, `0 ≤ C₁′`, `2 ≤ L`, `M₀ ≤ N`, a level
`j`, `h0`, plaquette bounds `0 ≤ α_m ≤ α₀` of the root averages of the levels `m ∈ (j, K]`, a radius
`ρ₁` on which `log ∘ exp = id`, and a field `Z` with `‖Z‖ ≤ e`, `‖Z‖ < ρ₁`,
`8 (8 B / r²) Λ_j e ≤ L²` and `2 Λ_{j+1} e ≤ r / 4`: at every level `m ∈ [j, K]` the continued chart
`z_m` is one step at the root average of level `m + 1` read at `z_{m+1}` (for `m < K`), `log`
inverts `exp` at the values of level `m`, `L² ‖z_m‖ ≤ L² Λ_m e + 8 (8 B / r²) Λ_m² e²` and
`‖z_m‖ ≤ 2 Λ_m e`. -/
theorem norm_towerNewCoordC_le_of_plaquette
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁')
    (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {e : ℝ} (hZ : ‖Z‖ ≤ e)
    (hZρ : ‖Z‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    (m < K → towerNewCoordC F U m Z = fun c ↦
      -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (expField (towerNewCoordC F U (m + 1) Z) *
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
        (stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
    (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      exp (localLog ℂ A
        ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
    (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z‖ ≤
      (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e +
        8 * (8 * B / r ^ 2) *
          (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ^ 2 * e ^ 2 ∧
    ‖towerNewCoordC F U m Z‖ ≤
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have he0 : 0 ≤ e := (norm_nonneg _).trans hZ
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h1' : 8 * (8 * B / r ^ 2) * (∏ l ∈ Ico j K, lam l) * e ≤ (L : ℝ) ^ 2 := by
    simp only [hlam]
    exact h1
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have key : ∀ m, j ≤ m → m ≤ K →
      (m < K → towerNewCoordC F U m Z = fun c ↦
        -(I • localLog ℂ A ((stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (expField (towerNewCoordC F U (m + 1) Z) *
              (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))) c *
          (stepNewAverageUnits F L (towerSize L N m)
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1)) c)⁻¹ : Aˣ) : A))) ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        exp (localLog ℂ A
          ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
            (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) ∧
      (L : ℝ) ^ 2 * ‖towerNewCoordC F U m Z‖ ≤
        (L : ℝ) ^ 2 * (∏ l ∈ Ico m K, lam l) * e +
          8 * (8 * B / r ^ 2) * (∏ l ∈ Ico m K, lam l) ^ 2 * e ^ 2 ∧
      ‖towerNewCoordC F U m Z‖ ≤ 2 * (∏ l ∈ Ico m K, lam l) * e := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      obtain ⟨hzK, hexpK⟩ := towerNewCoordC_self_of_localLog F U (Z := Z) fun l ↦ hρ₁ _ (by
        rw [norm_smul, Complex.norm_I, one_mul]
        exact (norm_le_pi_norm Z l).trans_lt hZρ)
      refine ⟨fun h ↦ absurd h (lt_irrefl K), hexpK, ?_, ?_⟩
      · simp only [hzK, Ico_self, prod_empty, one_pow, mul_one]
        have h3 := mul_le_mul_of_nonneg_left hZ (sq_nonneg (L : ℝ))
        have h4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂) (sq_nonneg e)
        linarith
      · simp only [hzK, Ico_self, prod_empty, mul_one]
        linarith
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨-, hexp1, hy, hy'⟩ := ih (by omega)
      obtain ⟨hαn, hαα, hp⟩ := hα (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have h0' : ∀ i, m ≤ i → i ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) i =
          Unitary.toUnits ∘ levelFieldN A L N K U i := fun i hi hiK ↦ h0 i (by omega) hiK
      have hbr := towerNewCoordC_eq_pairChart_levelFieldN_of_lt F U hmK h0' Z hexp1
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hx : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
          (by omega)
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0
        linarith
      have hz : towerNewCoordC F U (m + 1) Z ∈ ball 0 r :=
        mem_ball_zero_iff.2 (by linarith)
      have hexp0 : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          exp (localLog ℂ A
            ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
              (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))) =
            (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
              (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := fun c ↦ by
        rw [towerNewAverageUnits_mul_inv_eq_pairStep_levelFieldN_of_lt F U hmK h0' Z hexp1 c]
        exact hS.exp_localLog (towerSize L N m) hM (levelFieldN A L N K U (m + 1)) c
          (fun p _ ↦ (hp p).trans hαα) _ hz
      have hstep := hS.norm_pairChart_le hC hM (levelFieldN A L N K U (m + 1)) hαn hαα hp hy'
        hx
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm] at hstep
      have hxm : ‖towerNewCoordC F U m Z‖ ≤ lam m * ‖towerNewCoordC F U (m + 1) Z‖ +
          8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e) ^ 2 :=
        (congrArg (fun x ↦ ‖x‖) hbr).trans_le hstep
      have hmono := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j) (b := m) le_rfl hjm
      have h1m : 8 * (8 * B / r ^ 2) * (lam m * ∏ l ∈ Ico (m + 1) K, lam l) * e ≤
          (L : ℝ) ^ 2 := by
        rw [← hΛs]
        have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)) he0
        linarith
      obtain ⟨g1, g2⟩ := growth_le_of_step hL2 (hlamL m hjm hmK) hK₂ he0 hΛ0 h1m hy hxm
      rw [hΛs]
      exact ⟨fun _ ↦ hbr, hexp0, g1, g2⟩
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAtPlaquette

end LatticeGauge
