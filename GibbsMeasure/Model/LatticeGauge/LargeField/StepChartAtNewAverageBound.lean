/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageTowerBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeLocal
public import GibbsMeasure.Model.LatticeGauge.CovariantStep
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage
public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistBound
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogNearOne

/-!
# The bound on `B_n` under the first inequality of CMP 99b (3.37) alone

AT LINK-SMALL BACKGROUNDS ONLY: every level background `Ū^{K-m}(U) = exp (i Y_m)`, `Y_m` Hermitian,
`‖Y_m‖ ≤ r₀`, with plaquette bounds `α_m` whose growth product `Λ_m` is at most `2 L^{K-m}` (at the
flat background `U₀ = 1`: `α_m = 0`, `Λ_m = L^{K-m}`); the print's backgrounds are all `U₀` with the
plaquette bound (52) of CMP 98; the regular-background form is owed. WEAKER THAN CMP 99b p. 406,
said first: every bound asked on ALL links of the fine torus and of every level (the print: `|A| <
α₁ (L^j η)^{-1}` on `B^j(Λ_j)` only); `e = sup ‖Y‖` in place of `α₁ ξ` and the level `m` in place of
`n = K - m` (the rescaling `η → ξ = L^{-j}` is this reading); Hermitian fields (the print's `A` has
values in the complexified algebra, CMP 99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the
complex form is owed); the conclusion bounds `‖Ũ′ⁿ - 1‖`: `B_n` itself (the logarithm) is not taken,
and the analyticity of the averages (the first sentence of p. 406) is not compiled; the contours
`contourFamily` of CMP 109 (0.4); the constants depend on `d`, `L` and the algebra `A` (a READING of
"O(1)").

T. Bałaban, CMP 99b (1985), p. 406: "By Proposition 6 [5] the averages `Ũ′ⁿ`, `n = j-1, …, 0`,
are analytic functions of `A` on configurations satisfying the first inequality in (3.37) …
Denoting `Ũ′ⁿ = exp iB_n`, we have `|B_n| < O(1) α₁ Lⁿ ξ`, `ξ = L^{-j}`"; by CMP 98 (159)–(163),
p. 42: the relative average through the NEW average and the normaliser, (161) "From Proposition 4,
and especially from (131)" at every level, (162)–(163) summed geometrically.

* `towerNewAverageUnits_expField_self`, `towerNewAverageUnits_expField_eq_of_succ` — the new
  averages in the units of the twisted field are those of the carrier (`towerNewAverage`), level by
  level, where the loops of the field and its relative contour variables are within the ball of
  the argument.
* `IsStepChartAt.norm_towerNewAverage_twistField_sub_le` — (161) for the UNITARY new average at
  every level `m ∈ [i, K]` on every link: within `4 Λ_m e` of `Ū^{K-m}(U)`.
* the geometric sum `Σ_{i ≤ m < K} L^{K-m-1} ≤ L^{K-i} - 1` is the carrier's
  `sum_Ico_pow_sub_succ_le`.
* `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality` — the bound on `B_n`: constants
  chosen first, then `‖Ū^{K-m}(exp (i Y) U)_b - Ū^{K-m}(U)_b‖ ≤ C e L^{K-m}` on every link `b` of
  every level `m ∈ [i, K]`, when `‖Y‖ ≤ e` on every fine link and `e L^{K-i} ≤ c₀`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: Hermitian fields; the finest level only.

**On the finest level the new average in the units of `exp (i Y) U` is the twisted field.** -/
theorem towerNewAverageUnits_expField_self {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K) :
    towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) K =
      Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) K := by
  rw [towerNewAverageUnits_self, towerNewAverage_of_le F U _ le_rfl, levelFieldN_self]
  funext l
  refine Units.ext ?_
  simp [twistField, selfAdjoint.expUnitary_coe]

/-- Said first: Hermitian fields; one level, from the next finer one; the loops of the field and
the relative contour variables asked at every block centre of the level.

**The new averages in the units are the carrier's, one level down** (CMP 98 (63), (89)–(91)): if
on level `m + 1` the new average in the units of `exp (i Y) U` is the carrier's new average of the
twisted field, and on level `m + 1` the loops of that field at the block centres and its relative
contour variables are within a ball `ρ` on which `log` is `i` times the argument, then the same
holds on level `m`. -/
theorem towerNewAverageUnits_expField_eq_of_succ {L N K : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {ρ : ℝ} (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {m : ℕ} (hm : m < K)
    (hsucc : towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U))
        (m + 1) = Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) (m + 1))
    (hloops : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (m + 1))
        (torusBlockCenter L (towerSize L N m) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ)
    (hrel : ∀ z : ι → ZMod (towerSize L N m), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (m + 1))
          (torusBlockCenter L (towerSize L N m) z) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
          (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ : unitary A) : A) - 1‖ < ρ) :
    towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m =
      Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) m := by
  rw [towerNewAverageUnits_of_lt F U _ hm, hsucc, towerNewAverage_of_lt F U _ hm]
  funext c
  refine Units.ext ((coe_stepNewAverageUnits_toUnits F L (towerSize L N m) harg
    (levelFieldN A L N K U (m + 1)) (towerNewAverage F U (twistField U Y) (m + 1)) c
    (hloops c) hrel).trans ?_)
  rw [Function.comp_apply, Unitary.val_toUnits_apply]

namespace IsStepChartAt

/-- Said first: AT LINK-SMALL BACKGROUNDS ONLY: `Ū^{K-m}(U) = exp (i Y_m)`, `Y_m` Hermitian,
`‖Y_m‖ ≤ r₀`, plaquettes at most `α_m`, at every link and plaquette of the levels `m ∈ (i, K]`;
the print's backgrounds are all `U₀` with the plaquette bound (52); the regular-background form is
owed. Every premise and the conclusion on ALL links (the print: on `B^j(Λ_j)`); Hermitian fields;
the conditions `h1`, `h2` of the chart at every level `j ∈ [i, K]` and the smallness `hs` are
premises on numbers.

**CMP 98 (161) for the unitary new average at every level** (p. 42, "From Proposition 4, and
especially from (131)"; through the chart at the level of each link,
`norm_towerNewCoordC_apply_le_of_cone_of_local`): for the step with the bundle,
`Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})` and a Hermitian field `Y` with `‖Y‖ ≤ e` on every fine
link, at every level `m ∈ [i, K]` the new average in the units of `exp (i Y) U` is the carrier's
new average of the twisted field, and the latter is within `4 Λ_m e` of `Ū^{K-m}(U)` on every
link. -/
theorem norm_towerNewAverage_twistField_sub_le {L M₀ : ℕ} [NeZero L]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ} (hρ : 0 < ρ)
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    {ℓ : ℕ} (hℓ : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, Γ.length ≤ ℓ) {i : ℕ}
    (hloops : ∀ m, i ≤ m → m < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
        (torusBlockCenter L (towerSize L N m) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ / 2)
    (Yb : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (αp : ℕ → ℝ)
    (hY : ∀ m, i < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      Unitary.toUnits (levelFieldN A L N K U m l) = expField (Yb m) l ∧
        star (Yb m l) = Yb m l ∧ ‖Yb m l‖ ≤ r₀)
    (hαp : ∀ m, i < m → m ≤ K → 0 ≤ αp m)
    (hp : ∀ m, i < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Yb m)) p : Aˣ) : A) - 1‖ ≤ αp m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Y : FineField ι A L N K) {e : ℝ} (he0 : 0 ≤ e) (hYe : ∀ l, ‖(Y l : A)‖ ≤ e)
    (heρ : e < ρ₁)
    (h1 : ∀ j, i ≤ j → j ≤ K → 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : ∀ j, i ≤ j → j ≤ K →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        r / 4)
    (hs : ∀ m, i ≤ m → m ≤ K →
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ 1 ∧
      (ℓ : ℝ) * (4 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
        ρ ∧
      2 * ((Fintype.card ι : ℝ) + 1) * L *
        (4 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
          ρ / 2) :
    ∀ m, i ≤ m → m ≤ K →
      towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m =
        Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) m ∧
      ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖((towerNewAverage F U (twistField U Y) m c : unitary A) : A) -
            levelFieldN A L N K U m c‖ ≤
          4 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e := by
  have hD : ∀ m, i ≤ m → m ≤ K →
      towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m =
        Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) m →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖((towerNewAverage F U (twistField U Y) m c : unitary A) : A) -
            levelFieldN A L N K U m c‖ ≤
          4 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e := by
    intro m him hmK hI c
    have h0 := hS.towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c
      (fun i' hi' hi'K c' _ t ht ↦ (hloops i' (by omega) hi'K c' t ht).trans (half_lt_self hρ))
    obtain ⟨-, hexp, -, hz⟩ := hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN U c h0
      Yb αp (fun m' hm' hm'K l _ ↦ hY m' (by omega) hm'K l)
      (fun m' hm' hm'K ↦ hαp m' (by omega) hm'K) (fun m' hm' hm'K p _ ↦ hp m' (by omega) hm'K p)
      hρ₁ (fun l ↦ (Y l : A)) he0 (fun l _ _ ↦ ⟨hYe l, (hYe l).trans_lt heρ⟩) (h1 m him hmK)
      (h2 m him hmK) le_rfl hmK c ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
    have hX : (towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U))
          m c : A) * (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) =
        ((towerNewAverage F U (twistField U Y) m c * (levelFieldN A L N K U m c)⁻¹ :
          unitary A) : A) := by
      rw [hI, Function.comp_apply, Unitary.val_toUnits_apply, Submonoid.coe_mul]
    have hzn : ‖localLog ℂ A ((towerNewAverageUnits F U
          (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m c : A) *
          (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A))‖ =
        ‖towerNewCoordC F U m (fun l ↦ (Y l : A)) c‖ := by
      simp only [towerNewCoordC, norm_neg, norm_smul, Complex.norm_I, one_mul]
    have hle1 := (hs m him hmK).1
    rw [CStarRing.norm_coe_unitary_sub, ← hX, ← hexp]
    refine (norm_exp_sub_one_le_two_mul (by rw [hzn]; linarith)).trans ?_
    rw [hzn]
    linarith
  have hI : ∀ m, i ≤ m → m ≤ K →
      towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m =
        Unitary.toUnits ∘ towerNewAverage F U (twistField U Y) m := by
    intro m him hmK
    revert him
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      exact towerNewAverageUnits_expField_self F U Y
    | of_succ m hmK ih =>
      intro him
      have hI1 := ih (by omega)
      have hD1 := hD (m + 1) (by omega) hmK hI1
      have hβ0 : (0 : ℝ) ≤ 4 * (∏ l ∈ Ico (m + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e := by
        refine mul_nonneg (mul_nonneg (by norm_num) (prod_nonneg fun l hl ↦ ?_)) he0
        have hl' := mem_Ico.1 hl
        exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
          (mul_nonneg hC (hαp (l + 1) (by omega) (by omega))))
      obtain ⟨-, hsρ, hsP⟩ := hs (m + 1) (by omega) hmK
      refine towerNewAverageUnits_expField_eq_of_succ F U Y harg hmK hI1
        (fun c t ht ↦ ?_) (fun z n hn Γ hΓ ↦ ?_)
      · have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
            2 * ((Fintype.card ι : ℝ) + 1) * L := by
          exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
        have hpath := norm_coe_pathHolonomy_sub_le (Pi.single · 1)
          (x := torusBlockCenter L (towerSize L N m) c.site)
          (w := blockLoopWord L c.dir t.2.1 t.2.2) (fun l _ ↦ hD1 l)
        have hb := hloops m him hmK c t ht
        have hlenr := mul_le_mul_of_nonneg_right hlen hβ0
        exact (norm_sub_le_norm_sub_add_norm_sub _ ((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K U (m + 1)) (torusBlockCenter L (towerSize L N m) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) _).trans_lt
          ((add_lt_add (lt_of_le_of_lt (hpath.trans hlenr) hsP) hb).trans_eq (add_halves ρ))
      · rw [← CStarRing.norm_coe_unitary_sub]
        refine (norm_coe_pathHolonomy_sub_le _ fun l _ ↦ hD1 l).trans_lt ?_
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hβ0) hsρ
        exact_mod_cast hℓ n hn Γ hΓ
  exact fun m him hmK ↦ ⟨hI m him hmK, hD m him hmK (hI m him hmK)⟩

end IsStepChartAt

variable (A) in
/-- Said first: AT LINK-SMALL BACKGROUNDS ONLY: the level backgrounds `exp (i Y_m)`, `Y_m`
Hermitian, `‖Y_m‖ ≤ r₀`, plaquettes at most `α_m` with growth `Λ_m ≤ 2 L^{K-m}` (at the flat
background `U₀ = 1`: `α_m = 0`, `Λ_m = L^{K-m}`); the print's backgrounds are all `U₀` with the
plaquette bound (52) of CMP 98; the regular-background form is owed. WEAKER THAN CMP 99b p. 406: the
bound on the field asked on ALL fine links and the conclusion on ALL links of every level (the
print: `|A| < α₁ (L^j η)^{-1}` on `B^j(Λ_j)` only); `e = sup ‖Y‖` in place of `α₁ ξ` and the level
`m` in place of `n = K - m` (the rescaling `η → ξ = L^{-j}` is this reading); Hermitian fields (the
print's `A` has values in the complexified algebra, CMP 99b PDF p. 396 and CMP 98 Proposition 6, PDF
p. 43: the complex form is owed); the conclusion bounds `‖Ũ′ⁿ - 1‖`: `B_n` itself (the logarithm) is
not taken, and the analyticity of the averages (the first sentence of p. 406) is not compiled; the
contours `contourFamily` of CMP 109 (0.4); the constants depend on `d`, `L` and the algebra `A` (a
READING of "O(1)").

**The bound on `B_n` under the first inequality of CMP 99b (3.37) alone** (p. 406, by CMP 98
(159)–(163), p. 42): for `L ≥ 2` and finite-dimensional `A` there are `r₀, C₁′` (of the bundle of
the step (0.4)), `ρ > 0` (a ball of the argument), `c₀ > 0` and `C ≥ 0` such that for every
threshold `M₀`, torus `N ≥ M₀`, depth `K`, background `U` and level `i` with the loops of the
levels `m ∈ [i, K)` within `ρ / 2` and the level backgrounds as above, and every Hermitian field
`Y` with `‖Y‖ ≤ e` on every fine link and `e L^{K-i} ≤ c₀`:
`‖Ū^{K-m}(exp (i Y) U)_b - Ū^{K-m}(U)_b‖ ≤ C e L^{K-m}` on every link `b` of every level
`m ∈ [i, K]`. BINDERS: the constants are bound before `M₀`, `N`, `K`, `U`, `i`, `Y`, `e`, `m`, `b`;
`C = 8 + 32 d L`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_firstInequality [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > (0 : ℝ), ∃ C₁' ≥ (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ →
      ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ),
      (∀ m, i ≤ m → m < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ / 2) →
      ∀ (Yb : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (αp : ℕ → ℝ),
      (∀ m, i < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        Unitary.toUnits (levelFieldN A L N K U m l) = expField (Yb m) l ∧
          star (Yb m l) = Yb m l ∧ ‖Yb m l‖ ≤ r₀) →
      (∀ m, i < m → m ≤ K → 0 ≤ αp m) →
      (∀ m, i < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Yb m)) p : Aˣ) : A) - 1‖ ≤ αp m) →
      (∀ m, i ≤ m → m ≤ K →
        ∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1))) ≤
          2 * (L : ℝ) ^ (K - m)) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e → (∀ l, ‖(Y l : A)‖ ≤ e) →
      e * (L : ℝ) ^ (K - i) ≤ c₀ →
      ∀ m, i ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog₁⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨δ, hδ, hδlog⟩ := exists_ball_norm_localLog_le_one_add ℂ A one_pos
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := by positivity
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = Fintype.card ι * L := ⟨_, rfl⟩
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L := by positivity
  obtain ⟨c₀, hc₀, hcK, hcr, hc1, hcρ, hcQ, hcδ, hcρ₁⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧
      16 * (8 * B / r ^ 2) * c₀ ≤ (L : ℝ) ^ 2 ∧ c₀ ≤ r / 16 ∧ c₀ ≤ 1 / 4 ∧
      8 * (ℓ : ℝ) * c₀ < ρ ∧ 8 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * c₀ < ρ / 2 ∧
      8 * (ℓ : ℝ) * c₀ < δ ∧ c₀ < ρ₁ := by
    obtain ⟨m₀, hm₀, hm₀r, hm₀1, hm₀ρ, hm₀δ, hm₀ρ₁, hm₀L⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ r ∧
        m₀ ≤ 1 ∧ m₀ ≤ ρ ∧ m₀ ≤ δ ∧ m₀ ≤ ρ₁ ∧ m₀ ≤ (L : ℝ) ^ 2 :=
      ⟨min (min r 1) (min (min ρ δ) (min ρ₁ ((L : ℝ) ^ 2))),
        lt_min (lt_min hr one_pos) (lt_min (lt_min hρ hδ) (lt_min hρ₁ (by positivity))),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hD0 : 0 < 16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1) := by
      positivity
    obtain ⟨c, hc, hcD⟩ : ∃ c : ℝ, 0 < c ∧
        16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1) * c = m₀ :=
      ⟨m₀ / (16 * (8 * B / r ^ 2 + ℓ + 2 * ((Fintype.card ι : ℝ) + 1) * L + 1)),
        div_pos hm₀ hD0, by field_simp⟩
    have P1 := mul_nonneg hℓ0 hc.le
    have P2 := mul_nonneg hQ0 hc.le
    have P3 := mul_nonneg hK₂ hc.le
    refine ⟨c, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨r₀, hr₀, C₁', hC₁', ρ, hρ, c₀, hc₀, 8 + 32 * (ℓ : ℝ), by positivity, ?_⟩
  intro M₀ hM₀ hM₀4 N K _ hN U i hloops Yb αp hY hαp hp hΛ Y e he hYe hec m him hmK b
  have hS := H M₀ hM₀ hM₀4
  have hℓc : ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n, Γ.length ≤ ℓ := fun n hn Γ hΓ ↦ by
    rw [hℓdef]
    exact length_le_of_mem_contourFamily hn hΓ
  have hpow1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  have hee : e ≤ c₀ := by
    have := mul_le_mul_of_nonneg_left hpow1 he
    linarith
  have hΛ0 : ∀ j, i ≤ j → j ≤ K →
      0 ≤ ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1))) := by
    intro j hj hjK
    refine prod_nonneg fun l hl ↦ ?_
    have hl' := mem_Ico.1 hl
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg hC₁' (hαp (l + 1) (by omega) (by omega))))
  have hΛe : ∀ j, i ≤ j → j ≤ K →
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ 2 * c₀ := by
    intro j hj hjK
    have h1 := mul_le_mul_of_nonneg_right (hΛ j hj hjK) he
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : K - j ≤ K - i))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) he)
    linarith
  have h1' : ∀ j, i ≤ j → j ≤ K → 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        (L : ℝ) ^ 2 := by
    intro j hj hjK
    have := mul_le_mul_of_nonneg_left (hΛe j hj hjK)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)
    linarith
  have h2' : ∀ j, i ≤ j → j ≤ K →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤
        r / 4 := by
    intro j hj hjK
    rcases Nat.lt_or_ge j K with hjK' | hjK'
    · have := hΛe (j + 1) (by omega) hjK'
      linarith
    · rw [Ico_eq_empty_of_le (by omega), prod_empty]
      linarith
  have hs' : ∀ j, i ≤ j → j ≤ K →
      2 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e ≤ 1 ∧
      (ℓ : ℝ) * (4 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
        ρ ∧
      2 * ((Fintype.card ι : ℝ) + 1) * L *
        (4 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) <
          ρ / 2 := by
    intro j hj hjK
    have h := hΛe j hj hjK
    have hl := mul_le_mul_of_nonneg_left h hℓ0
    have hq := mul_le_mul_of_nonneg_left h hQ0
    refine ⟨by linarith, by linarith, by linarith⟩
  have key := hS.norm_towerNewAverage_twistField_sub_le hC₁' hL hN U hρ harg hℓc hloops Yb αp
    hY hαp hp (fun x hx ↦ hlog₁ x (by rwa [Metric.mem_ball, dist_zero_right])) Y he hYe
    (hee.trans_lt hcρ₁) h1' h2' hs'
  have hred : ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
      levelFieldN A L N K U m b‖ ≤
      4 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e +
        2 * ∑ j ∈ Ico m K, (1 + 1) * ((ℓ : ℝ) * (4 * (∏ l ∈ Ico (j + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e)) :=
    norm_levelFieldN_sub_le_of_newAverage contourFamily isContourChoice_contourFamily hℓc
      (fun a ha ↦ (hδlog a ha).2) (by norm_num) U (twistField U Y) hmK
      (α := fun j ↦ 4 * (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e)
      (fun j hj hjK ↦ mul_nonneg (mul_nonneg (by norm_num) (hΛ0 j (by omega) hjK)) he)
      (fun j hj hjK ↦ by
        have h := mul_le_mul_of_nonneg_left (hΛe j (by omega) hjK) hℓ0
        change (ℓ : ℝ) * (4 * (∏ l ∈ Ico j K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e) < δ
        linarith)
      (fun j hj hjK l ↦ (key j (by omega) hjK).2 l) b
  have hsum : ∑ j ∈ Ico m K, (1 + 1) * ((ℓ : ℝ) * (4 * (∏ l ∈ Ico (j + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αp (l + 1)))) * e)) ≤
      16 * ℓ * e * (L : ℝ) ^ (K - m) := by
    calc _ ≤ ∑ j ∈ Ico m K, 16 * ℓ * e * (L : ℝ) ^ (K - (j + 1)) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj' := mem_Ico.1 hj
          have h := mul_le_mul_of_nonneg_left (hΛ (j + 1) (by omega) (by omega))
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hℓ0) he)
          linarith
      _ = 16 * ℓ * e * ∑ j ∈ Ico m K, (L : ℝ) ^ (K - (j + 1)) := by rw [mul_sum]
      _ ≤ 16 * ℓ * e * (L : ℝ) ^ (K - m) :=
          mul_le_mul_of_nonneg_left ((sum_Ico_pow_sub_succ_le hL hmK).trans (by linarith))
            (mul_nonneg (mul_nonneg (by norm_num) hℓ0) he)
  have hαm := mul_le_mul_of_nonneg_left (hΛ m him hmK) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) he)
  linarith

end LatticeGauge
