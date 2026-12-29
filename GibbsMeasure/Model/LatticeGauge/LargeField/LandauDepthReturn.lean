/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthComparison
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLiftClass

/-!
# Return of a logarithmic fibre

At a crossing of layers the normaliser is prescribed at only one endpoint.
The relative contours inside the next block still read retained bonds, so
two fields with the same new averages return to the same data.
Exponential recovery on the weighted ball gives special unitary representatives,
with matrices differentiable in the logarithmic field.
-/

@[expose] public section

open Finset Matrix Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] [Nonempty n] {L : ℕ} [NeZero L]

/-- **Equal new averages return to equal averages.** Let `v`, `v'` satisfy the normaliser condition
for `V`, `V'` at the background `W`. If the new averages of `V` and `V'` agree on the retained
bonds, and are within `β` of the averages of `W` on those with both ends retained, `d L β` less than
the radius `r` of the logarithm, then `v · V` and `v' · V'` have the same averages there. -/
theorem levelFieldN_gaugeTransform_congr_of_normaliser {B : Type*} [CStarAlgebra B]
    {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {r β : ℝ}
    (hlog : ∀ u : unitary B, ‖(u : B) - 1‖ < r →
      localLog ℂ B u = I • (Unitary.argSelfAdjoint u : B))
    (hβ : 0 ≤ β) (hr : ((Fintype.card ι * L : ℕ) : ℝ) * β < r)
    (W V V' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (v v' : (ι → ZMod (towerSize L N K)) → unitary B)
    (hn : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN B L N K v i z * towerNewNormalizer F W V i z = 1)
    (hn' : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN B L N K v' i z * towerNewNormalizer F W V' i z = 1)
    (hc : ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      l.1.site ∈ levelSites L N K Ω i → l.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
        ‖(towerNewAverage F W V i l.1 : B) - levelFieldN B L N K W i l.1‖ ≤ β)
    (hd : ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F W V i l.1 = towerNewAverage F W V' i l.1)
    (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) :
    levelFieldN B L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      v V) i l.1 = levelFieldN B L N K (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v' V') i l.1 := by
  let D := fun (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
    levelFieldN B L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      v' V') i b.1
  have key (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
      (u : (ι → ZMod (towerSize L N K)) → unitary B)
      (hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        levelGaugeN B L N K u i z * towerNewNormalizer F W Z i z = 1)
      (hz : ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
        l.1.site ∈ levelSites L N K Ω i → l.1.target (Pi.single · 1) ∈ levelSites L N K Ω i →
          ‖(towerNewAverage F W Z i l.1 : B) - levelFieldN B L N K W i l.1‖ ≤ β) :=
    levelFieldN_gaugeTransform_eq_iff_towerNewAverage_eq F W hΩ hϱ hF hlog u Z D hu
      (fun j hj y hy _ hq _ hΓ ↦
        (norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le hF W Z y hβ
          (fun e h₁ h₂ ↦ by
            have ht := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) j
            have hs := hy e.site ((ht _).trans h₁)
            have he := hy (e.target (Pi.single · 1)) ((ht _).trans h₂)
            have hb : e ∈ retainedBonds L N K Ω ⟨j + 1, by omega⟩ := mem_retainedBonds.mpr
              ⟨Or.inl hs, notMem_levelInnerSites_of_mem_levelSites hΩ hj hs,
                notMem_levelInnerSites_of_mem_levelSites hΩ hj he⟩
            exact hz ⟨j + 1, by omega⟩ ⟨e, hb⟩ hs he) hq hΓ).trans_lt hr)
      (fun j b z h hK he ↦ (he (mem_levelSites_of_mem_retainedBonds_last
        hΩ hroot j b z h hK)).elim)
  have he := (key V' v' hn' (fun j b h₁ h₂ ↦ by
    rw [← hd]
    exact hc j b h₁ h₂)).mp fun _ _ ↦ rfl
  exact (key V v hn hc).mpr (fun j b ↦ by
    rw [hd]
    exact he j b) i l

/-- Equality to the background on retained new averages forces equality on
the ordinary retained tower in any gauge satisfying the normaliser condition. -/
theorem levelFieldN_gaugeTransform_eq_of_normaliser_of_retained {B : Type*} [CStarAlgebra B]
    {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (v : (ι → ZMod (towerSize L N K)) → unitary B)
    (hn : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN B L N K v i z * towerNewNormalizer F W V i z = 1)
    (hd : ∀ (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F W V i l.1 = levelFieldN B L N K W i l.1)
    (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) :
    levelFieldN B L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      v V) i l.1 = levelFieldN B L N K W i l.1 := by
  obtain ⟨r, hr, -, hlog⟩ := exists_ball_localLog_unitary B
  have h := levelFieldN_gaugeTransform_congr_of_normaliser hΩ hroot hϱ hF hlog le_rfl
    (by rwa [mul_zero]) W V W v 1 hn (fun j hj z _ ↦ by
      rw [levelGaugeN_eq _ hj, towerNewNormalizer_self, Pi.one_apply, Pi.one_apply, one_mul])
    (fun j b _ _ ↦ by rw [hd, sub_self, norm_zero])
    (fun j b ↦ by rw [hd, towerNewAverage_self]) i l
  rwa [gaugeTransform_one] at h

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

omit [Nonempty n] [NeZero L] in
/-- At the background itself the normaliser is `1`: a gauge at the normaliser condition is `1` at
the lifts, and equality of the unitary fields is equality of the special unitary ones. -/
theorem eq_gaugeTransform_and_towerLift_eq_one_of_normaliser {N K : ℕ} [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (U V : LevelField ι n L N K)
    (v : (ι → ZMod (towerSize L N K)) → SU) {S : (i : ℕ) → Finset (ι → ZMod (towerSize L N i))}
    (h : toUnitaryLevelField V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        (toUnitaryLevelField U))
    (hn : ∀ i ≤ K, ∀ z ∈ S i, Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
      towerNewNormalizer F (toUnitaryLevelField U) (toUnitaryLevelField U) i z = 1) :
    (∀ i ≤ K, ∀ z ∈ S i, v (towerLift L N K i z) = 1) ∧
      V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U := by
  refine ⟨fun i hi z hz ↦ Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective ?_,
    funext fun l ↦ Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
      (congrFun (h.trans (toUnitaryLevelField_gaugeTransform v U).symm) l)⟩
  have h1 := hn i hi z hz
  rw [towerNewNormalizer_self, Pi.one_apply, mul_one] at h1
  exact h1.trans (map_one _).symm

/-- **The return map of the chart to the group.** The constants precede the tower. At a background
`W` of the class of T. Bałaban, CMP 102 (1985), 277, (14), p. 280, on a domain sequence with `Ω₀`
the torus, every traceless field `y` with `L^{j(l)} ‖y(l)‖ ≤ τ` has an `SU(n)` field
`V y = v y · exp(i y) W`, `v y` at the normaliser condition. The matrices of `V y` are
differentiable in `y` within this ball, the action and the membership in the class are those of
`exp(i y) W`, and two fields with equal logarithmic averages, both in the class, return to the same
data. -/
theorem exists_return_of_regular (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ α : ℝ, 0 ≤ α → α ≤ ε → ∀ εl : ℕ → ℝ,
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) εl Ω K Set.univ
    ∀ U : LevelField ι n L N K,
    let W := toUnitaryLevelField U
    W ∈ reg →
    let B := {y : FineField ι A L N K | (∀ l, (y l : A) ∈ tracelessSelfAdjoint n) ∧
      ∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(y l : A)‖ ≤ τ}
    ∃ (v : FineField ι A L N K → X → SU) (V : FineField ι A L N K → LevelField ι n L N K),
      (∀ y ∈ B, toUnitaryLevelField (V y) = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v y)
            (twistField W y) ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          Matrix.specialUnitaryGroup.toUnitary (v y (towerLift L N K i z)) *
            towerNewNormalizer contourFamily W (twistField W y) i z = 1) ∧
        domainWilsonAction Set.univ (V y) = (Fintype.card n : ℝ)⁻¹ *
          plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y) ∧
        (toUnitaryLevelField (V y) ∈ reg ↔ twistField W y ∈ reg) ∧
        DifferentiableWithinAt ℝ (fun z l ↦ (V z l : A)) B y) ∧
      ∀ y ∈ B, ∀ z ∈ B, twistField W y ∈ reg → twistField W z ∈ reg →
        (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
          towerNewCoord contourFamily W i y b.1 = towerNewCoord contourFamily W i z b.1) →
        mixedData Ω (V y) = mixedData Ω (V z) := by
  classical
  obtain ⟨ν₁, ϱ₁, a, ha, t, ht, _, _, coord⟩ :=
    exists_towerNewCoordC_eq_coe_and_norm_sub_le_of_retained (ι := ι) A hL
  obtain ⟨ν₂, b, hb, s, hs, lift⟩ :=
    exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet (ι := ι) (n := n) hL
  obtain ⟨c, hc, cmp⟩ := exists_toUnitary_mixedData_eq_levelFieldN_of_plaquette
    (ι := ι) (n := n) hL
  obtain ⟨ν₄, ϱ₄, a₄, ha₄, t₄, ht₄, ana⟩ :=
    exists_analyticAt_coe_towerNewNormalizer_of_regular (ι := ι) A hL
  obtain ⟨ν₅, a₅, ha₅, t₅, ht₅, C, hC, near⟩ :=
    exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet (ι := ι) A hL
  obtain ⟨ρ, hρ, -, hlog⟩ := exists_ball_localLog_unitary A
  let d := (Fintype.card ι : ℝ)
  let q := ((Fintype.card ι * L : ℕ) : ℝ)
  let r := 2 * ((d + 1) * (3 * (d + 1) + 5 * L + 2)) * L
  let τ := min (min t s) (min t₄ (min t₅ (ρ / (2 * (q * C + 1)))))
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hτ : 0 < τ := lt_min (lt_min ht hs) (lt_min ht₄ (lt_min ht₅ (by positivity)))
  have hτt : τ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hτs : τ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hτ₄ : τ ≤ t₄ := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₅ : τ ≤ t₅ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqC : 0 ≤ q * C := mul_nonneg hq hC
  have hτρ : q * (C * τ) < ρ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (q * C + 1))).mp
      (show τ ≤ _ from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h' := mul_nonneg hqC hτ.le
    nlinarith only [h, h', hρ, hτ]
  refine ⟨max (max ν₁ ν₂) (max ν₄ ν₅), max (max ϱ₁ ϱ₄) (max r (2 * d * L)),
    min (min a b) (min c (min a₄ a₅)),
    lt_min (lt_min ha hb) (lt_min hc (lt_min ha₄ ha₅)), τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hroot X H α hα hsmall εl reg U W hW B
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hsmall
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  let T : FineField ι A L N K → LevelField ι n L N K := fun y j ↦
    if h : (y j : A) ∈ tracelessSelfAdjoint n then Matrix.specialUnitaryGroup.expTracelessPart
      (Matrix.tracelessToSelfAdjoint n ⟨y j, h⟩) * U j else U j
  have hT (y : FineField ι A L N K) (hy : y ∈ B) : toUnitaryLevelField (T y) = twistField W y := by
    have h := toUnitaryLevelField_expTracelessPart_mul U fun j ↦ ⟨(y j : A), hy.1 j⟩
    refine Eq.trans (congrArg toUnitaryLevelField (funext fun j ↦ ?_)) h
    simp only [T, hy.1 j, dite_true]
  have hw (y : FineField ι A L N K) (hy : y ∈ B) (j : LatticeLink X ι) :
      layerScale L K Ω j.site * ‖(y j : A)‖ ≤ τ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (le_max_left _ _))
      (norm_nonneg _)).trans (hy.2 j)
  have hex (y : FineField ι A L N K) (hy : y ∈ B) :=
    lift N K hN.1.2 hg hroot hϱ.2.1 hα hsmall.1.2 (Set.subset_univ _) U (T y) rfl (hT y hy) hW τ
      hτ.le hτs y rfl (fun l ↦ by
        rw [levelSpacing, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact hy.2 l)
  choose! v hv using hex
  let V : FineField ι A L N K → LevelField ι n L N K := fun y ↦
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v y) (T y)
  have hV (y : FineField ι A L N K) (hy : y ∈ B) : toUnitaryLevelField (V y) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ v y) (twistField W y) := by
    rw [toUnitaryLevelField_gaugeTransform, hT y hy]
  have hreg (y : FineField ι A L N K) (hy : y ∈ B) :
      toUnitaryLevelField (V y) ∈ reg ↔ twistField W y ∈ reg := by
    rw [← hT y hy]
    exact toUnitaryLevelField_gaugeTransform_mem_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1) (v y) (T y)
  refine ⟨v, V, fun y hy ↦ ⟨hV y hy, fun i hi z hz ↦ ?_, ?_, hreg y hy, ?_⟩, ?_⟩
  · have h := (hv y hy).2.1 i hi z hz
    rwa [levelGaugeN_eq _ hi, levelEmbedN, dite_eq_left (Nat.lt_succ_of_le hi),
      ← towerLift_eq_levelEmbed hi] at h
  · rw [(hv y hy).2.2.2, domainWilsonAction_univ, levelWilsonAction_eq]
    change (Fintype.card n : ℝ)⁻¹ * plaquetteAction (Pi.single · 1) (reTrace n) univ
      (toUnitaryLevelField (T y)) = _
    rw [hT y hy]
  · -- the matrices of the return are those of an analytic function on the ball
    let g : FineField ι A L N K → X → unitary A := fun z x ↦
      towerNewNormalizer contourFamily W (twistField W z) (K - layer K Ω x)
        (towerIndex L N K (K - layer K Ω x) x)
    have hga (x : X) : AnalyticAt ℝ (fun z ↦ (g z x : A)) y :=
      ana hN.2.1 hϱ.1.2 hg hroot W hα hsmall.2.2.1 hW (V := fun z ↦ twistField W z)
        (fun l ↦ analyticAt_coe_twistField W l y) y rfl
        (fun l ↦ (hw y hy l).trans hτ₄) _ (Nat.sub_le _ _) _
        ((mem_levelSites_towerIndex_iff hg (Nat.sub_le _ _) x).mpr ⟨hroot ▸ mem_univ x, by
          have := layer_le K Ω x
          omega⟩)
    have hVg (z : FineField ι A L N K) (hz : z ∈ B) (l : LatticeLink X ι) : (V z l : A) =
        star (g z l.site : A) * (twistField W z l : A) *
          (g z (l.target (Pi.single · 1)) : A) := by
      have h1 := congrArg (Subtype.val) (congrFun (hV z hz) l)
      refine Eq.trans ?_ (h1.trans ?_)
      · rfl
      · have h2 (x : X) : Matrix.specialUnitaryGroup.toUnitary (v z x) = (g z x)⁻¹ := by
          refine (congrFun (hv z hz).1 x).trans ?_
          rw [normalizerReturnGauge, ite_eq_left (hroot ▸ mem_univ x)]
        simp only [gaugeTransform_apply, Function.comp_apply, h2, Submonoid.coe_mul,
          ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    have hl (l : LatticeLink X ι) : DifferentiableWithinAt ℝ (fun z ↦ (V z l : A)) B y := by
      have h : AnalyticAt ℝ (fun z ↦ star (g z l.site : A) * (twistField W z l : A) *
          (g z (l.target (Pi.single · 1)) : A)) y :=
        ((((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp (hga _)).mul
          (analyticAt_coe_twistField W l y)).mul (hga _)
      exact (h.differentiableAt.differentiableWithinAt (s := B)).congr (fun z hz ↦ hVg z hz l)
        (hVg y hy l)
    exact (differentiableWithinAt_pi (𝕜 := ℝ) (E := FineField ι A L N K)
      (F' := fun _ : LatticeLink X ι ↦ A)).2 hl
  · intro y hy z hz hty htz hd
    have hcmp (x : FineField ι A L N K) (hx : x ∈ B) (htx : twistField W x ∈ reg) :=
      cmp hg hϱ.2.2 (V x) α hα hsmall.2.1 (fun p ↦ by
        have hh := (((hreg x hx).mpr htx).1 p (LatticePlaquette.meets_univ _ p)).le
        rw [plaquetteHolonomy_toUnitaryLevelField] at hh
        exact hh)
    have hnew (x : FineField ι A L N K) (hx : x ∈ B) (i : Fin (K + 1))
        (l : ↥(retainedBonds L N K Ω i)) :
        ((towerNewAverage contourFamily W (twistField W x) i l.1 *
          (levelFieldN A L N K W i l.1)⁻¹ : unitary A) : A) =
            exp (I • (towerNewCoord contourFamily W i x l.1 : A)) := by
      obtain ⟨-, hq, -, heq⟩ := coord hN.1.1 hϱ.1.1 hg W x τ hτ.le hτt
        (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le
          ha.le (fun _ _ ↦ hsmall.1.1) hW) (hw x hx) i l
      rw [heq, hq]
    funext i l
    apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
    rw [hcmp y hy hty i l, hcmp z hz htz i l, hV y hy, hV z hz]
    refine levelFieldN_gaugeTransform_congr_of_normaliser hg hroot hϱ.2.2
      isContourChoice_contourFamily hlog (mul_nonneg hC hτ.le) hτρ W _ _ _ _ (hv y hy).2.1
      (hv z hz).2.1 (fun j e h₁ h₂ ↦ ?_) (fun j e ↦ mul_right_cancel (Subtype.ext
        ((hnew y hy j e).trans (by rw [hd j e, hnew z hz j e])))) i l
    have hj : (j : ℕ) ≤ K := by omega
    have hcorner : layer K Ω (towerCorner L N K j e.1.site) = K - j :=
      ((mem_levelSites_towerIndex_iff hg hj _).mp (by
        rw [towerIndex_towerCorner hj]
        exact h₁)).2
    refine (near N K hN.2.2 hg hroot hϱ.2.1 hα hsmall.2.2.2 (Set.subset_univ _) hW j e.1
      (by rw [hcorner]; omega) τ hτ.le hτ₅ y (fun l' h _ ↦ ?_) j le_rfl hj e.1
      ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩).trans_eq ?_
    · have hl : layer K Ω l'.site = K - j := ((mem_levelSites_towerIndex_iff hg hj _).mp (by
        rcases h with h | h <;> rw [h]
        exacts [h₁, h₂])).2
      have h3 := hw y hy l'
      rw [layerScale, hl] at h3
      rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    · rw [Nat.sub_self, pow_zero, inv_one, mul_one]

/-- Uniform return to the group fibre. For a small traceless twist the
action and class membership transfer without a regularity assumption on
the twist. Membership implies equality of the special unitary data. -/
theorem exists_mixedData_eq_of_towerNewCoord_eq_zero (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    let H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A :=
      plaquetteDivergence (Pi.single · 1) 1
    ∀ α : ℝ, 0 ≤ α → α ≤ ε → ∀ εl : ℕ → ℝ,
    let reg := domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) εl Ω K Set.univ
    ∀ (U : LevelField ι n L N K) (y : FineField ι A L N K),
    let W := toUnitaryLevelField U
    W ∈ reg → (∀ l, (y l : A) ∈ tracelessSelfAdjoint n) →
    (∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(y l : A)‖ ≤ τ) →
    (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      towerNewCoord contourFamily W i y b.1 = 0) →
    ∃ V : LevelField ι n L N K,
      domainWilsonAction Set.univ V = (Fintype.card n : ℝ)⁻¹ *
        plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField W y) ∧
      (toUnitaryLevelField V ∈ reg ↔ twistField W y ∈ reg) ∧
      (twistField W y ∈ reg → mixedData Ω V = mixedData Ω U) := by
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, ret⟩ := exists_return_of_regular (ι := ι) (n := n) hL
  refine ⟨ν, max ϱ₀ (2 * Fintype.card ι * L), ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hroot X H α hα hsmall εl reg U y W hW hy hw hd
  obtain ⟨v, V, hV, hdata⟩ := ret hN (le_of_max_le_left hϱ) hg hroot α hα hsmall εl U hW
  obtain ⟨-, -, hact, hreg, -⟩ := hV y ⟨hy, hw⟩
  refine ⟨V y, hact, hreg, fun hty ↦ ?_⟩
  have h0 : (0 : FineField ι A L N K) ∈ {y : FineField ι A L N K |
      (∀ l, (y l : A) ∈ tracelessSelfAdjoint n) ∧
      ∀ l, (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l * ‖(y l : A)‖ ≤ τ} := by
    refine ⟨fun _ ↦ Submodule.zero_mem _, fun l ↦ ?_⟩
    rw [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero, mul_zero]
    exact hτ.le
  obtain ⟨hV0, hn0, -⟩ := hV 0 h0
  have ht0 : twistField W (0 : FineField ι A L N K) = W := twistField_zero W
  rw [ht0] at hV0 hn0
  obtain ⟨h1, hU⟩ := eq_gaugeTransform_and_towerLift_eq_one_of_normaliser contourFamily U (V 0)
    (v 0) hV0 hn0
  refine (hdata y ⟨hy, hw⟩ 0 h0 hty (ht0.symm ▸ hW) fun i b ↦ ?_).trans ?_
  · rw [hd, towerNewCoord_zero, Pi.zero_apply]
  · rw [hU]
    exact mixedData_gaugeTransform_eq_of_towerLift_eq_one hg hroot (le_of_max_le_right hϱ) _ U h1

end LatticeGauge.LargeField
