/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataNormaliser
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliserBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain

/-!
# The return gauge determined by the new-average normaliser

On each layer block the return gauge is the inverse normaliser at its retained site;
outside the first domain it is `1`. This file owns that gauge and its retained-site,
exterior-endpoint and norm properties on the existing layer decomposition.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
  (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
  (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- The return gauge is `a_i(W)(y)⁻¹` on the block of a retained site `y` of level `i`,
and `1` outside the first domain. This is the (NC) repair of the return printed after
Bałaban, CMP 99 (1985), p. 100, (1.143), where the gauge is fixed by (1.29) and (1.19).
Equations (1.139)–(1.140) are hypotheses on the background and fluctuation. -/
noncomputable def normalizerReturnGauge (x : ι → ZMod (towerSize L N K)) : unitary A :=
  if x ∈ Ω 0 then
    (towerNewNormalizer F U₀ W (K - Multiscale.layer K Ω x)
      (towerIndex L N K (K - Multiscale.layer K Ω x) x))⁻¹
  else 1

/-- The (NC) return fixes the exterior by definition. It repairs the return following
Bałaban, CMP 99 (1985), p. 100, (1.143). -/
theorem normalizerReturnGauge_of_notMem {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ω 0) :
    normalizerReturnGauge F U₀ Ω W x = 1 := by
  rw [normalizerReturnGauge, ite_eq_right hx]

variable [NeZero L] [NeZero N] {M : ℕ} {ϱ : ℝ}

/-- A fine site over a retained site receives exactly the inverse normaliser of that
retained site. This is the block-constant (NC) repair of the return following Bałaban,
CMP 99 (1985), p. 100, (1.143). -/
theorem normalizerReturnGauge_eq_of_towerIndex_mem_levelSites
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i ≤ K)
    (x : ι → ZMod (towerSize L N K)) (hx : towerIndex L N K i x ∈ levelSites L N K Ω i) :
    normalizerReturnGauge F U₀ Ω W x =
      (towerNewNormalizer F U₀ W i (towerIndex L N K i x))⁻¹ := by
  obtain ⟨hx0, hxl⟩ := (mem_levelSites_towerIndex_iff hΩ hi x).1 hx
  have he : K - Multiscale.layer K Ω x = i := by omega
  rw [normalizerReturnGauge, ite_eq_left hx0, he]

/-- At the lift of a retained site the (NC) return gauge is its inverse normalizer.
This repairs the return following Bałaban, CMP 99 (1985), p. 100, (1.143). -/
theorem normalizerReturnGauge_levelEmbedN (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i))
    (hz : z ∈ levelSites L N K Ω i) :
    normalizerReturnGauge F U₀ Ω W (levelEmbedN L N K i z) =
      (towerNewNormalizer F U₀ W i z)⁻¹ := by
  have ht := towerIndex_levelEmbedN hi z
  rw [normalizerReturnGauge_eq_of_towerIndex_mem_levelSites F U₀ Ω W hΩ hi _
    (ht.symm ▸ hz), ht]

/-- The explicit return gauge satisfies normaliser normalisation at every retained site,
by cancellation with the inverse normalizer. This is the (NC) return repair. -/
theorem normalizerReturnGauge_normalizerCondition (hΩ : IsDomainSequence L N K M ϱ Ω) :
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      levelGaugeN A L N K (normalizerReturnGauge F U₀ Ω W) i z *
        towerNewNormalizer F U₀ W i z = 1 := by
  intro i hi z hz
  rw [levelGaugeN_eq _ hi, normalizerReturnGauge_levelEmbedN F U₀ Ω W hΩ hi z hz,
    inv_mul_cancel]

/-- A finest retained-bond endpoint outside the retained sites is outside the first
domain. Hence the explicit return fixes it, as required for the proper-domain form of
Bałaban, CMP 99 (1985), 75, (1.30)–(1.31). -/
theorem normalizerReturnGauge_finestExterior (hΩ : IsDomainSequence L N K M ϱ Ω)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i))
    (z : ι → ZMod (towerSize L N i)) (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1))
    (hiK : (i : ℕ) = K) (hzs : z ∉ levelSites L N K Ω i) :
    levelGaugeN A L N K (normalizerReturnGauge F U₀ Ω W) i z = 1 := by
  have hi : (i : ℕ) ≤ K := by omega
  have ht := towerIndex_levelEmbedN hi z
  have hout : levelEmbedN L N K i z ∉ Ω 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos (Multiscale.layer K Ω (levelEmbedN L N K i z)) with hl | hl
    · exact hzs (ht ▸ (mem_levelSites_towerIndex_iff hΩ hi _).2 ⟨h0, by omega⟩)
    · have hin := (mem_levelInnerSites_towerIndex_iff hΩ hi _).2 ⟨h0, by omega⟩
      rw [ht] at hin
      obtain ⟨-, h₁, h₂⟩ := mem_retainedBonds.1 b.2
      rcases hz with rfl | rfl
      · exact h₁ hin
      · exact h₂ hin
  rw [levelGaugeN_eq _ hi, normalizerReturnGauge_of_notMem F U₀ Ω W hout]

omit [NeZero L] [NeZero N] in
/-- The return stays in any subgroup containing the normalisers. In particular this
transfers the special unitary normalizer property to the (NC) return repair. -/
theorem normalizerReturnGauge_mem_subgroup (S : Subgroup (unitary A))
    (hS : ∀ i z, towerNewNormalizer F U₀ W i z ∈ S)
    (x : ι → ZMod (towerSize L N K)) : normalizerReturnGauge F U₀ Ω W x ∈ S := by
  unfold normalizerReturnGauge
  split_ifs
  · exact S.inv_mem (hS _ _)
  · exact S.one_mem

omit [NeZero L] [NeZero N] in
/-- Given bounds on all one-step correction exponents, the return at a site is within
their sum over its layer ancestry of `1`, by the algebraic half of Bałaban, CMP 98 (1985), p. 42,
(163).
The one-step bounds are explicit hypotheses here. -/
theorem norm_normalizerReturnGauge_sub_one_le_of_stepNewGauge {β : ℕ → ℝ}
    (hβ : ∀ m < K, ∀ z : ι → ZMod (towerSize L N m),
      ‖stepNewGauge F L (towerSize L N m) (levelFieldN A L N K U₀ (m + 1))
        (towerNewAverage F U₀ W (m + 1)) z‖ ≤ β m)
    (x : ι → ZMod (towerSize L N K)) (hx : x ∈ Ω 0) :
    ‖(normalizerReturnGauge F U₀ Ω W x : A) - 1‖ ≤
      ∑ m ∈ Finset.Ico (K - Multiscale.layer K Ω x) K, β m := by
  rw [normalizerReturnGauge, ite_eq_left hx, CStarRing.norm_coe_unitary_inv_sub_one]
  exact norm_towerNewNormalizer_sub_one_le_of_stepNewGauge F U₀ W hβ _ _

/-- The normalizer is real analytic at the zero fine field when the background loops
in its backward block cone lie on the branch of the unitary argument. This is the
analytic dependence of
the normaliser recursion in Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105). -/
theorem analyticAt_coe_towerNewNormalizer_of_arg {r : ℝ}
    (hF : IsContourChoice F)
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i))
    (hU : ∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z → ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (towerNewNormalizer F U₀ (twistField U₀ Y) i z : A)) 0 := by
  revert z
  induction hi using Nat.decreasingInduction with
  | self =>
    intro z _
    simp only [towerNewNormalizer_of_le F U₀ _ le_rfl, Pi.one_apply, OneMemClass.coe_one]
    exact analyticAt_const
  | of_succ i hiK ih =>
    intro z hU
    let G (Y : FineField ι A L N K)
        (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :=
      if torusBlockIndex L (towerSize L N i) l.site = z ∧
          torusBlockIndex L (towerSize L N i) (l.target (Pi.single · 1)) = z then
        towerNewAverage F U₀ (twistField U₀ Y) (i + 1) l
      else levelFieldN A L N K U₀ (i + 1) l
    have hG (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :
        AnalyticAt ℝ (fun Y ↦ (G Y l : A)) 0 := by
      by_cases hl : torusBlockIndex L (towerSize L N i) l.site = z ∧
          torusBlockIndex L (towerSize L N i) (l.target (Pi.single · 1)) = z
      · simp only [G, hl]
        have hp (j : ℕ) (hj : i + 1 ≤ j) (y : ι → ZMod (towerSize L N j))
            (hy : towerIndex L N j (i + 1) y ∈
              ({l.site, l.site + Pi.single l.dir 1} : Finset _)) :
            towerIndex L N j i y = z := by
          rw [← LargeField.towerIndex_towerIndex (Nat.le_succ i) hj y]
          rcases Finset.mem_insert.1 hy with he | he
          · rw [he, towerIndex_succ_self_eq_torusBlockIndex]
            exact hl.1
          · rw [Finset.mem_singleton.1 he, towerIndex_succ_self_eq_torusBlockIndex]
            exact hl.2
        exact analyticAt_coe_towerNewAverage_apply_of_cone harg hF U₀ l
          (fun j hj hjK c hs ht t ht' ↦ hU j hj hjK c (hp j hj _ hs) (hp j hj _ ht) t ht')
          (i + 1) (by omega) le_rfl l
          (by simp only [towerIndex_self, Finset.mem_insert, Finset.mem_singleton, true_or])
          (by simp only [towerIndex_self, Finset.mem_insert, Finset.mem_singleton, or_true])
      · simpa only [G, hl, ↓reduceIte] using
          (analyticAt_const : AnalyticAt ℝ (fun _ : FineField ι A L N K ↦
            (levelFieldN A L N K U₀ (i + 1) l : A)) 0)
    have hG0 : G 0 = levelFieldN A L N K U₀ (i + 1) := by
      funext l
      dsimp only [G]
      split_ifs <;> simp only [twistField_zero, towerNewAverage_self]
    have hθeq (Y : FineField ι A L N K) :
        stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1))
          (towerNewAverage F U₀ (twistField U₀ Y) (i + 1)) z =
        stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1)) (G Y) z := by
      apply stepNewGauge_congr
      intro q hq Γ hΓ
      refine pathHolonomy_congr fun l hl ↦ ?_
      obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
      obtain ⟨hs, ht⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z
        (mem_blockOffsets.1 hq) hl
      exact (ite_eq_left ⟨hs, ht⟩).symm
    have hθ : AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
        (stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1))
          (towerNewAverage F U₀ (twistField U₀ Y) (i + 1)) z : A)) 0 := by
      simp only [hθeq]
      exact analyticAt_coe_stepNewGauge F L (towerSize L N i) hG hG0 z
    have hcenter : towerIndex L N (i + 1) i (torusBlockCenter L (towerSize L N i) z) = z :=
      (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) i _).trans
        (torusBlockIndex_torusBlockCenter z)
    have hn := ih (torusBlockCenter L (towerSize L N i) z)
      (fun j hj hjK c hs ht t ht' ↦ hU j (by omega) hjK c
        (by rw [← LargeField.towerIndex_towerIndex (Nat.le_succ i) (by omega) c.site,
          hs]
            exact hcenter)
        (by rw [← LargeField.towerIndex_towerIndex (Nat.le_succ i) (by omega)
          (c.target (Pi.single · 1)), ht]
            exact hcenter) t ht')
    have he : (fun Y : FineField ι A L N K ↦
        (towerNewNormalizer F U₀ (twistField U₀ Y) i z : A)) = fun Y ↦
        (towerNewNormalizer F U₀ (twistField U₀ Y) (i + 1)
          (torusBlockCenter L (towerSize L N i) z) : A) *
        exp (I • (stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1))
          (towerNewAverage F U₀ (twistField U₀ Y) (i + 1)) z : A)) := by
      funext Y
      rw [towerNewNormalizer_of_lt F U₀ _ hiK, Submonoid.coe_mul,
        selfAdjoint.expUnitary_coe]
    rw [he]
    exact hn.mul ((exp_analytic (𝕂 := ℝ) _).comp (hθ.const_smul (c := I)))

/-- The return gauge and its inverse are real analytic in the fine field at zero on
the argument branch on the queried site's backward layer-block cone.
This assertion is at zero and states no uniform weighted radius. -/
theorem analyticAt_coe_normalizerReturnGauge_of_arg {r : ℝ}
    (hF : IsContourChoice F)
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (x : ι → ZMod (towerSize L N K))
    (hU : x ∈ Ω 0 → let i := K - Multiscale.layer K Ω x
      ∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = towerIndex L N K i x →
      towerIndex L N j i (c.target (Pi.single · 1)) = towerIndex L N K i x →
      ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (normalizerReturnGauge F U₀ Ω (twistField U₀ Y) x : A)) 0 ∧
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (((normalizerReturnGauge F U₀ Ω (twistField U₀ Y) x)⁻¹ : unitary A) : A)) 0 := by
  by_cases hx : x ∈ Ω 0
  · simp only [normalizerReturnGauge, hx, ↓reduceIte, inv_inv]
    have hn := analyticAt_coe_towerNewNormalizer_of_arg F U₀ hF harg
      (Nat.sub_le K _) (towerIndex L N K (K - Multiscale.layer K Ω x) x) (hU hx)
    refine ⟨?_, hn⟩
    simp only [← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp hn
  · simp only [normalizerReturnGauge, hx, ↓reduceIte, inv_one, OneMemClass.coe_one]
    exact ⟨analyticAt_const, analyticAt_const⟩

/-- The field returned by the normaliser gauge is real analytic at zero in matrix
coordinates, on the background tower argument branch. This is the analytic return
construction repairing the return following Bałaban, CMP 99 (1985), p. 100, (1.143). -/
theorem analyticAt_coe_normalizerReturn_of_arg {r : ℝ}
    (hF : IsContourChoice F)
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (hU : ∀ x ∈ ({l.site, l.target (Pi.single · 1)} : Finset _), x ∈ Ω 0 →
      let i := K - Multiscale.layer K Ω x
      ∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = towerIndex L N K i x →
      towerIndex L N j i (c.target (Pi.single · 1)) = towerIndex L N K i x →
      ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U₀ (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (normalizerReturnGauge F U₀ Ω (twistField U₀ Y)) (twistField U₀ Y) l : unitary A) : A))
          0 := by
  simp only [gaugeTransform_apply, Submonoid.coe_mul]
  exact (((analyticAt_coe_normalizerReturnGauge_of_arg F U₀ Ω hF harg l.site
      (hU _ (Finset.mem_insert_self _ _))).1).mul
    (analyticAt_coe_twistField U₀ l 0)).mul
      (analyticAt_coe_normalizerReturnGauge_of_arg F U₀ Ω hF harg
        (l.target (Pi.single · 1)) (hU _ (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))).2

/-- The normaliser is real analytic at the zero fine field when all background tower
loops lie on the branch of the unitary argument. This is the analytic dependence of
the normaliser recursion of Bałaban, CMP 98 (1985), pp. 31–32, (89)–(91), (105).
The finite path family here is arbitrary. -/
theorem analyticAt_coe_towerNewNormalizer_of_towerLoopsNear {r : ℝ}
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U₀) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (towerNewNormalizer F U₀ (twistField U₀ Y) i z : A)) 0 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [towerNewNormalizer_of_le F U₀ _ le_rfl, Pi.one_apply, OneMemClass.coe_one]
    exact analyticAt_const
  | of_succ i hiK ih =>
    have hfun : (fun Y : FineField ι A L N K ↦
        (towerNewNormalizer F U₀ (twistField U₀ Y) i z : A)) =
        fun Y ↦ (towerNewNormalizer F U₀ (twistField U₀ Y) (i + 1)
          (torusBlockCenter L (towerSize L N i) z) : A) *
          exp (I • (stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U₀ (i + 1))
            (towerNewAverage F U₀ (twistField U₀ Y) (i + 1)) z : A)) := by
      funext Y
      rw [towerNewNormalizer_of_lt F U₀ _ hiK, Submonoid.coe_mul,
        selfAdjoint.expUnitary_coe]
    rw [hfun]
    have hG (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :=
      analyticAt_coe_towerNewAverage_of_arg F U₀ harg hU hiK l
    have hθ := analyticAt_coe_stepNewGauge F L (towerSize L N i)
      (V₀ := levelFieldN A L N K U₀ (i + 1)) hG
      (by rw [twistField_zero, towerNewAverage_self]) z
    exact (ih _).mul ((exp_analytic (𝕂 := ℝ) _).comp (hθ.const_smul (c := I)))

/-- The return gauge and its inverse are real analytic in the fine field at zero on
the background tower argument branch for an arbitrary finite path family.
This assertion is at zero and states no uniform weighted radius. -/
theorem analyticAt_coe_normalizerReturnGauge_of_towerLoopsNear {r : ℝ}
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U₀) (x : ι → ZMod (towerSize L N K)) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (normalizerReturnGauge F U₀ Ω (twistField U₀ Y) x : A)) 0 ∧
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      (((normalizerReturnGauge F U₀ Ω (twistField U₀ Y) x)⁻¹ : unitary A) : A)) 0 := by
  by_cases hx : x ∈ Ω 0
  · simp only [normalizerReturnGauge, hx, ↓reduceIte, inv_inv]
    have hn := analyticAt_coe_towerNewNormalizer_of_towerLoopsNear F U₀ harg hU
      (Nat.sub_le K _) (towerIndex L N K (K - Multiscale.layer K Ω x) x)
    refine ⟨?_, hn⟩
    simp only [← Unitary.star_eq_inv, Unitary.coe_star]
    exact ((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp hn
  · simp only [normalizerReturnGauge, hx, ↓reduceIte, inv_one, OneMemClass.coe_one]
    exact ⟨analyticAt_const, analyticAt_const⟩

/-- The field returned by the normaliser gauge is real analytic at zero in matrix
coordinates, on the background tower argument branch. This is the analytic return
construction repairing the return following Bałaban, CMP 99 (1985), p. 100, (1.143). -/
theorem analyticAt_coe_normalizerReturn_of_towerLoopsNear {r : ℝ}
    (harg : ∀ {f : FineField ι A L N K → unitary A} {p₀ : FineField ι A L N K},
      AnalyticAt ℝ (fun p ↦ (f p : A)) p₀ → ‖(f p₀ : A) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : A)) p₀)
    (hU : TowerLoopsNear A L N K r U₀)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    AnalyticAt ℝ (fun Y : FineField ι A L N K ↦
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (normalizerReturnGauge F U₀ Ω (twistField U₀ Y)) (twistField U₀ Y) l : unitary A) : A))
          0 := by
  simp only [gaugeTransform_apply, Submonoid.coe_mul]
  exact (((analyticAt_coe_normalizerReturnGauge_of_towerLoopsNear F U₀ Ω harg hU l.site).1).mul
    (analyticAt_coe_twistField U₀ l 0)).mul
      (analyticAt_coe_normalizerReturnGauge_of_towerLoopsNear F U₀ Ω harg hU
        (l.target (Pi.single · 1))).2

end LatticeGauge

/-- info:
'LatticeGauge.normalizerReturnGauge_of_notMem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_of_notMem

/-- info:
'LatticeGauge.normalizerReturnGauge_eq_of_towerIndex_mem_levelSites' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_eq_of_towerIndex_mem_levelSites

/-- info:
'LatticeGauge.normalizerReturnGauge_levelEmbedN' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_levelEmbedN

/-- info:
'LatticeGauge.normalizerReturnGauge_normalizerCondition' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_normalizerCondition

/-- info:
'LatticeGauge.normalizerReturnGauge_finestExterior' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_finestExterior

/-- info:
'LatticeGauge.normalizerReturnGauge_mem_subgroup' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge_mem_subgroup

/-- info:
'LatticeGauge.norm_normalizerReturnGauge_sub_one_le_of_stepNewGauge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_normalizerReturnGauge_sub_one_le_of_stepNewGauge

/-- info:
'LatticeGauge.analyticAt_coe_towerNewNormalizer_of_arg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_towerNewNormalizer_of_arg

/-- info:
'LatticeGauge.analyticAt_coe_normalizerReturnGauge_of_arg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_normalizerReturnGauge_of_arg

/-- info:
'LatticeGauge.analyticAt_coe_normalizerReturn_of_arg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_normalizerReturn_of_arg

/-- info:
'LatticeGauge.normalizerReturnGauge' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.normalizerReturnGauge

/-- info:
'LatticeGauge.analyticAt_coe_towerNewNormalizer_of_towerLoopsNear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_towerNewNormalizer_of_towerLoopsNear

/-- info:
'LatticeGauge.analyticAt_coe_normalizerReturnGauge_of_towerLoopsNear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_normalizerReturnGauge_of_towerLoopsNear

/-- info:
'LatticeGauge.analyticAt_coe_normalizerReturn_of_towerLoopsNear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_normalizerReturn_of_towerLoopsNear
