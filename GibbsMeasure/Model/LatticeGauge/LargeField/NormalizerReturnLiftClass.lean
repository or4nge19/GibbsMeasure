/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnClass

/-!
# The special unitary lift of the normalizer return at the regularity class

T. Bałaban, CMP 99 (1985), 75, p. 100, Proposition 7, (1.139)–(1.140): for a background `U₀` of
the regularity class at a constant plaquette threshold and the twisted field `e^{iY} U₀` with
`|Y(b)| ≤ θ L^{-j(b)}`, the normalizer return gauge of the twisted field lifts to `SU(n)`, meets
the normaliser condition, is `1` off `Ω₀` and leaves the Wilson action invariant.

* `exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet`.
-/

@[expose] public section

open Complex NormedSpace
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **The special unitary lift of the normalizer return at the class** (the gauge `u` of CMP 99
(1985), 75, p. 100, before Proposition 7, under (1.139) and the first bound of (1.140), through the
form of (1.143) on the backward cones of the layer blocks): for `2 ≤ L` there are `ν`, `α₁ > 0`
and `θ₀ > 0` such that, on every torus `N ≥ ν` and depth `K`, for a domain sequence with `Ω₀` the
whole torus and the separation of the cone loops, a background `V₀ = U₀` of the class at a
constant plaquette threshold `α ≤ α₁` and `V = W = e^{iY} V₀` with `|Y(b)| ≤ θ L^{-j(b)}`,
`θ ≤ θ₀`, the normalizer return gauge of `V` is special unitary, meets the normaliser condition, is
`1` off `Ω₀` and leaves the Wilson action of `W` invariant. -/
theorem exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ α₁ > 0, ∃ θ₀ > 0, ∀ (N K : ℕ) [NeZero N], ν ≤ N →
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = Finset.univ →
      2 * (((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2)) * L ≤ ϱ →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {α : ℝ}, 0 ≤ α → α ≤ α₁ →
      ∀ {εl : ℕ → ℝ} {Yr : Set (ι → ZMod (towerSize L N K))},
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Yr →
      ∀ (U₀ W : LevelField ι n L N K)
        {V₀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)},
      toUnitaryLevelField U₀ = V₀ → toUnitaryLevelField W = V →
      V₀ ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Yr →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ₀ → ∀ Y : FineField ι (Matrix n n ℂ) L N K, V = twistField V₀ Y →
      (∀ b, ‖(Y b : Matrix n n ℂ)‖ ≤ θ * levelSpacing L (linkLayer (Pi.single · 1) K Ω b)) →
      ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
          normalizerReturnGauge (contourFamily (ι := ι)) V₀ Ω V ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
          levelGaugeN (Matrix n n ℂ) L N K (Matrix.specialUnitaryGroup.toUnitary ∘ v) i z *
            towerNewNormalizer (contourFamily (ι := ι)) V₀ V i z = 1) ∧
        (∀ x ∉ Ω 0, v x = 1) ∧
        ∀ R : Set (ι → ZMod (towerSize L N K)),
          LargeField.domainWilsonAction R
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v W) =
            LargeField.domainWilsonAction R W := by
  obtain ⟨ν, α₁, hα₁, θ₀, hθ₀, C, hC, H⟩ :=
    exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet (ι := ι)
      (Matrix n n ℂ) hL
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary (Matrix n n ℂ))
  have harg : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ) :=
    fun u hu ↦ hball (u : Matrix n n ℂ) (by rwa [Metric.mem_ball, dist_eq_norm]) u rfl
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨α₂, hα₂⟩ : ∃ α₂ : ℝ, α₂ = min (min α₁ (1 / (3 * (κ + 1) * (L : ℝ) ^ 2)))
      (1 / (16 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * Fintype.card n)) := ⟨_, rfl⟩
  have hα₂0 : 0 < α₂ := by
    rw [hα₂]; exact lt_min (lt_min hα₁ (by positivity)) (by positivity)
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ₂ : ℝ, θ₂ = min (θ₀ / L) (min
      (1 / (4 * (((Fintype.card ι : ℝ) + 1) * L) * ((C + 1) * L) * Fintype.card n))
      (ρ / (2 * ((Fintype.card ι : ℝ) * L + 1) * ((C + 1) * L)))) := ⟨_, rfl⟩
  have hθ₂0 : 0 < θ₂ := by
    rw [hθ₂]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ν + 2 * ((2 * Fintype.card ι + 3) * L + 1), α₂, hα₂0, θ₂, hθ₂0, ?_⟩
  intro N K _ hN M ϱ Ω hΩ h0 hϱ S α hα hαα₂ εl Yr hYr U₀ W V₀ V hV₀ hV hU₀ θ hθ hθθ₂ Y hVY hY
  subst hVY
  have hNν : ν ≤ N := by omega
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    le_trans (by omega) (Nat.le_mul_of_pos_left N (by omega))
  have hαα₁ : α ≤ α₁ :=
    hαα₂.trans (by rw [hα₂]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hLα : (0 : ℝ) ≤ (L : ℝ) ^ 2 * α := by positivity
  have hκα : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (κ + 1) * (L : ℝ) ^ 2)).1
      (hαα₂.trans (by rw [hα₂]; exact (min_le_left _ _).trans (min_le_right _ _)))
    rw [← hκ]
    linarith only [h, hLα]
  have hαn : 8 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * α) * Fintype.card n ≤
      1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) <
      16 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * Fintype.card n)).1
      (hαα₂.trans (by rw [hα₂]; exact min_le_right _ _))
    linarith only [h]
  have hLθ : (L : ℝ) * θ ≤ θ₀ := by
    have h := (le_div_iff₀ hL0).1 (hθθ₂.trans (by rw [hθ₂]; exact min_le_left _ _))
    linarith only [h]
  have hCθ : 0 ≤ C * ((L : ℝ) * θ) := by positivity
  have hθn : 2 * (((Fintype.card ι : ℝ) + 1) * L) * (C * ((L : ℝ) * θ)) * Fintype.card n ≤
      1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) <
      4 * (((Fintype.card ι : ℝ) + 1) * L) * ((C + 1) * L) * Fintype.card n)).1
      (hθθ₂.trans (by rw [hθ₂]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have h2 : 0 ≤ (((Fintype.card ι : ℝ) + 1) * L) * ((L : ℝ) * θ) * Fintype.card n := by
      positivity
    linarith only [h, h2]
  have hr₁ : ((Fintype.card ι * L : ℕ) : ℝ) * (C * ((L : ℝ) * θ)) <
      min ρ (2 / Fintype.card n) := by
    push_cast
    refine lt_min ?_ ?_
    · have h := (le_div_iff₀ (by positivity : (0 : ℝ) <
        2 * ((Fintype.card ι : ℝ) * L + 1) * ((C + 1) * L))).1
        (hθθ₂.trans (by rw [hθ₂]; exact (min_le_right _ _).trans (min_le_right _ _)))
      have h3 : 0 ≤ (Fintype.card ι : ℝ) * L * ((L : ℝ) * θ) := by positivity
      have h4 : 0 ≤ C * ((L : ℝ) * θ) := hCθ
      have h5 : 0 ≤ (L : ℝ) * θ := by positivity
      linarith only [h, h3, h4, h5, hρ]
    · rw [lt_div_iff₀ hn0]
      have h6 : 0 ≤ (L : ℝ) * (C * ((L : ℝ) * θ)) * Fintype.card n := by positivity
      have h7 : 0 ≤ (Fintype.card ι : ℝ) * L * (C * ((L : ℝ) * θ)) * Fintype.card n := by
        positivity
      linarith only [hθn, h6, h7]
  have hϱ1 : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    have h1 : (1 : ℝ) ≤ 3 * (Fintype.card ι + 1) + 5 * L + 2 := by linarith only [hd0, hL0]
    have h := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L)
    linarith only [h, hϱ]
  -- the corner of the layer block of a site
  have hcorner : ∀ x : ι → ZMod (towerSize L N K),
      K - Multiscale.layer K Ω (towerCorner L N K (K - Multiscale.layer K Ω x)
        (towerIndex L N K (K - Multiscale.layer K Ω x) x)) ≤ K - Multiscale.layer K Ω x := by
    intro x
    have hJK := Multiscale.layer_le K Ω x
    have hx0 : x ∈ Ω 0 := by rw [h0]; exact Finset.mem_univ _
    have hxJ : x ∈ Ω (Multiscale.layer K Ω x) := (hΩ.mem_iff_le_layer hJK hx0).2 le_rfl
    have hz := hΩ.mem_of_towerIndex_eq (Nat.sub_le K (Multiscale.layer K Ω x)) (by omega) hJK
      (towerIndex_towerCorner (Nat.sub_le K (Multiscale.layer K Ω x))
        (towerIndex L N K (K - Multiscale.layer K Ω x) x)).symm hxJ
    have hz0 : towerCorner L N K (K - Multiscale.layer K Ω x)
        (towerIndex L N K (K - Multiscale.layer K Ω x) x) ∈ Ω 0 := by
      rw [h0]; exact Finset.mem_univ _
    have hle := (hΩ.mem_iff_le_layer hJK hz0).1 hz
    omega
  -- closeness of the new averages on the layer block of a site
  have hclose : ∀ x : ι → ZMod (towerSize L N K), ∀ m, K - Multiscale.layer K Ω x ≤ m → m ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      towerIndex L N m (K - Multiscale.layer K Ω x) l.site =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      towerIndex L N m (K - Multiscale.layer K Ω x) (l.site + Pi.single l.dir 1) =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      ‖((towerNewAverage (contourFamily (ι := ι)) V₀ (twistField V₀ Y) m l :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - levelFieldN (Matrix n n ℂ) L N K V₀ m l‖ ≤
          C * ((L : ℝ) * θ) := by
    intro x m hm hmK l hs ht
    have hb := H N K hNν hΩ h0 hϱ hα hαα₁ hYr hU₀ (K - Multiscale.layer K Ω x)
      ⟨towerIndex L N K (K - Multiscale.layer K Ω x) x, l.dir⟩ (hcorner x) ((L : ℝ) * θ)
      (by positivity) hLθ Y (fun b hb₁ _ ↦ (hY b).trans
        ((mul_le_mul_of_nonneg_left (levelSpacing_linkLayer_le_of_towerIndex_mem hΩ hϱ1
          (j := K - Multiscale.layer K Ω x) (Nat.sub_le K _)
          ⟨towerIndex L N K (K - Multiscale.layer K Ω x) x, l.dir⟩ (hcorner x) hb₁) hθ).trans_eq
          (by ring)))
      m hm hmK l ⟨Or.inl hs, Or.inl ht⟩
    exact hb.trans (mul_le_of_le_one_right hCθ (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)))
  -- the blocks of the next level inside the layer block
  have hbl : ∀ x : ι → ZMod (towerSize L N K), ∀ j, K - Multiscale.layer K Ω x ≤ j →
      ∀ y : ι → ZMod (towerSize L N j),
      towerIndex L N j (K - Multiscale.layer K Ω x) y =
        towerIndex L N K (K - Multiscale.layer K Ω x) x →
      ∀ z : ι → ZMod (towerSize L N (j + 1)), torusBlockIndex L (towerSize L N j) z = y →
      towerIndex L N (j + 1) (K - Multiscale.layer K Ω x) z =
        towerIndex L N K (K - Multiscale.layer K Ω x) x := by
    intro x j hj y hy z hz
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hj, hz, hy]
  refine exists_specialUnitary_normalizerReturnGauge_of_close (contourFamily (ι := ι))
    isContourChoice_contourFamily U₀ W hV₀ hV Ω hΩ harg hCθ hCθ hr₁ ?_ ?_
  · intro x _ j hj hjK c hs ht
    refine ⟨fun l hl ↦ ?_, fun t ht' ↦ ?_⟩
    · have hl' := mem_doubleBlockLinks.1 hl
      exact hclose x (j + 1) (by omega) (by omega) l
        (hl'.1.elim (hbl x j hj _ hs _) (hbl x j hj _ ht _))
        (hl'.2.elim (hbl x j hj _ hs _) (hbl x j hj _ ht _))
    · have h1 := norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet_of_layer hL
        hN' hΩ h0 hϱ hα hκα hYr hU₀ x hj hjK c hs ht'
      have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
      rw [lt_div_iff₀ hn0]
      push_cast
      linarith only [h2, hαn, hθn]
  · intro x _ j hj hjK y hy l h₁ h₂
    exact hclose x (j + 1) (by omega) (by omega) l (hbl x j hj y hy _ h₁) (hbl x j hj y hy _ h₂)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet
