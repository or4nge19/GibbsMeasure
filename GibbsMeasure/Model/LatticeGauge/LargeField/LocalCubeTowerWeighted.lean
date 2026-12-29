/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerAxial

/-!
# A uniform source coefficient for the selected cube

Choose the coefficient before the collar. The global estimate pays for outer rows
using the distance forced by the missing read cone. At depth zero every row is inner.
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge.LargeField

open Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "boxAt(" z ", " r ")" =>
  torusBox (z - (fun _ : ι ↦ ((r : ℕ) : ZMod _))) (2 * r)
local notation "gauge(" u ", " U ")" =>
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U

/-- Turning the global and affine bounds into the two source weights. The only use
of the radius is through the comparison `R ≤ 2 d P`. -/
theorem le_mul_layerDist_add_one_of_inner_outer {d L J R P A D ε₀ ε₁ v : ℝ}
    (hd : 0 ≤ d) (hL : 0 ≤ L) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hR : R ≤ 2 * d * P) (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁)
    (hv : v ≤ 2 * d * L * (2 * (R + J) * (L ^ 2 * ε₀)))
    (hs : v ≤ 2 * d * L * (2 * (L ^ 2 * ε₁) * (D + 3 * d + 1) + J * ε₁) ∨
      (A ≤ D ∧ P ≤ 2 * (D + 1))) :
    let H := 2 * d * L * (1 + 2 * L ^ 2 * (3 * d + 1) + J + 2 * (4 * d + J) * L ^ 2)
    v ≤ H * (D + 1) * ε₁ ∨ (v ≤ H * (D + 1) * ε₀ ∧ A ≤ D) := by
  intro H
  rcases hs with h | ⟨ha, hp⟩
  · left
    refine h.trans ?_
    have h₁' : D + 3 * d + 1 ≤ (3 * d + 1) * (D + 1) := by nlinarith
    have h₂ : J ≤ J * (D + 1) := by nlinarith
    calc _ ≤ 2 * d * L * (2 * (L ^ 2 * ε₁) * ((3 * d + 1) * (D + 1)) +
          J * (D + 1) * ε₁) := by gcongr
      _ = 2 * d * L * (2 * L ^ 2 * (3 * d + 1) + J) * (D + 1) * ε₁ := by ring
      _ ≤ H * (D + 1) * ε₁ := by
        unfold H
        gcongr 2 * d * L * ?_ * (D + 1) * ε₁
        linarith only [show 0 ≤ 2 * (4 * d + J) * L ^ 2 by positivity]
  · right
    refine ⟨hv.trans ?_, ha⟩
    have hr : R + J ≤ (4 * d + J) * (D + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hp hd]
    calc _ ≤ 2 * d * L * (2 * ((4 * d + J) * (D + 1)) * (L ^ 2 * ε₀)) := by gcongr
      _ = 2 * d * L * (2 * (4 * d + J) * L ^ 2) * (D + 1) * ε₀ := by ring
      _ ≤ H * (D + 1) * ε₀ := by unfold H; gcongr; exact le_add_of_nonneg_left (by positivity)

local notation "J" =>
  Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
    2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)

variable (n L) in
/-- Uniform retained-source bounds at a selected layer, including the cutoff at layer
zero. Both the fine and mixed caps hold for the same extension. -/
theorem exists_unitExtension_norm_correctedDatum_le_of_layer (hL : 2 ≤ L) :
    ∃ H ≥ 0, ∀ {P A : ℕ}, 5 ≤ P → L ≤ A → 4 * A ≤ P →
    let R := Fintype.card ι * (P + 2 * A + 3)
    let r := R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L
    ∃ g ≥ 0, ∃ δ > 0, ∀ {N K M k q : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {x c : ι → ZMod (towerSize L N K)},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      q ≤ k → k ≤ K → 2 * (R + 1) ≤ N → (∀ μ, L ^ q ∣ (c μ).val) →
      ZMod.torusSupDist x c ≤ L ^ q → 0 ≤ ε₁ → ε₁ ≤ ε₀ → ε₀ ≤ δ →
      let Δ := truncatedDomains Ω k
      (∀ z, torusDist z x ≤ (L : ℝ) ^ q * r ∨
        (∃ i, K = i + q ∧ torusDist (towerIndex L N K i z) (towerIndex L N K i x) +
          Fintype.card ι ≤ r) → z ∈ Ω (q - 1) ∧ z ∉ Δ (q + 1)) →
      ∀ U : LevelField ι n L N K,
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
        (fun _ ↦ ε₀) (fun _ ↦ ε₀) Δ k (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      MixedCurvatureSmall Δ ε₁ (mixedData Δ U) →
      let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A q a)
      let Ξ := fun a ↦ if a = 0 then univ else C a
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) C →
      ∃ (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N K),
      let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
      (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K))) →
        E l = gauge(u, U) l) ∧
      (∀ l, ‖((E l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ g * ε₀) ∧
      (∀ i b, ‖(mixedData Ξ E i b : Matrix n n ℂ) - 1‖ ≤ g * ε₀) ∧
      ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        let z := towerCorner L N K i b.1.site
        let a := if layer K Ξ z = K - i then z else z + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N K))
        let d := layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ξ
          (layerCorner L K Ξ x) a
        ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ H * (d + 1) * ε₁ ∨
          (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ H * (d + 1) * ε₀ ∧ A ≤ d) := by
  let d := (Fintype.card ι : ℝ)
  let H := 2 * d * L * (1 + 2 * (L : ℝ) ^ 2 * (3 * d + 1) + J +
    2 * (4 * d + J) * (L : ℝ) ^ 2)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast Fintype.card_pos
  have hd₀ : 0 ≤ d := by linarith
  refine ⟨H, by unfold H; positivity, ?_⟩
  intro P A hP hA hPA R r
  obtain ⟨a, ha, hp⟩ :=
    exists_gaugeTransform_norm_correctedDatum_le_and_norm_sub_one_le (ι := ι) n L hL
  obtain ⟨b, hb, hz⟩ :=
    exists_norm_correctedDatum_le_of_mixedCurvatureSmall_finest (ι := ι) n L hL
  let g := 2 * ((R : ℝ) + J) * (L : ℝ) ^ 2
  let κ := 432 * (Real.pi * (d + 1) * (2 * d + 3)) ^ 2 * (L : ℝ) ^ 2
  let β := 4 * (Fintype.card n : ℝ) * (d + 1) ^ 2 * (L : ℝ) ^ 2
  have hg : (R : ℝ) ≤ g := by
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hj : 0 ≤ J := by positivity
    exact (show (R : ℝ) ≤ 2 * (R + J) by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  obtain ⟨δ, hδ, he⟩ := exists_pos_mul_lt (by positivity : 0 < min (1 / 3 : ℝ) (min a b))
    (max g (max κ β))
  refine ⟨g, (Nat.cast_nonneg _).trans hg, δ, hδ, ?_⟩
  intro N K M k q _ ϱ ε₀ ε₁ Ω x c hΩ h0 hϱ hq hk hN hc hx h₁ hε hδ₀ Δ hball U hU hΦ C Ξ hC
  have h₀ := h₁.trans hε
  have small {s t : ℝ} (hs : s ≤ max g (max κ β)) (ht : 0 ≤ t) (ht' : t ≤ ε₀) :
      s * t < min (1 / 3 : ℝ) (min a b) :=
    (mul_le_mul hs (ht'.trans hδ₀) ht
      (le_max_of_le_left ((Nat.cast_nonneg _).trans hg))).trans_lt he
  have size (i) : 2 * (R + 1) ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
  have hr : (R : ℝ) + 3 + (Fintype.card ι : ℝ) ≤ r := by
    unfold r
    push_cast
    change (R : ℝ) + 3 + d ≤ R + 3 * d + 2 + (2 * d + 3) * L
    linarith [show 0 ≤ (2 * d + 3) * L by positivity]
  rcases Nat.eq_zero_or_pos q with hq₀ | hq₀
  · subst q
    have hΔ := isDomainSequence_truncatedDomains hΩ k
    have hΔ₀ : Δ 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
    have hΞ : Ξ 0 = univ := rfl
    have he' (i) (hi : 0 < i) : Ξ i = ∅ := by
      unfold Ξ C
      rw [ite_eq_right hi.ne']
      exact inter_cubeTowerOuterBox_eq_empty c hi
    have hs : ε₁ * R < b := by
      rw [mul_comm]
      exact (small (hg.trans (le_max_left _ _)) h₁ hε).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
    have hout (z) (h : torusDist z x ≤ R + 3) : z ∉ Δ 1 := by
      apply (hball z (.inl ?_)).2
      rw [pow_zero, one_mul]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    classical
    let E : LevelField ι n L N K := fun l ↦
      if l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K)))
      then baseAxial U x l else 1
    have hE (l) (hl : E l ≠ 1) : torusDist l.site x ≤ R ∧ E l = baseAxial U x l := by
      have hm : l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K))) :=
        Classical.byContradiction fun h ↦ hl (ite_eq_right h)
      refine ⟨?_, ite_eq_left hm⟩
      have ht := torusDist_towerIndex_le_of_meets_cubeTowerOuterBox (m := K) (l := l)
        (q := 0) (A := A) (P := P) hx (le_refl R)
        (Or.imp (fun h ↦ (mem_inter.1 h).2) (fun h ↦ (mem_inter.1 h).2) hm)
      change torusDist (towerIndex L N K K l.site) (towerIndex L N K K x) ≤ R at ht
      rwa [towerIndex_self, towerIndex_self] at ht
    have hf (l) : ‖((E l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ g * ε₀ := by
      by_cases hl : E l = 1
      · rw [hl, OneMemClass.coe_one, sub_self, norm_zero]
        exact mul_nonneg ((Nat.cast_nonneg _).trans hg) h₀
      obtain ⟨hd', heq⟩ := hE l hl
      rw [heq]
      refine (norm_baseAxial_sub_one_le_of_mixedCurvatureSmall hΔ hΔ₀ hϱ h₁ hΦ x
        (size K) hout l hd').trans ?_
      rw [mul_comm]
      exact mul_le_mul (hd'.trans hg) hε h₁ ((Nat.cast_nonneg _).trans hg)
    have hw := hz hΔ hΔ₀ hϱ hΞ he' h₁ hs x U E hΦ (size K) hout hE
    refine ⟨baseFrame U x, E, fun _ h ↦ ite_eq_left h, hf, fun i b ↦ ?_, ?_⟩
    · obtain rfl := (hw i b).1
      change ‖((finestAverage L N K E b.1 : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ _
      rw [finestAverage_self_apply]
      exact hf _
    intro i b' z a' D
    have hl (w) : layer K Ξ w = 0 :=
      Nat.eq_zero_of_le_zero (layer_le_of_forall_eq_empty he' (by rw [hΞ]; exact mem_univ _))
    have ha' : a' = z := ite_eq_left (by rw [hl, (hw i b').1, Fin.val_last, Nat.sub_self])
    have hx' : layerCorner L K Ξ x = x := by
      rw [layerCorner, hl]
      funext μ
      simp [blockCorner]
    have hn : 0 ≤ D := layerDist_nonneg (Nat.cast_nonneg L) _ _
    have hH : 2 * d * L ≤ H := by
      apply le_mul_of_one_le_right (by positivity)
      exact ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    left
    have h := (hw i b').2
    have hD : D = layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ξ x z := by
      unfold D
      rw [ha', hx']
    have he : ε₁ * min (R : ℝ) D ≤ ε₁ * (D + 1) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_add_of_nonneg_right
        zero_le_one)) h₁
    have hu := mul_le_mul hH he (mul_nonneg h₁ (le_min (Nat.cast_nonneg _) hn))
      ((by positivity : 0 ≤ 2 * d * L).trans hH)
    rw [hD] at hu
    exact h.trans (hu.trans_eq (by rw [hD]; ring))
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, K = m + (j + 1) := ⟨K - (j + 1), by omega⟩
  subst K
  have hk₀ := (small (le_max_of_le_right (le_max_left κ β)) h₀ le_rfl).trans_le
    (min_le_left _ _)
  have hb₀ := (small (le_max_of_le_right (le_max_right κ β)) h₀ le_rfl).trans_le
    (min_le_left _ _)
  have hk₁ := (small (le_max_of_le_right (le_max_left κ β)) h₁ hε).trans_le (min_le_left _ _)
  have hb₁ := (small (le_max_of_le_right (le_max_right κ β)) h₁ hε).trans_le (min_le_left _ _)
  have hg₀ := (small (le_max_left g _) h₀ le_rfl).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  unfold κ at hk₀ hk₁
  unfold β at hb₀ hb₁
  unfold g at hg₀
  rw [mul_assoc] at hk₀ hb₀ hk₁ hg₀
  have hn₁ : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2 := by
    push_cast
    unfold d at hb₁
    linarith
  obtain ⟨u, E, hin, hout, hf, hm, hw⟩ := hp (m := m) (j := j) (k := k) (x := x)
    (c := c) (P := P) (A := A) hΩ h0 hϱ hq hP hA hc hx (le_refl R) (size m)
    (fun z hz ↦ (hball z (.inl (by unfold r; push_cast; exact hz))).1)
    (fun z hz ↦ (hball z (.inr ⟨m, rfl, by linarith only [hr, hz]⟩)).2)
    h₀ h₁ hg₀ hk₀.le (hb₀.trans (by norm_num)) (hk₁.le.trans (by norm_num)) hn₁ U hU hΦ
  unfold g
  simp only [mul_assoc (2 * ((R : ℝ) + J)) ((L : ℝ) ^ 2) ε₀]
  refine ⟨u, E, hin, hf, fun i b ↦ ?_, ?_⟩
  · have hl : (L : ℝ) ≤ min ϱ (A : ℝ) := le_min (by
      have hd' : (1 : ℝ) ≤ Fintype.card ι := hd
      nlinarith) (by exact_mod_cast hA)
    exact norm_mixedData_ite_zero_univ_sub_one_le hC hl (by positivity) hin hout i b
      (fun hb ↦ hm i ⟨_, hb⟩)
  intro i b
  have hR : (R : ℝ) ≤ 2 * d * P := by
    unfold d
    exact_mod_cast (show R ≤ 2 * Fintype.card ι * P by
      have h := Nat.mul_le_mul_left (Fintype.card ι) (by omega : P + 2 * A + 3 ≤ 2 * P)
      unfold R
      nlinarith)
  exact le_mul_layerDist_add_one_of_inner_outer hd₀ (Nat.cast_nonneg L) (by positivity : 0 ≤ J)
    (layerDist_nonneg (Nat.cast_nonneg L) _ _) hR h₀ h₁ (hw i b).1 (hw i b).2

end LatticeGauge.LargeField
