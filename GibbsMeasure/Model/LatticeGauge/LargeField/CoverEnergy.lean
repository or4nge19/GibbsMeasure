/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverVariational
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# Descent after cancelling the fixed plaquettes

On an exact mixed fibre, the finest mixed plaquettes have prescribed
holonomy. Only the remaining squares count towards the action estimate
for improving a field outside the inner window.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "𝔸" => Matrix n n ℂ

/-- Cancel the common summands in a Wilson action comparison before
passing from trace to operator norm. -/
theorem sum_norm_sub_one_sq_le_of_sum_normalizedWilsonEnergy_le {I : Type*} [Fintype I]
    (T : Finset I) (U V : I → unitary 𝔸)
    (he : ∀ i ∉ T, normalizedWilsonEnergy n (U i) = normalizedWilsonEnergy n (V i))
    (h : ∑ i, normalizedWilsonEnergy n (U i) ≤ ∑ i, normalizedWilsonEnergy n (V i)) :
    ∑ i ∈ T, ‖(U i : 𝔸) - 1‖ ^ 2 ≤ Fintype.card n * ∑ i ∈ T, ‖(V i : 𝔸) - 1‖ ^ 2 := by
  classical
  have he' : ∑ i ∈ Tᶜ, normalizedWilsonEnergy n (U i) =
      ∑ i ∈ Tᶜ, normalizedWilsonEnergy n (V i) :=
    sum_congr rfl fun i hi ↦ he i (mem_compl.mp hi)
  rw [← sum_add_sum_compl T, ← sum_add_sum_compl T (fun i ↦ normalizedWilsonEnergy n (V i)),
    he', add_le_add_iff_right] at h
  calc
    _ ≤ 2 * Fintype.card n * ∑ i ∈ T, normalizedWilsonEnergy n (U i) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ ↦ norm_sub_one_sq_le_normalizedWilsonEnergy _
    _ ≤ 2 * Fintype.card n * ∑ i ∈ T, normalizedWilsonEnergy n (V i) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      calc
        _ ≤ 2 * Fintype.card n * (‖(V i : 𝔸) - 1‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (normalizedWilsonEnergy_le_norm_sub_one_sq _) (by positivity)
        _ = _ := by ring

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open scoped Classical in
/-- The first descent test from a bound on the squared curvature of a trial
field on the complement of the finest mixed plaquettes. The bound δ₀
on the fixed exterior enters only the zeroth layer. The energy of this
exterior may be arbitrarily large. -/
theorem exists_descent_of_sum_norm_plaquetteHolonomy_sq (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ {a b δ δ₀ : ℝ}, a ≤ c → 0 ≤ δ →
      let d := fun j : ℕ ↦ if j = 0 then max δ δ₀ else δ
      (∀ p, let j := plaquetteLayer (Pi.single · 1) k Ω p
        d j < b * levelSpacing L j ^ 2) →
      (∀ l, let j := linkLayer (Pi.single · 1) k Ω l
        Fintype.card ι * (2 * d j) < b * levelSpacing L j ^ 3) →
      let P := LatticePlaquette (ι → ZMod (towerSize L N K)) ι
      let T := univ.filter fun p : P ↦ ¬ IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p
      let F := fun (W : LevelField ι n L N K) i x ↦ mixedData (truncatedDomains Ω k) W i x
      let R := fun t ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ t) (fun _ ↦ t)
        Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let H := fun (W : LevelField ι n L N K) (p : P) ↦
        ((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) : 𝔸)
      ∀ W, (∀ p ∉ T, ‖H W p - 1‖ ≤ δ₀) →
      Fintype.card n * ∑ p ∈ T, ‖H W p - 1‖ ^ 2 ≤ δ ^ 2 →
      ∀ U ∈ closure {V ∈ R a | F V = F W}, F U = F W ∧ W ∈ R b ∧
        (U ∈ R b ∨ domainWilsonAction Set.univ W < domainWilsonAction Set.univ U) := by
  obtain ⟨c, hc, G⟩ := exists_mixedData_eq_of_mem_closure (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hs k hk a b δ δ₀ ha hδ d hp hl P T F R H W hw ht U hu
  have hf : F U = F W := G hΩ hs hk (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
    (fun _ ↦ a) (fun _ ↦ a) (fun _ ↦ ha) (F W) U hu
  have hΩ' := isDomainSequence_truncatedDomains hΩ k
  have hr := (truncatedDomains_of_le (Ω := Ω) (Nat.zero_le k)).trans hroot
  let A := fun (Z : LevelField ι n L N K) (p : P) ↦
    plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField Z) p
  have hA (Z : LevelField ι n L N K) (p : P) : (A Z p : 𝔸) = H Z p := by
    simp only [A, H, plaquetteHolonomy_toUnitaryLevelField,
      Matrix.specialUnitaryGroup.coe_toUnitary]
  have low (j : ℕ) : δ ≤ d j := by
    unfold d
    split
    · exact le_max_left _ _
    · exact le_rfl
  have anti : Antitone d := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := by omega
      rw [hi, hj]
    · rw [show d j = δ by simp [d, hj]]
      exact low i
  have mixed (p : P) (h : p ∉ T) :
      IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p := by
    by_contra hn
    exact h (mem_filter.mpr ⟨mem_univ _, hn⟩)
  have zero (p : P) (h : p ∉ T) : plaquetteLayer (Pi.single · 1) k Ω p = 0 := by
    have hm := (mixed p h).2
    have hid : towerIndex (ι := ι) L N K K = id := funext towerIndex_self
    simp only [Fin.val_last, Nat.sub_self, Nat.zero_add, hid, image_id] at hm
    by_contra hn
    have hj : 1 ≤ plaquetteLayer (Pi.single · 1) K (truncatedDomains Ω k) p := by
      simp only [plaquetteLayer, layer_truncatedDomains hk, layer_truncatedDomains_self]
      exact Nat.one_le_iff_ne_zero.mpr hn
    have hK := hj.trans (plaquetteLayer_le _ _ _ _)
    have hc := (le_plaquetteLayer_iff (Pi.single · 1)
      (Ω := truncatedDomains Ω k) (fun j _ hj ↦ hΩ'.antitone j hj) le_rfl hK p).mp hj
    rcases hm with he | ⟨h₁, h₂, h₃, h₄⟩
    · omega
    exact hc.elim h₁ (fun h ↦ h.elim h₂ (fun h ↦ h.elim h₃ h₄))
  have sub (V) (hv : F V = F W) (hle : levelWilsonAction V ≤ levelWilsonAction W) : V ∈ R b := by
    have he (p : P) (h : p ∉ T) : A V p = A W p := by
      have hm := mixed p h
      have hd := congrArg (fun Φ ↦ mixedHolonomy (truncatedDomains Ω k) Φ (Fin.last K) p) hv
      have hcone : ∀ l ∈ p.links (Pi.single · 1),
          IsMixedCone (truncatedDomains Ω k) (Fin.last K) l :=
        fun _ hl ↦ isMixedCone_of_isMixedPlaquette hΩ' hr hs hm hl
      change mixedHolonomy (truncatedDomains Ω k) (mixedData (truncatedDomains Ω k) V)
        (Fin.last K) p = mixedHolonomy (truncatedDomains Ω k)
          (mixedData (truncatedDomains Ω k) W) (Fin.last K) p at hd
      rw [mixedHolonomy_mixedData hcone, mixedHolonomy_mixedData hcone] at hd
      simp only [Fin.val_last, finestAverage_self] at hd
      simp only [A, plaquetteHolonomy_toUnitaryLevelField, hd]
    have hsum := sum_norm_sub_one_sq_le_of_sum_normalizedWilsonEnergy_le T (A V) (A W)
      (fun p h ↦ congrArg _ (he p h)) hle
    have bound (p : P) :
        ‖(A V p : 𝔸) - 1‖ ≤ d (plaquetteLayer (Pi.single · 1) k Ω p) := by
      by_cases h : p ∈ T
      · refine le_trans (le_of_sq_le_sq ?_ hδ) (low _)
        refine (single_le_sum (f := fun q ↦ ‖(A V q : 𝔸) - 1‖ ^ 2)
          (fun q _ ↦ sq_nonneg _) h).trans (hsum.trans ?_)
        simpa only [hA] using ht
      rw [he p h, hA, zero p h]
      exact (hw p h).trans (le_max_right _ _)
    refine ⟨fun p _ ↦ (bound p).trans_lt (hp p), fun l _ ↦ ?_⟩
    refine lt_of_le_of_lt (norm_plaquetteDivergence_le_of_meets _ (hδ.trans (low _)) _ l ?_)
      (hl l)
    intro p h₁ h₂
    exact (bound p).trans (anti (max_le (layer_le_plaquetteLayer_of_meets _ _ _ h₁)
      (layer_le_plaquetteLayer_of_meets _ _ _ h₂)))
  refine ⟨hf, sub W rfl le_rfl, ?_⟩
  rw [domainWilsonAction_univ, domainWilsonAction_univ]
  exact (le_or_gt (levelWilsonAction U) (levelWilsonAction W)).imp_left (sub U hf)

open scoped Classical in
/-- A radius test in terms of just the number of finest plaquettes which
are absent from the mixed data. Only spacings actually attained by the
domains occur in the two scalar inequalities. -/
theorem exists_descent_of_card_not_isMixedPlaquette (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      let P := LatticePlaquette (ι → ZMod (towerSize L N K)) ι
      let T := univ.filter fun p : P ↦ ¬ IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p
      let C := 1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2
      ∀ {a b e δ : ℝ}, a ≤ c → C * e ≤ δ → 0 ≤ δ →
      Fintype.card n * (#T * (C * e) ^ 2) ≤ δ ^ 2 →
      (∀ p, let j := plaquetteLayer (Pi.single · 1) k Ω p
        δ < b * levelSpacing L j ^ 2) →
      (∀ l, let j := linkLayer (Pi.single · 1) k Ω l
        Fintype.card ι * (2 * δ) < b * levelSpacing L j ^ 3) →
      let F := fun (W : LevelField ι n L N K) i x ↦ mixedData (truncatedDomains Ω k) W i x
      let R := fun t ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ t) (fun _ ↦ t)
        Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      ∀ Φ, MixedCurvatureSmall (truncatedDomains Ω k) e Φ →
      ∃ W ∈ R b, F W = Φ ∧ ∀ U ∈ closure {V ∈ R a | F V = Φ}, F U = Φ ∧
        (U ∈ R b ∨ domainWilsonAction Set.univ W < domainWilsonAction Set.univ U) := by
  obtain ⟨c, hc, H⟩ := exists_descent_of_sum_norm_plaquetteHolonomy_sq (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hϱ hs k hk P T C a b e δ ha he hδ ht hp hl F R Φ hΦ
  obtain ⟨W, hw, hw'⟩ :=
    exists_norm_plaquetteHolonomy_sub_one_lt_of_mixedCurvatureSmall hΩ hroot hϱ hk Φ hΦ
  have hb (p) : ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
      unitary 𝔸) : 𝔸) - 1‖ ≤ δ := by
    rw [plaquetteHolonomy_toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (hw' p).le.trans he
  have hr : W ∈ R b := ⟨fun p _ ↦ (hb p).trans_lt (hp p), fun l _ ↦
    (norm_plaquetteDivergence_le_of_meets _ hδ _ l fun p _ _ ↦ hb p).trans_lt (hl l)⟩
  refine ⟨W, hr, hw, ?_⟩
  change F W = Φ at hw
  rw [← hw]
  have hsum : ∑ p ∈ T, ‖((plaquetteHolonomy (Pi.single · 1) W p :
      Matrix.specialUnitaryGroup n ℂ) : 𝔸) - 1‖ ^ 2 ≤ #T * (C * e) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw' p).le 2
  intro U hu
  have key := H hΩ hroot hs hk (b := b) (δ₀ := δ) ha hδ
  simp only [max_self, ite_self] at key
  obtain ⟨hf, -, h⟩ := key hp hl W (fun p _ ↦ (hw' p).le.trans he)
    ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans ht) U hu
  exact ⟨hf, h⟩

open scoped Classical in
/-- A common inner loss at every cut if the trial field has small squared
curvature on the free plaquettes. This includes fields flat there with
arbitrary prescribed curvature below e on the fixed plaquettes. -/
theorem exists_descent_of_sum_norm_plaquetteHolonomy_sq_le_spacing (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ {a B e : ℝ}, a ≤ c → 1 < B → 2 * (Fintype.card ι : ℝ) < B → 0 < e →
      let P := LatticePlaquette (ι → ZMod (towerSize L N K)) ι
      let T := univ.filter fun p : P ↦ ¬ IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p
      let F := fun (W : LevelField ι n L N K) i x ↦ mixedData (truncatedDomains Ω k) W i x
      let R := fun t ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ t) (fun _ ↦ t)
        Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      ∀ W, MixedCurvatureSmall (truncatedDomains Ω k) e (F W) →
      Fintype.card n * ∑ p ∈ T, ‖((plaquetteHolonomy (Pi.single · 1) W p :
        Matrix.specialUnitaryGroup n ℂ) : 𝔸) - 1‖ ^ 2 ≤ (e * levelSpacing L k ^ 3) ^ 2 →
      ∀ U ∈ closure {V ∈ R a | F V = F W}, F U = F W ∧ W ∈ R (B * e) ∧
        (U ∈ R (B * e) ∨ domainWilsonAction Set.univ W < domainWilsonAction Set.univ U) := by
  obtain ⟨c, hc, H⟩ := exists_descent_of_sum_norm_plaquetteHolonomy_sq (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hroot hs k hk a B e ha hB hd he P T F R W hΦ ht
  let δ := e * levelSpacing L k ^ 3
  let d := fun j : ℕ ↦ if j = 0 then max δ e else δ
  have hc' (j : ℕ) (hj : j ≤ k) : d j ≤ e * levelSpacing L j ^ 3 := by
    have le := antitone_const_mul_levelSpacing_pow (L := L) NeZero.one_le he.le 3 hj
    by_cases hz : j = 0
    · rw [show d j = max δ e by simp [d, hz]]
      exact max_le le (by simp [hz, levelSpacing])
    · simpa only [d, hz, ↓reduceIte] using le
  have hp (j : ℕ) (hj : j ≤ k) : d j < B * e * levelSpacing L j ^ 2 := by
    have hpos := levelSpacing_pos (NeZero.pos L) j
    have h1 : levelSpacing L j ≤ 1 := by
      simpa [levelSpacing] using levelSpacing_anti (show 1 ≤ L from NeZero.one_le) (Nat.zero_le j)
    calc
      _ ≤ e * levelSpacing L j ^ 3 := hc' j hj
      _ ≤ e * levelSpacing L j ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hpos.le h1 (by decide)) he.le
      _ < _ := mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left he hB) (sq_pos_of_pos hpos)
  have hl (j : ℕ) (hj : j ≤ k) :
      Fintype.card ι * (2 * d j) < B * e * levelSpacing L j ^ 3 := by
    rw [← mul_assoc, mul_comm _ (2 : ℝ)]
    calc
      _ ≤ 2 * Fintype.card ι * (e * levelSpacing L j ^ 3) :=
        mul_le_mul_of_nonneg_left (hc' j hj) (by positivity)
      _ < _ := by
        rw [mul_assoc B]
        exact mul_lt_mul_of_pos_right hd
          (mul_pos he (pow_pos (levelSpacing_pos (NeZero.pos L) j) 3))
  have hr := (truncatedDomains_of_le (Ω := Ω) (Nat.zero_le k)).trans hroot
  have hmix := (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence
    (isDomainSequence_truncatedDomains hΩ k) hr hs (U := W) (ε₁ := e)).mp hΦ
  refine H hΩ hroot hs hk (δ := δ) (δ₀ := e) (b := B * e) ha
    (mul_nonneg he.le (pow_nonneg (levelSpacing_nonneg _ _) 3))
    (fun p ↦ hp _ (plaquetteLayer_le (Pi.single · 1) k Ω p))
    (fun l ↦ hl _ (linkLayer_le (Pi.single · 1) k Ω l)) W (fun p hn ↦ ?_) ht
  have hm : IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p := by
    by_contra h
    exact hn (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h := hmix (Fin.last K) p hm
  change ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N K W) p :
    Matrix.specialUnitaryGroup n ℂ) : 𝔸) - 1‖ < e at h
  rw [finestAverage_self] at h
  exact h.le

end LatticeGauge.LargeField
