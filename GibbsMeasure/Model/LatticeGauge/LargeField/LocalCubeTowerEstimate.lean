/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerDistance
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalAxialUnitExtension

/-!
# From the axial estimate to a bound at a row anchor

The axial gauge estimates use graph distance on the top grid. The kernel uses the
layer distance on the fine torus. This file compares the two for both endpoint blocks.
-/

@[expose] public section

namespace LatticeGauge

open Finset SimpleGraph Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N m q : ℕ} [NeZero L] [NeZero N]

local notation "T" => towerSize L N (m + q)
local notation "D(" Ω ", " x ", " a ")" =>
  layerDist (cubeWallGraph ι (ZMod T)) (L : ℝ) (m + q) Ω (layerCorner L (m + q) Ω x) a

/-- At a row of level `i ≥ m`, either endpoint projects within `D + 3 d + 1` top steps
of the observation if the anchor lies in one of the two blocks. -/
theorem torusDist_towerIndex_le_layerDist_add {Ω : ℕ → Finset (ι → ZMod T)}
    (hΩ : ∀ z, layer (m + q) Ω z ≤ q) {i : ℕ} (hm : m ≤ i) (hi : i ≤ m + q)
    (x a : ι → ZMod T) {w : ι → ZMod (towerSize L N i)}
    (hw : torusDist w (towerIndex L N (m + q) i a) ≤ 1) :
    torusDist (towerIndex L N i m w) (towerIndex L N (m + q) m x) ≤
      D(Ω, x, a) + 3 * Fintype.card ι + 1 := by
  obtain ⟨z, rfl⟩ := exists_towerIndex_eq (L := L) (N := N) hi w
  rw [LargeField.towerIndex_towerIndex hm hi]
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hp := pow_le_pow_right₀ hL (by omega : m + q - i ≤ q)
  have hz := torusDist_le_pow_mul_torusDist_towerIndex hi z a
  have hz' := mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
    (m + q - i)) hw
  let u := layerCorner L (m + q) Ω x
  have hx : torusDist u x ≤ Fintype.card ι * (L : ℝ) ^ q :=
    (torusDist_le_of_blockCorner_eq (NeZero.pos L)
      (blockCorner_blockCorner (NeZero.pos L) (layer (m + q) Ω x) x)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (hΩ x)) hd)
  have ha := pow_mul_dist_le_layerDist_of_layer_le (G := cubeWallGraph ι (ZMod T)) hL hΩ u a
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← torusDist_eq_dist, torusDist_comm u a] at ha
  have h₁ := torusDist_triangle z a x
  have h₂ := torusDist_triangle a u x
  have h₃ := pow_mul_torusDist_towerIndex_le m q z x
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.2 (NeZero.pos L) : (0 : ℝ) < L) q)
  linarith only [hz, hz', hp, mul_le_mul_of_nonneg_left hp hd, hd, hx, ha, h₁, h₂, h₃]

local notation "boxAt(" z ", " r ")" => torusBox (z - (fun _ : ι ↦ ((r : ℕ) : ZMod _))) (2 * r)

/-- Choose the layer and centre for a padded ball. Truncation forces the promoted layer
to remain below the truncation index. The same choice works on the fine torus and on
the top grid, with the diameter of a block charged on the latter. -/
theorem IsDomainSequence.exists_cubeTowerOuterBox_select_and_ball {K M k j r : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hL : 2 ≤ L)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (r + 3) * L ≤ ϱ)
    (h0 : j = 0 → Ω 0 = univ) (hj : j ≤ k) (hk : k ≤ K)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω j) (hx' : j + 1 ≤ k → x ∉ Ω (j + 1)) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N K)), (q = j ∨ q = j + 1) ∧ q ≤ k ∧
      (∀ μ, L ^ q ∣ (c μ).val) ∧ ZMod.torusSupDist x c ≤ L ^ q ∧
      ∀ z, torusDist z x ≤ (L : ℝ) ^ q * r ∨
        (∃ i, K = i + q ∧ torusDist (towerIndex L N K i z) (towerIndex L N K i x) +
          Fintype.card ι ≤ r) →
        z ∈ Ω (q - 1) ∧ z ∉ LargeField.truncatedDomains Ω k (q + 1) := by
  let Δ := LargeField.truncatedDomains Ω k
  have hΔ := LargeField.isDomainSequence_truncatedDomains hΩ k
  have hxΔ : x ∈ Δ j := by rwa [show Δ j = Ω j from LargeField.truncatedDomains_of_le hj]
  have hxΔ' (_ : j + 1 ≤ K) : x ∉ Δ (j + 1) := by
    by_cases h : j + 1 ≤ k
    · rw [show Δ (j + 1) = Ω (j + 1) from LargeField.truncatedDomains_of_le h]
      exact hx' h
    · simp [Δ, LargeField.truncatedDomains, h]
  obtain ⟨q, c, hq, hqK, hc, hxc, -, ⟨w, hw⟩, hbox, hsub, hmiss⟩ :=
    hΔ.exists_cubeTowerOuterBox_select_and_torusSupDist_le (P := r + 3) (A := 0)
      (s := 0) hL (by omega) (by simpa using hϱ) (hj.trans hk) hxΔ hxΔ'
  have hqk : q ≤ k := by
    by_contra! h
    simp [LargeField.truncatedDomains, not_le.2 h] at hw
  refine ⟨q, c, hq, hqk, hc, hxc, fun z hz ↦ ?_⟩
  have hd : torusDist z x ≤ (L : ℝ) ^ q * r := by
    rcases hz with h | ⟨i, hi, h⟩
    · exact h
    have hu := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N)
      (by omega : i ≤ K) z x
    rw [show K - i = q by omega] at hu
    linarith only [hu, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L : ℝ) ^ q),
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hs : ZMod.torusSupDist z x ≤ L ^ q * r := by
    rw [torusDist_eq_torusNatDist] at hd
    refine le_trans (b := torusNatDist z x) ?_ (by exact_mod_cast hd)
    exact ZMod.torusSupDist_le_iff.2 fun μ ↦
      single_le_sum (f := fun ν ↦ (z ν - x ν).valMinAbs.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ μ)
  have hr : L ^ q + L ^ q * r ≤ cubeTowerOuterRadius L (r + 3) 0 q 0 := by
    rw [cubeTowerOuterRadius_zero, add_mul, mul_comm r]
    omega
  have hz' := hbox _ _ hr z hs
  constructor
  · rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.zero_sub, h0 (by omega)]
      exact mem_univ _
    have hm := hsub h hz'
    rwa [LargeField.truncatedDomains_of_le (by omega : q - 1 ≤ k)] at hm
  · by_cases h : q + 1 ≤ K
    · exact hmiss h z hz'
    · simp [LargeField.truncatedDomains, show ¬ q + 1 ≤ k by omega]

section Source

variable {E : Type*} [CStarAlgebra E]

variable (E L) in
/-- Convert a global cap and an affine axial bound on the two original layers to the
inner and outer estimates on the corrected datum. Only the global cap has to be small. -/
theorem exists_norm_correctedDatum_le_inner_outer (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N K M P A m q : ℕ} [NeZero N] {ϱ α β γ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {x c : ι → ZMod (towerSize L N K)},
      K = m + q → IsDomainSequence L N K M ϱ Ω → 5 ≤ P → 8 ≤ P + 2 * A →
      2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K → ZMod.torusSupDist x c ≤ L ^ q →
      let Q := boxAt(c, cubeTowerOuterRadius L P A q q)
      let Ξ := fun j ↦ if j = 0 then univ else Ω j ∩ boxAt(c, cubeTowerOuterRadius L P A q j)
      Q ⊆ Ω (q - 1) → (q + 1 ≤ K → ∀ z ∈ Q, z ∉ Ω (q + 1)) →
      α < δ → 0 ≤ β →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary E)
        (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ξ i) → unitary E),
      (∀ i b, ‖(V i b : E) - levelFieldN E L N K U i b.1‖ ≤ α) →
      (∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i), m ≤ i.val → i.val ≤ m + 1 →
        b.1 ∈ retainedBonds L N K Ω i →
        (∀ z, towerIndex L N K i z = b.1.site ∨
          towerIndex L N K i z = b.1.target (Pi.single · 1) → z ∈ Q) →
        ‖(V i b : E) - levelFieldN E L N K U i b.1‖ ≤
          β * torusDist (towerIndex L N i m b.1.site) (towerIndex L N K m x) + γ) →
      ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        let y := towerCorner L N K i b.1.site
        let a := if layer K Ξ y = K - i then y else y + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N K))
        let d := layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ξ
          (layerCorner L K Ξ x) a
        ‖correctedDatum contourFamily U Ξ V i b‖ ≤ 2 * Fintype.card ι * L * α ∧
          (‖correctedDatum contourFamily U Ξ V i b‖ ≤
            2 * Fintype.card ι * L * (β * (d + 3 * Fintype.card ι + 1) + γ) ∨
            (A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1))) := by
  obtain ⟨δ, hδ, h⟩ := exists_norm_correctedDatum_le_of_mem_blocks (ι := ι) E L hL
  refine ⟨δ, hδ, ?_⟩
  intro N K M P A m q _ ϱ α β γ Ω x c hK hΩ hP hPA hT hx Q Ξ hsub hmiss
    hα hβ U V hV hax i b y a d
  have hall := h isContourChoice_contourFamily U Ξ V i b hα (hV i b)
    (fun _ _ _ _ l _ _ ↦ hV _ l)
  refine ⟨hall, ?_⟩
  have hq : q ≤ K := by omega
  rcases mem_cubeTowerOuterBox_or_le_layerDist_of_mem_retainedBonds
      hΩ hL hq hP hPA hT hx hsub hmiss i b with ⟨hiq, -, -, hbox⟩ | hfar
  · left
    let B := β * (d + 3 * Fintype.card ι + 1) + γ
    by_cases hB : α ≤ B
    · exact hall.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    have hroot (z) : z ∈ Ξ 0 := by simp [Ξ]
    have : Nonempty ι := ⟨b.1.dir⟩
    have hcap (z) : layer K Ξ z ≤ q := by
      refine LargeField.layer_le_of_forall_eq_empty (fun t ht ↦ ?_) (hroot z)
      simp only [Ξ, show t ≠ 0 by omega, ↓reduceIte]
      exact inter_cubeTowerOuterBox_eq_empty c ht
    have hd (w) (hw : w = b.1.site ∨ w = b.1.target (Pi.single · 1)) :
        torusDist (towerIndex L N i m w) (towerIndex L N K m x) ≤
          d + 3 * Fintype.card ι + 1 := by
      have ha : towerIndex L N K i a = b.1.site ∨
          towerIndex L N K i a = b.1.site + Pi.single b.1.dir 1 := towerIndex_anchor_eq_or i b
      have hw' : torusDist w (towerIndex L N K i a) ≤ 1 := by
        rcases hw with rfl | rfl <;> rcases ha with ha | ha <;> rw [ha]
        · rw [torusDist_self]; exact zero_le_one
        · exact torusDist_add_single_le _ _
        · rw [torusDist_comm]; exact torusDist_add_single_le _ _
        · exact (torusDist_self _).trans_le zero_le_one
      subst K
      exact torusDist_towerIndex_le_layerDist_add hcap (by omega) i.is_le x a hw'
    have key (j : Fin (K + 1)) (l : retainedBonds L N K Ξ j)
        (hj : m ≤ j.val)
        (hd' : torusDist (towerIndex L N j m l.1.site) (towerIndex L N K m x) ≤
          d + 3 * Fintype.card ι + 1)
        (hc : ∀ z, towerIndex L N K j z = l.1.site ∨
          towerIndex L N K j z = l.1.target (Pi.single · 1) →
          towerIndex L N K i z = b.1.site ∨ towerIndex L N K i z = b.1.target (Pi.single · 1)) :
        ‖(V j l : E) - levelFieldN E L N K U j l.1‖ ≤ B := by
      have hm : l.1 ∈ retainedBonds L N K Ω j := by
        apply mem_retainedBonds_of_layer_eq_on_blocks l.2
        intro z hz
        obtain ⟨hzQ, hl, -⟩ := hbox z (hc z hz)
        exact ⟨iff_of_true (hroot z)
          (hΩ.antitone_le (Nat.zero_le _) (by omega : q - 1 ≤ K) (hsub hzQ)), hl⟩
      have hj' : j.val ≤ m + 1 := by
        have hp {w} (hw : w = l.1.site ∨ w = l.1.target (Pi.single · 1))
            (hw' : w ∈ levelSites L N K Ω j) : j.val ≤ m + 1 := by
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hw'
          have hl := (mem_filter.1 hz).2
          have hg := (hbox z (hc z hw)).2.2.1
          omega
        exact (mem_retainedBonds.1 hm).1.elim (hp (.inl rfl)) (hp (.inr rfl))
      exact (hax j l hj hj' hm (fun z hz ↦ (hbox z (hc z hz)).1)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hd' hβ) le_rfl)
    have hi : m ≤ i.val := by omega
    refine h isContourChoice_contourFamily U Ξ V i b ((not_le.1 hB).trans hα)
      (key i b hi (hd _ (.inl rfl)) (fun _ hz ↦ hz)) ?_
    intro z hz _ hi' l hs ht
    refine key ⟨i.val + 1, hi'⟩ l (Nat.le_succ_of_le hi) ?_ ?_
    · change torusDist (towerIndex L N (i.val + 1) m l.1.site) _ ≤ _
      rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hi, hs]
      exact hd z hz
    · intro w hw
      rw [← torusBlockIndex_towerIndex_succ (by omega : i.val + 1 ≤ K)]
      rcases hw with hw | hw
      · rw [hw, hs]; exact hz
      · rw [hw]
        exact hz.imp (ht.trans ·) (ht.trans ·)
  · exact Or.inr hfar

end Source

/-- The axial ball covers the outer box and one more top block in every direction. -/
theorem torusDist_towerIndex_le_of_mem_cubeTowerOuterBox [Nonempty ι] {P A R : ℕ}
    {x c z y : ι → ZMod T} (hx : ZMod.torusSupDist x c ≤ L ^ q)
    (hR : Fintype.card ι * (P + 2 * A + 3) ≤ R)
    (hz : z ∈ boxAt(c, cubeTowerOuterRadius L P A q 0))
    (hyz : ZMod.torusSupDist y z ≤ L ^ q) :
    torusDist (towerIndex L N (m + q) m y) (towerIndex L N (m + q) m x) ≤ R := by
  have hD : Fintype.card ι * ((P + 2 * A + 2) * L ^ q + L ^ q) ≤ R * L ^ q := by
    convert Nat.mul_le_mul_right (L ^ q) hR using 1
    ring
  have hyx : ZMod.torusSupDist y x ≤ (P + 2 * A + 2) * L ^ q := by
    have hz' := torusSupDist_le_of_mem_torusBox hz
    rw [cubeTowerOuterRadius_zero] at hz'
    rw [ZMod.torusSupDist_comm x c] at hx
    have ht := ZMod.torusSupDist_triangle y z x
    have ht' := ZMod.torusSupDist_triangle z c x
    rw [add_mul, add_mul]
    omega
  exact forall_torusSupDist_le_of_forall_torusDist_towerIndex_le (x := x)
    (P := fun l ↦ torusDist (towerIndex L N (m + q) m l.site)
      (towerIndex L N (m + q) m x) ≤ R) hD (fun _ hl ↦ hl) ⟨y, Classical.choice ‹Nonempty ι›⟩ hyx

namespace LargeField

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A top-grid ball for the axial estimate covers every retained bond before rooting.
The extra top block accommodates bonds retained at the target alone. -/
theorem norm_mixedData_sub_one_le_of_cubeTowerOuterBox {P A R : ℕ} {α : ℝ}
    (Ω : ℕ → Finset (ι → ZMod T)) {x c : ι → ZMod T} (hx : ZMod.torusSupDist x c ≤ L ^ q)
    (hR : Fintype.card ι * (P + 2 * A + 3) ≤ R) (W : LevelField ι n L N (m + q))
    (h : ∀ i, m ≤ i → i ≤ m + q → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist (towerIndex L N i m l.site) (towerIndex L N (m + q) m x) ≤ R →
      ‖((finestAverage L N i W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α) :
    let C := fun j ↦ Ω j ∩ boxAt(c, cubeTowerOuterRadius L P A q j)
    ∀ i b, ‖(mixedData C W i b : Matrix n n ℂ) - 1‖ ≤ α := by
  intro C i b
  have : Nonempty ι := ⟨b.1.dir⟩
  obtain ⟨z, hz, he⟩ : ∃ z ∈ C 0, layer (m + q) C z = m + q - i.val ∧
      (towerIndex L N (m + q) i z = b.1.site ∨
        towerIndex L N (m + q) i z = b.1.site + Pi.single b.1.dir 1) := by
    rcases (mem_retainedBonds.1 b.2).1 with hs | ht
    · obtain ⟨z, hz, hzb⟩ := mem_image.1 hs
      exact ⟨z, (mem_filter.1 hz).1, (mem_filter.1 hz).2, .inl hzb⟩
    · obtain ⟨z, hz, hzb⟩ := mem_image.1 ht
      exact ⟨z, (mem_filter.1 hz).1, (mem_filter.1 hz).2, .inr hzb⟩
  have hi : m + q - i.val ≤ q := he.1.ge.trans
    (layer_le_of_forall_eq_empty (fun t ht ↦ inter_cubeTowerOuterBox_eq_empty c ht) hz)
  obtain ⟨y, hy, hyz⟩ : ∃ y, towerIndex L N (m + q) i y = b.1.site ∧
      ZMod.torusSupDist y z ≤ L ^ q := by
    rcases he.2 with he | he
    · exact ⟨z, he, by simp⟩
    obtain ⟨y, hy, hyz⟩ := exists_towerIndex_eq_torusSupDist_le_of_adj
      i.is_le b.1.dir (s := b.1.site) (z := z) (Or.inl he)
    exact ⟨y, hy, hyz.trans (Nat.pow_le_pow_right (NeZero.pos L) hi)⟩
  have hm : m ≤ i.val := by omega
  apply h i hm i.is_le b.1
  rw [← hy, towerIndex_towerIndex hm i.is_le]
  exact torusDist_towerIndex_le_of_mem_cubeTowerOuterBox hx hR (mem_inter.1 hz).2 hyz

variable (n L) in
/-- The two source estimates at the unit extension. The uniform cap is tested before
rooting. The axial estimate is tested only on original rows over the inner box. -/
theorem exists_norm_correctedDatum_le_inner_outer_of_unitExtension (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N K M M' P A m q : ℕ} [NeZero N] {ϱ ϱ' α β γ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {x c : ι → ZMod (towerSize L N K)},
      K = m + q → IsDomainSequence L N K M ϱ Ω → 5 ≤ P → 8 ≤ P + 2 * A →
      2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K → ZMod.torusSupDist x c ≤ L ^ q →
      let Q := boxAt(c, cubeTowerOuterRadius L P A q q)
      let C := fun j ↦ Ω j ∩ boxAt(c, cubeTowerOuterRadius L P A q j)
      let Ξ := fun j ↦ if j = 0 then univ else C j
      Q ⊆ Ω (q - 1) → (q + 1 ≤ K → ∀ z ∈ Q, z ∉ Ω (q + 1)) →
      IsDomainSequence L N K M' ϱ' C → (L : ℝ) ≤ ϱ' → 0 ≤ α → α < δ → 0 ≤ β →
      ∀ (W U : LevelField ι n L N K),
      (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K))) → U l = W l) →
      (∀ l, ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K))) → U l = 1) →
      (∀ i b, ‖(mixedData C W i b : Matrix n n ℂ) - 1‖ ≤ α) →
      (∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ω i), m ≤ i.val → i.val ≤ m + 1 →
        (∀ z, towerIndex L N K i z = b.1.site ∨
          towerIndex L N K i z = b.1.target (Pi.single · 1) → z ∈ Q) →
        ‖(mixedData Ω W i b : Matrix n n ℂ) - 1‖ ≤
          β * torusDist (towerIndex L N i m b.1.site) (towerIndex L N K m x) + γ) →
      let V := fun j l ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ U j l)
      ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        let y := towerCorner L N K i b.1.site
        let a := if layer K Ξ y = K - i then y else y + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N K))
        let d := layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ξ
          (layerCorner L K Ξ x) a
        ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L * α ∧
          (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤
            2 * Fintype.card ι * L * (β * (d + 3 * Fintype.card ι + 1) + γ) ∨
            (A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1))) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_correctedDatum_le_inner_outer (ι := ι) (E := Matrix n n ℂ) (L := L) hL
  refine ⟨δ, hδ, ?_⟩
  intro N K M M' P A m q _ ϱ ϱ' α β γ Ω x c hK hΩ hP hPA hT hx Q C Ξ hsub hmiss
    hC hϱ hα hδ' hβ W U hin hout hW hax V
  refine h (γ := γ) hK hΩ hP hPA hT hx hsub hmiss hδ' hβ 1 V ?_ ?_
  · intro i b
    rw [levelFieldN_one, Pi.one_apply, OneMemClass.coe_one]
    exact norm_mixedData_ite_zero_univ_sub_one_le hC hϱ hα hin hout i b
      (fun hb ↦ hW i ⟨b.1, hb⟩)
  · intro i b hi hi' hb hQ
    have hl := hax i ⟨b.1, hb⟩ hi hi' hQ
    rw [levelFieldN_one, Pi.one_apply, OneMemClass.coe_one]
    exact norm_mixedData_ite_zero_univ_sub_one_le hC hϱ ((norm_nonneg _).trans hl)
      hin hout i b (fun _ ↦ hl)

end LargeField

end LatticeGauge
