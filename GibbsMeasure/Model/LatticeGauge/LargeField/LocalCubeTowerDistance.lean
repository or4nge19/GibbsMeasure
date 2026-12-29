/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerReadCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerSelection
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalkBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLayerDistCap

/-!
# Distance to the outer rows of a local cube tower

For the kernel in CMP 102b §F the observation is read at its layer corner and a row at
the endpoint of its own layer. An outer row loses at most five top blocks in distance,
including two for the full read cone.
-/

@[expose] public section

namespace LatticeGauge

open Finset SimpleGraph Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

local notation "boxAt(" z ", " R ")" => torusBox (z - (fun _ : ι ↦ ((R : ℕ) : ZMod _))) (2 * R)

/-- Compare the radius of a half-open box to the layer distance between two sites, with
the displacements from the centre and the exterior site charged in fine units. -/
theorem layerDist_ge_of_notMem_torusBox {q r : ℕ} {Ω : ℕ → Finset (ι → ZMod N)}
    (hΩ : ∀ z, layer K Ω z ≤ q) {c y : ι → ZMod N} (hy : y ∉ boxAt(c, r))
    (x a : ι → ZMod N) :
    (r : ℝ) ≤ ZMod.torusSupDist x c + ZMod.torusSupDist y a +
      (L : ℝ) ^ q * layerDist (cubeWallGraph ι (ZMod N)) L K Ω x a := by
  have hr : r ≤ ZMod.torusSupDist y c := by
    by_contra! h
    apply hy
    refine mem_torusBox_iff_val.2 fun μ ↦ ?_
    have hμ := (ZMod.natAbs_valMinAbs_le_torusSupDist y c μ).trans_lt h
    let t := (y μ - c μ).valMinAbs + (r : ℤ)
    have ht : 0 ≤ t := by unfold t; omega
    have he : y μ - (c μ - (r : ZMod N)) = (t.toNat : ZMod N) := by
      rw [← Int.cast_natCast t.toNat, Int.toNat_of_nonneg ht]
      simp only [t, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
      abel
    rw [Pi.sub_apply, he, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by unfold t; omega)
  have hd : ZMod.torusSupDist x a ≤ (cubeWallGraph ι (ZMod N)).dist x a := by
    rw [← torusNatDist_eq_dist]
    exact ZMod.torusSupDist_le_iff.2 fun μ ↦
      single_le_sum (f := fun ν ↦ (x ν - a ν).valMinAbs.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ μ)
  have h : r ≤ ZMod.torusSupDist x c + ZMod.torusSupDist y a +
      (cubeWallGraph ι (ZMod N)).dist x a := by
    have h₁ := ZMod.torusSupDist_triangle y a c
    have h₂ := ZMod.torusSupDist_triangle a x c
    rw [ZMod.torusSupDist_comm a x] at h₂
    omega
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hm := pow_mul_dist_le_layerDist_of_layer_le (G := cubeWallGraph ι (ZMod N)) hL hΩ x a
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at hm
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl hm)

local notation "T" => towerSize L N K
local notation "D(" Ω ", " x ", " a ")" =>
  layerDist (cubeWallGraph ι (ZMod T)) (L : ℝ) K Ω (layerCorner L K Ω x) a

/-- Either the initial block meets the box inset by two top blocks or every possible
anchor in the endpoint blocks is far from the observation corner. -/
theorem mem_cubeTowerOuterBox_or_le_layerDist {P A q i : ℕ} (hi : i ≤ K) (hiq : K - i ≤ q)
    {Ω : ℕ → Finset (ι → ZMod T)} (hΩ : ∀ z, layer K Ω z ≤ q)
    {x c : ι → ZMod T} (hx : ZMod.torusSupDist x c ≤ L ^ q)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} {a : ι → ZMod T}
    (ha : towerIndex L N K i a = b.site ∨ towerIndex L N K i a = b.site + Pi.single b.dir 1) :
    (∃ y ∈ boxAt(c, cubeTowerOuterRadius L P A q q - 2 * L ^ q),
      towerIndex L N K i y = b.site) ∨ (P : ℝ) + A ≤ D(Ω, x, a) + 5 := by
  obtain ⟨y, hy, hya⟩ : ∃ y, towerIndex L N K i y = b.site ∧ ZMod.torusSupDist y a ≤ L ^ q := by
    rcases ha with ha | ha
    · exact ⟨a, ha, by simp⟩
    obtain ⟨y, hy, hd⟩ := LargeField.exists_towerIndex_eq_torusSupDist_le_of_adj
      hi b.dir (s := b.site) (z := a) (Or.inl ha)
    exact ⟨y, hy, hd.trans (Nat.pow_le_pow_right (NeZero.pos L) hiq)⟩
  by_cases hm : y ∈ boxAt(c, cubeTowerOuterRadius L P A q q - 2 * L ^ q)
  · exact Or.inl ⟨y, hm, hy⟩
  right
  have hxc : ZMod.torusSupDist (layerCorner L K Ω x) c ≤ 2 * L ^ q := by
    refine (ZMod.torusSupDist_triangle _ x c).trans ?_
    rw [two_mul, ZMod.torusSupDist_comm _ x]
    refine add_le_add (ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_) hx
    rw [layerCorner, blockCorner_apply_eq_sub, sub_sub_cancel]
    exact (circleDist_natCast_le _).trans ((Nat.mod_lt _ (pow_pos (NeZero.pos L) _)).le.trans
      (Nat.pow_le_pow_right (NeZero.pos L) (hΩ x)))
  have hd := layerDist_ge_of_notMem_torusBox (L := L) hΩ hm (layerCorner L K Ω x) a
  have hr : (P + A) * L ^ q ≤ cubeTowerOuterRadius L P A q q - 2 * L ^ q + 2 * L ^ q :=
    (mul_pow_le_cubeTowerOuterRadius_self L P A q).trans (by omega)
  have hr' : ((P : ℝ) + A) * (L : ℝ) ^ q ≤
      ((cubeTowerOuterRadius L P A q q - 2 * L ^ q : ℕ) : ℝ) + 2 * (L : ℝ) ^ q := by
    exact_mod_cast hr
  have hc' : (ZMod.torusSupDist (layerCorner L K Ω x) c : ℝ) ≤ 2 * (L : ℝ) ^ q := by
    exact_mod_cast hxc
  have ha' : (ZMod.torusSupDist y a : ℝ) ≤ (L : ℝ) ^ q := by exact_mod_cast hya
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.2 (NeZero.pos L) : (0 : ℝ) < L) q)
  linarith only [hr', hd, hc', ha']

/-- A retained row stays retained if the root and layer agree on its two blocks. -/
theorem mem_retainedBonds_of_layer_eq_on_blocks {Ω Ξ : ℕ → Finset (ι → ZMod T)}
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ξ i)
    (h : ∀ z, towerIndex L N K i z = b.site ∨ towerIndex L N K i z = b.target (Pi.single · 1) →
      (z ∈ Ξ 0 ↔ z ∈ Ω 0) ∧ layer K Ξ z = layer K Ω z) :
    b ∈ retainedBonds L N K Ω i := by
  obtain ⟨hb₀, hb₁, hb₂⟩ := mem_retainedBonds.1 hb
  have he {w} (hw : w = b.site ∨ w = b.target (Pi.single · 1)) :
      w ∈ levelSites L N K Ξ i → w ∈ levelSites L N K Ω i := by
    intro hw'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw'
    obtain ⟨hz₀, hz₁⟩ := mem_filter.1 hz
    obtain ⟨hr, hl⟩ := h z hw
    exact mem_image.2 ⟨z, mem_filter.2 ⟨hr.mp hz₀, hl.symm.trans hz₁⟩, rfl⟩
  have hi {w} (hw : w = b.site ∨ w = b.target (Pi.single · 1)) :
      w ∈ levelInnerSites L N K Ω i → w ∈ levelInnerSites L N K Ξ i := by
    intro hw'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw'
    obtain ⟨hz₀, hz₁⟩ := mem_filter.1 hz
    obtain ⟨hr, hl⟩ := h z hw
    exact mem_image.2 ⟨z, mem_filter.2 ⟨hr.mpr hz₀, hz₁.trans_eq hl.symm⟩, rfl⟩
  exact mem_retainedBonds.2 ⟨hb₀.imp (he (.inl rfl)) (he (.inr rfl)),
    mt (hi (.inl rfl)) hb₁, mt (hi (.inr rfl)) hb₂⟩

local notation "cube(" c ", " P ", " A ", " q ", " n ")" =>
  boxAt(c, cubeTowerOuterRadius L P A q n)

/-- On the rooted intersection, every retained row either reads two full blocks in the
original two layers or satisfies both outer-source inequalities at the kernel anchor. -/
theorem mem_cubeTowerOuterBox_or_le_layerDist_of_mem_retainedBonds
    {M P A q : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod T)}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hL : 2 ≤ L) (hq : q ≤ K)
    (hP : 5 ≤ P) (hPA : 8 ≤ P + 2 * A)
    (hT : 2 * cubeTowerOuterRadius L P A q 0 ≤ T)
    {x c : ι → ZMod T} (hx : ZMod.torusSupDist x c ≤ L ^ q)
    (hsub : cube(c, P, A, q, q) ⊆ Ω (q - 1))
    (hmiss : q + 1 ≤ K → ∀ z ∈ cube(c, P, A, q, q), z ∉ Ω (q + 1)) :
    let Ξ := fun n ↦ if n = 0 then univ else Ω n ∩ cube(c, P, A, q, n)
    ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
      let y := towerCorner L N K i b.1.site
      let a := if layer K Ξ y = K - i then y else y + L ^ (K - (i : ℕ)) •
        (Pi.single b.1.dir 1 : ι → ZMod T)
      (K - (i : ℕ) ≤ q ∧ b.1 ∈ retainedBonds L N K Ω i ∧
        (∃ z ∈ boxAt(c, cubeTowerOuterRadius L P A q q - 2 * L ^ q),
          towerIndex L N K i z = b.1.site) ∧
        ∀ z, towerIndex L N K i z = b.1.site ∨
          towerIndex L N K i z = b.1.site + Pi.single b.1.dir 1 →
          z ∈ cube(c, P, A, q, q) ∧ layer K Ξ z = layer K Ω z ∧
            q - 1 ≤ layer K Ω z ∧ layer K Ω z ≤ q) ∨
      (A ≤ D(Ξ, x, a) ∧ (P : ℝ) ≤ 2 * (D(Ξ, x, a) + 1)) := by
  intro Ξ i b y a
  have : Nonempty ι := ⟨b.1.dir⟩
  have hroot (z) : z ∈ Ξ 0 := by simp [Ξ]
  have hcap (z) : layer K Ξ z ≤ q := by
    refine LargeField.layer_le_of_forall_eq_empty (fun t ht ↦ ?_) (hroot z)
    simp only [Ξ, show t ≠ 0 by omega, ↓reduceIte]
    exact inter_cubeTowerOuterBox_eq_empty c ht
  have hiq : K - (i : ℕ) ≤ q := by
    have h {w} (hw : w ∈ levelSites L N K Ξ i) : K - (i : ℕ) ≤ q := by
      obtain ⟨z, hz, -⟩ := mem_image.1 hw
      exact (mem_filter.1 hz).2.ge.trans (hcap z)
    exact (mem_retainedBonds.1 b.2).1.elim h h
  rcases mem_cubeTowerOuterBox_or_le_layerDist (P := P) (A := A) (b := b.1) i.is_le
      hiq hcap hx (towerIndex_anchor_eq_or i b) with hnear | hfar
  · obtain ⟨z₀, hz₀, he⟩ := hnear
    have hblock (z) (hz : towerIndex L N K i z = b.1.site ∨
        towerIndex L N K i z = b.1.site + Pi.single b.1.dir 1) :
        z ∈ cube(c, P, A, q, q) ∧ layer K Ξ z = layer K Ω z ∧
          q - 1 ≤ layer K Ω z ∧ layer K Ω z ≤ q := by
      have hm : z ∈ cube(c, P, A, q, q) := by
        have h₁ := mul_pow_le_cubeTowerOuterRadius_self L P A q
        have h₂ := Nat.pow_le_pow_right (NeZero.pos L) hiq
        have h₃ := Nat.mul_le_mul_right (L ^ q) (show 2 ≤ P + A by omega)
        have h₄ := cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le q)
        have h₅ := mem_torusBox_add_of_towerIndex_eq i.is_le hz₀ he hz
        exact torusBox_sub_subset (by omega) (by omega) c h₅
      have hl := (layer_inter_cubeTowerOuterBox_eq hΩ hL hT hm (fun h ↦ hmiss h z hm)).2
      have hz₀' := hΩ.antitone_le (Nat.zero_le _) (by omega : q - 1 ≤ K) (hsub hm)
      exact ⟨hm, hl, (hΩ.mem_iff_le_layer (by omega) hz₀').mp (hsub hm),
        hl.ge.trans (hcap z)⟩
    refine Or.inl ⟨hiq, mem_retainedBonds_of_layer_eq_on_blocks b.2 (fun z hz ↦ ?_),
      ⟨z₀, hz₀, he⟩, hblock⟩
    obtain ⟨hm, hl, -⟩ := hblock z hz
    exact ⟨iff_of_true (hroot z)
      (hΩ.antitone_le (Nat.zero_le _) (by omega : q - 1 ≤ K) (hsub hm)), hl⟩
  · have hp : (5 : ℝ) ≤ P := by exact_mod_cast hP
    have hpa : (8 : ℝ) ≤ P + 2 * (A : ℝ) := by exact_mod_cast hPA
    change (P : ℝ) + A ≤ D(Ξ, x, a) + 5 at hfar
    exact Or.inr ⟨by linarith only [hp, hfar], by linarith only [hpa, hfar]⟩

/-- Agreement on the inner box suffices for equality of the actual averages, even if
the fields disagree everywhere outside the box. -/
theorem finestAverage_apply_congr_of_mem_cubeTowerOuterBox {P A q i : ℕ} (hi : i ≤ K)
    (hPA : 2 ≤ P + A) (hiq : K - i ≤ q) (hT : 2 * cubeTowerOuterRadius L P A q q ≤ T)
    {c x₀ : ι → ZMod T} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hx₀ : x₀ ∈ boxAt(c, cubeTowerOuterRadius L P A q q - 2 * L ^ q))
    (hx₀b : towerIndex L N K i x₀ = b.site)
    {n : Type*} [Fintype n] [DecidableEq n] {U W : LevelField ι n L N K}
    (h : ∀ l, l.site ∈ cube(c, P, A, q, q) → l.target (Pi.single · 1) ∈ cube(c, P, A, q, q) →
      U l = W l) :
    LargeField.finestAverage L N i U b = LargeField.finestAverage L N i W b := by
  have he (k : ℕ) (hk : K = i + k) : ∀ l ∈ levelReadLinks L N i k {b},
      cast (congrArg (LevelField ι n L N) hk) U l =
        cast (congrArg (LevelField ι n L N) hk) W l := by
    subst K
    rw [Nat.add_sub_cancel_left] at hiq
    intro l hl
    obtain ⟨hs, ht⟩ := mem_cubeTowerOuterBox_of_mem_levelReadLinks hPA hiq hT hx₀ hx₀b hl
    exact h l hs ht
  exact LargeField.finestAverage_apply_congr hi (he _ (Nat.add_sub_cancel' hi).symm)
    b (Set.mem_singleton b)

/-- Choose a single tower for the full stencil and every source row. Near rows read the
original data on the inner box alone. All other rows satisfy both tail estimates. -/
theorem IsDomainSequence.exists_cubeTowerOuterBox_select_and_layerDist [Nonempty ι]
    {M P A s j : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod T)}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hL : 2 ≤ L) (hs : s + 3 ≤ P)
    (hP : 5 ≤ P) (hPA : 8 ≤ P + 2 * A)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (hj : j ≤ K)
    (hT : 2 * cubeTowerOuterRadius L P A (min (j + 1) K) 0 ≤ T)
    (hroot : j = 0 → Ω 0 = univ)
    {x : ι → ZMod T} (hx : x ∈ Ω j) (hx' : j + 1 ≤ K → x ∉ Ω (j + 1)) :
    ∃ (q : ℕ) (c : ι → ZMod T), (q = j ∨ q = j + 1) ∧ q ≤ K ∧
      (∀ μ, L ^ q ∣ (c μ).val) ∧ ZMod.torusSupDist x c ≤ L ^ q ∧
      2 * cubeTowerOuterRadius L P A q 0 ≤ T ∧
      let Q := cube(c, P, A, q, q)
      let C := fun t ↦ Ω t ∩ cube(c, P, A, q, t)
      let Ξ := fun t ↦ if t = 0 then univ else C t
      Q ⊆ Ω (q - 1) ∧ (q + 1 ≤ K → ∀ z ∈ Q, z ∉ Ω (q + 1)) ∧
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) C ∧
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) Ξ ∧
      (∀ y, ZMod.torusSupDist y x ≤ s → y ∈ Q ∧
        layer K C y = layer K Ω y ∧ layer K Ξ y = layer K Ω y) ∧
      ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        let y := towerCorner L N K i b.1.site
        let a := if layer K Ξ y = K - i then y else y + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod T)
        (∃ hb : b.1 ∈ retainedBonds L N K Ω i,
          ∀ {n : Type*} [Fintype n] [DecidableEq n] (U W : LevelField ι n L N K),
          (∀ l, l.site ∈ Q → l.target (Pi.single · 1) ∈ Q → U l = W l) →
          LargeField.mixedData Ξ U i b = LargeField.mixedData Ω W i ⟨b.1, hb⟩) ∨
        (A ≤ D(Ξ, x, a) ∧ (P : ℝ) ≤ 2 * (D(Ξ, x, a) + 1)) := by
  obtain ⟨q, c, hq, hqK, hc, hxc, hst, -, -, hsub, hmiss⟩ :=
    hΩ.exists_cubeTowerOuterBox_select_and_torusSupDist_le hL hs hϱ hj hx hx'
  have h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ T := by
    apply le_trans _ hT
    rw [cubeTowerOuterRadius_zero, cubeTowerOuterRadius_zero]
    have hp := Nat.pow_le_pow_right (NeZero.pos L) (by omega : q ≤ min (j + 1) K)
    have h₁ := Nat.mul_le_mul_left P hp
    have h₂ := Nat.mul_le_mul_left (2 * A) hp
    omega
  refine ⟨q, c, hq, hqK, hc, hxc, h0, ?_⟩
  intro Q C Ξ
  have hr := cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le q)
  have hQ : Q ⊆ cube(c, P, A, q, 0) := torusBox_sub_subset hr h0 c
  have hsub' : Q ⊆ Ω (q - 1) := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.zero_sub, hroot (by omega)]
      exact subset_univ _
    exact hQ.trans (hsub h)
  have hmiss' (hk : q + 1 ≤ K) : ∀ z ∈ Q, z ∉ Ω (q + 1) :=
    fun z hz ↦ hmiss hk z (hQ hz)
  have hC := (hΩ.of_dvd (one_dvd M)).inter_cubeTowerOuterBox (q := q) (c := c) hL
    (one_dvd N) (one_dvd A) (one_dvd P) (fun μ ↦ by rw [one_mul]; exact hc μ) h0
  refine ⟨hsub', hmiss', hC, hC.ite_zero_univ, fun z hz ↦ ?_, ?_⟩
  · have hm := hst z hz
    exact ⟨hm, layer_inter_cubeTowerOuterBox_eq hΩ hL h0 hm (fun h ↦ hmiss' h z hm)⟩
  intro i b y a
  rcases mem_cubeTowerOuterBox_or_le_layerDist_of_mem_retainedBonds
      hΩ hL hqK hP hPA h0 hxc hsub' hmiss' i b with ⟨hiq, hb, ⟨z, hz, he⟩, -⟩ | hfar
  · refine Or.inl ⟨hb, ?_⟩
    intro n _ _ U W h
    exact finestAverage_apply_congr_of_mem_cubeTowerOuterBox (b := b.1) i.is_le
      (by omega : 2 ≤ P + A) hiq ((Nat.mul_le_mul_left 2 hr).trans h0) hz he h
  · exact Or.inr hfar

end LatticeGauge
