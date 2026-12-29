/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCoarseSites
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.LevelDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerEstimate
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# Axial estimates on the two original layers of a cube

A preceding-layer bond internal to its block needs plaquettes of that block alone.
Its neighbour in the bond direction can belong to the top domain. Across a block face
both blocks are outside the top domain by retention.
-/

@[expose] public section

namespace LatticeGauge.LargeField

open Finset Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N m j M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ} {o : List ι}

local notation "K" => m + (j + 1)
local notation "X" => ι → ZMod (towerSize L N K)
local notation "B" => towerSize L N m
local notation "gauge(" u ", " U ")" =>
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U

/-- Inside one block of the preceding layer the axial estimate requires no information
about adjacent blocks or the deviation of the coarse link. -/
theorem norm_finestAverage_sub_one_le_of_torusAxial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    (U : LevelField ι n L N K) {ε : ℝ} (hε : 0 ≤ ε)
    (hΦ : MixedCurvatureSmall Ω ε (mixedData Ω U))
    (u : (X) → Matrix.specialUnitaryGroup n ℂ)
    (hax : ∀ x : ι → ZMod (L * B),
      pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) gauge(u, U))
        (torusBlockCenter L B (torusBlockIndex L B x))
        (axialWord o (torusBlockOffset L B x)) = 1)
    (l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι)
    (hin : ∀ z, towerIndex L N K m z = torusBlockIndex L B l.site → z ∈ Ω j)
    (hout : torusBlockIndex L B l.site ∉ (Ω (j + 1)).image (towerIndex L N K m))
    (hl : torusBlockOffset L B l.site l.dir + 1 < L - (L / 2 : ℕ)) :
    ‖((finestAverage L N (m + 1) gauge(u, U) l : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 * ε := by
  let W : LevelField ι n L N (m + 1) := finestAverage L N (m + 1) gauge(u, U)
  have hax' (x : ι → ZMod (L * B)) : pathHolonomy (Pi.single · 1) (toUnitaryField W)
      (torusBlockCenter L B (torusBlockIndex L B x))
      (axialWord o (torusBlockOffset L B x)) = 1 := by
    rw [pathHolonomy_toUnitaryField]
    exact (congrArg Matrix.specialUnitaryGroup.toUnitary (hax x)).trans (map_one _)
  have hi : m + 1 ≤ K := by omega
  have hp : IsPlaquetteBoundOver L B {torusBlockIndex L B l.site} ε (toUnitaryField W) := by
    unfold W
    rw [finestAverage_gaugeTransform hi]
    refine IsPlaquetteBoundOver.gaugeTransform ?_ _
    intro p hp
    have hm : IsMixedPlaquette Ω ⟨m + 1, by omega⟩ p := by
      refine isMixedPlaquette_of_corners ⟨p.site, Set.mem_insert _ _, ?_⟩ ?_
      · simp only [Fin.val_mk, show K - (m + 1) = j by omega]
        obtain ⟨z, hz⟩ := exists_towerIndex_eq (L := L) (N := N) hi
          (p.site : ι → ZMod (towerSize L N (m + 1)))
        refine mem_image.2 ⟨z, hin z ?_, hz⟩
        rw [← torusBlockIndex_towerIndex_succ hi, hz]
        exact hp p.site (Set.mem_insert _ _)
      · intro w hw hw'
        simp only [Fin.val_mk, show K - (m + 1) = j by omega] at hw'
        obtain ⟨z, hz, he⟩ := mem_image.1 hw'
        apply hout
        refine mem_image.2 ⟨z, hz, ?_⟩
        rw [← torusBlockIndex_towerIndex_succ hi, he]
        exact hp w hw
    have hc := (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence hΩ h0 hϱ).1
      hΦ ⟨m + 1, by omega⟩ p hm
    have he := coe_plaquetteHolonomy_toUnitary
      (fun b ↦ finestAverage L N (m + 1) U b) p (Pi.single · 1)
    exact (congrArg (fun z : Matrix n n ℂ ↦ ‖z - 1‖) he).trans_le hc.le
  exact norm_sub_one_le_of_torusAxial_of_blockBox ho ho' hax' hε l.site l.dir
    (isPlaquetteBoundOver_blockBox hp rfl l.dir) hl

local notation "J" =>
  Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
    2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)

/-- The two original layers have a common affine cap in the distance from the axial
base. The radius in the axial estimate is chosen separately at each bond. -/
theorem norm_mixedData_sub_one_le_of_mixedCurvatureSmall (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {k : ℕ} (hjk : j + 1 ≤ k)
    (U : LevelField ι n L N K) {ε : ℝ} (hε : 0 ≤ ε)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε) ≤ 1)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε) < 2)
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω k) ε (mixedData (truncatedDomains Ω k) U))
    (u₁ u : (X) → Matrix.specialUnitaryGroup n ℂ) (y : ι → ZMod B)
    (hax : ∀ i, m ≤ i → i < K → ∀ z : ι → ZMod (L * towerSize L N i),
      pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1) gauge(u, U))
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) z))
        (axialWord o (torusBlockOffset L (towerSize L N i) z)) = 1)
    (hbase : (fun b ↦ finestAverage L N m gauge(u, U) b) =
      baseAxial (fun b ↦ finestAverage L N m gauge(u₁, U) b) y)
    {R : ℕ} (hRM : 2 * (R + 1) ≤ B)
    (hin : ∀ z : X, torusDist (towerIndex L N K m z) y ≤ R + 3 → z ∈ Ω j)
    (hout : ∀ z : X, torusDist (towerIndex L N K m z) y ≤ R + 3 →
      z ∉ truncatedDomains Ω k (j + 2))
    (i : Fin (K + 1)) (b : retainedBonds L N K (truncatedDomains Ω k) i)
    (hi : m ≤ i.val) (hi' : i.val ≤ m + 1)
    (hr : torusDist (towerIndex L N i m b.1.site) y ≤ R) :
    ‖(mixedData (truncatedDomains Ω k) gauge(u, U) i b : Matrix n n ℂ) - 1‖ ≤
      2 * ((L : ℝ) ^ 2 * ε) * torusDist (towerIndex L N i m b.1.site) y + J * ε := by
  let r := torusNatDist (towerIndex L N i m b.1.site) y
  have he : torusDist (towerIndex L N i m b.1.site) y = r := torusDist_eq_torusNatDist _ _
  have hrR : r ≤ R := by exact_mod_cast he.ge.trans hr
  have hin' (z : X) (hz : torusDist (towerIndex L N K m z) y ≤ r + 3) : z ∈ Ω j :=
    hin z (hz.trans (add_le_add (Nat.cast_le.2 hrR) le_rfl))
  have hk : 1 ≤ Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h : (1 : ℝ) ≤ Real.pi * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h (by linarith)
  have hsmall : 42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
      ((L : ℝ) ^ 2 * ε) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (le_self_pow₀ hk two_ne_zero)
      (by positivity : 0 ≤ (L : ℝ) ^ 2 * ε)
    linarith only [h, hC]
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hmax : max ε (2 * ((L : ℝ) ^ 2 * ε)) = 2 * ((L : ℝ) ^ 2 * ε) := by
    have h := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hL)
    exact max_eq_right (by linarith)
  obtain ⟨htop, hprev⟩ := norm_finestAverage_cube_sub_one_le_of_mixedCurvatureSmall
    (δ := 2 * ((L : ℝ) ^ 2 * ε)) (R := r) ho ho' hΩ h0 hϱ hjk U hε hn hΦ u₁ u y hax hbase
    (by omega) hin' (fun z hz ↦ hout z (hz.trans (add_le_add (Nat.cast_le.2 hrR) le_rfl)))
    (fun p hp hc ↦ by
      refine (norm_plaquetteHolonomy_finestAverage_cube_sub_one_le_of_blocks
        hΩ h0 hϱ hjk U hΦ hsmall hn y hin' p hp hc).trans ?_
      rw [sq ((L : ℝ) ^ 2 * ε), ← mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (L : ℝ) ^ 2 * ε)])
  rw [hmax] at htop hprev
  rw [he, mul_comm (2 * ((L : ℝ) ^ 2 * ε))]
  obtain ⟨i, hiK⟩ := i
  change m ≤ i at hi
  change i ≤ m + 1 at hi'
  rcases (by omega : i = m ∨ i = m + 1) with rfl | rfl
  · have hs : torusDist b.1.site y ≤ r := by
      simpa only [Fin.val_mk, towerIndex_self] using he.le
    exact (htop b.1 hs).trans (le_add_of_nonneg_right (by positivity))
  let l := b.1
  have hs : torusDist (torusBlockIndex L B l.site) y ≤ r := by
    change torusDist (towerIndex L N (m + 1) m l.site) y = r at he
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self] at he
    exact he.le
  let Ξ := truncatedDomains Ω k
  have hΞ := isDomainSequence_truncatedDomains hΩ k
  have hΞ₀ : Ξ 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  have hnot (w : ι → ZMod (towerSize L N (m + 1)))
      (hw : w ∉ levelInnerSites L N K Ξ (m + 1)) :
      torusBlockIndex L B w ∉ (Ω (j + 1)).image (towerIndex L N K m) := by
    intro hm
    obtain ⟨z, hz, rfl⟩ := mem_image.1
      (mem_image_towerIndex_succ_of_torusBlockIndex_mem hΩ (by omega) (by omega) (by omega) hm)
    have hz₀ : z ∈ Ξ 0 := hΞ₀.symm ▸ mem_univ z
    have hz' : z ∈ Ξ (j + 1) := by rwa [show Ξ (j + 1) = Ω (j + 1) from truncatedDomains_of_le hjk]
    have hle := (hΞ.mem_iff_le_layer (by omega) hz₀).1 hz'
    exact hw ((mem_levelInnerSites_towerIndex_iff hΞ (by omega) z).2 ⟨hz₀, by omega⟩)
  have hsrc := hnot l.site (mem_retainedBonds.1 b.2).2.1
  have hd := torusBlockOffset_mem_box (L := L) (N := B) l.site l.dir
  rcases lt_or_eq_of_le (show torusBlockOffset L B l.site l.dir + 1 ≤ L - (L / 2 : ℕ)
      by omega) with hl | hl
  · have hbox (z : X) (hz : towerIndex L N K m z = torusBlockIndex L B l.site) : z ∈ Ξ j := by
      rw [show Ξ j = Ω j from truncatedDomains_of_le (by omega)]
      apply hin' z
      rw [hz]
      exact hs.trans (le_add_of_nonneg_right (by norm_num))
    have hout' : torusBlockIndex L B l.site ∉ (Ξ (j + 1)).image (towerIndex L N K m) := by
      rwa [show Ξ (j + 1) = Ω (j + 1) from truncatedDomains_of_le hjk]
    refine (norm_finestAverage_sub_one_le_of_torusAxial ho ho' hΞ hΞ₀ hϱ U hε hΦ u
      (hax m le_rfl (by omega)) l hbox hout' hl).trans ?_
    have hle : ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 ≤
        ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 := by gcongr; omega
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hε)
    exact le_add_of_nonneg_of_le (by positivity)
      (hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · have ht := hnot (l.target (Pi.single · 1)) (mem_retainedBonds.1 b.2).2.2
    have heq := (torusBlock_add_single_of_eq l.site l.dir hl).1
    exact hprev l hs hsrc (fun h ↦ ht ((congrArg
      (fun z ↦ z ∈ (Ω (j + 1)).image (towerIndex L N K m)) heq).mpr h))

local notation "boxAt(" z ", " r ")" => torusBox (z - (fun _ : ι ↦ ((r : ℕ) : ZMod _))) (2 * r)

variable (n L) in
/-- In a cube of positive top layer, original mixed curvature gives the near estimate
for the unit extension. The all-level axial cap supplies the global estimate. The two
radii and the choice of gauge are shared by both estimates. -/
theorem exists_norm_correctedDatum_le_of_mixedCurvatureSmall [Nonempty ι] (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N m j M k P A R : ℕ} [NeZero N] {ϱ α ε : ℝ} {o : List ι},
      let t := m + (j + 1)
      ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N t))} {x c : ι → ZMod (towerSize L N t)},
      o.Nodup → (∀ μ, μ ∈ o) → IsDomainSequence L N t M ϱ Ω → Ω 0 = univ →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → j + 1 ≤ k → 5 ≤ P → L ≤ A →
      (∀ μ, L ^ (j + 1) ∣ (c μ).val) → ZMod.torusSupDist x c ≤ L ^ (j + 1) →
      2 * cubeTowerOuterRadius L P A (j + 1) 0 ≤ towerSize L N t →
      Fintype.card ι * (P + 2 * A + 3) ≤ R → 2 * (R + 1) ≤ towerSize L N m →
      let y := towerIndex L N t m x
      let Δ := truncatedDomains Ω k
      (∀ z, torusDist (towerIndex L N t m z) y ≤ R + 3 → z ∈ Ω j) →
      (∀ z, torusDist (towerIndex L N t m z) y ≤ R + 3 → z ∉ Δ (j + 2)) →
      0 ≤ α → α < δ → 0 ≤ ε →
      432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        ((L : ℝ) ^ 2 * ε) ≤ 1 →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε) < 2 →
      ∀ (U : LevelField ι n L N t)
        (u₁ u : (ι → ZMod (towerSize L N t)) → Matrix.specialUnitaryGroup n ℂ),
      MixedCurvatureSmall Δ ε (mixedData Δ U) →
      let W := gauge(u, U)
      (∀ i, m ≤ i → i < t → ∀ z : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1) W)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) z))
          (axialWord o (torusBlockOffset L (towerSize L N i) z)) = 1) →
      (fun b ↦ finestAverage L N m W b) =
        baseAxial (fun b ↦ finestAverage L N m gauge(u₁, U) b) y →
      (∀ i, m ≤ i → i ≤ t → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist (towerIndex L N i m l.site) y ≤ R →
        ‖((finestAverage L N i W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α) →
      let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A (j + 1) a)
      let Ξ := fun a ↦ if a = 0 then univ else C a
      ∀ E : LevelField ι n L N t,
      (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = W l) →
      (∀ l, ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = 1) →
      let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
      ∀ (i : Fin (t + 1)) (b : retainedBonds L N t Ξ i),
        let z := towerCorner L N t i b.1.site
        let a := if layer t Ξ z = t - i then z else z + L ^ (t - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N t))
        let d := layerDist (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N t))) L t Ξ
          (layerCorner L t Ξ x) a
        ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L * α ∧
          (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L *
            (2 * ((L : ℝ) ^ 2 * ε) * (d + 3 * Fintype.card ι + 1) + J * ε) ∨
            (A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1))) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_correctedDatum_le_inner_outer_of_unitExtension (ι := ι) (n := n) (L := L) hL
  refine ⟨δ, hδ, ?_⟩
  intro N m j M k P A R _ ϱ α ε o t Ω x c ho ho' hΩ h0 hϱ hjk hP hA hc hx hT hR hRM y Δ
    hin hout hα hδ' hε hsmall hn U u₁ u hΦ W hax hbase hG C Ξ E hE hE'
  have hΔ := isDomainSequence_truncatedDomains hΩ k
  have hC := (hΔ.of_dvd (one_dvd M)).inter_cubeTowerOuterBox (q := j + 1) (c := c) hL
    (one_dvd N) (one_dvd A) (one_dvd P) (fun μ ↦ by rw [one_mul]; exact hc μ) hT
  have hsep : (L : ℝ) ≤ min ϱ A := by
    refine le_min (le_trans ?_ hϱ) (by exact_mod_cast hA)
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  let Q := boxAt(c, cubeTowerOuterRadius L P A (j + 1) (j + 1))
  have hd (z) (hz : z ∈ Q) : torusDist (towerIndex L N t m z) y ≤ R := by
    have hr := cubeTowerOuterRadius_le_of_le hL P A (j + 1) (Nat.zero_le (j + 1))
    exact torusDist_towerIndex_le_of_mem_cubeTowerOuterBox hx hR
      (torusBox_sub_subset hr hT c hz) (by simp)
  have hsub : Q ⊆ Δ (j + 1 - 1) := by
    rw [Nat.add_sub_cancel, show Δ j = Ω j from truncatedDomains_of_le (by omega)]
    exact fun z hz ↦ hin z ((hd z hz).trans (le_add_of_nonneg_right (by norm_num)))
  have hmiss : j + 1 + 1 ≤ t → ∀ z ∈ Q, z ∉ Δ (j + 1 + 1) :=
    fun _ z hz ↦ hout z ((hd z hz).trans (le_add_of_nonneg_right (by norm_num)))
  refine h (m := m) (q := j + 1) (β := 2 * ((L : ℝ) ^ 2 * ε)) (γ := J * ε) rfl hΔ hP
    (by omega : 8 ≤ P + 2 * A) hT hx hsub hmiss hC hsep hα hδ' (by positivity) W E hE hE'
    (norm_mixedData_sub_one_le_of_cubeTowerOuterBox Δ hx hR W hG) ?_
  intro i b hi hi' hb
  refine norm_mixedData_sub_one_le_of_mixedCurvatureSmall ho ho' hΩ h0 hϱ hjk U hε hsmall hn
    hΦ u₁ u y hax hbase hRM hin hout i b hi hi' ?_
  obtain ⟨z, hz⟩ := exists_towerIndex_eq (L := L) (N := N) i.is_le b.1.site
  have he := hd z (hb z (.inl hz))
  rw [← towerIndex_towerIndex hi i.is_le, hz] at he
  exact he

/-- If the ball misses the first inner domain, every plaquette used by the base
axial gauge is already an original mixed plaquette at the finest level. -/
theorem norm_baseAxial_sub_one_le_of_mixedCurvatureSmall {k R : ℕ} {ε : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (h0 : Ω 0 = univ)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) (hε : 0 ≤ ε)
    {U : LevelField ι n L N k} (hΦ : MixedCurvatureSmall Ω ε (mixedData Ω U))
    (x : ι → ZMod (towerSize L N k)) (hR : 2 * (R + 1) ≤ towerSize L N k)
    (hout : ∀ z, torusDist z x ≤ R + 3 → z ∉ Ω 1)
    (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) (hl : torusDist l.site x ≤ R) :
    ‖((baseAxial U x l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      ε * torusDist l.site x := by
  let r := torusNatDist l.site x
  have he : torusDist l.site x = r := torusDist_eq_torusNatDist _ _
  have hr : r ≤ R := by exact_mod_cast he.ge.trans hl
  rw [← coe_baseAxial_toUnitaryLevelField, he, mul_comm]
  refine norm_baseAxial_sub_one_le_of_le hε x (by omega : 2 * (r + 1) ≤ towerSize L N k)
    (fun p hp ↦ ?_) l he.le
  have hm : IsMixedPlaquette Ω (Fin.last k) p := by
    refine isMixedPlaquette_of_corners ⟨p.site, Set.mem_insert _ _, ?_⟩ ?_
    · simp only [Fin.val_last, Nat.sub_self, h0]
      exact mem_image.2 ⟨p.site, mem_univ _, towerIndex_self _⟩
    · intro z hz hz'
      simp only [Fin.val_last, Nat.sub_self, zero_add] at hz'
      obtain ⟨w, hw, hwz⟩ := mem_image.1 hz'
      rw [towerIndex_self] at hwz
      subst w
      exact hout z (by
        have h₁ := torusDist_le_two_of_mem_corners p.site p.dir1 p.dir2 hz
        have h₂ := torusDist_triangle z p.site x
        linarith only [hp, h₁, h₂, (Nat.cast_le (α := ℝ)).2 hr]) hw
  have hc := (mixedCurvatureSmall_mixedData_iff_of_isDomainSequence hΩ h0 hϱ).1
    hΦ (Fin.last k) p hm
  simp only [Fin.val_last, finestAverage_self] at hc
  exact (congrArg (fun z : Matrix n n ℂ ↦ ‖z - 1‖)
    (coe_plaquetteHolonomy_toUnitary U p (Pi.single · 1))).trans_le hc.le

variable (n L) in
/-- At top layer zero the whole source is controlled by the original curvature.
The unit extension may be cut on any set of links supported in the axial ball. -/
theorem exists_norm_correctedDatum_le_of_mixedCurvatureSmall_finest (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N k M R : ℕ} [NeZero N] {ϱ ε : ℝ}
      {Ω Ξ : ℕ → Finset (ι → ZMod (towerSize L N k))},
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      Ξ 0 = univ → (∀ t, 0 < t → Ξ t = ∅) → 0 ≤ ε → ε * R < δ →
      ∀ (x : ι → ZMod (towerSize L N k)) (U E : LevelField ι n L N k),
      MixedCurvatureSmall Ω ε (mixedData Ω U) → 2 * (R + 1) ≤ towerSize L N k →
      (∀ z, torusDist z x ≤ R + 3 → z ∉ Ω 1) →
      (∀ l, E l ≠ 1 → torusDist l.site x ≤ R ∧ E l = baseAxial U x l) →
      let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
      ∀ (i : Fin (k + 1)) (b : retainedBonds L N k Ξ i),
        let z := towerCorner L N k i b.1.site
        let d := layerDist (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N k))) L k Ξ x z
        i = Fin.last k ∧ ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤
          2 * Fintype.card ι * L * (ε * min (R : ℝ) d) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_correctedDatum_le_of_mem_blocks (ι := ι) (Matrix n n ℂ) L hL
  refine ⟨δ, hδ, ?_⟩
  intro N k M R _ ϱ ε Ω Ξ hΩ h0 hϱ hΞ he hε hsmall x U E hΦ hR hout hE V i b
  have hcap (z) : layer k Ξ z ≤ 0 := layer_le_of_forall_eq_empty he (by rw [hΞ]; exact mem_univ _)
  have hi : i = Fin.last k := by
    have hs (w) (hw : w ∈ levelSites L N k Ξ i) : i.val = k := by
      obtain ⟨z, hz, -⟩ := mem_image.1 hw
      have hl := (mem_filter.1 hz).2
      have hc := hcap z
      omega
    exact Fin.ext ((mem_retainedBonds.1 b.2).1.elim (hs _) (hs _))
  subst i
  intro z d
  have hd : torusDist b.1.site x ≤ d := by
    have hc := pow_mul_dist_le_layerDist_of_layer_le
      (G := SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N k)))
      (L := (L : ℝ)) (by exact_mod_cast NeZero.one_le) hcap x b.1.site
    rw [pow_zero, one_mul, ← torusDist_eq_dist, torusDist_comm] at hc
    have hz : z = b.1.site := towerCorner_self _
    unfold d
    rwa [hz]
  refine ⟨rfl, h isContourChoice_contourFamily 1 Ξ V (Fin.last k) b
    ((mul_le_mul_of_nonneg_left (min_le_left _ d) hε).trans_lt hsmall) ?_
    (fun _ _ _ h' ↦ absurd h' (by simp))⟩
  rw [levelFieldN_one, Pi.one_apply, OneMemClass.coe_one]
  change ‖(finestAverage L N k E b.1 : Matrix n n ℂ) - 1‖ ≤ _
  rw [finestAverage_self_apply]
  by_cases hb : E b.1 = 1
  · rw [hb, OneMemClass.coe_one, sub_self, norm_zero]
    rw [torusDist_eq_torusNatDist] at hd
    exact mul_nonneg hε (le_min (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd))
  obtain ⟨hr, hu⟩ := hE b.1 hb
  rw [hu]
  exact (norm_baseAxial_sub_one_le_of_mixedCurvatureSmall hΩ h0 hϱ hε hΦ x hR hout b.1 hr).trans
    (mul_le_mul_of_nonneg_left (le_min hr hd) hε)

/-- Both orientations of a link meeting the outer cube project into the axial ball. -/
theorem torusDist_towerIndex_le_of_meets_cubeTowerOuterBox [Nonempty ι] {q P A R : ℕ}
    {x c : ι → ZMod (towerSize L N (m + q))} (hx : ZMod.torusSupDist x c ≤ L ^ q)
    (hR : Fintype.card ι * (P + 2 * A + 3) ≤ R)
    {l : LatticeLink (ι → ZMod (towerSize L N (m + q))) ι}
    (hl : l.Meets (Pi.single · 1) (boxAt(c, cubeTowerOuterRadius L P A q 0) :
      Set (ι → ZMod (towerSize L N (m + q))))) :
    torusDist (towerIndex L N (m + q) m l.site) (towerIndex L N (m + q) m x) ≤ R := by
  rcases hl with hs | hs
  · exact torusDist_towerIndex_le_of_mem_cubeTowerOuterBox hx hR hs (by simp)
  have hd : ZMod.torusSupDist l.site (l.site + Pi.single l.dir 1) ≤ 1 := by
    rw [ZMod.torusSupDist_comm]
    simpa using torusSupDist_add_single_natCast_le l.site l.dir 1
  exact torusDist_towerIndex_le_of_mem_cubeTowerOuterBox hx hR hs
    (hd.trans (Nat.one_le_pow _ _ (NeZero.pos L)))

variable (n L) in
/-- The same axial gauge controls the finest links of the extension and the retained
rows. This allows the enlarged regularity cap and the kernel to use the same field. -/
theorem exists_gaugeTransform_norm_correctedDatum_le_and_norm_sub_one_le [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N m j M k P A R : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ},
      let t := m + (j + 1)
      ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N t))} {x c : ι → ZMod (towerSize L N t)},
      IsDomainSequence L N t M ϱ Ω → Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      j + 1 ≤ k → 5 ≤ P → L ≤ A →
      (∀ μ, L ^ (j + 1) ∣ (c μ).val) → ZMod.torusSupDist x c ≤ L ^ (j + 1) →
      Fintype.card ι * (P + 2 * A + 3) ≤ R → 2 * (R + 1) ≤ towerSize L N m →
      let Δ := truncatedDomains Ω k
      (∀ z, torusDist z x ≤ (L : ℝ) ^ (j + 1) *
        (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) → z ∈ Ω j) →
      (∀ z, torusDist (towerIndex L N t m z) (towerIndex L N t m x) ≤ R + 3 → z ∉ Δ (j + 2)) →
      let κ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2
      let α := 2 * (R + J) * ((L : ℝ) ^ 2 * ε₀)
      0 ≤ ε₀ → 0 ≤ ε₁ → α < δ →
      κ * ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3 →
      4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1 →
      κ * ((L : ℝ) ^ 2 * ε₁) ≤ 1 →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2 →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N t)) ι → unitary (Matrix n n ℂ)) →
        LatticeLink (ι → ZMod (towerSize L N t)) ι → Matrix n n ℂ} (U : LevelField ι n L N t),
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀)
        (fun _ ↦ ε₀) Δ k (Ω 0 : Set (ι → ZMod (towerSize L N t))) →
      MixedCurvatureSmall Δ ε₁ (mixedData Δ U) →
      let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A (j + 1) a)
      let Ξ := fun a ↦ if a = 0 then univ else C a
      ∃ (u : (ι → ZMod (towerSize L N t)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N t),
        let W := gauge(u, U)
        let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
        (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = W l) ∧
        (∀ l, ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = 1) ∧
        (∀ l, ‖((E l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α) ∧
        (∀ i b, ‖(mixedData C W i b : Matrix n n ℂ) - 1‖ ≤ α) ∧
        ∀ (i : Fin (t + 1)) (b : retainedBonds L N t Ξ i),
          let z := towerCorner L N t i b.1.site
          let a := if layer t Ξ z = t - i then z else z + L ^ (t - (i : ℕ)) •
            (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N t))
          let d := layerDist (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N t))) L t Ξ
            (layerCorner L t Ξ x) a
          ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L * α ∧
            (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L *
              (2 * ((L : ℝ) ^ 2 * ε₁) * (d + 3 * Fintype.card ι + 1) + J * ε₁) ∨
              (A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1))) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_correctedDatum_le_of_mixedCurvatureSmall (ι := ι) (n := n) (L := L) hL
  refine ⟨δ, hδ, ?_⟩
  intro N m j M k P A R _ ϱ ε₀ ε₁ t Ω x c hΩ h0 hϱ hjk hP hA hc hx hR hRM Δ hpad hout
    κ α hε₀ hε₁ hsmall hC hn hC₁ hn₁ S U hU hΦ C Ξ
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hR' : 2 * Fintype.card ι + 3 ≤ R := by
    have hh := Nat.mul_le_mul_left (Fintype.card ι) (by omega : 5 ≤ P + 2 * A + 3)
    omega
  have hT : 2 * cubeTowerOuterRadius L P A (j + 1) 0 ≤ towerSize L N t := by
    have hh := Nat.le_mul_of_pos_left (P + 2 * A + 3) hd
    have ht : 2 * (P + 2 * A) ≤ towerSize L N m := by omega
    rw [cubeTowerOuterRadius_zero, towerSize_eq, show t = m + (j + 1) from rfl, pow_add]
    rw [towerSize_eq] at ht
    convert Nat.mul_le_mul_left (L ^ (j + 1)) ht using 1 <;> ring
  have hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (2 * (R + 1)) := by nlinarith
      _ ≤ L * towerSize L N m := Nat.mul_le_mul_left L hRM
  have hin (z) (hz : torusDist (towerIndex L N t m z) (towerIndex L N t m x) ≤ R + 3) :
      z ∈ Ω j := by
    apply hpad
    have hl := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N)
      (Nat.le_add_right m (j + 1)) z x
    rw [Nat.add_sub_cancel_left] at hl
    have hs : (3 : ℝ) + Fintype.card ι ≤
        3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L := by
      have hd' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
      nlinarith
    have hp : (0 : ℝ) ≤ (L : ℝ) ^ (j + 1) := by positivity
    linarith only [hl, mul_le_mul_of_nonneg_left hz hp, mul_le_mul_of_nonneg_left hs hp,
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  let o := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := by simp [o]
  let a := (L : ℝ) ^ 2 * ε₀
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨u₁, u, -, hax, hbase, hbd⟩ := exists_gaugeTransform_cube_of_plaquetteBound hL ho ho'
    hN U ha hC hn x hRM (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_site_mem hΩ
      (by omega : j ≤ k) (by omega) hε₀ hU p (hpad p.site hp))
  let W := gauge(u, U)
  have hJ : 0 ≤ J := by positivity
  have hκ : 0 ≤ 2 * κ := by unfold κ; positivity
  have hg : a + 2 * κ * a ^ 2 ≤ 2 * a := by
    have hb : κ * a ≤ 1 / 3 := hC
    nlinarith [mul_le_mul_of_nonneg_right hb ha]
  have hG (i) (hi : m ≤ i) (hi' : i ≤ t) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
      (hl : torusDist (towerIndex L N i m l.site) (towerIndex L N t m x) ≤ R) :
      ‖((finestAverage L N i W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α := by
    have hsum := sum_Icc_div_pow_add_mul_sq_le hL ha hκ m i
    refine (hbd i hi hi' l hl).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg R))
      (mul_le_mul_of_nonneg_left (hsum.trans hg) hJ)).trans_eq (by unfold α a; ring)
  classical
  let E : LevelField ι n L N t := fun l ↦
    if l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) then W l else 1
  have hE (l : LatticeLink (ι → ZMod (towerSize L N t)) ι)
      (hl : l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t)))) :
      E l = W l := ite_eq_left hl
  have hE' (l : LatticeLink (ι → ZMod (towerSize L N t)) ι)
      (hl : ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t)))) :
      E l = 1 := ite_eq_right hl
  have hfin (l) : ‖((E l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α := by
    by_cases hl : l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t)))
    · rw [hE l hl]
      have ht := torusDist_towerIndex_le_of_meets_cubeTowerOuterBox (l := l) (P := P)
        (A := A) (m := m) hx hR (Or.imp (fun h ↦ (mem_inter.1 h).2)
          (fun h ↦ (mem_inter.1 h).2) hl)
      have he := hG t (Nat.le_add_right _ _) le_rfl l ht
      rwa [finestAverage_self_apply] at he
    · rw [hE' l hl, OneMemClass.coe_one, sub_self, norm_zero]
      exact mul_nonneg (by positivity) ha
  refine ⟨u, E, hE, hE', hfin, norm_mixedData_sub_one_le_of_cubeTowerOuterBox Δ hx hR W hG, ?_⟩
  exact h ho ho' hΩ h0 hϱ hjk hP hA hc hx hT hR hRM hin hout (by unfold α; positivity)
    hsmall hε₁ hC₁ hn₁ U u₁ u hΦ hax hbase hG E hE hE'

variable (n L) in
/-- Construct the common gauge and the unit extension from regularity and the original
mixed curvature. The padded ball can meet the top domain away from its centre. -/
theorem exists_gaugeTransform_norm_correctedDatum_le [Nonempty ι] (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {N m j M k P A R : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ},
      let t := m + (j + 1)
      ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N t))} {x c : ι → ZMod (towerSize L N t)},
      IsDomainSequence L N t M ϱ Ω → Ω 0 = univ → 2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      j + 1 ≤ k → 5 ≤ P → L ≤ A →
      (∀ μ, L ^ (j + 1) ∣ (c μ).val) → ZMod.torusSupDist x c ≤ L ^ (j + 1) →
      Fintype.card ι * (P + 2 * A + 3) ≤ R → 2 * (R + 1) ≤ towerSize L N m →
      let Δ := truncatedDomains Ω k
      (∀ z, torusDist z x ≤ (L : ℝ) ^ (j + 1) *
        (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) → z ∈ Ω j) →
      (∀ z, torusDist (towerIndex L N t m z) (towerIndex L N t m x) ≤ R + 3 → z ∉ Δ (j + 2)) →
      let κ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2
      let α := 2 * (R + J) * ((L : ℝ) ^ 2 * ε₀)
      0 ≤ ε₀ → 0 ≤ ε₁ → α < δ →
      κ * ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3 →
      4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1 →
      κ * ((L : ℝ) ^ 2 * ε₁) ≤ 1 →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε₁) < 2 →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N t)) ι → unitary (Matrix n n ℂ)) →
        LatticeLink (ι → ZMod (towerSize L N t)) ι → Matrix n n ℂ} (U : LevelField ι n L N t),
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀)
        (fun _ ↦ ε₀) Δ k (Ω 0 : Set (ι → ZMod (towerSize L N t))) →
      MixedCurvatureSmall Δ ε₁ (mixedData Δ U) →
      let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A (j + 1) a)
      let Ξ := fun a ↦ if a = 0 then univ else C a
      ∃ (u : (ι → ZMod (towerSize L N t)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N t),
        let W := gauge(u, U)
        let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
        (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = W l) ∧
        (∀ l, ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = 1) ∧
        (∀ i b, ‖(mixedData C W i b : Matrix n n ℂ) - 1‖ ≤ α) ∧
        ∀ (i : Fin (t + 1)) (b : retainedBonds L N t Ξ i),
          let z := towerCorner L N t i b.1.site
          let a := if layer t Ξ z = t - i then z else z + L ^ (t - (i : ℕ)) •
            (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N t))
          let d := layerDist (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N t))) L t Ξ
            (layerCorner L t Ξ x) a
          ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L * α ∧
            (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 2 * Fintype.card ι * L *
              (2 * ((L : ℝ) ^ 2 * ε₁) * (d + 3 * Fintype.card ι + 1) + J * ε₁) ∨
              (A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1))) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_gaugeTransform_norm_correctedDatum_le_and_norm_sub_one_le (ι := ι) n L hL
  refine ⟨δ, hδ, ?_⟩
  intro N m j M k P A R _ ϱ ε₀ ε₁ t Ω x c hΩ h0 hϱ hjk hP hA hc hx hR hRM Δ hpad hout
    κ α hε₀ hε₁ hsmall hC hn hC₁ hn₁ S U hU hΦ C Ξ
  obtain ⟨u, E, he, he', -, hm, hw⟩ := h (m := m) (j := j) (x := x) (c := c)
    hΩ h0 hϱ hjk hP hA hc hx hR hRM hpad hout hε₀ hε₁ hsmall hC hn hC₁ hn₁ U hU hΦ
  exact ⟨u, E, he, he', hm, hw⟩

end LatticeGauge.LargeField
