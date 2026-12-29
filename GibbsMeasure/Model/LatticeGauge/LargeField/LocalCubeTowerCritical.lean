/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerWeighted
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.TorusRootedCriticality
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalAxialUnitExtension

/-!
# Localising critical configurations with their sources

The cube and its extension serve both the criticality argument and the retained kernel
estimate. Every observation uses the same constants, even at a promoted centre.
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

/-- A padded selection with the complete two-step stencil and both required balls. -/
theorem exists_cubeTowerOuterBox_select_and_stencil {N K M k P A : ℕ} [NeZero N] {ϱ : ℝ}
    (hL : 2 ≤ L) (hP : 5 ≤ P) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ) (hk : k ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    let R := Fintype.card ι * (P + 2 * A + 3)
    let r := R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L
    let Δ := truncatedDomains Ω k
    2 * (R + 1) ≤ N → 2 * (Fintype.card ι : ℝ) * (r + 3) * L ≤ ϱ →
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N K)), q ≤ k ∧
      (∀ μ, L ^ q ∣ (c μ).val) ∧ ZMod.torusSupDist x c ≤ L ^ q ∧
      2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K ∧
      (∀ z, torusDist z x ≤ (L : ℝ) ^ q * r ∨
        (∃ i, K = i + q ∧ torusDist (towerIndex L N K i z) (towerIndex L N K i x) +
          Fintype.card ι ≤ r) → z ∈ Ω (q - 1) ∧ z ∉ Δ (q + 1)) ∧
      let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A q a)
      let Ξ := fun a ↦ if a = 0 then univ else C a
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) C ∧
      ∀ y, torusDist x y ≤ 2 → y ∈ C 0 ∧ layer K Ξ y = layer K Δ y := by
  intro R r Δ hN hϱ
  let j := layer k Ω x
  have hj : j ≤ k := layer_le _ _ _
  have hx : x ∈ Ω j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, h0]
      exact mem_univ _
    exact mem_of_le_layer (fun i _ hi ↦ hΩ.antitone i (hi.trans_le hk)) h (le_refl j)
  obtain ⟨q, c, -, hq, hc, hxc, hb⟩ :=
    hΩ.exists_cubeTowerOuterBox_select_and_ball (r := r) hL hϱ (fun _ ↦ h0)
      hj hk hx (not_mem_of_layer_lt (Nat.lt_succ_self j))
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hT : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K := by
    rw [cubeTowerOuterRadius_zero, towerSize_eq]
    have hr : 2 * (P + 2 * A) ≤ N := by
      have h := Nat.le_mul_of_pos_left (P + 2 * A + 3) hd
      unfold R at hN
      omega
    convert Nat.mul_le_mul (Nat.pow_le_pow_right (NeZero.pos L) (hq.trans hk)) hr using 1
    ring
  have hΔ := isDomainSequence_truncatedDomains hΩ k
  have hC := (hΔ.of_dvd (one_dvd M)).inter_cubeTowerOuterBox (q := q) (c := c) hL
    (one_dvd N) (one_dvd A) (one_dvd P) (fun μ ↦ by rw [one_mul]; exact hc μ) hT
  refine ⟨q, c, hq, hc, hxc, hT, hb, hC, ?_⟩
  intro y hy
  have hyx : torusDist y x ≤ 2 := (torusDist_comm _ _).trans_le hy
  have hys : ZMod.torusSupDist y x ≤ 2 := by
    rw [torusDist_eq_torusNatDist] at hyx
    refine le_trans (b := torusNatDist y x) ?_ (by exact_mod_cast hyx)
    exact ZMod.torusSupDist_le_iff.2 fun μ ↦
      single_le_sum (f := fun ν ↦ (y ν - x ν).valMinAbs.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ μ)
  have hyc := (ZMod.torusSupDist_triangle y x c).trans (add_le_add hys hxc)
  have ht := cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le q)
  have hm : y ∈ boxAt(c, cubeTowerOuterRadius L P A q q) := by
    refine torusBox_sub_subset_of_torusSupDist_le (r := 1) hyc ?_ (by omega) ?_
    · apply le_trans _ (mul_pow_le_cubeTowerOuterRadius_self L P A q)
      have hmul := Nat.mul_le_mul_right (L ^ q) (show 5 ≤ P + A by omega)
      have hpow := Nat.one_le_pow q L (NeZero.pos L)
      omega
    · rw [mem_torusBox_iff_val]
      intro ν
      simp only [Pi.sub_apply, sub_sub_cancel, Nat.cast_one, mul_one]
      rw [ZMod.val_one_eq_one_mod]
      exact (Nat.mod_le 1 _).trans_lt one_lt_two
  have hm' : y ∉ Δ (q + 1) := by
    have hr : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by unfold r; omega)
    exact (hb y (.inl (hyx.trans (hr.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_pow₀ (by exact_mod_cast NeZero.one_le))))))).2
  have hΔ₀ : Δ 0 = univ := (truncatedDomains_of_le (Nat.zero_le k)).trans h0
  exact ⟨mem_inter.2 ⟨by rw [hΔ₀]; exact mem_univ _,
    torusBox_sub_subset ht hT c hm⟩, (layer_inter_cubeTowerOuterBox_eq hΔ hL hT hm
      (fun _ ↦ hm')).2⟩

variable (n L) in
/-- Uniform local input to the flat chart. The original field need only be critical
in its original class. The new field is critical for the actual rooted datum and its
harmonic lift obeys (164) in every complete axial order. -/
theorem exists_localTorusUnitExtension_of_isCriticalConfiguration (hL : 2 ≤ L) :
    ∃ H ≥ 0, ∃ B : ℝ, 1 ≤ B ∧ 4 * Fintype.card ι ≤ B ∧
    ∀ ρ ϱ₀ : ℝ, ∃ N₀ : ℕ, ∃ ϱ₁ : ℝ, ∃ g > 0, ∃ δ > 0,
    ∀ {N K M k : ℕ} [NeZero N] {ϱ ε₀ ε₁ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      N₀ ≤ N → ϱ₁ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      1 ≤ K → k ≤ K → 0 < ε₀ → 0 ≤ ε₁ → ε₁ ≤ ε₀ → ε₀ ≤ δ →
      let Δ := truncatedDomains Ω k
      ∀ (Φ : MixedField ι n L N K Δ) (U : LevelField ι n L N K),
      MixedCurvatureSmall Δ ε₁ Φ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))) (mixedData Δ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U →
      ∀ x : ι → ZMod (towerSize L N K),
      ∃ (Ξ : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N K),
      let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
      IsDomainSequence L N K 1 ϱ₀ Ξ ∧ Ξ 0 = univ ∧
      (∀ y, torusDist x y ≤ 2 → layer K Ξ y = layer K Δ y) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist x l.site ≤ 2 → E l = gauge(u, U) l) ∧
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N K)))) (mixedData Ξ)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ g * ε₀) (fun _ ↦ g * ε₀) Ξ K Set.univ).preimage toUnitaryLevelField)
        (mixedData Ξ E) E ∧
      (∀ i b, ‖(mixedData Ξ E i b : Matrix n n ℂ) - 1‖ ≤ g * ε₀) ∧
      (∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        let z := towerCorner L N K i b.1.site
        let a := if layer K Ξ z = K - i then z else z + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N K))
        let d := layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ξ
          (layerCorner L K Ξ x) a
        ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ H * (d + 1) * ε₁ ∨
          (‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ H * (d + 1) * ε₀ ∧ ρ ≤ d)) ∧
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      let Y := ScaledSup.toFun (towerFlatVariationalH (Matrix n n ℂ) L K N Ξ o
        (correctedDatum contourFamily 1 Ξ V))
      let t := max (B * ε₁) (ε₀ / 2) / 4
      let W := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤ 2 →
        ∀ σ : ℝ, (layerScale L K Δ l.site)⁻¹ ≤ L * σ →
        ‖Y l‖ ≤ t * σ ∧ (∀ μ, ‖covariantGrad (Pi.single · 1) 1 W Y μ l‖ ≤ t * σ ^ 2) ∧
          ‖curlAdjointCurl (Pi.single · 1) W 1 Y l‖ ≤ t * σ ^ 3 := by
  obtain ⟨H, hH, h⟩ := exists_unitExtension_norm_correctedDatum_le_of_layer (ι := ι) n L hL
  obtain ⟨B, ρH, ϱH, hB, hB4, -, hh⟩ :=
    exists_stencil_le_towerFlatVariationalH_of_layerDist ι L hL hH
  refine ⟨H, hH, B, hB, hB4, fun ρ ϱ₀ ↦ ?_⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (max (max (max ρ ρH) (max ϱ₀ ϱH))
    (max (max (L : ℝ) 3) ((Fintype.card ι : ℝ) * (L * 1 + 2))))
  obtain ⟨⟨⟨hρ, hρH⟩, hϱ₀, hϱH⟩, ⟨hLA, h3⟩, hsep⟩ := (show
      ((ρ ≤ A ∧ ρH ≤ A) ∧ ϱ₀ ≤ A ∧ ϱH ≤ A) ∧ ((L : ℝ) ≤ A ∧ (3 : ℝ) ≤ A) ∧
        (Fintype.card ι : ℝ) * (L * 1 + 2) ≤ A from by simpa only [max_le_iff] using hA.le)
  have hLA' : L ≤ A := by exact_mod_cast hLA
  have h3' : 3 ≤ A := by exact_mod_cast h3
  let P := 4 * A
  have hP : 5 ≤ P := by unfold P; omega
  let R := Fintype.card ι * (P + 2 * A + 3)
  let r := R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L
  obtain ⟨g, hg, δ, hδ, he⟩ := h hP hLA' (le_refl P)
  let G := 1 + (Fintype.card ι : ℝ) * (2 * (4 * g))
  refine ⟨2 * (R + 1), max (A : ℝ) (max (2 * (Fintype.card ι : ℝ) * L)
    (2 * (Fintype.card ι : ℝ) * (r + 3) * L)), G, by unfold G; positivity, δ, hδ, ?_⟩
  intro N K M k _ ϱ ε₀ ε₁ Ω hN hϱ hΩ h0 hK hk hε h₁ hle hs Δ Φ U hΦ hU x
  obtain ⟨ha, ha', hb⟩ := (show (A : ℝ) ≤ ϱ ∧ 2 * (Fintype.card ι : ℝ) * L ≤ ϱ ∧
      2 * (Fintype.card ι : ℝ) * (r + 3) * L ≤ ϱ from by simpa only [max_le_iff] using hϱ)
  obtain ⟨q, c, hq, hc, hx, ht, hball, hC, hst⟩ :=
    exists_cubeTowerOuterBox_select_and_stencil (A := A) hL hP hΩ h0 hk x hN hb
  let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A q a)
  let Ξ := fun a ↦ if a = 0 then univ else C a
  have hreg := hU.1
  rw [Set.mem_preimage, ← domainRegularSet_truncatedDomains_self (k := k)] at hreg
  rw [← hU.2.1] at hΦ
  obtain ⟨u, E, hin, hf, hm, hw⟩ :=
    he (x := x) (c := c) hΩ h0 ha' hq hk hN hc hx h₁ hle hs hball U hreg hΦ hC
  rw [min_eq_right ha] at hC
  have hΞ : IsDomainSequence L N K 1 (A : ℝ) Ξ := hC.ite_zero_univ
  have hΞ' : IsDomainSequence L N K 1 ϱ₀ Ξ :=
    ⟨hΞ.antitone, hΞ.cubes, fun i hi z hz w hw ↦
      (mul_le_mul_of_nonneg_right hϱ₀ (pow_nonneg (Nat.cast_nonneg L) i)).trans_lt
        (hΞ.separated i hi z hz w hw)⟩
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hg' : 4 * g ≤ (Fintype.card ι : ℝ) * (2 * (4 * g)) :=
    (show 4 * g ≤ 2 * (4 * g) by linarith).trans (le_mul_of_one_le_left (by positivity) hd)
  have h8 : Fintype.card ι * (2 * (4 * (g * ε₀))) < G * ε₀ := by
    unfold G
    linarith only [hε]
  have h4 : 4 * (g * ε₀) < G * ε₀ := by
    linarith only [h8, mul_le_mul_of_nonneg_right hg' hε.le]
  have hΔ₀ : Δ 0 = Ω 0 := truncatedDomains_of_le (Nat.zero_le k)
  have hE : toUnitaryLevelField E ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
      (fun _ ↦ G * ε₀) (fun _ ↦ G * ε₀) Ξ K Set.univ := by
    have hgeo := meets_torusBox_zero_of_pos_layer (Ω' := Ξ) (K := K) (c := c) hL h3' ht
      hΞ.isMultiscaleGeometry.nested (fun _ h ↦ (mem_inter.1 h).2)
    rw [← domainRegularSet_truncatedDomains hk, h0, Finset.coe_univ] at hreg
    refine mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets (Pi.single · 1)
      (NeZero.one_le) (fun i hi _ ↦ ?_) hgeo.1 hgeo.2 hε.le
      (le_mul_of_one_le_left hε.le (show 1 ≤ G from
        le_add_of_nonneg_right (by positivity))) h4 h8
      (fun z ↦ Matrix.specialUnitaryGroup.toUnitary (u z)) hreg (fun l hl ↦ ?_) hf
    · unfold Ξ
      rw [ite_eq_right hi.ne']
      exact inter_subset_left
    · have hC₀ : C 0 = boxAt(c, cubeTowerOuterRadius L P A q 0) := by
        unfold C
        rw [hΔ₀, h0, univ_inter]
      change Matrix.specialUnitaryGroup.toUnitary (E l) = _
      have hl' : l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N K))) := by
        rw [hC₀]
        exact hl
      rw [hin l hl']
      exact congrFun (toUnitaryLevelField_gaugeTransform u U) l
  refine ⟨Ξ, u, E, hΞ', rfl, fun y hy ↦ (hst y hy).2, fun l hl ↦
    hin l (.inl (hst l.site hl).1), ?_, fun i b ↦ (hm i b).trans
      (by linarith only [h4, mul_nonneg hg hε.le]), ?_, ?_⟩
  · have hU' := hU
    rw [← hΔ₀] at hU'
    exact isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration
      (Ω := Δ) (U₁ := E) hC (one_dvd N)
      (by simpa only [Nat.cast_one] using hsep) hK (fun _ _ ↦ inter_subset_left) hU' u
      (fun l hl ↦ hin l (.inl (mem_filter.1 hl).2.1)) (Set.mem_preimage.mpr hE)
  · intro i b z a d
    exact (hw i b).imp_right fun h ↦ ⟨h.1, hρ.trans h.2⟩
  intro o ho ho' Y t W l hl σ hσ
  let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
  refine hh hϱH hΞ o ho ho' (correctedDatum contourFamily 1 Ξ V) x hε.le h₁
    (fun i b ↦ (hw i b).imp_right fun h ↦ ⟨h.1, hρH.trans h.2⟩) l hl σ ?_
  unfold layerScale at hσ ⊢
  rwa [(hst l.site hl).2]

end LatticeGauge.LargeField
