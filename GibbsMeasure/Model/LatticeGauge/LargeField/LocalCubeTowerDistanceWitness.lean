/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerAxial
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTowerDistance
public import GibbsMeasure.Model.LatticeGauge.LargeField.TorusRootedCriticalityWitness

/-!
# An outer row created by torus rooting

On a whole-torus sequence the finest level has no retained bond at positive depth.
A link parallel to an exterior face of the selected cube is retained after rooting.
The flat field exercises the simultaneous curvature and axial hypotheses.
-/

@[expose] public section

namespace LatticeGauge

open Finset SimpleGraph Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nontrivial ι] {L N K : ℕ} [NeZero L] [NeZero N]

local notation "T" => towerSize L N K
local notation "boxAt(" z ", " R ")" => torusBox (z - (fun _ : ι ↦ ((R : ℕ) : ZMod T))) (2 * R)

/-- A proper box enclosing the first inner domain leaves a finest retained bond
parallel to a face after rooting. -/
theorem exists_mem_retainedBonds_last_ite_zero_univ_cube {M r : ℕ} {ϱ : ℝ}
    {C : ℕ → Finset (ι → ZMod T)} (hC : IsDomainSequence L N K M ϱ C) (hK : 1 ≤ K)
    {c : ι → ZMod T} (hr : 2 * r < T) (hsub : C 1 ⊆ boxAt(c, r)) :
    ∃ b, b ∈ retainedBonds L N K (fun n ↦ if n = 0 then univ else C n) (Fin.last K) := by
  obtain ⟨μ, ν, hμν⟩ := exists_pair_ne ι
  let b : LatticeLink (ι → ZMod T) ι := ⟨c + fun _ ↦ (r : ZMod T), ν⟩
  have hb : b ∈ retainedBonds L N K (fun n ↦ if n = 0 then univ else C n) (Fin.last K) := by
    refine (mem_retainedBonds_last_ite_zero_univ_iff hC hK b).2
      ⟨fun hz ↦ notMem_torusBox_of_apply_eq_add hr (μ := μ) (y := b.site)
        (c := c) rfl (hsub hz), ?_⟩
    intro hz
    exact notMem_torusBox_of_apply_eq_add hr (μ := μ) (c := c) (y := b.target (Pi.single · 1))
      (by simp [b, LatticeLink.target, Pi.single_eq_of_ne hμν]) (hsub hz)
  exact ⟨b, hb⟩

/-- For every observation the selected cube has a frozen finest row satisfying both
outer estimates, with a two-site stencil. -/
theorem exists_cubeTowerOuterBox_layerDist_univ {P A : ℕ} (hL : 2 ≤ L)
    (hP : 5 ≤ P) (hPA : 8 ≤ P + 2 * A) (hN : 2 * (P + 2 * A) < N) (hK : 1 ≤ K)
    (x : ι → ZMod T) :
    ∃ c : ι → ZMod T, ZMod.torusSupDist x c ≤ L ^ K ∧
      (∀ z, ZMod.torusSupDist z x ≤ 2 → z ∈ boxAt(c, cubeTowerOuterRadius L P A K K)) ∧
      let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod T))
      let C := fun n ↦ Ω n ∩ boxAt(c, cubeTowerOuterRadius L P A K n)
      let Ξ := fun n ↦ if n = 0 then univ else C n
      IsDomainSequence L N K 1 (min (2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L) A) Ξ ∧
      ∃ (i : Fin (K + 1)) (b : retainedBonds L N K Ξ i),
        i = Fin.last K ∧ b.1 ∉ retainedBonds L N K Ω i ∧
        let y := towerCorner L N K i b.1.site
        let a := if layer K Ξ y = K - i then y else y + L ^ (K - (i : ℕ)) •
          (Pi.single b.1.dir 1 : ι → ZMod T)
        let d := layerDist (cubeWallGraph ι (ZMod T)) L K Ξ (layerCorner L K Ξ x) a
        A ≤ d ∧ (P : ℝ) ≤ 2 * (d + 1) := by
  let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod T))
  have hΩ : IsDomainSequence L N K 1
      (2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L) Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ z hz ↦ absurd (mem_univ z) hz⟩
  obtain ⟨q, c, hq, hqK, hc, hxc, hst, -⟩ :=
    hΩ.exists_cubeTowerOuterBox_select_and_torusSupDist_le (P := P) (A := A) (s := 2)
      (j := K) hL hP le_rfl le_rfl (mem_univ x)
      (fun h ↦ absurd h (by omega))
  have hq' : q = K := by omega
  subst q
  have hT : 2 * cubeTowerOuterRadius L P A K 0 < T := by
    rw [cubeTowerOuterRadius_zero, towerSize_eq]
    convert Nat.mul_lt_mul_of_pos_left hN (pow_pos (NeZero.pos L) K) using 1
    ring
  have hC := hΩ.inter_cubeTowerOuterBox (c := c) (P := P) (A := A) (q := K) hL
    (one_dvd N) (one_dvd _) (one_dvd _) (fun μ ↦ by rw [one_mul]; exact hc μ) hT.le
  let r := cubeTowerOuterRadius L P A K 1
  have hr : 2 * r < T := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (cubeTowerOuterRadius_le_of_le hL P A K (Nat.zero_le 1))) hT
  obtain ⟨b, hb⟩ := exists_mem_retainedBonds_last_ite_zero_univ_cube hC hK (c := c) hr
    inter_subset_right
  have hb' : b ∉ retainedBonds L N K Ω (Fin.last K) := by
    simp [Ω, retainedBonds_univ, show K ≠ 0 by omega]
  refine ⟨c, hxc, hst, hC.ite_zero_univ, Fin.last K, ⟨b, hb⟩, rfl, hb', ?_⟩
  have hs := mem_cubeTowerOuterBox_or_le_layerDist_of_mem_retainedBonds
    (P := P) (A := A) hΩ hL le_rfl hP hPA hT.le hxc
    (subset_univ _) (fun h ↦ absurd h (by omega))
  exact (hs (Fin.last K) ⟨b, hb⟩).resolve_left (fun hn ↦ hb' hn.2.1)

end LatticeGauge

/-- info:
'LatticeGauge.exists_mem_retainedBonds_last_ite_zero_univ_cube'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mem_retainedBonds_last_ite_zero_univ_cube

/-- info:
'LatticeGauge.exists_cubeTowerOuterBox_layerDist_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_cubeTowerOuterBox_layerDist_univ

namespace LatticeGauge.LargeField

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

local notation "boxAt(" z ", " r ")" => torusBox (z - (fun _ : ι ↦ ((r : ℕ) : ZMod _))) (2 * r)

variable (n) in
/-- Exercise the two-layer estimate at every positive top layer and every colour size.
The original curvature tolerance is positive and the all-level cap is zero. -/
theorem exists_norm_correctedDatum_le_inner_outer_univ {P A : ℕ} (hL : 2 ≤ L)
    (hP : 5 ≤ P) (hA : L ≤ A) (hN : 2 * (Fintype.card ι * (P + 2 * A + 3) + 1) ≤ N)
    (j : ℕ) :
    let t := 0 + (j + 1)
    let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N t)))
    let Δ := truncatedDomains Ω (j + 1)
    let C := fun a ↦ Δ a ∩ boxAt((0 : ι → ZMod (towerSize L N t)),
      cubeTowerOuterRadius L P A (j + 1) a)
    let Ξ := fun a ↦ if a = 0 then univ else C a
    let U : LevelField ι n L N t := 1
    let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ U i b)
    ∃ ε > 0, 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        ((L : ℝ) ^ 2 * ε) ≤ 1 ∧
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * ε) < 2 ∧
      MixedCurvatureSmall Δ ε (mixedData Δ U) ∧
      ∀ i b, ‖correctedDatum contourFamily 1 Ξ V i b‖ ≤ 0 := by
  intro t Ω Δ C Ξ U V
  let a := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (L : ℝ) ^ 2
  let b := (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2)
  obtain ⟨ε, hε, hab⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1) (max a b)
  have ha := (mul_le_mul_of_nonneg_right (le_max_left a b) hε.le).trans hab.le
  have hb := (mul_le_mul_of_nonneg_right (le_max_right a b) hε.le).trans_lt
    (hab.trans (by norm_num : (1 : ℝ) < 2))
  unfold a at ha
  unfold b at hb
  rw [mul_assoc] at ha hb
  let ϱ := 2 * (Fintype.card ι : ℝ) * L
  have hΩ : IsDomainSequence L N t 1 ϱ Ω :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ z _ _ ↦ mem_univ z,
      fun _ _ z hz ↦ absurd (mem_univ z) hz⟩
  have hT : 2 * cubeTowerOuterRadius L P A (j + 1) 0 ≤ towerSize L N t := by
    have hd := Nat.le_mul_of_pos_left (P + 2 * A + 3) (Fintype.card_pos (α := ι))
    have h : 2 * (P + 2 * A) ≤ N := by omega
    rw [cubeTowerOuterRadius_zero, towerSize_eq, show t = j + 1 from Nat.zero_add _]
    convert Nat.mul_le_mul_left (L ^ (j + 1)) h using 1
    ring
  obtain ⟨hΦ, hout, -⟩ := cube_data_hypotheses_of_flat (ι := ι) (n := n) (L := L)
    (N := N) (M := 1) (m := 0) (j := j) le_rfl hε (le_refl 0)
  obtain ⟨δ, hδ, h⟩ :=
    exists_norm_correctedDatum_le_of_mixedCurvatureSmall (ι := ι) (n := n) (L := L) hL
  let o := (univ : Finset ι).toList
  have hd := h (m := 0) (j := j) (k := j + 1) (P := P) (A := A) (o := o) (x := 0)
    (c := 0) (nodup_toList _) (by simp [o]) hΩ rfl le_rfl le_rfl hP hA (by simp) (by simp) hT
    le_rfl hN (fun _ _ ↦ mem_univ _) (fun z _ ↦ hout z) le_rfl hδ hε.le ha hb U 1 1 hΦ
  simp only [gaugeTransform_one] at hd
  have hbase (y : ι → ZMod (towerSize L N 0)) :
      (fun l ↦ finestAverage L N 0 U l) = baseAxial (fun l ↦ finestAverage L N 0 U l) y := by
    have he : (fun l ↦ finestAverage L N 0 U l) = (1 : LevelField ι n L N 0) :=
      finestAverage_one _
    have hf : baseFrame (1 : LevelField ι n L N 0) y = 1 := funext fun _ ↦ pathHolonomy_one _ _ _
    rw [he, baseAxial, hf, gaugeTransform_one]
  refine ⟨ε, hε, ha, hb, hΦ, fun i l ↦ ?_⟩
  have hrow := hd (by
      intro i _ _ z
      rw [show U = 1 from rfl, finestAverage_one]
      exact pathHolonomy_one _ _ _)
    (hbase _) (by
      intro i _ _ l _
      simp [U, finestAverage_one_apply]) U (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) i l
  exact hrow.1.trans_eq (mul_zero _)

variable (n) in
/-- The selected cube, regularity with plaquette divergence, mixed curvature and an
arbitrarily small corrected datum occur together at every positive depth. -/
theorem exists_gaugeTransform_norm_correctedDatum_le_univ {P A : ℕ} (hL : 2 ≤ L)
    (hP : 5 ≤ P) (hA : L ≤ A) (hN : 2 * (Fintype.card ι * (P + 2 * A + 3) + 1) ≤ N)
    (j : ℕ) (x : ι → ZMod (towerSize L N (0 + (j + 1)))) {η : ℝ} (hη : 0 < η) :
    let t := 0 + (j + 1)
    let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N t)))
    let Δ := truncatedDomains Ω (j + 1)
    let U : LevelField ι n L N t := 1
    ∃ ε₀ > 0, ∃ ε₁ > 0,
      toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀)
        (fun _ ↦ ε₀) Δ (j + 1) (Ω 0 : Set (ι → ZMod (towerSize L N t))) ∧
      MixedCurvatureSmall Δ ε₁ (mixedData Δ U) ∧
      ∃ (c : ι → ZMod (towerSize L N t))
        (u : (ι → ZMod (towerSize L N t)) → Matrix.specialUnitaryGroup n ℂ)
        (E : LevelField ι n L N t),
        let C := fun a ↦ Δ a ∩ boxAt(c, cubeTowerOuterRadius L P A (j + 1) a)
        let Ξ := fun a ↦ if a = 0 then univ else C a
        let W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
        let V := fun i b ↦ Matrix.specialUnitaryGroup.toUnitary (mixedData Ξ E i b)
        ZMod.torusSupDist x c ≤ L ^ (j + 1) ∧
        (∀ l, l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = W l) ∧
        (∀ l, ¬ l.Meets (Pi.single · 1) (C 0 : Set (ι → ZMod (towerSize L N t))) → E l = 1) ∧
        ∀ i b, ‖correctedDatum contourFamily 1 Ξ V i b‖ < η := by
  intro t Ω Δ U
  obtain ⟨δ, hδ, h⟩ :=
    exists_gaugeTransform_norm_correctedDatum_le (ι := ι) (n := n) (L := L) hL
  let R := Fintype.card ι * (P + 2 * A + 3)
  let r := R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L
  let J := Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
    2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)
  let a := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (L : ℝ) ^ 2
  let b := 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2
  let g := 2 * ((R : ℝ) + J) * (L : ℝ) ^ 2
  let d := 2 * (Fintype.card ι : ℝ) * L
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨ε₀, hε₀, hs⟩ := exists_pos_mul_lt
    (by positivity : 0 < min (1 / 3 : ℝ) (min δ (η / d))) (max (max a b) g)
  have ha := ((mul_le_mul_of_nonneg_right
    ((le_max_left a b).trans (le_max_left _ g)) hε₀.le).trans hs.le).trans (min_le_left _ _)
  have hb := ((mul_le_mul_of_nonneg_right
    ((le_max_right a b).trans (le_max_left _ g)) hε₀.le).trans hs.le).trans (min_le_left _ _)
  have hg := lt_min_iff.mp (((mul_le_mul_of_nonneg_right (le_max_right (max a b) g)
    hε₀.le).trans_lt hs).trans_le (min_le_right _ _))
  unfold a at ha
  unfold b at hb
  unfold g at hg
  rw [mul_assoc] at ha hb
  rw [mul_assoc] at hg
  have hN' : 2 * (2 * Fintype.card ι + 3 + 1) ≤ N := by
    have hu := Nat.mul_le_mul_left (Fintype.card ι) (by omega : 5 ≤ P + 2 * A + 3)
    have hv : 0 < Fintype.card ι := Fintype.card_pos
    omega
  obtain ⟨hΩ, hU, -⟩ := cube_hypotheses_of_flat (n := n) (m := 0) (j := j) (j + 1) 1 hε₀ hN' x
  obtain ⟨ε₁, hε₁, hC, hn, hΦ, -⟩ :=
    exists_norm_correctedDatum_le_inner_outer_univ (ι := ι) n hL hP hA hN j
  obtain ⟨q, c, hq, hqk, hc, hx, hball⟩ :=
    (hΩ (2 * (Fintype.card ι : ℝ) * (r + 3) * L)).exists_cubeTowerOuterBox_select_and_ball
      (r := r) (k := j + 1) (j := j + 1) hL le_rfl (fun _ ↦ rfl) le_rfl (by omega)
      (mem_univ x) (by omega)
  have hq' : q = j + 1 := by omega
  subst q
  have hpad (z) (hz : torusDist z x ≤ (L : ℝ) ^ (j + 1) *
      (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L)) : z ∈ Ω j := by
    exact (hball z (.inl (by unfold r; push_cast; exact hz))).1
  have hout (z) (hz : torusDist (towerIndex L N t 0 z) (towerIndex L N t 0 x) ≤ R + 3) :
      z ∉ Δ (j + 2) := by
    refine (hball z (.inr ⟨0, rfl, ?_⟩)).2
    unfold r
    push_cast
    have hv : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    nlinarith
  obtain ⟨u, E, hE, hE', -, hrow⟩ := h (m := 0) (j := j) (k := j + 1) (R := R)
    (x := x) (c := c) (hΩ _) rfl le_rfl le_rfl hP hA hc hx le_rfl hN hpad hout hε₀.le hε₁.le
    hg.1 ha (hb.trans_lt (by norm_num)) hC hn U hU hΦ
  exact ⟨ε₀, hε₀, ε₁, hε₁, hU, hΦ, c, u, E, hx, hE, hE',
    fun i l ↦ (hrow i l).1.trans_lt ((lt_div_iff₀' hd).1 hg.2)⟩

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_norm_correctedDatum_le_inner_outer_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_norm_correctedDatum_le_inner_outer_univ

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_norm_correctedDatum_le_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_gaugeTransform_norm_correctedDatum_le_univ
