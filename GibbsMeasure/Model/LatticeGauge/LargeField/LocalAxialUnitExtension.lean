/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.UnitExtensionCube
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityCore
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep

/-!
# The local axial unit extension

T. Bałaban, CMP 102 (1985) 277, §F, (144)–(151), with the torus-rooting of the cube problem: for
an observation of layer `j` of a regular field `U`, the gauge of the cube of the observation makes
every link meeting `□̃` small (CMP 102b (145)–(146)), and the unit extension `U₁` (`u · U` on the
links meeting `□̃`, `1` elsewhere) lies in the regularity class of the torus-rooted cube tower `Ĉ`
at an enlarged cap.

* `forall_torusSupDist_le_of_forall_torusDist_towerIndex_le`: from the level of the cube to the
  finest sup distance;
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] in
/-- **A ball of the level `m` covers a sup ball of the finest level**: if a property holds for the
links whose site of the level `m` is within `ℓ¹` distance `R` of that of `x`, it holds for the links
within sup distance `D` of `x`, for `|ι| (D + L^j) ≤ R L^j`. -/
theorem forall_torusSupDist_le_of_forall_torusDist_towerIndex_le {m j : ℕ}
    {x : ι → ZMod (towerSize L N (m + j))} {R D : ℕ}
    (hD : Fintype.card ι * (D + L ^ j) ≤ R * L ^ j)
    {P : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → Prop}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι,
      torusDist (towerIndex L N (m + j) m l.site) (towerIndex L N (m + j) m x) ≤ R → P l) :
    ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι,
      ZMod.torusSupDist l.site x ≤ D → P l := by
  intro l hl
  refine h l ?_
  have h1 := pow_mul_torusDist_towerIndex_le (L := L) (N := N) m j l.site x
  have h2 := AbelianGauge.OddCover.torusDist_le_card_mul_torusSupDist l.site x
  have hD' : (Fintype.card ι : ℝ) * (D + (L : ℝ) ^ j) ≤ R * (L : ℝ) ^ j := by exact_mod_cast hD
  have hl' : (ZMod.torusSupDist l.site x : ℝ) ≤ D := by exact_mod_cast hl
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) j
  have h3 : (Fintype.card ι : ℝ) * ZMod.torusSupDist l.site x ≤ Fintype.card ι * D :=
    mul_le_mul_of_nonneg_left hl' hd
  have key : (L : ℝ) ^ j *
      torusDist (towerIndex L N (m + j) m l.site) (towerIndex L N (m + j) m x) ≤ R * (L : ℝ) ^ j :=
    calc _ ≤ torusDist l.site x + Fintype.card ι * ((L : ℝ) ^ j - 1) := h1
      _ ≤ Fintype.card ι * ZMod.torusSupDist l.site x + Fintype.card ι * ((L : ℝ) ^ j - 1) :=
          add_le_add h2 le_rfl
      _ ≤ Fintype.card ι * D + Fintype.card ι * ((L : ℝ) ^ j - 1) := add_le_add h3 le_rfl
      _ = Fintype.card ι * (D + (L : ℝ) ^ j) - Fintype.card ι := by ring
      _ ≤ R * (L : ℝ) ^ j - 0 := sub_le_sub hD' hd
      _ = R * (L : ℝ) ^ j := sub_zero _
  exact le_of_mul_le_mul_left (key.trans_eq (mul_comm _ _)) hLj

namespace LargeField

omit [NeZero L] [NeZero N] in
/-- **The observations of positive layer read only links meeting `□̃`** (CMP 102b §F, the collar
of (144)): for nested domains `Ω'` with `Ω'_1 ⊆ □_1` and collars `A ≥ 3`, every link of a
plaquette of positive layer, and every link of a plaquette through a link of positive layer,
meets `□̃`. -/
theorem meets_torusBox_zero_of_pos_layer {T K : ℕ} [NeZero T] (hL : 2 ≤ L) {P A q : ℕ}
    (hA : 3 ≤ A) (hT : 2 * cubeTowerOuterRadius L P A q 0 ≤ T) {c : ι → ZMod T}
    {Ω' : ℕ → Finset (ι → ZMod T)} (hnest : ∀ j, 1 ≤ j → j < K → Ω' (j + 1) ⊆ Ω' j)
    (h1 : ∀ z ∈ Ω' 1, z ∈ torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 1 : ZMod T))
      (2 * cubeTowerOuterRadius L P A q 1)) :
    (∀ p : LatticePlaquette (ι → ZMod T) ι, 0 < plaquetteLayer (Pi.single · 1) K Ω' p →
      ∀ l ∈ p.links (Pi.single · 1), l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod T))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod T))) ∧
    (∀ l : LatticeLink (ι → ZMod T) ι, 0 < linkLayer (Pi.single · 1) K Ω' l →
      ∀ p : LatticePlaquette (ι → ZMod T) ι, l ∈ p.links (Pi.single · 1) →
      ∀ l' ∈ p.links (Pi.single · 1), l'.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod T))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod T))) := by
  have key : ∀ p : LatticePlaquette (ι → ZMod T) ι, ∀ z ∈ p.corners (Pi.single · 1), z ∈ Ω' 1 →
      ∀ l ∈ p.links (Pi.single · 1), l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod T))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod T)) :=
    fun p z hzc hz l hl ↦ Or.inl (Finset.mem_coe.2
      (mem_torusBox_zero_of_torusSupDist_le_of_mem_one hL hA hT (h1 z hz)
        (torusSupDist_le_two_of_mem_corners (mem_corners_of_mem_links hl).1 hzc)))
  refine ⟨fun p hp ↦ ?_, fun l hl p hlp ↦ ?_⟩
  · have hK : 1 ≤ K := (Nat.succ_le_of_lt hp).trans (plaquetteLayer_le _ _ _ p)
    obtain ⟨z, hzc, hz⟩ := (LatticePlaquette.meets_iff_exists_mem_corners (e := (Pi.single · 1))
      (Ξ := (↑(Ω' 1) : Set (ι → ZMod T))) (p := p)).1
        ((le_plaquetteLayer_iff (Pi.single · 1) hnest le_rfl hK p).1 hp)
    exact key p z hzc hz
  · have hK : 1 ≤ K := (Nat.succ_le_of_lt hl).trans (linkLayer_le _ _ _ l)
    rcases (le_linkLayer_iff (Pi.single · 1) hnest le_rfl hK l).1 hl with hz | hz
    · exact key p _ (mem_corners_of_mem_links hlp).1 hz
    · exact key p _ (mem_corners_of_mem_links hlp).2 hz

/-- **CMP 102b (145)–(146) at the finest level around an observation**: for a field `U` of the
space (6) at `ε₀` on a torus-rooted domain sequence and a site `x ∈ Ω_j`, there is a gauge `u` such
that every link within sup distance `D` of `x` is within `(R + C_L)(α₀ + 2 C₀ α₀²)` of `1`,
`α₀ = L² ε₀`, for an `ℓ¹` cube radius `R` on the level of the blocks of side `L^j` with
`|ι| (D + L^j) ≤ R L^j` (the cube of `exists_gaugeTransform_cube_of_mem_domainRegularSet` for
`j ≥ 1`, of `exists_gaugeTransform_norm_finestAverage_sub_one_le` on the finest level for `j = 0`;
`finestAverage_self`). -/
theorem exists_gaugeTransform_norm_sub_one_le_of_torusSupDist_le {n : Type*} [Fintype n]
    [DecidableEq n] (hL : 2 ≤ L) {K M j : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = univ) (hjK : j ≤ K) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1)
    (U : LevelField ι n L N K)
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains Ω K) K (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω j) {R D : ℕ}
    (hR : 2 * Fintype.card ι + 3 ≤ R)
    (hϱ : (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) ≤ ϱ)
    (hRM : 2 * (R + 1) * L ^ j ≤ towerSize L N K)
    (hD : Fintype.card ι * (D + L ^ j) ≤ R * L ^ j) :
    ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, ZMod.torusSupDist l.site x ≤ D →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        (R + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) *
            (2 * Fintype.card ι + 3)) ^ 2) * ((L : ℝ) ^ 2 * ε₀) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + j := ⟨K - j, by omega⟩
  have hRM' : 2 * (R + 1) ≤ towerSize L N m := by
    have e : towerSize L N (m + j) = towerSize L N m * L ^ j := by
      rw [towerSize_eq, towerSize_eq, pow_add]
      ring
    rw [e] at hRM
    exact Nat.le_of_mul_le_mul_right hRM (pow_pos (NeZero.pos L) j)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hα : (0 : ℝ) ≤ (L : ℝ) ^ 2 * ε₀ := mul_nonneg (by positivity) hε₀
  have hCL : (0 : ℝ) ≤ Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
      2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hb0 : (0 : ℝ) ≤ 2 * (432 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2) := by positivity
  rcases j with _ | j'
  · have hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
      calc 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (2 * (R + 1)) := by nlinarith
        _ ≤ L * towerSize L N m := Nat.mul_le_mul_left L hRM'
    have hUm : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + 0))) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ε₀ / (L : ℝ) ^ (2 * 0) := fun p ↦
      (norm_plaquetteHolonomy_sub_one_le_of_site_mem hΩ (j := 0) (Nat.zero_le _) (Nat.zero_le _)
        hε₀ hU p (by rw [hroot]; exact Finset.mem_univ _)).trans
        (div_le_div_of_nonneg_left hα (by positivity) (pow_le_pow_right₀ hL1 (by omega)))
    obtain ⟨u₁, u, -, -, -, hb⟩ := exists_gaugeTransform_norm_finestAverage_sub_one_le hL
      (o := (Finset.univ : Finset ι).sort (· ≤ ·)) (Finset.sort_nodup _ _)
      (fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)) hN U hα hC hn
      (towerIndex L N (m + 0) m x) hRM'
      (fun i ↦ {l | torusDist (towerIndex L N i m l.site) (towerIndex L N (m + 0) m x) ≤ R})
      (fun l hl ↦ by
        have e := towerIndex_self (L := L) (N := N) l.site
        simp only [Set.mem_ofPred_eq] at hl
        rw [e] at hl
        exact hl)
      (fun i hi hi' ↦ absurd hi' (by omega)) (fun p _ ↦ hUm p)
      (fun i hi hi' ↦ absurd hi' (by omega))
    have hsum := sum_Icc_div_pow_add_mul_sq_le hL hα hb0 m (m + 0)
    refine ⟨u, forall_torusSupDist_le_of_forall_torusDist_towerIndex_le hD fun l hl ↦ ?_⟩
    have h := hb (m + 0) (by omega) le_rfl l hl
    rw [finestAverage_self_apply] at h
    exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hCL)).trans_eq
      (add_mul _ _ _).symm)
  · obtain ⟨u₁, u, -, -, -, hb⟩ := exists_gaugeTransform_cube_of_mem_domainRegularSet hL
      (o := (Finset.univ : Finset ι).sort (· ≤ ·)) (Finset.sort_nodup _ _)
      (fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)) hΩ (by omega) hε₀ hC hn U hU hx hR hϱ
      hRM'
    have hsum := sum_Icc_div_pow_add_mul_sq_le hL hα hb0 m (m + (j' + 1))
    refine ⟨u, forall_torusSupDist_le_of_forall_torusDist_towerIndex_le hD fun l hl ↦ ?_⟩
    have h := hb (m + (j' + 1)) (by omega) le_rfl l hl
    rw [finestAverage_self_apply] at h
    exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hCL)).trans_eq
      (add_mul _ _ _).symm)

omit [NeZero L] [NeZero N] in
/-- **The links meeting a box are near its points**: if `x` is within sup distance `r` of `c`,
every link meeting `c + [-r, r)^ι` has its site within `2 r + 1` of `x`. -/
theorem torusSupDist_site_le_of_meets_torusBox {T r : ℕ} [NeZero T] {c x : ι → ZMod T}
    (hxc : ZMod.torusSupDist x c ≤ r) {l : LatticeLink (ι → ZMod T) ι}
    (hl : l.Meets (Pi.single · 1)
      (↑(torusBox (c - fun _ ↦ (r : ZMod T)) (2 * r)) : Set (ι → ZMod T))) :
    ZMod.torusSupDist l.site x ≤ 2 * r + 1 := by
  have hcx := ZMod.torusSupDist_comm c x
  rcases hl with h0 | h0
  · have h1 : ZMod.torusSupDist l.site c ≤ r :=
      torusSupDist_le_of_mem_torusBox (Finset.mem_coe.1 h0)
    have t := ZMod.torusSupDist_triangle l.site c x
    omega
  · have h1 : ZMod.torusSupDist (l.site + Pi.single l.dir 1) c ≤ r :=
      torusSupDist_le_of_mem_torusBox (Finset.mem_coe.1 h0)
    have h2 : ZMod.torusSupDist (l.site + Pi.single l.dir 1) l.site ≤ 1 := by
      simpa using torusSupDist_add_single_natCast_le l.site l.dir 1
    have h3 := ZMod.torusSupDist_comm (l.site + Pi.single l.dir 1) l.site
    have t1 := ZMod.torusSupDist_triangle l.site (l.site + Pi.single l.dir 1) c
    have t2 := ZMod.torusSupDist_triangle l.site c x
    omega

/-- **The unit extension of the cube gauge** (CMP 102b §F, (145)–(151), torus-rooted): for `U` in
the space (6) at `ε₀`, `x ∈ Ω_j`, a box `□̃` whose meeting links lie within `D` of `x`, and nested
domains `Ω'` with `Ω'_1 ⊆ □_1`, `Ω'_i ⊆ Ω_i`, there are `u` and `U₁ = u · U` on the links meeting
`□̃`, `1` elsewhere, with every link within `h` of `1`, in the class of `Ω'` at every `ε ≥ ε₀` with
`8 |ι| h < ε`. -/
theorem exists_unitExtension_mem_domainRegularSet_of_cube [Nonempty ι] {n : Type*} [Fintype n]
    [DecidableEq n] (hL : 2 ≤ L) {K M j R D : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = univ) (hjK : j ≤ K) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1)
    (U : LevelField ι n L N K)
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains Ω K) K (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω j) (hR : 2 * Fintype.card ι + 3 ≤ R)
    (hϱR : (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) ≤ ϱ)
    (hRM : 2 * (R + 1) * L ^ j ≤ towerSize L N K)
    (hRD : Fintype.card ι * (D + L ^ j) ≤ R * L ^ j) {P A q : ℕ} (hA : 3 ≤ A)
    {c : ι → ZMod (towerSize L N K)}
    (hTq : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K)
    (hnear : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.Meets (Pi.single · 1)
      (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
        (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
      ZMod.torusSupDist l.site x ≤ D)
    {Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hnest : ∀ i, 1 ≤ i → i < K → Ω' (i + 1) ⊆ Ω' i)
    (h1 : ∀ z ∈ Ω' 1, z ∈ torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A q 1 : ZMod (towerSize L N K)))
        (2 * cubeTowerOuterRadius L P A q 1))
    (hΩ' : ∀ i, 0 < i → i ≤ K → Ω' i ⊆ Ω i) {h ε : ℝ}
    (hh : (R + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) *
            (2 * Fintype.card ι + 3)) ^ 2) * ((L : ℝ) ^ 2 * ε₀) ^ 2) ≤ h)
    (hε : ε₀ ≤ ε) (h8 : Fintype.card ι * (2 * (4 * h)) < ε) :
    ∃ (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
      (U₁ : LevelField ι n L N K),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
        U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, ¬ l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
        U₁ l = 1) ∧
      (∀ l, ‖((U₁ l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ h) ∧
      toUnitaryLevelField U₁ ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε)
        Ω' K Set.univ := by
  classical
  obtain ⟨u, hu⟩ := exists_gaugeTransform_norm_sub_one_le_of_torusSupDist_le hL hΩ hroot hjK hε₀
    hC hn U hU hx hR hϱR hRM hRD
  obtain ⟨U₁, hU₁m, hU₁o⟩ : ∃ U₁ : LevelField ι n L N K,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
        U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, ¬ l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
        U₁ l = 1) :=
    ⟨fun l ↦ if l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K)))
      then gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l else 1,
      fun _ hl ↦ ite_eq_left hl, fun _ hl ↦ ite_eq_right hl⟩
  have hα : (0 : ℝ) ≤ (L : ℝ) ^ 2 * ε₀ := mul_nonneg (by positivity) hε₀
  have hCL : (0 : ℝ) ≤ Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
      2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hb0 : (0 : ℝ) ≤ 2 * (432 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2) := by positivity
  have hh0 : 0 ≤ h := le_trans (mul_nonneg (add_nonneg (Nat.cast_nonneg R) hCL)
    (add_nonneg hα (mul_nonneg hb0 (sq_nonneg _)))) hh
  have hU₁h : ∀ l, ‖((U₁ l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ h := by
    intro l
    by_cases hl : l.Meets (Pi.single · 1)
        (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K)))
    · rw [hU₁m l hl]
      exact (hu l (hnear l hl)).trans hh
    · rw [hU₁o l hl, show ((1 : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = 1 from rfl,
        sub_self, norm_zero]
      exact hh0
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h4 : 4 * h < ε :=
    lt_of_le_of_lt (le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hd1)) h8
  have hgeo := meets_torusBox_zero_of_pos_layer (K := K) (c := c) hL hA hTq hnest h1
  have hU' : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains Ω K) K Set.univ := by
    rw [hroot, Finset.coe_univ] at hU
    exact hU
  refine ⟨u, U₁, hU₁m, hU₁o, hU₁h, ?_⟩
  refine mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets (Pi.single · 1) (by omega)
    (fun i hi hiK ↦ ?_) hgeo.1 hgeo.2 hε₀ hε h4 h8
    (fun z ↦ Matrix.specialUnitaryGroup.toUnitary (u z)) hU' (fun l hl ↦ ?_) (fun l ↦ hU₁h l)
  · have e : truncatedDomains Ω K i = Ω i := by simp [truncatedDomains, hiK]
    rw [e]
    exact hΩ' i hi hiK
  · change Matrix.specialUnitaryGroup.toUnitary (U₁ l) = _
    rw [hU₁m l hl]
    exact congrFun (toUnitaryLevelField_gaugeTransform u U) l

/-- **The local axial unit extension and its class at an enlarged cap** (CMP 102b §F,
(144)–(151), torus-rooted): for `U` in the space (6) at `ε₀` on a torus-rooted
domain sequence and an observation `x ∈ Ω_j \ Ω_{j+1}`, on the cube tower of `x` (top layer
`q ∈ {j, j+1}`, `C_n = Ω_n ∩ □_n`, its torus-rooted form `Ĉ`) there are a gauge `u` and `U₁` equal
to `u · U` on the links meeting `□̃` and to `1` elsewhere, with every link within `h` of `1`, in
the class of `Ĉ` at every cap `ε ≥ ε₀` with `8 |ι| h < ε`. -/
theorem _root_.LatticeGauge.IsDomainSequence.exists_localAxialUnitExtension_mem_domainRegularSet
    [Nonempty ι]
    {n : Type*} [Fintype n] [DecidableEq n] {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hroot : Ω 0 = univ) (hL : 2 ≤ L) {A P s j R : ℕ} (hP : s + 3 ≤ P) (hA : 3 ≤ A)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (hjK : j ≤ K)
    (hT : 2 * cubeTowerOuterRadius L P A (j + 1) 0 ≤ towerSize L N K)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∈ Ω j) (hx' : j + 1 ≤ K → x ∉ Ω (j + 1))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₀) < 1)
    (U : LevelField ι n L N K)
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains Ω K) K (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (hR : 2 * Fintype.card ι + 3 ≤ R)
    (hϱR : (L : ℝ) * (R + 3 * Fintype.card ι + 2 + (2 * Fintype.card ι + 3) * L) ≤ ϱ)
    (hRM : 2 * (R + 1) * L ^ j ≤ towerSize L N K)
    (hRD : Fintype.card ι * (2 * cubeTowerOuterRadius L P A (j + 1) 0 + 1 + L ^ j) ≤ R * L ^ j)
    {h ε : ℝ}
    (hh : (R + (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) *
            (2 * Fintype.card ι + 3)) ^ 2) * ((L : ℝ) ^ 2 * ε₀) ^ 2) ≤ h)
    (hε : ε₀ ≤ ε) (h8 : Fintype.card ι * (2 * (4 * h)) < ε) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N K)), (q = j ∨ q = j + 1) ∧ q ≤ K ∧
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q n)) ∧
      IsDomainSequence L N K 1 (min ϱ (A : ℝ)) (fun n ↦ if n = 0 then univ else Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N K)))
          (2 * cubeTowerOuterRadius L P A q n)) ∧
      ∃ (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (U₁ : LevelField ι n L N K),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.Meets (Pi.single · 1)
          (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
            (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
          U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) ∧
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, ¬ l.Meets (Pi.single · 1)
          (↑(torusBox (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N K)))
            (2 * cubeTowerOuterRadius L P A q 0)) : Set (ι → ZMod (towerSize L N K))) →
          U₁ l = 1) ∧
        (∀ l, ‖((U₁ l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ h) ∧
        toUnitaryLevelField U₁ ∈ domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε)
          (fun n ↦ if n = 0 then univ else Ω n ∩ torusBox
            (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N K)))
              (2 * cubeTowerOuterRadius L P A q n)) K Set.univ := by
  refine (hΩ.exists_localCubeTower hL hP hϱ hjK hT hx hx').elim fun q hq ↦ hq.elim fun c hc ↦ ?_
  have hrq : cubeTowerOuterRadius L P A q 0 ≤ cubeTowerOuterRadius L P A (j + 1) 0 := by
    rw [cubeTowerOuterRadius_zero, cubeTowerOuterRadius_zero]
    have hqj : q ≤ j + 1 := by rcases hc.1 with h | h <;> omega
    have hp : L ^ q ≤ L ^ (j + 1) := Nat.pow_le_pow_right (by omega) hqj
    have h1 := Nat.mul_le_mul_left P hp
    have h2 := Nat.mul_le_mul_left (2 * A) hp
    omega
  have hTq : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N K := by omega
  have hxc : ZMod.torusSupDist x c ≤ cubeTowerOuterRadius L P A q 0 :=
    (torusSupDist_le_of_mem_torusBox
      (hc.2.2.2.2.1 x (by rw [ZMod.torusSupDist_self]; omega)).1).trans
      (cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le q))
  exact ⟨q, c, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    exists_unitExtension_mem_domainRegularSet_of_cube hL hΩ hroot hjK hε₀ hC hn U hU hx hR hϱR
      hRM hRD hA hTq (fun l hl ↦ (torusSupDist_site_le_of_meets_torusBox hxc hl).trans (by omega))
      (fun i _ hi ↦ hc.2.2.2.1.antitone i hi)
      (fun z hz ↦ by
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_inter] at hz
        exact hz.2)
      (fun i hi _ ↦ by
        simp only [hi.ne', ↓reduceIte]
        exact Finset.inter_subset_left) hh hε h8⟩

/-- **Joint witness of `IsDomainSequence.exists_localAxialUnitExtension_mem_domainRegularSet`**:
all its premises hold together on the whole-torus tower (every domain the torus) at `L = 2`,
`N = 100 (|ι| + 1)`, `ϱ = 200 (|ι| + 1)`, `P = 5`, `A = 3`, `s = 2`, `j = K`, `R = 46 |ι| + 3`, the
flat field, a small `ε₀ > 0`, `h` the gauge bound and a cap `ε` above `8 |ι| h`.
Exercises: (i) PREMISE SATISFIABILITY only. -/
theorem exists_localAxialUnitExtension_univ [Nonempty ι] {n : Type*} [Fintype n] [DecidableEq n]
    (K : ℕ) (x : ι → ZMod (towerSize 2 (100 * (Fintype.card ι + 1)) K)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (h : ℝ) (q : ℕ), q ≤ K ∧
      ∃ U₁ : LevelField ι n 2 (100 * (Fintype.card ι + 1)) K,
        ∀ l, ‖((U₁ l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ h := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((2 : ℕ) : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) ≤ 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((2 : ℕ) : ℝ) ^ 2 := by positivity
  obtain ⟨a, ha', hadef⟩ : ∃ a, 0 ≤ a ∧ a = 432 * (Real.pi * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 := ⟨_, ha, rfl⟩
  obtain ⟨b, hb', hbdef⟩ : ∃ b, 0 ≤ b ∧ b = 4 * (Fintype.card n : ℝ) *
      ((Fintype.card ι : ℝ) + 1) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 := ⟨_, hb, rfl⟩
  have hpos : (0 : ℝ) < 3 * (a + b + 1) := by linarith
  have hε₀ : (0 : ℝ) < 1 / (3 * (a + b + 1)) := one_div_pos.2 hpos
  have hC : a * (1 / (3 * (a + b + 1))) ≤ 1 / 3 := by
    rw [mul_one_div, div_le_iff₀ hpos]
    linarith
  have hn : b * (1 / (3 * (a + b + 1))) < 1 := by
    rw [mul_one_div, div_lt_iff₀ hpos]
    linarith
  have hΩ : IsDomainSequence 2 (100 * (Fintype.card ι + 1)) K 1
      (200 * ((Fintype.card ι : ℝ) + 1))
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize 2 (100 * (Fintype.card ι + 1)) K)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hU : toUnitaryLevelField (1 : LevelField ι n 2 (100 * (Fintype.card ι + 1)) K) ∈
      domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        2 (fun _ ↦ 1 / (3 * (a + b + 1))) (fun _ ↦ 1 / (3 * (a + b + 1)))
        (truncatedDomains (fun _ ↦ univ) K) K
        ((univ : Finset (ι → ZMod (towerSize 2 (100 * (Fintype.card ι + 1)) K))) :
          Set (ι → ZMod (towerSize 2 (100 * (Fintype.card ι + 1)) K))) := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (by norm_num) _ _ _
      (fun _ _ ↦ hε₀) (fun _ _ ↦ hε₀)
  have hT : 2 * cubeTowerOuterRadius 2 5 3 (K + 1) 0 ≤
      towerSize 2 (100 * (Fintype.card ι + 1)) K := by
    have h1 := Nat.mul_le_mul_left (2 ^ K) (show 44 ≤ 100 * (Fintype.card ι + 1) by omega)
    rw [cubeTowerOuterRadius_zero, towerSize_eq, pow_succ]
    linarith
  have hRM : 2 * (46 * Fintype.card ι + 3 + 1) * 2 ^ K ≤
      towerSize 2 (100 * (Fintype.card ι + 1)) K := by
    rw [towerSize_eq]
    calc 2 * (46 * Fintype.card ι + 3 + 1) * 2 ^ K ≤ 100 * (Fintype.card ι + 1) * 2 ^ K :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ K * (100 * (Fintype.card ι + 1)) := mul_comm _ _
  have hRD : Fintype.card ι * (2 * cubeTowerOuterRadius 2 5 3 (K + 1) 0 + 1 + 2 ^ K) ≤
      (46 * Fintype.card ι + 3) * 2 ^ K := by
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [cubeTowerOuterRadius_zero, pow_succ]
    calc Fintype.card ι * (2 * (5 * (2 ^ K * 2) + 2 * 3 * (2 ^ K * 2)) + 1 + 2 ^ K) =
          Fintype.card ι * (45 * 2 ^ K + 1) := by ring
      _ ≤ Fintype.card ι * (46 * 2 ^ K) := Nat.mul_le_mul_left _ (by omega)
      _ = 46 * Fintype.card ι * 2 ^ K := by ring
      _ ≤ (46 * Fintype.card ι + 3) * 2 ^ K := Nat.mul_le_mul_right _ (by omega)
  refine ⟨1 / (3 * (a + b + 1)), hε₀, ?_⟩
  obtain ⟨hv, hhv⟩ : ∃ hv : ℝ,
      (((46 * Fintype.card ι + 3 : ℕ) : ℝ) +
        (Real.pi * (((2 * (Fintype.card ι + 1) * 2 : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * 2 + 2 + 1 : ℕ) : ℝ) ^ 2))) *
        (((2 : ℕ) : ℝ) ^ 2 * (1 / (3 * (a + b + 1))) + 2 * (432 * (Real.pi *
          (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
            (((2 : ℕ) : ℝ) ^ 2 * (1 / (3 * (a + b + 1)))) ^ 2) = hv := ⟨_, rfl⟩
  have hab := abs_nonneg ((Fintype.card ι : ℝ) * (2 * (4 * hv)))
  have hle := le_abs_self ((Fintype.card ι : ℝ) * (2 * (4 * hv)))
  have key := IsDomainSequence.exists_localAxialUnitExtension_mem_domainRegularSet (n := n)
    hΩ rfl le_rfl (A := 3) (P := 5) (s := 2) (j := K) (R := 46 * Fintype.card ι + 3)
    (h := hv) (ε := 1 / (3 * (a + b + 1)) + |(Fintype.card ι : ℝ) * (2 * (4 * hv))| + 1)
    (by norm_num) le_rfl (by push_cast; linarith) le_rfl hT (mem_univ x)
    (fun h ↦ absurd h (by omega)) hε₀.le
    ((le_of_eq (by rw [hadef]; ring)).trans hC) (lt_of_eq_of_lt (by rw [hbdef]; ring) hn) 1 hU
    (by omega) (by push_cast; linarith) hRM hRD hhv.le (by linarith) (by linarith)
  obtain ⟨q, c, -, hqK, -, -, u, U₁, -, -, hU₁, -⟩ := key
  exact ⟨_, q, hqK, U₁, hU₁⟩

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.forall_torusSupDist_le_of_forall_torusDist_towerIndex_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.forall_torusSupDist_le_of_forall_torusDist_towerIndex_le

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_norm_sub_one_le_of_torusSupDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeTransform_norm_sub_one_le_of_torusSupDist_le

/-- info:
'LatticeGauge.LargeField.exists_unitExtension_mem_domainRegularSet_of_cube'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_unitExtension_mem_domainRegularSet_of_cube

/-- info:
'LatticeGauge.IsDomainSequence.exists_localAxialUnitExtension_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.exists_localAxialUnitExtension_mem_domainRegularSet

/-- info:
'LatticeGauge.LargeField.exists_localAxialUnitExtension_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_localAxialUnitExtension_univ
