/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomainNear
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# Curved witnesses for the plain complex domain on a link

* `eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_curved_witness`: an `SU(2)`
  field curved inside the rectangle of the two blocks of a link and at distance `2` from `1` at a
  plaquette outside it meets the premise of
  `eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint

/-- **A field curved on the rectangle of a link and large outside it** (`SU(2)`, `d = 4`, `N ≥ 4`,
every level `i < K` and link `c`; `a` the fine corner of the block of `c.site`, `s = L^{K-i}`):
`diag(e^{iθ}, e^{-iθ})`, `θ = εᵥ L^{-2(K-i)}`, on the link `⟨a, 0⟩`, `-1` on the link
`⟨a + 2 s e₀, 0⟩` outside the rectangle, `1` elsewhere. Its internal plaquettes are within
`εᵥ L^{-2(K-i)}` of `1`, the internal plaquette `⟨a, 0, 1⟩` is not `1`, a plaquette is at
distance `2` from `1`, and the plain complex domain holds on `c`.

Exercises: (ii) the global route (`eventuallyChosenAt_complexLevelAverageDefined_of_base`, a
plaquette bound `εᵥ L^{-2(K-i₀)}` on the whole torus) fails at the plaquette at distance `2`, for
every `i₀` (compiled conjunct); the flat route (`complexLevelAverage_congr` and the domain at a
field gauge equivalent to `1` on the determining links of `c`) fails at the curved plaquette
`⟨a, 0, 1⟩`, an internal plaquette of the premise (index `0`, `0 < s - 1`, compiled; its links lie
in the block of `c.site`, not compiled); the vacuous case `i = K` (no internal plaquette) is
excluded. (iii) the curvature conjunct is stated. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_curved_witness :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N → ∀ (i : ℕ) (hi : i < K)
        (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4)),
        ∃ U : LevelField (Fin 4) (Fin 2) L N K,
          (∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
            (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            ‖((plaquetteHolonomy (Pi.single · 1) U
              ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
                Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * (K - i))) ∧
          0 < L ^ (K - i) - 1 ∧
          plaquetteHolonomy (Pi.single · 1) U ⟨towerCorner L N K i c.site +
            fun _ ↦ ((0 : ℕ) : ZMod (towerSize L N K)), 0, 1, by decide⟩ ≠ 1 ∧
          (∃ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = 2 ∧
            ∀ i₀ : ℕ, εᵥ / (L : ℝ) ^ (2 * (K - i₀)) <
              ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
                Matrix (Fin 2) (Fin 2) ℂ) - 1‖) ∧
          complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N i (K - i)
            (cast (levelFieldUnits_cast_eq L N hi.le)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)) c := by
  have Hsmall : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ ∧ εᵥ < 1 :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ ∧ εᵥ < 1)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Ioo_mem_nhdsGT one_pos
  refine ((eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette 2).and Hsmall).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN i hi c
  have hL0 : 0 < L := NeZero.pos L
  have hs2 : 2 ≤ L ^ (K - i) :=
    calc 2 ≤ L := hL
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (K - i) := pow_le_pow_right₀ (by omega) (by omega)
  have hn : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
  have hNi : 4 ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact le_trans hN (Nat.le_mul_of_pos_left N (pow_pos hL0 i))
  have h2s : 2 * L ^ (K - i) + 1 < towerSize L N K := by
    rw [hn]
    nlinarith
  have h2n : 2 ≤ towerSize L N K := by omega
  have hθ0 : 0 < εᵥ / (L : ℝ) ^ (2 * (K - i)) := div_pos h.2.1 (by positivity)
  have hθ1 : εᵥ / (L : ℝ) ^ (2 * (K - i)) < Real.pi :=
    (div_le_self h.2.1.le (one_le_pow₀ (by exact_mod_cast hL0))).trans_lt
      (h.2.2.trans (by linarith [Real.pi_gt_three]))
  obtain ⟨a, ha⟩ : ∃ a, a = towerCorner L N K i c.site := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ZMod (towerSize L N K),
      w = Pi.single 0 ((2 * L ^ (K - i) : ℕ) : ZMod (towerSize L N K)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      g = expI (diagonalSub 0 1 (εᵥ / (L : ℝ) ^ (2 * (K - i)))) := ⟨_, rfl⟩
  have hm1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    simp [Matrix.det_neg]
  obtain ⟨m1, hm1d⟩ : ∃ m1 : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (m1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := ⟨⟨-1, hm1⟩, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      b₁ = ⟨a, 0⟩ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : LevelField (Fin 4) (Fin 2) L N K, ∀ l, U l =
      if l = ⟨a + w, 0⟩ then m1 else (Pi.mulSingle b₁ g : LevelField (Fin 4) (Fin 2) L N K) l :=
    ⟨fun l ↦ if l = ⟨a + w, 0⟩ then m1 else
      (Pi.mulSingle b₁ g : LevelField (Fin 4) (Fin 2) L N K) l, fun _ ↦ rfl⟩
  -- the sites of the rectangle are not the site of the far link
  have hfar : ∀ t : ℕ, t < 2 * L ^ (K - i) → ∀ y : Fin 4 → ZMod (towerSize L N K),
      y 0 = (t : ZMod (towerSize L N K)) → a + y ≠ a + w := by
    intro t ht y hy he
    have h0 := congrFun (add_left_cancel he) 0
    rw [hy, hw, Pi.single_eq_same, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show t < towerSize L N K by omega),
      Nat.mod_eq_of_lt (show 2 * L ^ (K - i) < towerSize L N K by omega)] at h0
    omega
  have hstep : ∀ (j : Fin 4 → ℕ) (μ : Fin 4), j 0 < 2 * L ^ (K - i) →
      (μ = 0 → j 0 + 1 < 2 * L ^ (K - i)) →
      a + (fun κ ↦ (j κ : ZMod (towerSize L N K))) + Pi.single μ 1 ≠ a + w := by
    intro j μ hj hj' he
    rw [add_assoc] at he
    refine hfar (j 0 + if (0 : Fin 4) = μ then 1 else 0) ?_ _ ?_ he
    · split_ifs with h0
      · exact hj' h0.symm
      · omega
    · rw [Pi.add_apply, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
  have hq0 : ∀ j : ℕ, j ≤ (if (0 : Fin 4) = c.dir then 2 * L ^ (K - i) - 1 else
      L ^ (K - i) - 1) → j < 2 * L ^ (K - i) := fun j hj ↦ by split_ifs at hj <;> omega
  -- the internal plaquettes do not see the far link
  have hne : ∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ∀ l ∈ (⟨a + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
        LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4)).links (Pi.single · 1),
        l ≠ ⟨a + w, 0⟩ := by
    intro j μ ν h hj hμ hν l hl he
    have hs := congrArg LatticeLink.site he
    have h0 := hq0 (j 0) (hj 0)
    rw [LatticePlaquette.mem_links] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact hfar (j 0) h0 (fun κ ↦ (j κ : ZMod (towerSize L N K))) rfl hs
    · exact hstep j μ h0 (fun h' ↦ by subst h'; exact hq0 _ hμ) hs
    · exact hstep j ν h0 (fun h' ↦ by subst h'; exact hq0 _ hν) hs
    · exact hfar (j 0) h0 (fun κ ↦ (j κ : ZMod (towerSize L N K))) rfl hs
  have hcongr : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      (∀ l ∈ p.links (Pi.single · 1), l ≠ ⟨a + w, 0⟩) →
      plaquetteHolonomy (Pi.single · 1) U p =
        plaquetteHolonomy (Pi.single · 1) (Pi.mulSingle b₁ g) p := by
    intro p hp
    have e : ∀ l ∈ p.links (Pi.single · 1),
        U l = (Pi.mulSingle b₁ g : LevelField (Fin 4) (Fin 2) L N K) l :=
      fun l hl ↦ (hU l).trans (ite_eq_right (hp l hl))
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [e _ (by simp [LatticePlaquette.mem_links]), e _ (by simp [LatticePlaquette.mem_links]),
      e _ (by simp [LatticePlaquette.mem_links]), e _ (by simp [LatticePlaquette.mem_links])]
  have hinv (P : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
        ‖(P : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hgθ : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ εᵥ / (L : ℝ) ^ (2 * (K - i)) := by
    rw [hg]
    exact (norm_expI_diagonalSub_sub_one_le 0 1 _).trans (abs_of_pos hθ0).le
  have hone : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) (Pi.mulSingle b₁ g) p :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εᵥ / (L : ℝ) ^ (2 * (K - i)) := by
    intro p
    rcases plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (Pi.single · 1)
      (pi_single_ne_zero h2n) b₁ g p with e | e | e
    · rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact hθ0.le
    · rw [e]
      exact hgθ
    · rw [e, hinv]
      exact hgθ
  have hrect : ∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U
        ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εᵥ / (L : ℝ) ^ (2 * (K - i)) := by
    intro j μ ν h hj hμ hν
    rw [← ha, hcongr _ (hne j μ ν h hj hμ hν)]
    exact hone _
  -- the curved internal plaquette
  have hP1 : plaquetteHolonomy (Pi.single · 1) U ⟨towerCorner L N K i c.site +
      fun _ ↦ ((0 : ℕ) : ZMod (towerSize L N K)), 0, 1, by decide⟩ = g := by
    have hq : ∀ μ : Fin 4, (fun _ ↦ 0 : Fin 4 → ℕ) μ <
        (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) := fun μ ↦ by
      dsimp only
      split_ifs <;> omega
    have key := hcongr _ (hne (fun _ ↦ 0) 0 1 (by decide) (fun κ ↦ (hq κ).le) (hq 0) (hq 1))
    rw [← ha]
    refine key.trans ?_
    have e0 : (⟨a + fun κ ↦ (((fun _ ↦ 0 : Fin 4 → ℕ) κ : ℕ) : ZMod (towerSize L N K)), 0, 1,
        by decide⟩ : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) =
        ⟨a, 0, 1, by decide⟩ := by
      congr 1
      funext κ
      simp
    rw [e0]
    subst hb₁
    exact plaquetteHolonomy_mulSingle_base (Pi.single · 1) (show (0 : Fin 4) < 1 by decide)
      (pi_single_ne_zero h2n 1) a g
  -- the plaquette at the far link
  have hl1 : ∀ x : Fin 4 → ZMod (towerSize L N K),
      (⟨x, 1⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) ≠ ⟨a + w, 0⟩ ∧
        (⟨x, 1⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) ≠ b₁ :=
    fun x ↦ ⟨fun he ↦ (by decide : (1 : Fin 4) ≠ 0) (congrArg LatticeLink.dir he),
      fun he ↦ (by decide : (1 : Fin 4) ≠ 0) (congrArg LatticeLink.dir (he.trans hb₁))⟩
  have e2 : U ⟨a + w + Pi.single 0 1, 1⟩ = 1 := by
    rw [hU, ite_eq_right (hl1 _).1]
    exact Pi.mulSingle_eq_of_ne (hl1 _).2 _
  have e4 : U ⟨a + w, 1⟩ = 1 := by
    rw [hU, ite_eq_right (hl1 _).1]
    exact Pi.mulSingle_eq_of_ne (hl1 _).2 _
  have e3 : U ⟨a + w + Pi.single 1 1, 0⟩ = 1 := by
    have h1 : (⟨a + w + Pi.single 1 1, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4))
        ≠ ⟨a + w, 0⟩ := fun he ↦
      pi_single_ne_zero h2n 1 (add_eq_left.1 (congrArg LatticeLink.site he))
    have h2 : (⟨a + w + Pi.single 1 1, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4))
        ≠ b₁ := fun he ↦ by
      have h3 : (a + w + Pi.single 1 1 : Fin 4 → ZMod (towerSize L N K)) 1 = a 1 :=
        congrFun (congrArg LatticeLink.site (he.trans hb₁)) 1
      rw [Pi.add_apply, Pi.add_apply, hw, Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 0 by decide),
        add_zero, Pi.single_eq_same, add_eq_left] at h3
      exact zmod_one_ne_zero h2n h3
    rw [hU, ite_eq_right h1]
    exact Pi.mulSingle_eq_of_ne h2 _
  have hP2 : plaquetteHolonomy (Pi.single · 1) U ⟨a + w, 0, 1, by decide⟩ = m1 := by
    have e1 : U ⟨a + w, 0⟩ = m1 := (hU _).trans (ite_eq_left rfl)
    change U ⟨a + w, 0⟩ * U ⟨a + w + Pi.single 0 1, 1⟩ * (U ⟨a + w + Pi.single 1 1, 0⟩)⁻¹ *
      (U ⟨a + w, 1⟩)⁻¹ = _
    rw [e1, e2, e3, e4]
    simp
  have hnorm : ‖(m1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = 2 := by
    rw [hm1d]
    calc ‖(-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) + 1‖ := by
          rw [norm_sub_rev, sub_neg_eq_add]
      _ = ‖(2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ := by rw [two_smul]
      _ = 2 := by rw [norm_smul, norm_one, mul_one]; norm_num
  refine ⟨U, hrect, by omega, ?_, ⟨⟨a + w, 0, 1, by decide⟩, ?_, fun i₀ ↦ ?_⟩,
    @h.1 hinst hL N K _ hN U i hi.le c hrect⟩
  · rw [hP1, hg]
    exact expI_diagonalSub_ne_one (by decide) (by rwa [abs_of_pos hθ0])
      (by rwa [abs_of_pos hθ0])
  · rw [hP2, hnorm]
  · rw [hP2, hnorm]
    exact (div_le_self h.2.1.le (one_le_pow₀ (by exact_mod_cast hL0))).trans_lt
      (h.2.2.trans one_lt_two)

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_curved_witness
