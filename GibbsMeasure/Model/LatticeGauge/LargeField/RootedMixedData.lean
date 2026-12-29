/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerGaugeConstraint
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefined
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality

/-!
# Freezing the exterior of a domain sequence

Replacing the first domain by the torus adds precisely the finest bonds disjoint from
that domain. Restriction of the resulting fibre is independent of the exterior values.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]
  {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- Changing the outer domain leaves every strictly coarser row unchanged. -/
theorem retainedBonds_ite_zero_univ_of_lt (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} (hi : i.val < K) :
    retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) i = retainedBonds L N K Ω i := by
  ext b
  rw [mem_retainedBonds, mem_retainedBonds, levelSites_ite_zero_univ_of_lt hΩ hi,
    levelInnerSites_ite_zero_univ hΩ]

omit [NeZero L] [NeZero N] in
/-- Every site outside the outer domain has layer zero, also for a tower of depth zero. -/
theorem IsDomainSequence.layer_eq_zero_of_notMem_zero (hΩ : IsDomainSequence L N K M ϱ Ω)
    {x : ι → ZMod (towerSize L N K)} (hx : x ∉ Ω 0) : Multiscale.layer K Ω x = 0 := by
  by_contra hn
  have hm := Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj)
    (Nat.pos_of_ne_zero hn) (le_refl (Multiscale.layer K Ω x))
  exact hx (hΩ.antitone_le (Nat.zero_le _) (Multiscale.layer_le K Ω x) hm)

/-- On the finest grid meeting the domain is necessary and sufficient on layer zero. -/
theorem mem_retainedBonds_last_of_layer_zero (hΩ : IsDomainSequence L N K M ϱ Ω)
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (hs : Multiscale.layer K Ω b.site = 0)
    (ht : Multiscale.layer K Ω (b.target (Pi.single · 1)) = 0) :
    b ∈ retainedBonds L N K Ω (Fin.last K) := by
  have h (x : ι → ZMod (towerSize L N K)) (hx : Multiscale.layer K Ω x = 0) :
      (x ∈ Ω 0 → x ∈ levelSites L N K Ω K) ∧ x ∉ levelInnerSites L N K Ω K := by
    have h₁ := mem_levelSites_towerIndex_iff hΩ le_rfl x
    have h₂ := mem_levelInnerSites_towerIndex_iff hΩ le_rfl x
    rw [towerIndex_self, Nat.sub_self, hx] at h₁ h₂
    exact ⟨fun hm ↦ h₁.mpr ⟨hm, rfl⟩, fun hm ↦ lt_irrefl _ (h₂.mp hm).2⟩
  exact mem_retainedBonds.mpr ⟨hb.imp (h _ hs).1 (h _ ht).1, (h _ hs).2, (h _ ht).2⟩

/-- At the finest level rooting at the torus adds all and only exterior bonds. -/
theorem mem_retainedBonds_last_ite_zero_univ_or (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    b ∈ retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) (Fin.last K) ↔
      b ∈ retainedBonds L N K Ω (Fin.last K) ∨
        ¬ b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  constructor
  · intro hb
    by_cases h : b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
    · left
      rcases K with _ | k
      · exact mem_retainedBonds_last_of_layer_zero hΩ h
          (Nat.eq_zero_of_le_zero (Multiscale.layer_le 0 Ω _))
          (Nat.eq_zero_of_le_zero (Multiscale.layer_le 0 Ω _))
      · exact (mem_retainedBonds_last_iff hΩ (by omega) b).mpr
          ⟨h, (mem_retainedBonds_last_ite_zero_univ_iff hΩ (by omega) b).mp hb⟩
    · exact Or.inr h
  · rintro (hb | hb)
    · exact retainedBonds_subset_ite_zero_univ hΩ _ hb
    · apply mem_retainedBonds_last_of_layer_zero hΩ.ite_zero_univ
      · exact Or.inl (by simp)
      · rw [Multiscale.layer_ite_zero_univ]
        exact hΩ.layer_eq_zero_of_notMem_zero fun h ↦ hb (Or.inl h)
      · rw [Multiscale.layer_ite_zero_univ]
        exact hΩ.layer_eq_zero_of_notMem_zero fun h ↦ hb (Or.inr h)

namespace LargeField

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
  {U V : LevelField ι n L N K} {Φ : MixedField ι n L N K Ω}
  {Ψ : MixedField ι n L N K (fun j ↦ if j = 0 then univ else Ω j)}

/-- Extending the outer domain imposes precisely the new exterior link values.
No locality or regularity of the averaging maps is needed for this identity. -/
theorem mixedData_ite_zero_univ_eq_iff (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hΨ : ∀ i (b : ↥(retainedBonds L N K Ω i)),
      Ψ i ⟨b.1, retainedBonds_subset_ite_zero_univ hΩ i b.2⟩ = Φ i b) :
    (fun i b ↦ mixedData (fun j ↦ if j = 0 then univ else Ω j) U i b A) = Ψ ↔
      (fun i b ↦ mixedData Ω U i b A) = Φ ∧
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (hl : ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))),
          U l = Ψ (Fin.last K) ⟨l, (mem_retainedBonds_last_ite_zero_univ_or hΩ l).2 (.inr hl)⟩ := by
  constructor
  · intro h
    constructor
    · funext i b
      rw [← hΨ i b]
      exact congrFun (congrFun h i) ⟨b.1, retainedBonds_subset_ite_zero_univ hΩ i b.2⟩
    · intro l hl
      rw [← h]
      exact (finestAverage_self_apply_of_map U l A).symm
  · rintro ⟨h, he⟩
    funext i b
    by_cases hb : b.1 ∈ retainedBonds L N K Ω i
    · exact (congrFun (congrFun h i) ⟨b.1, hb⟩).trans (hΨ i ⟨b.1, hb⟩).symm
    have hi : i = Fin.last K := by
      apply Fin.ext
      rw [Fin.val_last]
      by_contra hn
      have hs : retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) i ⊆
          retainedBonds L N K Ω i :=
        (retainedBonds_ite_zero_univ_of_lt hΩ (i := i) (by omega)).le
      exact hb (hs b.2)
    subst i
    exact (finestAverage_self_apply_of_map U b.1 A).trans
      (he b.1 (((mem_retainedBonds_last_ite_zero_univ_or hΩ b.1).1 b.2).resolve_left hb))

/-- The extension by the identity cuts out exactly the fibre with unit exterior. -/
theorem mixedData_ite_zero_univ_eq_extendRetained_iff (hΩ : IsDomainSequence L N K M ϱ Ω) :
    (fun i b ↦ mixedData (fun j ↦ if j = 0 then univ else Ω j) U i b A) =
        (fun i b ↦ extendRetained Ω Φ i b.1) ↔
      (fun i b ↦ mixedData Ω U i b A) = Φ ∧
        ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = 1 := by
  rw [mixedData_ite_zero_univ_eq_iff (Φ := Φ) hΩ (by
    intro i b
    simp [extendRetained, b.2])]
  refine and_congr_right fun _ ↦ forall_congr' fun l ↦ forall_congr' fun hl ↦ ?_
  have hn : l ∉ retainedBonds L N K Ω (Fin.last K) :=
    fun h ↦ hl (meets_of_mem_retainedBonds_last h)
  simp [extendRetained, hn]

end LargeField

section Corners

variable {X : Type*} [AddCommGroup X] [DecidableEq X] {e : ι → X}

omit [Fintype ι] in
/-- In a connected graph with steps of length at most one, the four corners of
a plaquette have diameter at most two, including when some corners coincide. -/
theorem LatticePlaquette.dist_le_two_of_mem_corners {G : SimpleGraph X} (hG : G.Connected)
    (he : ∀ x μ, G.dist x (x + e μ) ≤ 1) {p : LatticePlaquette X ι} {x y : X}
    (hx : x ∈ p.corners e) (hy : y ∈ p.corners e) : G.dist x y ≤ 2 := by
  have ha := he p.site p.dir1
  have hb := he p.site p.dir2
  have hc := he (p.site + e p.dir1) p.dir2
  have hd := he (p.site + e p.dir2) p.dir1
  rw [add_right_comm p.site (e p.dir2)] at hd
  have h₁ := (hG.dist_triangle (v := p.site + e p.dir1)).trans (Nat.add_le_add ha hc)
  have ha' := ha
  rw [SimpleGraph.dist_comm] at ha'
  have h₂ := (hG.dist_triangle (v := p.site)).trans
    (Nat.add_le_add ha' hb)
  simp only [corners_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | rw [SimpleGraph.dist_self]; decide
    | omega
    | rw [SimpleGraph.dist_comm]; omega

end Corners

local notation "𝕋" => SimpleGraph.addCayley
  (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))

/-- All four corners of a plaquette reaching outside the domain belong to layer zero. -/
theorem IsDomainSequence.layer_eq_zero_of_not_subset (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 ≤ ϱ) {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {y : ι → ZMod (towerSize L N K)} (hy : y ∈ p.corners (Pi.single · 1)) :
    Multiscale.layer K Ω y = 0 := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hp
  apply hΩ.layer_eq_zero_of_dist_le hx'
  refine le_trans ?_ hϱ
  exact_mod_cast LatticePlaquette.dist_le_two_of_mem_corners
    (G := 𝕋) Multiscale.torus_connected Multiscale.dist_add_single_le_one hx hy

namespace LargeField

variable {n : Type*} [Fintype n] [DecidableEq n]
  {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
  {U V : LevelField ι n L N K} {Φ : MixedField ι n L N K Ω}

/-- On a fibre with a fixed exterior the full Wilson action differs from the
domain action by a constant. Even the plaquettes crossing the boundary are
frozen, since the separation puts all their links among the finest data. -/
theorem levelWilsonAction_sub_domainWilsonAction_congr_of_mixedData_eq
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 ≤ ϱ)
    (h : (fun i b ↦ mixedData (fun j ↦ if j = 0 then univ else Ω j) U i b A) =
      fun i b ↦ mixedData (fun j ↦ if j = 0 then univ else Ω j) V i b A) :
    levelWilsonAction U - domainWilsonAction (Ω 0) U =
      levelWilsonAction V - domainWilsonAction (Ω 0) V := by
  classical
  simp only [levelWilsonAction, EffectiveActionData.plaquetteAction, domainWilsonAction,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · simp only [sub_self]
  · have he : ∀ l ∈ p.links (Pi.single · 1),
        toUnitaryLevelField U l = toUnitaryLevelField V l := by
      intro l hl
      have hb : l ∈ retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) (Fin.last K) := by
        apply mem_retainedBonds_last_of_layer_zero hΩ.ite_zero_univ
        · exact Or.inl (by simp)
        · rw [Multiscale.layer_ite_zero_univ]
          exact hΩ.layer_eq_zero_of_not_subset hϱ hp ⟨l, hl, .inl rfl⟩
        · rw [Multiscale.layer_ite_zero_univ]
          exact hΩ.layer_eq_zero_of_not_subset hϱ hp ⟨l, hl, .inr rfl⟩
      apply congrArg Matrix.specialUnitaryGroup.toUnitary
      exact (finestAverage_self_apply_of_map U l A).symm.trans
        ((congrFun (congrFun h (Fin.last K)) ⟨l, hb⟩).trans
          (finestAverage_self_apply_of_map V l A))
    rw [plaquetteHolonomy_congr_of_links he]

/-- Extending by the identity is transitive for nested sets of retained bonds. -/
theorem extendRetained_eq_of_subset {Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {i : Fin (K + 1)} (hi : retainedBonds L N K Ω i ⊆ retainedBonds L N K Ω' i) :
    extendRetained Ω' (fun j b ↦ extendRetained Ω Φ j b.1) i = extendRetained Ω Φ i := by
  funext b
  by_cases hb : b ∈ retainedBonds L N K Ω i
  · simp [extendRetained, hb, hi hb]
  · simp [extendRetained, hb]

/-- At the finest level no one-step maps enter the mixed link. -/
theorem mixedLinkOf_last (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (Φ : MixedField ι n L N K Ω)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    mixedLinkOf Ω Φ A (Fin.last K) = extendRetained Ω Φ (Fin.last K) := by
  funext b
  unfold mixedLinkOf extendRetained
  split_ifs with h₁ h₂
  · rfl
  · simp at h₂
  · rfl

/-- All mixed links are unchanged by extension by the identity, even when the
coarsest and finest levels coincide. The next finer row is read after extension. -/
theorem mixedLinkOf_ite_zero_univ (hΩ : IsDomainSequence L N K M ϱ Ω) (i : Fin (K + 1)) :
    mixedLinkOf (fun j ↦ if j = 0 then univ else Ω j)
        (fun j b ↦ extendRetained Ω Φ j b.1) A i = mixedLinkOf Ω Φ A i := by
  by_cases hi : i.val < K
  · funext b
    have hr := retainedBonds_ite_zero_univ_of_lt hΩ hi
    have he := extendRetained_eq_of_subset (Φ := Φ)
      (retainedBonds_subset_ite_zero_univ hΩ ⟨i + 1, by omega⟩)
    unfold mixedLinkOf
    by_cases hb : b ∈ retainedBonds L N K Ω i
    · have hb' : b ∈ retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) i := by
        rwa [hr]
      simp only [hb', hb, ↓reduceDIte]
      simp [extendRetained, hb]
    · have hb' : b ∉ retainedBonds L N K (fun j ↦ if j = 0 then univ else Ω j) i := by
        rwa [hr]
      simp only [hb', hb, show i.val + 1 ≤ K from hi, ↓reduceDIte, he]
  · have hlast : i = Fin.last K := Fin.ext (by rw [Fin.val_last]; omega)
    subst i
    rw [mixedLinkOf_last, mixedLinkOf_last]
    exact extendRetained_eq_of_subset (retainedBonds_subset_ite_zero_univ hΩ _)

/-- Only the finest level can gain mixed plaquettes. -/
theorem isMixedPlaquette_of_ite_zero_univ_or {i : Fin (K + 1)}
    {p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι}
    (hp : IsMixedPlaquette (fun j ↦ if j = 0 then univ else Ω j) i p) :
    IsMixedPlaquette Ω i p ∨ i = Fin.last K := by
  by_cases hi : i.val < K
  · left
    simpa only [IsMixedPlaquette, Nat.ne_of_gt (Nat.sub_pos_of_lt hi), Nat.add_one_ne_zero,
      ↓reduceIte] using hp
  · exact Or.inr (Fin.ext (by rw [Fin.val_last]; omega))

/-- The two tests at the finest level, including the zero-depth case, can be
read directly on corners without projecting between tori. -/
theorem isMixedPlaquette_last_iff {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι} :
    IsMixedPlaquette Ω (Fin.last K) p ↔
      p.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) ∧
        (K = 0 ∨ ¬ p.Meets (Pi.single · 1) (Ω 1 : Set (ι → ZMod (towerSize L N K)))) := by
  have he : towerIndex (ι := ι) L N K K = id := funext towerIndex_self
  simp only [IsMixedPlaquette, Fin.val_last, Nat.sub_self, Nat.zero_add, he, Finset.image_id,
    LatticePlaquette.Meets, Finset.mem_coe, not_or]

/-- Unit exterior data preserve the curvature bound at every scale. Every added
plaquette is entirely exterior and has holonomy one. -/
theorem MixedCurvatureSmallOf.ite_zero_univ (hΩ : IsDomainSequence L N K M ϱ Ω)
    {ε : ℝ} (hε : 0 < ε) (hΦ : MixedCurvatureSmallOf Ω ε Φ A) :
    MixedCurvatureSmallOf (fun j ↦ if j = 0 then univ else Ω j) ε
      (fun i b ↦ extendRetained Ω Φ i b.1) A := by
  intro i p hp
  unfold mixedHolonomyOf
  rw [mixedLinkOf_ite_zero_univ hΩ]
  by_cases ho : IsMixedPlaquette Ω i p
  · exact hΦ i p ho
  obtain rfl := (isMixedPlaquette_of_ite_zero_univ_or hp).resolve_left ho
  have hn : ¬ p.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
    intro hm
    apply ho
    refine isMixedPlaquette_last_iff.mpr ⟨hm, ?_⟩
    simpa only [one_ne_zero, ↓reduceIte] using (isMixedPlaquette_last_iff.mp hp).2
  have he : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ¬ l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      mixedLinkOf Ω Φ A (Fin.last K) l = (1 : LevelField ι n L N K) l :=
    fun _ hl ↦ mixedLinkOf_last_of_notMem fun h ↦ hl (meets_of_mem_retainedBonds_last h)
  rw [plaquetteHolonomy_congr_of_not_meets he hn]
  simpa [plaquetteHolonomy, squareHolonomy] using hε

/-- A plaquette contained in the zeroth layer of a torus-rooted tower is read
exactly by the finest mixed curvature. -/
theorem norm_plaquetteHolonomy_sub_one_lt_of_layer_zero
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hr : Ω 0 = univ) {ε : ℝ}
    (hU : MixedCurvatureSmallOf Ω ε (fun i b ↦ mixedData Ω U i b A) A)
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : ∀ x ∈ p.corners (Pi.single · 1), Multiscale.layer K Ω x = 0) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < ε := by
  have hm : IsMixedPlaquette Ω (Fin.last K) p := by
    refine isMixedPlaquette_last_iff.mpr ⟨Or.inl (by simp [hr]), ?_⟩
    refine or_iff_not_imp_left.mpr fun hK h₁ ↦ ?_
    obtain ⟨x, hx, hx'⟩ := LatticePlaquette.meets_iff_exists_mem_corners.mp h₁
    exact Multiscale.not_mem_of_layer_lt (x := x) (Ω := Ω) (k := K) (j := 1)
      (by rw [hp x hx]; decide)
      (Nat.pos_of_ne_zero hK) hx'
  have hb : ∀ l ∈ p.links (Pi.single · 1), l ∈ retainedBonds L N K Ω (Fin.last K) :=
    fun l hl ↦ mem_retainedBonds_last_of_layer_zero hΩ (Or.inl (by simp [hr]))
      (hp _ ⟨l, hl, .inl rfl⟩) (hp _ ⟨l, hl, .inr rfl⟩)
  have he : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p =
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
    simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  rw [he, Matrix.specialUnitaryGroup.coe_toUnitary,
    ← mixedHolonomyOf_mixedData_last_of_forall_mem (A := A) hb]
  exact hU _ _ hm

/-- All corners of any plaquette sharing a corner with a boundary plaquette
remain in layer zero under separation by four steps. -/
theorem _root_.LatticeGauge.IsDomainSequence.layer_eq_zero_of_common_corner
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ)
    {p q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    {z : ι → ZMod (towerSize L N K)} (hz : z ∈ p.corners (Pi.single · 1))
    (hz' : z ∈ q.corners (Pi.single · 1))
    {y : ι → ZMod (towerSize L N K)} (hy : y ∈ q.corners (Pi.single · 1)) :
    Multiscale.layer K Ω y = 0 := by
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hp
  have hc : (𝕋).Connected := Multiscale.torus_connected
  have h₁ := LatticePlaquette.dist_le_two_of_mem_corners hc
    Multiscale.dist_add_single_le_one hx hz
  have h₂ := LatticePlaquette.dist_le_two_of_mem_corners hc
    Multiscale.dist_add_single_le_one hz' hy
  have hd : (𝕋).dist x y ≤ 4 := (hc.dist_triangle (v := z)).trans (Nat.add_le_add h₁ h₂)
  apply hΩ.layer_eq_zero_of_dist_le hx'
  exact (show ((𝕋).dist x y : ℝ) ≤ 4 by exact_mod_cast hd).trans hϱ

/-- Regularity passes to any exterior replacement with small mixed curvature on
the extended tower. The bounds used at the boundary are only the layer-zero
thresholds. Inside the domain all layers and the whole divergence stencil agree. -/
theorem mem_domainRegularSet_ite_zero_univ_of_mixedCurvatureSmallOf
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) {a d : ℕ → ℝ} (ha : ε ≤ a 0)
    (hd : Fintype.card ι * (2 * ε) < d 0)
    (hU : toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (Pi.single · 1) 1) L a d Ω k (Ω 0))
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → V l = U l)
    (hV : MixedCurvatureSmallOf (fun j ↦ if j = 0 then univ else Ω j) ε
      (fun i b ↦ mixedData (fun j ↦ if j = 0 then univ else Ω j) V i b A) A) :
    toUnitaryLevelField V ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (Pi.single · 1) 1) L a d
      (fun j ↦ if j = 0 then univ else Ω j) k Set.univ := by
  have h₂ : 2 ≤ ϱ := le_trans (by norm_num : (2 : ℝ) ≤ 4) hϱ
  have he (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
      ∀ l ∈ p.links (Pi.single · 1), toUnitaryLevelField V l = toUnitaryLevelField U l :=
    fun l hl ↦ congrArg Matrix.specialUnitaryGroup.toUnitary (h l (.inl (hp ⟨l, hl, .inl rfl⟩)))
  have hb (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : ∀ x ∈ p.corners (Pi.single · 1), Multiscale.layer K Ω x = 0) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < ε := by
    refine norm_plaquetteHolonomy_sub_one_lt_of_layer_zero hΩ.ite_zero_univ (by simp) hV ?_
    intro x hx
    rw [Multiscale.layer_ite_zero_univ, hp x hx]
  have hk0 {x : ι → ZMod (towerSize L N K)} (hx : Multiscale.layer K Ω x = 0) :
      Multiscale.layer k Ω x = 0 :=
    Nat.eq_zero_of_le_zero ((Nat.findGreatest_mono_right (fun j ↦ x ∈ Ω j) hk).trans_eq hx)
  constructor
  · intro p _
    simp only [plaquetteLayer, Multiscale.layer_ite_zero_univ]
    by_cases hp : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))
    · rw [plaquetteHolonomy_congr_of_links (he p hp)]
      exact hU.1 p (LatticePlaquette.meets_of_corners_subset hp)
    · have hp' := fun x hx ↦ hΩ.layer_eq_zero_of_not_subset h₂ hp (y := x) hx
      have hz := fun x hx ↦ hk0 (hp' x hx)
      have hh := (hb p hp').trans_le ha
      rw [corners_eq] at hz
      have hz₁ := hz p.site (by simp)
      have hz₂ := hz (p.site + Pi.single p.dir1 1) (by simp)
      have hz₃ := hz (p.site + Pi.single p.dir2 1) (by simp)
      have hz₄ := hz (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (by simp)
      simpa only [hz₁, hz₂, hz₃, hz₄, max_self, levelSpacing, pow_zero, inv_one, one_pow,
        mul_one] using hh
  · intro l _
    simp only [linkLayer, Multiscale.layer_ite_zero_univ]
    by_cases hm : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
    · by_cases hi : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          l ∈ p.links (Pi.single · 1) →
          p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      · rw [plaquetteDivergence_congr_of_links (Pi.single · 1) 1 (U' := toUnitaryLevelField U)
          (l := l) (fun p hp ↦ he p (hi p hp))]
        exact hU.2 l hm
      · obtain ⟨p, hn⟩ := not_forall.mp hi
        obtain ⟨hl, hp⟩ := not_imp.mp hn
        have hs := hk0 (hΩ.layer_eq_zero_of_not_subset h₂ hp ⟨l, hl, .inl rfl⟩)
        have ht := hk0 (hΩ.layer_eq_zero_of_not_subset h₂ hp ⟨l, hl, .inr rfl⟩)
        simp only [hs, ht, max_self, levelSpacing, pow_zero, inv_one, one_pow, mul_one]
        refine lt_of_le_of_lt (norm_plaquetteDivergence_le_of_meets _ hε _ _ ?_) hd
        intro q hq _
        have hz : l.site ∈ q.corners (Pi.single · 1) := by
          simpa using LatticePlaquette.meets_iff_exists_mem_corners.mp hq
        exact (hb q fun _ hy ↦
          hΩ.layer_eq_zero_of_common_corner hϱ hp ⟨l, hl, .inl rfl⟩ hz hy).le
    · have hs : l.site ∉ Ω 0 := fun h₀ ↦ hm (.inl h₀)
      have ht : l.site + Pi.single l.dir 1 ∉ Ω 0 := fun h₀ ↦ hm (.inr h₀)
      simp only [hk0 (hΩ.layer_eq_zero_of_notMem_zero hs),
        hk0 (hΩ.layer_eq_zero_of_notMem_zero ht), max_self, levelSpacing, pow_zero,
        inv_one, one_pow, mul_one]
      refine lt_of_le_of_lt (norm_plaquetteDivergence_le_of_meets _ hε _ _ ?_) hd
      intro q hq _
      have hz : l.site ∈ q.corners (Pi.single · 1) := by
          simpa using LatticePlaquette.meets_iff_exists_mem_corners.mp hq
      exact (hb q fun _ hy ↦
        hΩ.layer_eq_zero_of_not_subset h₂ (p := q) (fun hh ↦ hs (hh hz)) hy).le

local notation "Σ₀" => (ι → ZMod (towerSize L N K))
local notation "δ" => (fun μ : ι ↦ (Pi.single μ 1 : Σ₀))
local notation "Ωₜ" => (fun j : ℕ ↦ ite (j = 0) (Finset.univ : Finset Σ₀) (Ω j))
local notation "D₀" => (Ω 0 : Set Σ₀)
local notation "𝒥" =>
  (fun (W : LevelField ι n L N K) (l : LatticeLink Σ₀ ι) ↦ (W l : Matrix n n ℂ))

variable {Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))} {Ψ : MixedField ι n L N K Ω'}

/-- With equal constrained data and a common field on the domain, criticality
transfers in both directions. Each curve is spliced to the exterior of its
target. The two actions differ by a constant only along the constrained curves. -/
theorem isCriticalConfiguration_ite_zero_univ_iff
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 ≤ ϱ)
    (hM : ∀ W W' : LevelField ι n L N K, (∀ l : LatticeLink Σ₀ ι,
      l.Meets δ D₀ → W l = W' l) →
      (fun i b ↦ mixedData Ω W i b A) = fun i b ↦ mixedData Ω W' i b A)
    (hroot : Ω' = Ωₜ)
    (hΨ : ∀ i (b : ↥(retainedBonds L N K Ω i)),
      Ψ i ⟨b.1, by rw [hroot]; exact retainedBonds_subset_ite_zero_univ hΩ i b.2⟩ = Φ i b)
    (hV : (fun i b ↦ mixedData Ω' V i b A) = Ψ)
    (hUV : ∀ l : LatticeLink Σ₀ ι, l.Meets δ D₀ → U l = V l) :
    IsCriticalConfiguration 𝒥 (domainWilsonAction (Set.univ : Set Σ₀))
        (fun W i b ↦ mixedData Ω' W i b A) Set.univ Ψ V ↔
      IsCriticalConfiguration 𝒥 (domainWilsonAction D₀)
        (fun W i b ↦ mixedData Ω W i b A) Set.univ Φ U := by
  classical
  subst Ω'
  let s := {l : LatticeLink Σ₀ ι | l.Meets δ D₀}
  let P (Z W : LevelField ι n L N K) := s.piecewise W Z
  have he (Z W : LevelField ι n L N K) (l : LatticeLink Σ₀ ι) (hl : l.Meets δ D₀) :
      P Z W l = W l := Set.piecewise_eq_of_mem _ _ _ (show l ∈ s from hl)
  have he' (Z W : LevelField ι n L N K) (l : LatticeLink Σ₀ ι) (hl : ¬ l.Meets δ D₀) :
      P Z W l = Z l := Set.piecewise_eq_of_notMem _ _ _ (show l ∉ s from hl)
  have hid (Z W : LevelField ι n L N K) (h : ∀ l : LatticeLink Σ₀ ι,
      l.Meets δ D₀ → Z l = W l) : P Z W = Z := by
    funext l
    by_cases hl : l.Meets δ D₀
    · exact (he Z W l hl).trans (h l hl).symm
    · exact he' Z W l hl
  have hd (Z : LevelField ι n L N K) (γ : ℝ → LevelField ι n L N K)
      (h : DifferentiableAt ℝ (fun t ↦ 𝒥 (γ t)) 0) :
      DifferentiableAt ℝ (fun t ↦ 𝒥 (P Z (γ t))) 0 := by
    refine differentiableAt_pi.2 fun l ↦ ?_
    by_cases hl : l.Meets δ D₀
    · have h₁ (W : LevelField ι n L N K) := he Z W l hl
      simp only [h₁]
      exact differentiableAt_pi.1 h l
    · have h₁ (W : LevelField ι n L N K) := he' Z W l hl
      simp only [h₁]
      exact differentiableAt_const _
  have hs (Z W : LevelField ι n L N K) :
      domainWilsonAction D₀ (P Z W) = domainWilsonAction D₀ W :=
    domainWilsonAction_congr _ fun l hl ↦ he _ _ _ (domainLinks_subset_setOf_meets hl)
  have hf (W : LevelField ι n L N K) := mixedData_ite_zero_univ_eq_iff (U := W)
    (A := A) hΩ hΨ
  let c := levelWilsonAction V - domainWilsonAction D₀ V
  have hc (W : LevelField ι n L N K) (hw : (fun i b ↦ mixedData Ωₜ W i b A) = Ψ) :
      domainWilsonAction (Set.univ : Set Σ₀) W - domainWilsonAction D₀ W = c := by
    rw [domainWilsonAction_univ]
    exact levelWilsonAction_sub_domainWilsonAction_congr_of_mixedData_eq hΩ hϱ (hw.trans hV.symm)
  obtain ⟨hV₀, hVe⟩ := (hf V).mp hV
  constructor
  · intro h
    refine ⟨Set.mem_univ _, (hM U V hUV).trans hV₀, fun γ hγ hev hγd ↦ ?_⟩
    have hg : ∀ᶠ t in 𝓝 0, (fun i b ↦ mixedData Ωₜ (P V (γ t)) i b A) = Ψ := by
      filter_upwards [hev] with t ht
      exact (hf _).mpr ⟨(hM _ _ (he V (γ t))).trans ht.2,
        fun l hl ↦ (he' V _ l hl).trans (hVe l hl)⟩
    have hh := h.2.2 (fun t ↦ P V (γ t))
      (by rw [hγ]; exact hid V U fun l hl ↦ (hUV l hl).symm)
      (hg.mono fun _ ht ↦ ⟨Set.mem_univ _, ht⟩) (hd V γ hγd)
    refine (hh.sub_const c).congr_of_eventuallyEq ?_
    filter_upwards [hg] with t ht
    change domainWilsonAction D₀ (γ t) = domainWilsonAction (Set.univ : Set Σ₀) (P V (γ t)) - c
    rw [← hs V (γ t)]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp (hc _ ht)).symm)
  · intro h
    refine ⟨Set.mem_univ _, hV, fun γ hγ hev hγd ↦ ?_⟩
    have hh := h.2.2 (fun t ↦ P U (γ t)) (by rw [hγ]; exact hid U V hUV)
      (hev.mono fun t ht ↦ ⟨Set.mem_univ _,
        (hM _ _ (he U (γ t))).trans ((hf _).mp ht.2).1⟩) (hd U γ hγd)
    refine (hh.add_const c).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    change domainWilsonAction (Set.univ : Set Σ₀) (γ t) = domainWilsonAction D₀ (P U (γ t)) + c
    rw [hs, add_comm]
    exact sub_eq_iff_eq_add.mp (hc _ ht.2)

/-- Restricting a torus-regular configuration preserves both layer thresholds.
The layer function ignores the first domain. -/
theorem mem_domainRegularSet_of_ite_zero_univ {k : ℕ} {a d : ℕ → ℝ}
    (hU : toUnitaryLevelField U ∈ domainRegularSet δ (plaquetteDivergence δ 1)
      L a d Ωₜ k Set.univ) :
    toUnitaryLevelField U ∈ domainRegularSet δ (plaquetteDivergence δ 1) L a d Ω k D₀ := by
  apply domainRegularSet_anti (Set.subset_univ _)
  simpa only [domainRegularSet, linkLayer, plaquetteLayer, Multiscale.layer_ite_zero_univ]
    using hU

local notation "ℛ(" a ", " b ", " k ", " Y ")" =>
  (Set.preimage (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
    (domainRegularSet δ
    (plaquetteDivergence (A := Matrix n n ℂ) δ 1) L
    (fun _ ↦ a) (fun _ ↦ a) b k Y))

/-- Any regular competitor can be given the fixed exterior of one point of the
extended fibre, without leaving the regularity class. -/
theorem exists_mem_domainRegularSet_ite_zero_univ_of_mixedData
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    (hM : ∀ W W' : LevelField ι n L N K, (∀ l : LatticeLink Σ₀ ι,
      l.Meets δ D₀ → W l = W' l) →
      (fun i b ↦ mixedData Ω W i b A) = fun i b ↦ mixedData Ω W' i b A)
    (hroot : Ω' = Ωₜ)
    (hΨ : ∀ i (b : ↥(retainedBonds L N K Ω i)),
      Ψ i ⟨b.1, by rw [hroot]; exact retainedBonds_subset_ite_zero_univ hΩ i b.2⟩ = Φ i b)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : MixedCurvatureSmallOf Ω' ε Ψ A)
    (hU : (fun i b ↦ mixedData Ω' U i b A) = Ψ)
    {e : ℝ} (ha : ε ≤ e) (hd : Fintype.card ι * (2 * ε) < e)
    (hr : V ∈ ℛ(e, Ω, k, D₀)) (hv : (fun i b ↦ mixedData Ω V i b A) = Φ) :
    ∃ W ∈ ℛ(e, Ω', k, Set.univ), (fun i b ↦ mixedData Ω' W i b A) = Ψ ∧
      ∀ l : LatticeLink Σ₀ ι, l.Meets δ D₀ → W l = V l := by
  classical
  subst Ω'
  have hUe := ((mixedData_ite_zero_univ_eq_iff (A := A) (U := U) hΩ hΨ).mp hU).2
  let s := {l : LatticeLink Σ₀ ι | l.Meets δ D₀}
  let W := s.piecewise V U
  have hh : ∀ l : LatticeLink Σ₀ ι, l.Meets δ D₀ → W l = V l :=
    fun l hl ↦ Set.piecewise_eq_of_mem _ _ _ (show l ∈ s from hl)
  have hW : (fun i b ↦ mixedData Ωₜ W i b A) = Ψ := by
    refine (mixedData_ite_zero_univ_eq_iff (U := W) (A := A) hΩ hΨ).mpr
      ⟨(hM W V hh).trans hv, fun l hl ↦ ?_⟩
    have h₁ : W l = U l := Set.piecewise_eq_of_notMem _ _ _ (show l ∉ s from hl)
    exact h₁.trans (hUe l hl)
  refine ⟨W, ?_, hW, hh⟩
  exact mem_domainRegularSet_ite_zero_univ_of_mixedCurvatureSmallOf
    (A := A) (U := V) (V := W) (a := fun _ ↦ e) (d := fun _ ↦ e) hΩ hϱ hk hε ha hd hr hh
    (by rw [hW]; exact hsmall)

/-- Descent of the global minimum and the unique critical orbit through a
frozen exterior. The torus datum may prescribe any exterior values for which
the extended mixed curvature bound holds. The bound is used only in lifting
competitors and competing critical points. -/
theorem exists_minimal_critical_unique_of_rootUniv
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 ≤ ϱ) {k : ℕ} (hk : k ≤ K)
    (hM : ∀ W W' : LevelField ι n L N K, (∀ l : LatticeLink Σ₀ ι,
      l.Meets δ D₀ → W l = W' l) →
      (fun i b ↦ mixedData Ω W i b A) = fun i b ↦ mixedData Ω W' i b A)
    (hroot : Ω' = Ωₜ)
    (hΨ : ∀ i (b : ↥(retainedBonds L N K Ω i)),
      Ψ i ⟨b.1, by rw [hroot]; exact retainedBonds_subset_ite_zero_univ hΩ i b.2⟩ = Φ i b)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : MixedCurvatureSmallOf Ω' ε Ψ A)
    {e₁ : ℝ} {Win : ℝ → Prop} (he : Win e₁)
    (hWin : ∀ e, Win e → ε ≤ e ∧ Fintype.card ι * (2 * ε) < e)
    (hT : ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Set.univ : Set Σ₀))
        (fun W i b ↦ mixedData Ω' W i b A) ℛ(e₁, Ω', k, Set.univ) Ψ U ∧
      ∀ e, Win e →
        IsCriticalConfiguration 𝒥 (domainWilsonAction (Set.univ : Set Σ₀))
          (fun W i b ↦ mixedData Ω' W i b A) ℛ(e, Ω', k, Set.univ) Ψ U ∧
        ∀ V : LevelField ι n L N K,
          IsCriticalConfiguration 𝒥 (domainWilsonAction (Set.univ : Set Σ₀))
            (fun W i b ↦ mixedData Ω' W i b A) ℛ(e, Ω', k, Set.univ) Ψ V →
          ∃ u : Σ₀ → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω' i, u (towerLift L N K i z) = 1) ∧
            V = gaugeTransform LatticeLink.site (LatticeLink.target δ) u U) :
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction D₀) (fun W i b ↦ mixedData Ω W i b A)
        ℛ(e₁, Ω, k, D₀) Φ U ∧
      ∀ e, Win e →
        IsCriticalConfiguration 𝒥 (domainWilsonAction D₀)
          (fun W i b ↦ mixedData Ω W i b A) ℛ(e, Ω, k, D₀) Φ U ∧
        ∀ V : LevelField ι n L N K,
          IsCriticalConfiguration 𝒥 (domainWilsonAction D₀)
            (fun W i b ↦ mixedData Ω W i b A) ℛ(e, Ω, k, D₀) Φ V →
          ∃ u : Σ₀ → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
            ∀ l : LatticeLink Σ₀ ι, l.Meets δ D₀ →
              V l = gaugeTransform LatticeLink.site (LatticeLink.target δ) u U l := by
  classical
  subst Ω'
  obtain ⟨U, hmin, hcrit⟩ := hT
  have h₂ : 2 ≤ ϱ := le_trans (by norm_num : (2 : ℝ) ≤ 4) hϱ
  have hU : (fun i b ↦ mixedData Ωₜ U i b A) = Ψ := hmin.2.1
  have hU₀ := ((mixedData_ite_zero_univ_eq_iff (A := A) (U := U) hΩ hΨ).mp hU).1
  have lift (e : ℝ) (hw : Win e) (V : LevelField ι n L N K) :=
    exists_mem_domainRegularSet_ite_zero_univ_of_mixedData (A := A) (V := V) (U := U)
      hΩ hϱ hk hM rfl hΨ hε hsmall hU (hWin e hw).1 (hWin e hw).2
  have hc {e : ℝ} {Y : Set Σ₀} {Ω' : ℕ → Finset Σ₀} {V : LevelField ι n L N K}
      {S : LevelField ι n L N K → ℝ} {f : LevelField ι n L N K → MixedField ι n L N K Ω'}
      {v : MixedField ι n L N K Ω'}
      (hv : V ∈ ℛ(e, Ω', k, Y)) :
      IsCriticalConfiguration 𝒥 S f ℛ(e, Ω', k, Y) v V ↔
        IsCriticalConfiguration 𝒥 S f Set.univ v V :=
    isCriticalConfiguration_iff_of_mem_domainRegularSet
      (U := V) (Ω := Ω') (Y := Y) (k := k) (ε := fun _ ↦ e) (εl := fun _ ↦ e)
      (continuous_plaquetteDivergence δ 1) hv
  have hrestrict {e : ℝ} (h : U ∈ ℛ(e, Ωₜ, k, Set.univ)) : U ∈ ℛ(e, Ω, k, D₀) :=
    mem_domainRegularSet_of_ite_zero_univ (Ω := Ω) (U := U) (k := k)
      (a := fun _ ↦ e) (d := fun _ ↦ e) h
  refine ⟨U, ⟨hrestrict hmin.1, hU₀, ?_⟩, ?_⟩
  · intro V hr hv
    obtain ⟨W, hw, hW, hh⟩ := lift e₁ he V hr hv
    have hm := hmin.2.2 W hw hW
    rw [domainWilsonAction_univ, domainWilsonAction_univ] at hm
    have heq := levelWilsonAction_sub_domainWilsonAction_congr_of_mixedData_eq
      hΩ h₂ (hU.trans hW.symm)
    have hs : domainWilsonAction D₀ W = domainWilsonAction D₀ V :=
      domainWilsonAction_congr _ fun l hl ↦ hh l (domainLinks_subset_setOf_meets hl)
    rw [← hs]
    simpa only [sub_sub_cancel] using sub_le_sub hm heq.ge
  · intro e hw
    obtain ⟨hu, hu'⟩ := hcrit e hw
    constructor
    · refine (hc (hrestrict hu.1)).mpr ?_
      exact (isCriticalConfiguration_ite_zero_univ_iff hΩ h₂ hM rfl hΨ hU
        (fun _ _ ↦ rfl)).mp ((hc hu.1).mp hu)
    · intro V hv
      obtain ⟨W, hr, hW, hh⟩ := lift e hw V hv.1 hv.2.1
      have hwc := (isCriticalConfiguration_ite_zero_univ_iff (U := V) (V := W)
        hΩ h₂ hM rfl hΨ hW
        (fun l hl ↦ (hh l hl).symm)).mpr ((hc hv.1).mp hv)
      obtain ⟨u, hfix, hg⟩ := hu' W ((hc hr).mpr hwc)
      refine ⟨u, fun i hi z hz ↦ hfix i hi z (levelSites_subset_ite_zero_univ Ω i hz),
        fun l hl ↦ ?_⟩
      exact (hh l hl).symm.trans (congrFun hg l)

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.retainedBonds_ite_zero_univ_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.retainedBonds_ite_zero_univ_of_lt

/-- info:
'LatticeGauge.IsDomainSequence.layer_eq_zero_of_notMem_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layer_eq_zero_of_notMem_zero

/-- info:
'LatticeGauge.mem_retainedBonds_last_of_layer_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_retainedBonds_last_of_layer_zero

/-- info:
'LatticeGauge.mem_retainedBonds_last_ite_zero_univ_or'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.mem_retainedBonds_last_ite_zero_univ_or

/-- info:
'LatticeGauge.LargeField.mixedData_ite_zero_univ_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mixedData_ite_zero_univ_eq_iff

/-- info:
'LatticeGauge.LargeField.mixedData_ite_zero_univ_eq_extendRetained_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mixedData_ite_zero_univ_eq_extendRetained_iff

/-- info:
'LatticeGauge.LatticePlaquette.dist_le_two_of_mem_corners'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LatticePlaquette.dist_le_two_of_mem_corners

/-- info:
'LatticeGauge.IsDomainSequence.layer_eq_zero_of_not_subset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layer_eq_zero_of_not_subset

/-- info:
'LatticeGauge.LargeField.levelWilsonAction_sub_domainWilsonAction_congr_of_mixedData_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.levelWilsonAction_sub_domainWilsonAction_congr_of_mixedData_eq

/-- info:
'LatticeGauge.LargeField.extendRetained_eq_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.extendRetained_eq_of_subset

/-- info:
'LatticeGauge.LargeField.mixedLinkOf_last'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mixedLinkOf_last

/-- info:
'LatticeGauge.LargeField.mixedLinkOf_ite_zero_univ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mixedLinkOf_ite_zero_univ

/-- info:
'LatticeGauge.LargeField.isMixedPlaquette_of_ite_zero_univ_or'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isMixedPlaquette_of_ite_zero_univ_or

/-- info:
'LatticeGauge.LargeField.isMixedPlaquette_last_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isMixedPlaquette_last_iff

/-- info:
'LatticeGauge.LargeField.MixedCurvatureSmallOf.ite_zero_univ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.MixedCurvatureSmallOf.ite_zero_univ

/-- info:
'LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_lt_of_layer_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.norm_plaquetteHolonomy_sub_one_lt_of_layer_zero

/-- info:
'LatticeGauge.IsDomainSequence.layer_eq_zero_of_common_corner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.layer_eq_zero_of_common_corner

/-- info:
'LatticeGauge.LargeField.mem_domainRegularSet_ite_zero_univ_of_mixedCurvatureSmallOf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_domainRegularSet_ite_zero_univ_of_mixedCurvatureSmallOf

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_iff

/-- info:
'LatticeGauge.LargeField.mem_domainRegularSet_of_ite_zero_univ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_domainRegularSet_of_ite_zero_univ

/-- info:
'LatticeGauge.LargeField.exists_mem_domainRegularSet_ite_zero_univ_of_mixedData'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_mem_domainRegularSet_ite_zero_univ_of_mixedData

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_of_rootUniv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_minimal_critical_unique_of_rootUniv
