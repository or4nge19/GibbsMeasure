/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomainNear

/-!
# The extended tower is the complex tower on the blocks of a level bond

On the layered plaquette class of a separated multiscale geometry, the background of the extended
block average along the tower (`finestAverageTower` of `torusSpecialUnitaryExtendedBlockAverageMap`)
is the native complex average (`finestComplexAverage`, T. Bałaban, CMP 109 (1987), 249, (0.11),
(0.12), real on real fields by (0.9)) on every link inside the two blocks of a bond of the levels,
at every intermediate level. Both towers read only these blocks (CMP 98 (1985), 17, p. 26, after
(54), for the plaquette bound); the fold of the field onto them is small on the whole torus.

* `eventuallyChosenAt_extended_eq_finestComplexAverage_of_rect_plaquette`: from the plaquettes of
  the rectangle of the two blocks of a link;
* `eventuallyChosenAt_extended_eq_finestComplexAverage_of_layer`: on the layered class;
* `norm_plaquetteHolonomy_sub_one_le_of_levelBond_of_lt_four`: a bond on a level with fewer than
  four sites per direction forces the finest plaquette bound on the whole torus;
* `eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond`: every bond of the levels,
  every `N ≥ 2`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- **The extended tower is the complex tower on the two blocks of a link**: for `N ≥ 2` and at
least four sites per direction on the level `i` of `c`, if every plaquette internal to the
rectangle of the two blocks of `c` is within `εᵥ L^{-2(K-i)}` of `1`, the extended background of
every link of a level `t ∈ [i, K]` with both end points in the blocks of `c` is the complex average
of the finest field. -/
theorem eventuallyChosenAt_extended_eq_finestComplexAverage_of_rect_plaquette (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        ∀ (U : LevelField (Fin 4) (Fin n) L N K) (i : ℕ), i ≤ K → 4 ≤ towerSize L N i →
          ∀ c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
          (∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
            (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            ‖((plaquetteHolonomy (Pi.single · 1) U
              ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * (K - i))) →
          ∀ t, i ≤ t → t ≤ K → ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
            (towerIndex L N t i l.site = c.site ∨
              towerIndex L N t i l.site = c.site + Pi.single c.dir 1) →
            (towerIndex L N t i (l.site + Pi.single l.dir 1) = c.site ∨
              towerIndex L N t i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
            Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
                (finestAverageTower L 𝓐 N K U t l)) =
              finestComplexAverage L N K t
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) l := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n).and
    Hpos).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 U i hi hM4 c hloc t hit htK l hl1 hl2
  have hL0 : 0 < L := NeZero.pos L
  have hn : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hq : ∀ ν, 2 * (fun κ ↦ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) ν <
      towerSize L N K := by
    intro ν
    have hs : 0 < L ^ (K - i) := pow_pos hL0 _
    have h4 : 4 * L ^ (K - i) ≤ towerSize L N K :=
      hn ▸ (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hM4)
    dsimp only
    split_ifs <;> omega
  -- the fold of `U` onto the rectangle of the two blocks of `c`
  obtain ⟨V, hVdef⟩ : ∃ V : LevelField (Fin 4) (Fin n) L N K, V = stepPullback (Pi.single · 1)
      (rectFold (towerCorner L N K i c.site)
        (fun κ ↦ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1))
      (rectFoldSign (towerCorner L N K i c.site)
        (fun κ ↦ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1)) U := ⟨_, rfl⟩
  have hconj (g P : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ‖((g⁻¹ * P * g : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
        ‖(P : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      (Matrix.specialUnitaryGroup.toUnitary g) (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, ← map_mul, ← map_mul, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hinv (P : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
        ‖(P : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hV : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ / (L : ℝ) ^ (2 * (K - i)) := by
    intro p
    rw [hVdef]
    rcases plaquetteHolonomy_foldRect (a := towerCorner L N K i c.site) hq U p with
      hp | ⟨j, g, hj, h1, h2, hp | hp⟩
    · rw [hp, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact div_nonneg h.2.le (pow_nonneg (Nat.cast_nonneg L) _)
    · rw [hp, hconj]
      exact hloc j _ _ _ hj h1 h2
    · rw [hp, hconj, hinv]
      exact hloc j _ _ _ hj h1 h2
  -- the fold agrees with `U` on the links of the two blocks of `c`
  have hVU : ∀ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      (towerIndex L N K i l₀.site = c.site ∨
        towerIndex L N K i l₀.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l₀.site + Pi.single l₀.dir 1) = c.site ∨
        towerIndex L N K i (l₀.site + Pi.single l₀.dir 1) = c.site + Pi.single c.dir 1) →
      V l₀ = U l₀ := by
    intro l₀ h1 h2
    have hj : ∀ κ, (l₀.site κ - towerCorner L N K i c.site κ).val ≤
        if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 :=
      fun κ ↦ val_sub_towerCorner_le_of_towerIndex hi (by omega) c h1 κ
    have hjl : (l₀.site l₀.dir - towerCorner L N K i c.site l₀.dir).val <
        if l₀.dir = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 :=
      val_sub_towerCorner_lt_of_towerIndex hi (by omega) c l₀ h1 h2
    have hl₀ : l₀ = ⟨towerCorner L N K i c.site + fun κ ↦
        (((l₀.site κ - towerCorner L N K i c.site κ).val : ℕ) : ZMod (towerSize L N K)),
          l₀.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hVdef, hl₀]
    exact (stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hj hjl)).trans
      (congrArg (fun x ↦ U ⟨x, l₀.dir⟩) (rectFold_add_natCast hq hj))
  -- the links of the blocks of `l` lie in the blocks of `c`
  have hfine : ∀ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      (towerIndex L N K t l₀.site = l.site ∨
        towerIndex L N K t l₀.site = l.site + Pi.single l.dir 1) →
      (towerIndex L N K t (l₀.site + Pi.single l₀.dir 1) = l.site ∨
        towerIndex L N K t (l₀.site + Pi.single l₀.dir 1) = l.site + Pi.single l.dir 1) →
      V l₀ = U l₀ := by
    intro l₀ h1 h2
    have e1 := LargeField.towerIndex_towerIndex (L := L) (N := N) hit htK l₀.site
    have e2 := LargeField.towerIndex_towerIndex (L := L) (N := N) hit htK
      (l₀.site + Pi.single l₀.dir 1)
    refine hVU l₀ ?_ ?_
    · rw [← e1]
      rcases h1 with g | g <;> rw [g]
      · exact hl1
      · exact hl2
    · rw [← e2]
      rcases h2 with g | g <;> rw [g]
      · exact hl1
      · exact hl2
  have hreal : finestAverageTower L 𝓐 N K V t l = finestAverageTower L 𝓐 N K U t l := by
    simp only [finestAverageTower_apply]
    exact finestAverage_congr_of_twoBlock (A := fun j ↦ 𝓐 (towerSize L N j))
      (fun j _ _ _ hW ↦ torusSpecialUnitaryExtendedBlockAverageMap_apply_congr
        (L := L) (M := towerSize L N j) hW) htK hfine
  have hcx : finestComplexAverage L N K t
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) l =
      finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) l :=
    (finestComplexAverage_congr htK fun l₀ h1 h2 ↦ congrArg (fun u ↦ Unitary.toUnits
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) u)) (hfine l₀ h1 h2)).1
  have hbase := @h.1 hinst hL N K i _ hN V hV t hit htK
  calc Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (finestAverageTower L 𝓐 N K U t l))
      = Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
          (finestAverageTower L 𝓐 N K V t l)) := by rw [hreal]
    _ = finestComplexAverage L N K t
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) l :=
        congrFun hbase l
    _ = _ := hcx

open Multiscale in
/-- **The extended tower is the complex tower on the two blocks of a link of a layered
geometry**: for `N ≥ 2`, at least four sites per direction on the level `i` of `c`, nested
domains separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, a fine corner `x₀` of `c` of layer at least
`K - i`, and `L² α ≤ εᵥ`: if the plaquettes based within `(d + 1) L^{K-i}` of `x₀` are within
`α ℓ(p)⁻²` of `1`, the extended background of every link of a level `t ∈ [i, K]` with both end
points in the blocks of `c` is the complex average of the finest field. -/
theorem eventuallyChosenAt_extended_eq_finestComplexAverage_of_layer (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
        𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ (i : ℕ), i ≤ K → 4 ≤ towerSize L N i →
      ∀ (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4))
        (x₀ : Fin 4 → ZMod (towerSize L N K)), (x₀ = towerCorner L N K i c.site ∨
          x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        torusDist x₀ p.site ≤ (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ t, i ≤ t → t ≤ K → ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
        (towerIndex L N t i l.site = c.site ∨
          towerIndex L N t i l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N t i (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N t i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
            (finestAverageTower L 𝓐 N K U t l)) =
          finestComplexAverage L N K t
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) l := by
  refine (eventuallyChosenAt_extended_eq_finestComplexAverage_of_rect_plaquette n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 k Ω hΩ ϱ hϱ hsep U α hα hαε i hi hM4 c x₀ hx₀ hlay hU
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω x₀ := pow_le_pow_right₀ hL1 hlay
  have hε0 : 0 ≤ εᵥ := (mul_nonneg (by positivity) hα).trans hαε
  refine @h hinst hL N K _ hN U i hi hM4 c fun j μ ν hμν hj _ _ ↦ ?_
  have hd := torusDist_towerCorner_add_le hi c hx₀ j hj
  have hd' : torusDist x₀ (towerCorner L N K i c.site +
      fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
      ((Fintype.card (Fin 4) : ℝ) + 1) * layerScale L k Ω x₀ :=
    hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
  refine (hU ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, hμν⟩
    hd).trans ?_
  have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
    (r := (Fintype.card (Fin 4) : ℝ) + 1) (by positivity) (by linarith) hd' hα
  refine hg.trans ?_
  have h1 : (L : ℝ) ^ (2 * (K - i)) ≤ layerScale L k Ω x₀ ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hs0.le hsx 2
  calc (L : ℝ) ^ 2 * α / layerScale L k Ω x₀ ^ 2 ≤ εᵥ / layerScale L k Ω x₀ ^ 2 :=
        div_le_div_of_nonneg_right hαε (by positivity)
    _ ≤ εᵥ / (L : ℝ) ^ (2 * (K - i)) := div_le_div_of_nonneg_left hε0 (by positivity) h1

open Multiscale in
/-- **A bond on a level with fewer than four sites per direction forces the finest plaquette
bound**: for `N ≥ 2`, a multiscale geometry of depth `k ≤ K` separated by `ϱ L^j`,
`ϱ ≥ 2 (d + 1) L`, and a field whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ εᵥ`, a bond
of the levels whose level has fewer than four sites per direction is at the top level `K`, every
layer is then at least `K - 1`, and every plaquette is within `εᵥ L^{-2K}` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_levelBond_of_lt_four {n L N K k : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (hN : 2 ≤ N) {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hkK : k ≤ K) {ϱ : ℝ}
    (hϱ : 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    {U : LevelField (Fin 4) (Fin n) L N K} {α εᵥ : ℝ} (hα : 0 ≤ α)
    (hαε : (L : ℝ) ^ 2 * α ≤ εᵥ)
    (hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2)
    (c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω)
    (h4' : towerSize L N (K - (c.1.1.1 : ℕ)) < 4) :
    (c.1.1.1 : ℕ) = K ∧ ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ / (L : ℝ) ^ (2 * K) := by
  obtain ⟨⟨⟨j, _⟩, _⟩, hlb⟩ := c
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hjK : (j : ℕ) ≤ K := hjk.trans hkK
  have hL0 : 0 < L := NeZero.pos L
  have h4 : ¬ 4 ≤ towerSize L N (K - (j : ℕ)) := not_le.2 h4'
  have hKj : K - (j : ℕ) = 0 := by
    by_contra hne
    have hLp : L ≤ L ^ (K - (j : ℕ)) :=
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (K - (j : ℕ)) := pow_le_pow_right₀ hL0 (by omega)
    rw [towerSize_eq] at h4
    nlinarith
  have hN3 : N ≤ 3 := by
    rw [towerSize_eq, hKj, pow_zero, one_mul] at h4
    omega
  have hjK' : (j : ℕ) = K := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hlayer : ∀ x, K - 1 ≤ layer k Ω x := by
    intro x
    by_contra hx
    have hx' : layer k Ω x < K - 1 := lt_of_not_ge hx
    have hxn : x ∉ Ω (K - 1) := not_mem_of_layer_lt hx' (by omega)
    have hyk : ∃ y₀, y₀ ∈ Ω (K - 1 + 1) := by
      have e : K - 1 + 1 = (j : ℕ) := by omega
      rw [e]
      obtain ⟨z, hz⟩ : ∃ z, layer k Ω z = (j : ℕ) :=
        hlb.2.2.2.1.elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩)
      have hz' : Nat.findGreatest (fun i ↦ z ∈ Ω i) k = (j : ℕ) := hz
      have hj0 : (j : ℕ) ≠ 0 := by omega
      exact ⟨z, Nat.findGreatest_of_ne_zero hz' hj0⟩
    obtain ⟨y₀, hy₀⟩ := hyk
    have hs := hsep (K - 1) (by omega) (by omega) x hxn y₀ hy₀
    have hd2 : torusDist x y₀ ≤ 4 * ((towerSize L N K : ℝ) / 2) := by
      rw [torusDist]
      calc ∑ ν, (((x ν - y₀ ν).valMinAbs.natAbs : ℕ) : ℝ) ≤
            ∑ _ν : Fin 4, ((towerSize L N K : ℝ) / 2) :=
          Finset.sum_le_sum fun ν _ ↦ by
            have h' : ((towerSize L N K / 2 : ℕ) : ℝ) ≤ (towerSize L N K : ℝ) / 2 :=
              Nat.cast_div_le
            exact (Nat.cast_le.2 (ZMod.natAbs_valMinAbs_le (x ν - y₀ ν))).trans h'
        _ = 4 * ((towerSize L N K : ℝ) / 2) := by simp
    have hd := (Multiscale.dist_le_torusDist x y₀).trans hd2
    have hn : (towerSize L N K : ℝ) ≤ 3 * (L : ℝ) ^ (K - 1) * L := by
      have e : towerSize L N K = L ^ (K - 1) * L * N := by
        rw [towerSize_eq, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
      rw [e]
      push_cast
      have h3 : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
      have hpos : (0 : ℝ) ≤ (L : ℝ) ^ (K - 1) * L := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 hpos]
    have hϱ' : 10 * (L : ℝ) ≤ ϱ := by
      have := hϱ
      simp only [Fintype.card_fin] at this
      push_cast at this
      linarith
    have hP : (0 : ℝ) < (L : ℝ) ^ (K - 1) := by positivity
    have h1 : 10 * (L : ℝ) * (L : ℝ) ^ (K - 1) ≤ ϱ * (L : ℝ) ^ (K - 1) :=
      mul_le_mul_of_nonneg_right hϱ' hP.le
    have h2 : (0 : ℝ) < (L : ℝ) * (L : ℝ) ^ (K - 1) := mul_pos (by positivity) hP
    linarith
  have hglob : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ εᵥ / (L : ℝ) ^ (2 * (K - 0)) := by
    intro p
    refine (hU p).trans ?_
    have hls0 : 0 < layerScale L k Ω p.site := layerScale_pos hL0 _
    have hls : (L : ℝ) ^ (K - 1) ≤ layerScale L k Ω p.site :=
      pow_le_pow_right₀ hL1 (hlayer p.site)
    have hε0 : 0 ≤ εᵥ := (mul_nonneg (by positivity) hα).trans hαε
    have h2 : (L : ℝ) ^ (2 * (K - 0)) ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
      calc (L : ℝ) ^ (2 * (K - 0)) ≤ (L : ℝ) ^ (2 + 2 * (K - 1)) :=
            pow_le_pow_right₀ hL1 (by omega)
        _ = (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - 1)) ^ 2 := by rw [pow_add, pow_mul']
        _ ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by gcongr
    calc α / layerScale L k Ω p.site ^ 2 =
          (L : ℝ) ^ 2 * α / ((L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2) :=
          (mul_div_mul_left α _ (by positivity)).symm
      _ ≤ εᵥ / ((L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2) :=
          div_le_div_of_nonneg_right hαε (by positivity)
      _ ≤ εᵥ / (L : ℝ) ^ (2 * (K - 0)) := div_le_div_of_nonneg_left hε0 (by positivity) h2
  exact ⟨hjK', fun p ↦ (hglob p).trans_eq (by rw [Nat.sub_zero])⟩

open Multiscale in
/-- **The extended tower is the complex tower on the blocks of every bond of the levels** (the
background of the rows of the straightened average: the extended map agrees with T. Bałaban's
average, CMP 109 (1987), 249, (0.10)–(0.12), along the tower on the two blocks of the bond): for
`N ≥ 2`, a multiscale geometry of depth `k ≤ K` separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, and a
special unitary field whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ εᵥ`: for a bond of
the level `j` at `y` along `μ`, the extended background of every link of a level `t ≥ K - j` with
both end points in the blocks of the coarse link `(towerIndex y, μ)` is the complex average of the
finest field. Four sites per direction on the level of the bond: the fold of its two blocks; below
that the finest plaquette bound holds on the whole torus. -/
theorem eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
        𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω,
      ∀ t, K - (c.1.1.1 : ℕ) ≤ t → t ≤ K →
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
        (towerIndex L N t (K - (c.1.1.1 : ℕ)) l.site =
            towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
          towerIndex L N t (K - (c.1.1.1 : ℕ)) l.site =
            towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1) →
        (towerIndex L N t (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
            towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
          towerIndex L N t (K - (c.1.1.1 : ℕ)) (l.site + Pi.single l.dir 1) =
            towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1) →
        Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
            (finestAverageTower L 𝓐 N K U t l)) =
          finestComplexAverage L N K t
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) l := by
  refine ((eventuallyChosenAt_extended_eq_finestComplexAverage_of_layer n).and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN 𝓐 k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU c
  by_cases h4 : 4 ≤ towerSize L N (K - (c.1.1.1 : ℕ))
  · obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
    have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
    have hjK : (j : ℕ) ≤ K := hjk.trans hkK
    have hy : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
      towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
        (by rw [Nat.sub_sub_self hjK]; exact hlb.1)
    have hsh : (L ^ (j : ℕ)) • (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)) =
        Pi.single μ ((L ^ (K - (K - (j : ℕ))) : ℕ) : ZMod (towerSize L N K)) := by
      rw [Nat.sub_sub_self hjK]
      funext ν
      rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
      split_ifs
      · exact Nat.smul_one_eq_cast _
      · exact smul_zero _
    have hy' : towerCorner L N K (K - j) (towerIndex L N K (K - j) y + Pi.single μ 1) =
        y + (L ^ (j : ℕ)) • (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)) := by
      rw [← towerIndex_add_single_pow (Nat.sub_le K j) y μ, ← hsh]
      refine towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j) ?_
      rw [Nat.sub_sub_self hjK, blockCorner_add_pow_smul_single (NeZero.pos L)
        ((pow_dvd_pow L hjk).trans hgeom.pow_dvd), hlb.1]
    rcases hlb.2.2.2.1 with hl | hl
    · exact @h.1 hinst hL N K _ hN k Ω hgeom.nested ϱ hϱ hsep U α hα hαε (K - j)
        (Nat.sub_le K j) h4 ⟨towerIndex L N K (K - j) y, μ⟩ y (Or.inl hy.symm)
        (le_of_eq (by rw [Nat.sub_sub_self hjK, hl])) fun p _ ↦ hU p
    · exact @h.1 hinst hL N K _ hN k Ω hgeom.nested ϱ hϱ hsep U α hα hαε (K - j)
        (Nat.sub_le K j) h4 ⟨towerIndex L N K (K - j) y, μ⟩ _ (Or.inr hy'.symm)
        (le_of_eq (by rw [Nat.sub_sub_self hjK, hl])) fun p _ ↦ hU p
  · obtain ⟨-, hglob⟩ := norm_plaquetteHolonomy_sub_one_le_of_levelBond_of_lt_four hL hN hkK
      hϱ hsep hα hαε hU c (lt_of_not_ge h4)
    intro t _ htK l _ _
    have hb := @h.2 hinst hL N K 0 _ hN U
      (fun p ↦ (hglob p).trans_eq (by rw [Nat.sub_zero])) t (Nat.zero_le t) htK
    exact congrFun hb l

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_rect_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_rect_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_layer

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_levelBond_of_lt_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_levelBond_of_lt_four

/-- info:
'LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_extended_eq_finestComplexAverage_of_isLevelBond
