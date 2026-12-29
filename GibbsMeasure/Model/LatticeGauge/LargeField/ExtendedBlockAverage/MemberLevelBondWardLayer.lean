/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondWard
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomainNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.ScalarTransportUnitary
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.TracelessDiagonal
public import GibbsMeasure.Model.LatticeGauge.SingleLink
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# `Q D G' R = 0` on the layered plaquette class

The two premises of `mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame` on the
layered class `α ℓ(p)⁻²` of a separated geometry: the plain complex domain on the coarse link of
every bond of the levels (`eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond`, from
the plaquettes of the double block) and the unitarity of the ordered scalar transports on every
cell (`eventuallyChosenAt_scalarTransport_mem_unitary_of_block_plaquette`, by the fold of the
field onto one block, and its layered form). Hence the field `ward` of the rows of the
straightened average at the mean-contour frame
(`eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer`; T. Bałaban, CMP 99
(1985), 389, (3.115), at the average of CMP 109 (1987), 249, (0.11)–(0.12)). The `_of_two_le` forms
take `N ≥ 2` (at the top level of a small torus the domain comes from the whole-torus plaquette
bound); the forms at `N ≥ 4` are their corollaries. Joint premises at a curved field of a
two-layer geometry:
`eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_witness`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

/-- **The ordered scalar transports of a block are unitary from the plaquettes of the block**: for
`N ≥ 2`, if every plaquette internal to the block of `z` of the level `i` is within
`εᵥ L^{-2(K-i)}` of `1`, the transports of depth `K - i` at the sites of the block are unitary
(the fold of the field onto the block has its complex tower in the special unitary matrices). -/
theorem eventuallyChosenAt_scalarTransport_mem_unitary_of_block_plaquette (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ (U : LevelField (Fin 4) (Fin n) L N K) (i : ℕ) (hi : i ≤ K)
          (z : Fin 4 → ZMod (towerSize L N i)),
          (∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν), (∀ κ, j κ ≤ L ^ (K - i) - 1) →
            j μ < L ^ (K - i) - 1 → j ν < L ^ (K - i) - 1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U
              ⟨towerCorner L N K i z + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * (K - i))) →
          ∀ x, towerIndex L N K i x = z →
            scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
              (castSite (Fin 4) (towerSize L N K) (towerSize L N (i + (K - i))) x) ∈
                unitary (Matrix (Fin n) (Fin n) ℂ) := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base
    n).and Hpos).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U i hi z hloc x hx
  have hL0 : 0 < L := NeZero.pos L
  have hM2 : 2 ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos hL0 i))
  have hn : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hq : ∀ ν, 2 * (fun _ : Fin 4 ↦ L ^ (K - i) - 1) ν < towerSize L N K := by
    intro ν
    have hs : 0 < L ^ (K - i) := pow_pos hL0 _
    have h2 : 2 * L ^ (K - i) ≤ towerSize L N K := by
      rw [hn, mul_comm 2]
      exact Nat.mul_le_mul_left _ hM2
    dsimp only
    omega
  obtain ⟨V, hVdef⟩ : ∃ V : LevelField (Fin 4) (Fin n) L N K, V = stepPullback (Pi.single · 1)
      (rectFold (towerCorner L N K i z) fun _ ↦ L ^ (K - i) - 1)
      (rectFoldSign (towerCorner L N K i z) fun _ ↦ L ^ (K - i) - 1) U := ⟨_, rfl⟩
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
    rcases plaquetteHolonomy_foldRect (a := towerCorner L N K i z) hq U p with
      hp | ⟨j, g, hj, h1, h2, hp | hp⟩
    · rw [hp, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact div_nonneg h.2.le (pow_nonneg (Nat.cast_nonneg L) _)
    · rw [hp, hconj]
      exact hloc j _ _ _ hj h1 h2
    · rw [hp, hconj, hinv]
      exact hloc j _ _ _ hj h1 h2
  have hmem (g : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      ((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g) : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.specialUnitaryGroup.toUnitary g).2
  refine scalarTransport_cast_mem_unitary_of_eqOn_block L N hi _
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) z
    (fun l h1 h2 ↦ ?_) (fun t ht₁ ht₂ l ↦ ?_) x hx
  · have hj : ∀ κ, (l.site κ - towerCorner L N K i z κ).val ≤ L ^ (K - i) - 1 := fun κ ↦
      Nat.le_sub_one_of_lt (val_sub_towerCorner_lt_of_towerIndex_eq hi h1 κ)
    have hjl : (l.site l.dir - towerCorner L N K i z l.dir).val < L ^ (K - i) - 1 :=
      val_sub_towerCorner_lt_sub_one_of_towerIndex_eq hi hM2 l h1 h2
    have hl₀ : l = ⟨towerCorner L N K i z + fun κ ↦
        (((l.site κ - towerCorner L N K i z κ).val : ℕ) : ZMod (towerSize L N K)), l.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    have hVU : V l = U l := by
      rw [hVdef, hl₀]
      exact (stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hj hjl)).trans
        (congrArg (fun x ↦ U ⟨x, l.dir⟩) (rectFold_add_natCast hq hj))
    exact (congrArg (fun g ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) g))
      hVU).symm
  · have heq := @h.1 hinst hL N K i _ hN V hV t ht₁.le ht₂
    exact (congrArg (fun W : (Matrix (Fin n) (Fin n) ℂ)ˣ ↦
      (W : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
        (congrFun heq l)).mp (hmem _)

open Multiscale in
/-- **The ordered scalar transports of a block are unitary on the layered plaquette class**: for
`N ≥ 2`, nested domains separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, a block of the level `i` whose
corner has layer at least `K - i`, and `L² α ≤ εᵥ`: if the plaquettes based within
`(d + 1) L^{K-i}` of the corner are within `α ℓ(p)⁻²` of `1`, the transports of depth `K - i` at
the sites of the block are unitary. -/
theorem eventuallyChosenAt_scalarTransport_mem_unitary_of_layer (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ (i : ℕ) (hi : i ≤ K) (z : Fin 4 → ZMod (towerSize L N i)),
        K - i ≤ layer k Ω (towerCorner L N K i z) →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        torusDist (towerCorner L N K i z) p.site ≤
          (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ x, towerIndex L N K i x = z →
        scalarTransport L N i (K - i) (cast (levelFieldUnits_cast_eq L N hi)
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          (castSite (Fin 4) (towerSize L N K) (towerSize L N (i + (K - i))) x) ∈
            unitary (Matrix (Fin n) (Fin n) ℂ) := by
  refine (eventuallyChosenAt_scalarTransport_mem_unitary_of_block_plaquette n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hΩ ϱ hϱ hsep U α hα hαε i hi z hlay hU
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω (towerCorner L N K i z) :=
    pow_le_pow_right₀ hL1 hlay
  have hε0 : 0 ≤ εᵥ := (mul_nonneg (by positivity) hα).trans hαε
  refine @h hinst hL N K _ hN U i hi z fun j μ ν hμν hj _ _ ↦ ?_
  have hj' : ∀ κ, j κ ≤ if κ = (⟨z, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4)).dir
      then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 := fun κ ↦ by
    have := hj κ
    split_ifs <;> omega
  have hd := torusDist_towerCorner_add_le hi
    (⟨z, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4)) (Or.inl rfl) j hj'
  have hd' : torusDist (towerCorner L N K i z) (towerCorner L N K i z +
      fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
      ((Fintype.card (Fin 4) : ℝ) + 1) * layerScale L k Ω (towerCorner L N K i z) :=
    hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
  refine (hU ⟨towerCorner L N K i z + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, hμν⟩
    hd).trans ?_
  have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
    (r := (Fintype.card (Fin 4) : ℝ) + 1) (by positivity) (by linarith) hd' hα
  refine hg.trans ?_
  have h1 : (L : ℝ) ^ (2 * (K - i)) ≤ layerScale L k Ω (towerCorner L N K i z) ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hs0.le hsx 2
  calc (L : ℝ) ^ 2 * α / layerScale L k Ω (towerCorner L N K i z) ^ 2 ≤
        εᵥ / layerScale L k Ω (towerCorner L N K i z) ^ 2 :=
        div_le_div_of_nonneg_right hαε (by positivity)
    _ ≤ εᵥ / (L : ℝ) ^ (2 * (K - i)) := div_le_div_of_nonneg_left hε0 (by positivity) h1

/-- **The plain complex domain on the coarse link of every bond of the levels** on the layered
plaquette class (`N ≥ 2`, separation `ϱ ≥ 2 (d + 1) L`, `L² α ≤ εᵥ`; the domain premise of the
field `ward` for the rows of the straightened average): at four sites per direction on the level of
the bond by the fold of the double block; below that the bond is at the top level `j = K = k` on a
torus of side at most `3 L^K`, every layer is at least `K - 1` by the separation, and the plaquette
bound `εᵥ L^{-2K}` on the whole torus gives the domain. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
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
        complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N (K - (c.1.1.1 : ℕ))
          (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ := by
  refine ((eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le n).and
    (eventuallyChosenAt_complexLevelAverageDefined_of_base n)).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU c
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hjK : (j : ℕ) ≤ K := hjk.trans hkK
  have hL0 : 0 < L := NeZero.pos L
  by_cases h4 : 4 ≤ towerSize L N (K - j)
  · have hy : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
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
  · -- a small torus: the bond is at the top level and every layer is at least `K - 1`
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
    exact @h.2 hinst hL N K 0 _ hN U hglob (K - j) (Nat.sub_le K j) (Nat.zero_le _)
      ⟨towerIndex L N K (K - j) y, μ⟩

/-- **`Q D G' R = 0` for the rows of the straightened average and the mean-contour frame on the
layered plaquette class, at `N ≥ 2`** (the field `ward` of `IsLevelBondRows`; T. Bałaban, CMP 99
(1985), 389, (3.115) at the average of CMP 109 (1987), 249, (0.11)–(0.12)): for `N ≥ 2`, a
multiscale geometry of depth `k ≤ K` separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, and a special
unitary field whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ εᵥ`. -/
theorem eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le
    (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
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
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
        (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0)
        (s : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω → ℂ)
        (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦ s r.1 *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
        ∀ a : ℝ,
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
            ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) *
          (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix
            (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
              ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ)
            (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} →
                (Fin 4 → ZMod (towerSize L N K)) × κ) *
          (multiscaleOperatorOn univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
              (layer k Ω c) x)) a)⁻¹ *
          multiscaleLandauProjection univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
              (layer k Ω c) x)) a = 0 := by
  refine ((eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le n).and
    (eventuallyChosenAt_scalarTransport_mem_unitary_of_layer n)).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU κ _ _ cβ β hβ hcβ s Q hQ a
  refine mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_meanContourFrame β hβ hcβ hgeom hkK
    (Matrix.specialUnitaryGroup.toUnitary ∘ U) s Q hQ
    (@h.1 hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU) (fun c x hc hx ↦ ?_) a
  have hlK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hcz : towerCorner L N K (K - layer k Ω c) (towerIndex L N K (K - layer k Ω c) c) = c :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _)
      (by rw [Nat.sub_sub_self hlK]; exact hc)
  have hlc : K - (K - layer k Ω c) ≤ layer k Ω (towerCorner L N K (K - layer k Ω c)
      (towerIndex L N K (K - layer k Ω c) c)) :=
    le_of_eq (by rw [hcz, Nat.sub_sub_self hlK])
  have hxz : towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c := by
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc] at hx
    rw [towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hlK]
    exact hx
  exact @h.2 hinst hL N K _ (by omega) k Ω hgeom.nested ϱ hϱ hsep U α hα hαε
    (K - layer k Ω c) (Nat.sub_le K _) (towerIndex L N K (K - layer k Ω c) c) hlc
    (fun p _ ↦ hU p) x hxz

/-- The case `N ≥ 4` of
`eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le`. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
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
        complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N (K - (c.1.1.1 : ℕ))
          (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le n).mono
    fun _ _ _ _ h ↦ ?_
  intro hinst hL N K _ hN
  exact @h hinst hL N K _ (by omega)

/-- The case `N ≥ 4` of
`eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le`. -/
theorem eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer (n : ℕ)
    [NeZero n] :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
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
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
        (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0)
        (s : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω → ℂ)
        (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦ s r.1 *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
        ∀ a : ℝ,
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
            ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) *
          (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix
            (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
              ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ)
            (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} →
                (Fin 4 → ZMod (towerSize L N K)) × κ) *
          (multiscaleOperatorOn univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
              (layer k Ω c) x)) a)⁻¹ *
          multiscaleLandauProjection univ L k Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
              (layer k Ω c) x)) a = 0 := by
  refine (eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le
    n).mono fun _ _ _ _ h ↦ ?_
  intro hinst hL N K _ hN
  exact @h hinst hL N K _ (by omega)


open Multiscale Matrix.specialUnitaryGroup Matrix.tracelessSelfAdjoint in
/-- **`ward` on the layered class at a curved field of a two-layer geometry** (`SU(2)`, `d = 4`,
`N ≥ 2`, `K ≥ 1`): the depth-one geometry of the block of the origin (the origin of layer `1`, a
site of layer `0`), the separation `ϱ = 2 (d + 1) L`, `α = εᵥ L^{-2}` and the field
`diag(e^{iθ}, e^{-iθ})`, `θ = εᵥ L^{-4}`, on the link `⟨0, 0⟩` and `1` elsewhere meet the premises
of `eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le` (at
`N ≥ 4` also those of `eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer`)
together, the Pauli basis meets the trace premise, and `Q D G' R = 0` holds for every orthogonal
basis.

Exercises: (iii) the field is curved (`U(∂p) ≠ 1` at the plaquette `⟨0, 0, 1⟩` of the cell of the
origin, stated); (i) premise satisfiability for the rest (the separation premise reads the levels
`1 ≤ j < k` and is vacuous at depth one). -/
theorem eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_witness :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N → 1 ≤ K →
      ∃ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))) (ϱ : ℝ)
        (U : LevelField (Fin 4) (Fin 2) L N K) (α : ℝ),
        IsMultiscaleGeometry L 1 Ω ∧ layer 1 Ω 0 = 1 ∧ (∃ y, layer 1 Ω y = 0) ∧
        2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ ∧
        (∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
        0 ≤ α ∧ (L : ℝ) ^ 2 * α ≤ εᵥ ∧
        (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α / layerScale L 1 Ω p.site ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧
        (∃ β : Module.Basis (Fin 3) ℝ (Matrix.tracelessSelfAdjoint (Fin 2)),
          ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace = if a = a' then 2 else 0) ∧
        ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
          (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
          (hβ : ∀ a a', ((β a : Matrix (Fin 2) (Fin 2) ℂ) * β a').trace =
            if a = a' then cβ else 0) (hcβ : cβ ≠ 0)
          (s : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω → ℂ)
          (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω × κ)
            (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
          Q = Matrix.of (fun
            (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L 1 Ω × κ)
            (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦ s r.1 *
              (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
                straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                  (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U))
                    a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
                (Pi.single (castLink (towerSize L N K)
                  (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                    ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
          ∀ a : ℝ,
          Q.submatrix id (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
              ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) *
            (torusDiffMatrix (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
              (Matrix.specialUnitaryGroup.toUnitary (U l)))).submatrix
              (Subtype.val : BondOn (univ : Finset (Fin 4 → ZMod (towerSize L N K))) κ →
                ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ)
              (Subtype.val : {x : (Fin 4 → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (Fin 4 → ZMod (towerSize L N K)))} →
                  (Fin 4 → ZMod (towerSize L N K)) × κ) *
            (multiscaleOperatorOn univ L 1 Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
                (layer 1 Ω c) x)) a)⁻¹ *
            multiscaleLandauProjection univ L 1 Ω (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
                (Matrix.specialUnitaryGroup.toUnitary (U l)))
              (cellKernelMatrix L 1 Ω (fun c x ↦ meanContourFrame L N β hβ hcβ
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin 2)) ∘ U)
                (layer 1 Ω c) x)) a = 0 := by
  have Hsmall : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ ∧ εᵥ < 1 :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ ∧ εᵥ < 1)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Ioo_mem_nhdsGT one_pos
  refine ((eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le
    2).and Hsmall).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN hK
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLK : L ≤ L ^ K :=
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ K := pow_le_pow_right₀ hL0 hK
  have hLn : L < towerSize L N K := by
    rw [towerSize_eq]
    nlinarith
  have hLd : L ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (dvd_pow_self L (by omega)) N
  have h2n : 2 ≤ towerSize L N K := by omega
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = εᵥ / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos h.2.1 (by positivity)
  have hαε : (L : ℝ) ^ 2 * α ≤ εᵥ := le_of_eq (by rw [hα]; field_simp)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact div_pos hα0 (by positivity)
  have hθα : θ ≤ α := by
    rw [hθ]
    exact div_le_self hα0.le (one_le_pow₀ hLR)
  have hαe : α ≤ εᵥ := by
    rw [hα]
    exact div_le_self h.2.1.le (one_le_pow₀ hLR)
  have hθπ : θ < Real.pi := by linarith [Real.pi_gt_three, h.2.2]
  obtain ⟨g, hg⟩ : ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, g = expI (diagonalSub 0 1 θ) :=
    ⟨_, rfl⟩
  have hgθ : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ := by
    rw [hg]
    exact (norm_expI_diagonalSub_sub_one_le 0 1 _).trans (abs_of_pos hθ0).le
  have hinv (P : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      ‖((P⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
        ‖(P : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
    have e := CStarRing.norm_coe_unitary_inv_sub_one (Matrix.specialUnitaryGroup.toUnitary P)
    rwa [← map_inv, Matrix.specialUnitaryGroup.coe_toUnitary,
      Matrix.specialUnitaryGroup.coe_toUnitary] at e
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLd
  obtain ⟨hl0, -, hy⟩ := layer_blockOfOrigin (ι := Fin 4) (by omega : 1 ≤ L) hLn
  have hsep : ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ (fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) j,
      ∀ y ∈ (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ) (j + 1),
      (2 * (Fintype.card (Fin 4) + 1) * L : ℝ) * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j h1 h2 ↦ absurd h2 (by omega)
  have hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
          (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
          p.site ^ 2 := by
    intro p
    have hθp : θ ≤ α / layerScale L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ)
        p.site ^ 2 := by
      rw [hθ]
      refine div_le_div_of_nonneg_left hα0.le (pow_pos (layerScale_pos hL0 _) 2) ?_
      refine pow_le_pow_left₀ (layerScale_pos hL0 _).le ?_ 2
      rw [layerScale]
      exact (pow_le_pow_right₀ hLR (layer_le _ _ _)).trans_eq (pow_one _)
    refine le_trans ?_ hθp
    rcases plaquetteHolonomy_mulSingle_eq_one_or_eq_or_eq_inv (Pi.single · 1)
      (pi_single_ne_zero h2n)
      (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g p with e | e | e
    · rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      exact hθ0.le
    · rw [e]
      exact hgθ
    · rw [e, hinv]
      exact hgθ
  have hcurv : plaquetteHolonomy (Pi.single · 1)
      (Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g)
      ⟨0, 0, 1, by decide⟩ ≠ 1 := by
    rw [plaquetteHolonomy_mulSingle_base (Pi.single · 1) (show (0 : Fin 4) < 1 by decide)
      (pi_single_ne_zero h2n 1), hg]
    exact expI_diagonalSub_ne_one (by decide) (by rwa [abs_of_pos hθ0])
      (by rwa [abs_of_pos hθ0])
  refine ⟨fun j ↦ if j = 1 then univ.filter
      (fun x : Fin 4 → ZMod (towerSize L N K) ↦ blockCorner L 1 x = 0) else univ,
    2 * (Fintype.card (Fin 4) + 1) * L,
    Pi.mulSingle (⟨0, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4)) g, α, hgeom,
    hl0, ⟨_, hy⟩, le_rfl, hsep, hα0.le, hαε, hU, hcurv,
    ⟨Matrix.pauliTracelessBasis, fun a a' ↦ by
      rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis]
      exact Matrix.trace_pauli_mul_pauli a a'⟩, ?_⟩
  intro κ _ _ cβ β hβ hcβ s Q hQ a
  exact @h.1 hinst hL N K _ hN 1 _ hgeom hK _ le_rfl hsep _ α hα0.le hαε hU κ _ _ cβ β hβ hcβ s
    Q hQ a

open Multiscale in
/-- **The rows of the straightened average are holomorphic derivatives on the layered class**
(`N ≥ 2`, separation `ϱ ≥ 2 (d + 1) L`, `L² α ≤ εᵥ`): at every bond of the levels the evaluated
iterate `a ↦ 𝒬_j(U; a)(c)` is holomorphic at `0` (the domain of
`eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le` and
`analyticAt_straightenedIterate_apply_zero`), so the rows read by the field `ward` are
derivatives. -/
theorem eventuallyChosenAt_analyticAt_straightenedIterate_of_isLevelBond (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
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
        AnalyticAt ℂ (fun a ↦ straightenedIterate L N (K - (c.1.1.1 : ℕ))
          (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU c
  exact analyticAt_straightenedIterate_apply_zero _ _ _
    (@h hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU c)

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_block_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_block_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_layer

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond

/-- info:
'LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer

/-- info:
'LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_witness

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le

/-- info:
'LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_layer_of_two_le

/-- info:
'LatticeGauge.eventuallyChosenAt_analyticAt_straightenedIterate_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_analyticAt_straightenedIterate_of_isLevelBond
