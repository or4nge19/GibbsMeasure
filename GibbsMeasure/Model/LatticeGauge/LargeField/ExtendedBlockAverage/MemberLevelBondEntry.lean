/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondSmall
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomainNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Model.LatticeGauge.CornerBoxFold
public import GibbsMeasure.Mathlib.Analysis.Matrix.BasisReprNorm
public import GibbsMeasure.Model.LatticeGauge.LargeField.TracelessComplexBasis
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare

/-!
# The blocks of the rows of the straightened average

The row of the straightened average of T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.19), at the
averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12), on a link `c` of the level
`K - j` reads the field only on the links of the double block of `c`. Fold the field onto the
box of side `2 L^j` at the fine corner of `c`, put the fold in the pulled-back axial gauge of the
box (`exists_cornerBoxFold_axialGauge`): every plaquette and every link of the result is small, so
`eventuallyChosenAt_exists_rowDerivative_of_small` bounds its row; the row of the field is that
row conjugated by unitaries (`fderiv_straightenedIterate_apply_gaugeTransform`,
`straightenedIterate_congr_field`). Hence every block of the derivative is at most `3 L^{-3j}`
(`eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- **The blocks of a row of the straightened average from the plaquettes of a box**: far enough
along the order of choice, for `L ≥ 2` there is `ε₁ > 0` such that on every torus with `N ≥ 2`,
for `j ≤ K` with four sites per direction on the level `K - j`, every link `c` of that level and
`0 ≤ ε ≤ ε₁`: if the plaquettes of the box of side `2 L^j` at the fine corner of `c` are within
`ε L^{-2j}` of `1`, every block of the derivative at `0` of `a ↦ 𝒬_j(U; a)(c)` is at most
`3 L^{-3j}`. -/
theorem eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube (n : ℕ)
    [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (j : ℕ), j ≤ K →
        4 ≤ towerSize L N (K - j) →
      ∀ (c : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j))) (Fin 4)) (ε : ℝ), 0 ≤ ε →
        ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        p.InCornerBox (towerCorner L N K (K - j) c.site) (2 * L ^ j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε / (L : ℝ) ^ (2 * j)) →
      ∀ (e : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j))))) (Fin 4))
        (v : tracelessSubmodule (Fin n)),
        ‖fderiv ℂ (fun a ↦ straightenedIterate L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a c) 0
            (Pi.single e v)‖ ≤ 3 * ((L : ℝ) ^ j)⁻¹ ^ 3 * ‖v‖ := by
  refine (eventuallyChosenAt_exists_rowDerivative_of_small n).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, fun N K _ hN U j hj hM4 c ε hε0 hε hU e v ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
  have hT2 : towerSize L N K = L ^ j * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  have hs0 : 0 < L ^ j := pow_pos hL0 j
  have hℓ : 2 * (2 * L ^ j - 1) < towerSize L N K := by
    rw [hT2]
    have := Nat.mul_le_mul_left (L ^ j) hM4
    omega
  have hpow : (0 : ℝ) < (L : ℝ) ^ (2 * j) := pow_pos hL0' _
  have hδ : 0 ≤ ε / (L : ℝ) ^ (2 * j) := div_nonneg hε0 hpow.le
  obtain ⟨V, hV⟩ : ∃ V : LevelField (Fin 4) (Fin n) L N K, V = stepPullback (Pi.single · 1)
      (rectFold (towerCorner L N K (K - j) c.site) fun _ ↦ 2 * L ^ j - 1)
      (rectFoldSign (towerCorner L N K (K - j) c.site) fun _ ↦ 2 * L ^ j - 1) U := ⟨_, rfl⟩
  obtain ⟨u, hWl, hWp, hVU, -, -⟩ := exists_cornerBoxFold_axialGauge
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hℓ (List.nodup_finRange 4)
    (fun μ ↦ List.mem_finRange μ) (towerCorner L N K (K - j) c.site) U hδ
    (fun p hp ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hU p hp)
  rw [← hV] at hWl hWp hVU
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup (Fin n) ℂ,
      g = u ∘ rectFold (towerCorner L N K (K - j) c.site) fun _ ↦ 2 * L ^ j - 1 := ⟨_, rfl⟩
  rw [← hg] at hWl hWp
  -- the gauged fold is small, so its row is bounded
  obtain ⟨hdefW, hbdW⟩ := H N K hN
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) j hj ε hε0 hε
    (fun p ↦ by
      have := hWp p
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      refine this.trans (div_le_div_of_nonneg_right (by linarith) hpow.le))
    (fun l ↦ by
      have := hWl l
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      refine this.trans (le_of_eq ?_)
      push_cast
      ring)
  have he : towerSize L N (K - j + (K - (K - j))) = towerSize L N K := by
    rw [show K - j + (K - (K - j)) = K by omega]
  -- the row of `U` is the row of the fold
  have hUV : (fun a ↦ straightenedIterate L N (K - j) (K - (K - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a c) =
      fun a ↦ straightenedIterate L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V)) a c := by
    have hgen : ∀ {a b : ℕ} (e : a = b)
        (F : LatticeLink (Fin 4 → ZMod a) (Fin 4) → (Matrix (Fin n) (Fin n) ℂ)ˣ)
        (l₀ : LatticeLink (Fin 4 → ZMod a) (Fin 4)),
        cast (congrArg (fun s ↦ LatticeLink (Fin 4 → ZMod s) (Fin 4) →
          (Matrix (Fin n) (Fin n) ℂ)ˣ) e) F (castLink a b l₀) = F l₀ := by
      intro a b e F l₀
      subst e
      rw [castLink_self]
      rfl
    funext a
    refine (straightenedIterate_congr_field (K - j) (K - (K - j)) (fun l hl ↦ ?_)
      fun _ _ ↦ rfl).1
    obtain ⟨l₀, rfl⟩ : ∃ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        castLink (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) l₀ = l :=
      ⟨castLink _ _ l, castLink_castLink he l⟩
    obtain ⟨h1, h2⟩ := (castLink_mem_determiningLinks_iff (Nat.sub_le K j) c l₀).1 hl
    have hj1 : ∀ κ, (l₀.site κ - towerCorner L N K (K - j) c.site κ).val ≤ 2 * L ^ j - 1 := by
      intro κ
      have h3 := val_sub_towerCorner_le_of_towerIndex (Nat.sub_le K j) (by omega) c h1 κ
      rw [Nat.sub_sub_self hj] at h3
      refine h3.trans ?_
      split_ifs <;> omega
    have hj2 : (l₀.site l₀.dir - towerCorner L N K (K - j) c.site l₀.dir).val < 2 * L ^ j - 1 := by
      have h3 := val_sub_towerCorner_lt_of_towerIndex (Nat.sub_le K j) (by omega) c l₀ h1 h2
      rw [Nat.sub_sub_self hj] at h3
      refine lt_of_lt_of_le h3 ?_
      split_ifs <;> omega
    have hl₀ : l₀ = ⟨towerCorner L N K (K - j) c.site + fun κ ↦
        (((l₀.site κ - towerCorner L N K (K - j) c.site κ).val : ℕ) :
          ZMod (towerSize L N K)), l₀.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    have hVU' : V l₀ = U l₀ := by
      rw [hl₀]
      exact hVU _ hj1 _ hj2
    exact (hgen he.symm
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) l₀).trans
      ((congrArg (fun w ↦ Unitary.toUnits
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) w)) hVU'.symm).trans
        (hgen he.symm
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) l₀).symm)
  rw [hUV]
  -- the fold is the gauged fold transformed back
  have hVW : (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary ∘ g⁻¹))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) := by
    have e1 := map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary) g⁻¹
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)
    rw [gaugeTransform_inv_gaugeTransform] at e1
    exact e1
  rw [hVW, cast_gaugeTransform he.symm]
  -- the gauge covariance of the row
  obtain ⟨w, hw⟩ : ∃ w : tracelessSubmodule (Fin n), w = tracelessConj (Fin n)
      (star ((cast (congrArg (fun s : ℕ ↦ (Fin 4 → ZMod s) → unitary (Matrix (Fin n) (Fin n) ℂ))
        he.symm) (Matrix.specialUnitaryGroup.toUnitary ∘ g⁻¹) e.site :
          unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) v := ⟨_, rfl⟩
  have hsingle : (fun l : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j)))))
      (Fin 4) ↦ tracelessConj (Fin n)
        ((cast (congrArg (fun s : ℕ ↦ (Fin 4 → ZMod s) → unitary (Matrix (Fin n) (Fin n) ℂ))
          he.symm) (Matrix.specialUnitaryGroup.toUnitary ∘ g⁻¹) l.site :
            unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)
        ((Pi.single e w : Form (Fin 4) (Fin n) _) l)) = Pi.single e v := by
    funext l
    by_cases hl : l = e
    · subst hl
      rw [Pi.single_eq_same, Pi.single_eq_same, hw, tracelessConj_tracelessConj_star]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
  have hcov := fderiv_straightenedIterate_apply_gaugeTransform (K - j) (K - (K - j))
    (cast (congrArg (fun s : ℕ ↦ (Fin 4 → ZMod s) → unitary (Matrix (Fin n) (Fin n) ℂ))
      he.symm) (Matrix.specialUnitaryGroup.toUnitary ∘ g⁻¹))
    (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)) c
    (hdefW.mono fun a ha ↦ ha c) (Pi.single e w)
  rw [hsingle] at hcov
  rw [hcov, norm_tracelessConj_unitary]
  refine (hbdW c e w).trans (le_of_eq ?_)
  rw [hw, ← Unitary.coe_star, norm_tracelessConj_unitary]

open Multiscale in
/-- **The field `entry` of `IsLevelBondRows` for the rows of the straightened average on the
layered plaquette class** (`N ≥ 4`): far enough along the order of choice, for `L ≥ 2` there is
`ε₁ > 0` and, for every real basis `β` of the traceless self-adjoint matrices, `K_Q ≥ 0` such
that for a multiscale geometry separated by `ϱ L^j`, `ϱ ≥ 9 L`, and a special unitary field whose
plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ ε₁`, the rows `Q = L^{4 j(c)} D` (`D` the
coordinates of the derivative at `0` of the evaluated straightened iterate) have every block at
most `K_Q L^{j(c)}`. -/
theorem eventuallyChosenAt_norm_levelBondRow_block_le_of_layer (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n))), ∃ KQ : ℝ, 0 ≤ KQ ∧
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 9 * (L : ℝ) ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
      ∀ (c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω)
        (x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
  refine (eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ β ↦ ?_⟩
  obtain ⟨Cβ, hCβ, HC⟩ := (tracelessComplexBasis β).exists_norm_of_repr_apply_le
  refine ⟨3 * Cβ, mul_nonneg (by norm_num) hCβ,
    fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU Q hQ c x ↦ ?_⟩
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjK : (j : ℕ) ≤ K := (Nat.le_of_lt_succ j.2).trans hkK
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hM4 : 4 ≤ towerSize L N (K - j) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
  have hy : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hlb.1)
  -- the plaquettes of the box from the layered class
  have hmapP : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) =
        plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U) q :=
    fun q ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hbox : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox (towerCorner L N K (K - j) (towerIndex L N K (K - j) y))
        (2 * L ^ (j : ℕ)) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ)) := by
    intro p hp
    have hd := torusDist_site_le_of_inCornerBox hp
    rw [hy] at hd
    have h4 : ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4 := by simp
    have h2 : (((2 * L ^ (j : ℕ) : ℕ)) : ℝ) = 2 * (L : ℝ) ^ (j : ℕ) := by push_cast; ring
    rw [h4, h2] at hd
    have hd' : torusDist p.site y ≤ (8 : ℝ) * (L : ℝ) ^ (j : ℕ) := by
      nlinarith [pow_pos hL0 (j : ℕ)]
    have key := Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond
      (A := Matrix (Fin n) (Fin n) ℂ)
      hgeom.nested hsep (NeZero.pos L) (by norm_num : (0 : ℝ) ≤ 8)
      (by linarith) (U := Matrix.specialUnitaryGroup.toUnitary ∘ U) hα
      (fun q ↦ by
        rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary]
        exact hU q) hlb p hd'
    rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary] at key
    rwa [← pow_mul, mul_comm (j : ℕ) 2] at key
  -- the blocks of the derivative
  have hD := H N K (by omega) U j hjK hM4 ⟨towerIndex L N K (K - j) y, μ⟩ ((L : ℝ) ^ 2 * α)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 2) hα) hαε hbox
  let T : tracelessSubmodule (Fin n) →ₗ[ℂ] tracelessSubmodule (Fin n) :=
    (fderiv ℂ (fun a ↦ straightenedIterate L N (K - (j : ℕ)) (K - (K - (j : ℕ)))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (j : ℕ)))
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
        a ⟨towerIndex L N K (K - (j : ℕ)) y, μ⟩) 0).toLinearMap.comp
      (LinearMap.single ℂ (fun _ ↦ tracelessSubmodule (Fin n))
        (castLink (towerSize L N K) (towerSize L N (K - (j : ℕ) + (K - (K - (j : ℕ)))))
          ⟨x.1, x.2⟩))
  have hT : ∀ X, ‖T X‖ ≤ 3 * ((L : ℝ) ^ (j : ℕ))⁻¹ ^ 3 * ‖X‖ := fun X ↦
    hD (castLink (towerSize L N K) (towerSize L N (K - (j : ℕ) + (K - (K - (j : ℕ)))))
      ⟨x.1, x.2⟩) X
  have hblock := HC T _ (by positivity) hT
  have hQb : (Matrix.of fun i i' : κ ↦ Q (⟨⟨⟨j, y⟩, μ⟩, hlb⟩, i) (x, i')) =
      ((L : ℂ) ^ (4 * (j : ℕ))) • Matrix.of fun i h : κ ↦
        (tracelessComplexBasis β).repr (T (tracelessComplexBasis β h)) i := by
    rw [hQ]
    ext i h
    rfl
  rw [hQb, norm_smul, norm_pow, Complex.norm_natCast]
  calc (L : ℝ) ^ (4 * (j : ℕ)) * ‖Matrix.of fun i h : κ ↦
        (tracelessComplexBasis β).repr (T (tracelessComplexBasis β h)) i‖ ≤
        (L : ℝ) ^ (4 * (j : ℕ)) * (Cβ * (3 * ((L : ℝ) ^ (j : ℕ))⁻¹ ^ 3)) :=
        mul_le_mul_of_nonneg_left hblock (by positivity)
    _ = 3 * Cβ * (L : ℝ) ^ (j : ℕ) := by
        have hLj : (L : ℝ) ^ (j : ℕ) ≠ 0 := (pow_pos hL0 _).ne'
        rw [show 4 * (j : ℕ) = (j : ℕ) * 4 from mul_comm _ _, pow_mul, inv_pow]
        have e : ((L : ℝ) ^ (j : ℕ)) ^ 4 * (((L : ℝ) ^ (j : ℕ)) ^ 3)⁻¹ = (L : ℝ) ^ (j : ℕ) := by
          rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero 3 hLj)]
          ring
        linear_combination (3 * Cβ) * e

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer
