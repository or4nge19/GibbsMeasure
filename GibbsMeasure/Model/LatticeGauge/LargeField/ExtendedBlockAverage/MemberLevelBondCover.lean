/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondEntry
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRead
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningCover
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowNear
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCoverField
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare
import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondNearLayer

/-!
# The fields `entry` and `near` of the rows at every `N ≥ 2`

The tori `(ℤ/L^K N)⁴` with `N ∈ {2, 3}` are covered by `(ℤ/L^K 2N)⁴` (`Abelian.torusReduce`). The
rows of the straightened average of a pulled-back field act on pulled-back vectors as the rows of
the field (`levelBond_mulVec_torusReduce`, from `fderiv_straightenedIterate_cast_torusReduce`), the
pulled-back geometry and field are in the layered plaquette class
(`sep_and_plaquette_filter_torusReduce`), and the line sums and ball sums transfer
(`levelLineSum_comp_torusReduce`, `sum_filter_dist_comp_torusReduce_le`). So the fields at `N ≥ 4`
give them at every `N ≥ 2`:

* `eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le` (`entry`);
* `eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le` (`near`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

open Multiscale Abelian in
open scoped _root_.Matrix in
/-- **The rows of the straightened average under a cover act on pulled-back vectors**: for
`N ∣ P`, `N ≥ 2`, the row of a bond of the levels over `(ℤ/L^K N)^ι` applied to `v` is the row of
the lifted bond for the pulled-back field applied to `v ∘ π`. -/
theorem levelBond_mulVec_torusReduce {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] [Fintype κ] {L N P K k : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)
    (hN : 2 ≤ N) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule n))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) (s : ℕ → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s (r.1.1.1.1 : ℕ) * b.repr (fderiv ℂ
        (fun a ↦ straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) V) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (Q' : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L P K))) L k
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j)) × κ)
      (((ι → ZMod (towerSize L P K)) × ι) × κ) ℂ)
    (hQ' : Q' = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L P K))) L k
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j)) × κ)
      (p : ((ι → ZMod (towerSize L P K)) × ι) × κ) ↦ s (r.1.1.1.1 : ℕ) * b.repr (fderiv ℂ
        (fun a ↦ straightenedIterate L P (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L P (Nat.sub_le K (r.1.1.1.1 : ℕ)))
            (fun l ↦ V ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) a
            ⟨towerIndex L P K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L P K)
          (towerSize L P (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (j : Fin (k + 1)) (y : ι → ZMod (towerSize L P K)) (μ : ι)
    (hlb : IsLevelBond univ L k Ω j (torusReduce ι (towerSize_dvd_towerSize h K) y) μ)
    (hlb' : IsLevelBond univ L k
      (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j)) j y μ)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (i : κ) :
    (Q *ᵥ v) (⟨⟨⟨j, torusReduce ι (towerSize_dvd_towerSize h K) y⟩, μ⟩, hlb⟩, i) =
      (Q' *ᵥ fun p ↦ v ((torusReduce ι (towerSize_dvd_towerSize h K) p.1.1, p.1.2), p.2))
        (⟨⟨⟨j, y⟩, μ⟩, hlb'⟩, i) := by
  have hm : 2 ≤ towerSize L N (K - (j : ℕ)) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
  rw [levelBond_mulVec_apply_eq_fderiv_straightenedIterate b V (fun c ↦ s (c.1.1.1 : ℕ)) Q hQ v
      _ i,
    levelBond_mulVec_apply_eq_fderiv_straightenedIterate b _ (fun c ↦ s (c.1.1.1 : ℕ)) Q' hQ' _
      _ i]
  exact congrArg (fun X ↦ s (j : ℕ) * b.repr X i)
    (fderiv_straightenedIterate_cast_torusReduce h (Nat.add_sub_cancel' (Nat.sub_le K (j : ℕ)))
      hm (levelFieldUnits_cast_eq L N (Nat.sub_le K (j : ℕ)))
      (levelFieldUnits_cast_eq L P (Nat.sub_le K (j : ℕ))) V b y μ v)

open Multiscale Abelian in
/-- **The layered plaquette class under a cover**: for `N ∣ P`, the pull-backs of a separated
multiscale geometry and of a field of the layered plaquette class are separated and in the
class. -/
theorem sep_and_plaquette_filter_torusReduce {n L N P K k : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (h : N ∣ P) {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))} {ϱ α : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LevelField (Fin 4) (Fin n) L N K)
    (hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) :
    (∀ j, 1 ≤ j → j < k →
      ∀ x ∉ univ.filter (torusReduce (Fin 4) (towerSize_dvd_towerSize h K) · ∈ Ω j),
      ∀ y ∈ univ.filter (torusReduce (Fin 4) (towerSize_dvd_towerSize h K) · ∈ Ω (j + 1)),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L P K)))).dist x y : ℝ)) ∧
    ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L P K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨torusReduce (Fin 4) (towerSize_dvd_towerSize h K) l.site, l.dir⟩) p :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        α / layerScale L k (fun j ↦ univ.filter
          (torusReduce (Fin 4) (towerSize_dvd_towerSize h K) · ∈ Ω j)) p.site ^ 2 := by
  refine ⟨fun j hj hjk x hx y hy ↦ ?_, fun p ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hx hy
    exact (hsep j hj hjk _ hx _ hy).trans_le
      (Nat.cast_le.2 (dist_torusReduce_le (towerSize_dvd_towerSize h K) x y))
  · rw [plaquetteHolonomy_comp_map (torusReduce (Fin 4) (towerSize_dvd_towerSize h K))
      (torusReduce_single (towerSize_dvd_towerSize h K)) U p]
    have e : layerScale L k (fun j ↦ univ.filter
        (torusReduce (Fin 4) (towerSize_dvd_towerSize h K) · ∈ Ω j)) p.site =
        layerScale L k Ω (torusReduce (Fin 4) (towerSize_dvd_towerSize h K) p.site) := by
      unfold layerScale
      rw [layer_filter_torusReduce]
    rw [e]
    exact hU _

open Multiscale Abelian in
open scoped _root_.Matrix in
/-- **The field `entry` of `IsLevelBondRows` for the rows of the straightened average on the
layered plaquette class at every `N ≥ 2`**: `eventuallyChosenAt_norm_levelBondRow_block_le_of_layer`
on the torus `(ℤ/L^K 2N)⁴` covering `(ℤ/L^K N)⁴`, the block of a row being the block of the lifted
row at the one lift of the link among the determining links (or `0`). -/
theorem eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n))), ∃ KQ : ℝ, 0 ≤ KQ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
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
  refine (eventuallyChosenAt_norm_levelBondRow_block_le_of_layer n).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ β ↦ ?_⟩
  obtain ⟨KQ, hKQ, HQ⟩ := H β
  refine ⟨KQ, hKQ, fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε hU Q hQ c x ↦ ?_⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  have hNP : N ∣ 2 * N := Dvd.intro_left 2 rfl
  have hK := towerSize_dvd_towerSize (L := L) hNP K
  obtain ⟨hsep', hU'⟩ := sep_and_plaquette_filter_torusReduce hNP hsep U hU
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L (2 * N) K)))
        L k (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) × κ)
        (((Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4) × κ) ℂ,
      Q' = Matrix.of (fun
        (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L (2 * N) K))) L k
          (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) × κ)
        (p : ((Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4) × κ) ↦
          (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
          (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
            straightenedIterate L (2 * N) (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
              (cast (levelFieldUnits_cast_eq L (2 * N) (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
                  fun l ↦ U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩))
                a ⟨towerIndex L (2 * N) K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
            (Pi.single (castLink (towerSize L (2 * N) K)
              (towerSize L (2 * N) (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) := ⟨_, rfl⟩
  have HC := HQ (2 * N) K (by omega) k _ (hgeom.filter_torusReduce hK) hkK ϱ hϱ hsep'
    (fun l ↦ U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩) α hα hαε hU' Q' hQ'
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hd : L ^ (j : ℕ) ∣ towerSize L N K := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hm : 2 ≤ towerSize L N (K - (j : ℕ)) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
  obtain ⟨y₀, hy₀⟩ := exists_torusReduce_eq hK y
  have hyR : torusReduce (Fin 4) hK (blockCorner L j y₀) = y := by
    rw [torusReduce_blockCorner hK hd, hy₀, hlb.1]
  subst hyR
  have hlb' : IsLevelBond univ L k (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) j
      (blockCorner L j y₀) μ := by
    have := (isLevelBond_filter_torusReduce_iff hK hgeom hjk univ (blockCorner L j y₀) μ).2 hlb
    simpa using this
  -- the block of the row is the sum of the blocks of the lifted row over the fibre of `x`
  have hcol : ∀ i i', Q (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i)
      (x, i') = ∑ x' ∈ univ.filter (fun x' : (Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4 ↦
        (torusReduce (Fin 4) hK x'.1, x'.2) = x),
        Q' (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) (x', i') := by
    intro i i'
    have h1 : Q (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i) (x, i') =
        (Q *ᵥ Pi.single (x, i') 1)
          (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i) := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [h1, levelBond_mulVec_torusReduce hNP hN (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (fun j ↦ (L : ℂ) ^ (4 * j)) Q hQ Q' hQ' j (blockCorner L j y₀) μ hlb hlb' _ i]
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, sum_filter]
    refine Fintype.sum_congr _ _ fun a ↦ ?_
    dsimp only
    split_ifs with hxa
    · rw [hxa, Finset.sum_eq_single i' (fun b _ hb ↦ by
        rw [Pi.single_eq_of_ne (fun he ↦ hb (congrArg Prod.snd he)), mul_zero])
        (fun hi ↦ absurd (mem_univ i') hi), Pi.single_eq_same, mul_one]
    · exact Finset.sum_eq_zero fun b _ ↦ by
        rw [Pi.single_eq_of_ne (fun he ↦ hxa (congrArg Prod.fst he)), mul_zero]
  -- the lifted row vanishes off the determining links
  have hD : ∀ x' : (Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4,
      ¬ ((towerIndex L (2 * N) K (K - (j : ℕ)) x'.1 =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) ∨
          towerIndex L (2 * N) K (K - (j : ℕ)) x'.1 =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) + Pi.single μ 1) ∧
        (towerIndex L (2 * N) K (K - (j : ℕ)) (x'.1 + Pi.single x'.2 1) =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) ∨
          towerIndex L (2 * N) K (K - (j : ℕ)) (x'.1 + Pi.single x'.2 1) =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) + Pi.single μ 1)) →
      (Matrix.of fun i i' : κ ↦ Q' (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) (x', i')) = 0 :=
    fun x' hx' ↦ levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem
      (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
        fun l ↦ U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩)
      (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q' hQ' ⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩ x' hx'
  by_cases hx₀ : ∃ x₀ ∈ univ.filter (fun x' : (Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4 ↦
      (torusReduce (Fin 4) hK x'.1, x'.2) = x),
      (towerIndex L (2 * N) K (K - (j : ℕ)) x₀.1 =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) ∨
          towerIndex L (2 * N) K (K - (j : ℕ)) x₀.1 =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) + Pi.single μ 1) ∧
        (towerIndex L (2 * N) K (K - (j : ℕ)) (x₀.1 + Pi.single x₀.2 1) =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) ∨
          towerIndex L (2 * N) K (K - (j : ℕ)) (x₀.1 + Pi.single x₀.2 1) =
            towerIndex L (2 * N) K (K - (j : ℕ)) (blockCorner L j y₀) + Pi.single μ 1)
  · obtain ⟨x₀, hx₀F, hx₀D⟩ := hx₀
    have huniq : ∀ x' ∈ univ.filter (fun x' : (Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4 ↦
        (torusReduce (Fin 4) hK x'.1, x'.2) = x), x' ≠ x₀ →
        (Matrix.of fun i i' : κ ↦ Q' (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) (x', i')) = 0 := by
      intro x' hx'F hne
      refine hD x' fun hx'D ↦ hne ?_
      have e : (torusReduce (Fin 4) hK x'.1, x'.2) = (torusReduce (Fin 4) hK x₀.1, x₀.2) :=
        (mem_filter.1 hx'F).2.trans (mem_filter.1 hx₀F).2.symm
      exact Prod.ext (eq_of_torusReduce_eq_of_towerIndex_mem_pair hNP (Nat.sub_le K (j : ℕ)) hm
        hx'D.1 hx₀D.1 (Prod.mk.inj e).1) (Prod.mk.inj e).2
    have hblk : (Matrix.of fun i i' : κ ↦
        Q (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i) (x, i')) =
        Matrix.of fun i i' : κ ↦ Q' (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) (x₀, i') := by
      ext i i'
      rw [Matrix.of_apply, Matrix.of_apply, hcol i i']
      refine Finset.sum_eq_single x₀ (fun b hb hne ↦ ?_) (fun h0 ↦ absurd hx₀F h0)
      have := congrFun₂ (huniq b hb hne) i i'
      simpa only [Matrix.of_apply, Matrix.zero_apply] using this
    rw [hblk]
    exact HC ⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩ x₀
  · have hblk : (Matrix.of fun i i' : κ ↦
        Q (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i) (x, i')) = 0 := by
      ext i i'
      rw [Matrix.of_apply, hcol i i', Matrix.zero_apply]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have := congrFun₂ (hD b fun hbD ↦ hx₀ ⟨b, hb, hbD⟩) i i'
      simpa only [Matrix.of_apply, Matrix.zero_apply] using this
    rw [hblk, _root_.norm_zero]
    exact mul_nonneg hKQ (pow_nonneg (Nat.cast_nonneg L) _)

open Multiscale Abelian in
open scoped _root_.Matrix in
/-- **The field `near` of `IsLevelBondRows` for the rows of the straightened average on the
layered plaquette class at every `N ≥ 2`**:
`eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer` at `q / 4` on the torus
`(ℤ/L^K 2N)⁴` covering `(ℤ/L^K N)⁴`; the rows and the line sums of the pulled-back vector are those
of the vector, and the ball sum of the pulled-back vector is at most `2^d` times that of the
vector. -/
theorem eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le
    (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
        (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0) (q : ℝ), 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 9 * (L : ℝ) ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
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
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
          ∀ v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
                  Matrix.tracelessAdjointColour β hβ hcβ
                    (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card (Fin 4) + 2) *
              ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
                ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                  (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2 := by
  refine (eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ cβ β hβ hcβ q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, H₀⟩ := H β hβ hcβ (q / 4) (by positivity)
  refine ⟨ε₀, hε₀, hε₀₁, fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU Q hQ c ↦ ?_⟩
  have : NeZero (2 * N) := ⟨by omega⟩
  have hNP : N ∣ 2 * N := Dvd.intro_left 2 rfl
  have hK := towerSize_dvd_towerSize (L := L) hNP K
  obtain ⟨hsep', hU'⟩ := sep_and_plaquette_filter_torusReduce hNP hsep U hU
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L (2 * N) K)))
        L k (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) × κ)
        (((Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4) × κ) ℂ,
      Q' = Matrix.of (fun
        (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L (2 * N) K))) L k
          (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) × κ)
        (p : ((Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4) × κ) ↦
          (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
          (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
            straightenedIterate L (2 * N) (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
              (cast (levelFieldUnits_cast_eq L (2 * N) (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
                  fun l ↦ U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩))
                a ⟨towerIndex L (2 * N) K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
            (Pi.single (castLink (towerSize L (2 * N) K)
              (towerSize L (2 * N) (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) := ⟨_, rfl⟩
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hd : L ^ (j : ℕ) ∣ towerSize L N K := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  obtain ⟨y₀, hy₀⟩ := exists_torusReduce_eq hK y
  have hyR : torusReduce (Fin 4) hK (blockCorner L j y₀) = y := by
    rw [torusReduce_blockCorner hK hd, hy₀, hlb.1]
  subst hyR
  have hlb' : IsLevelBond univ L k (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) j
      (blockCorner L j y₀) μ := by
    have := (isLevelBond_filter_torusReduce_iff hK hgeom hjk univ (blockCorner L j y₀) μ).2 hlb
    simpa using this
  obtain ⟨Wc, hW⟩ := H₀ (2 * N) K (by omega) k _ (hgeom.filter_torusReduce hK) hkK ϱ hϱ hsep' o
    ho ho' (fun l ↦ U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩) α hα hαε hU' Q' hQ'
    ⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩
  refine ⟨Wc, fun v ↦ ?_⟩
  have h1 : (fun i ↦ (Q *ᵥ v)
      (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i)) =
      fun i ↦ (Q' *ᵥ fun p ↦ v ((torusReduce (Fin 4) hK p.1.1, p.1.2), p.2))
        (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) :=
    funext fun i ↦ levelBond_mulVec_torusReduce hNP hN (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (fun j ↦ (L : ℂ) ^ (4 * j)) Q hQ Q' hQ' j (blockCorner L j y₀) μ hlb hlb' v i
  have h2 : (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
      Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ v)
        (⟨⟨⟨j, torusReduce (Fin 4) hK (blockCorner L j y₀)⟩, μ⟩, hlb⟩, i)) =
      fun i ↦ (levelLineSumMatrix univ o L k
        (fun i ↦ univ.filter (torusReduce (Fin 4) hK · ∈ Ω i)) (fun l ↦
          Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary
            (U ⟨torusReduce (Fin 4) hK l.site, l.dir⟩))) *ᵥ
          fun p ↦ v ((torusReduce (Fin 4) hK p.1.1, p.1.2), p.2))
        (⟨⟨⟨j, blockCorner L j y₀⟩, μ⟩, hlb'⟩, i) := by
    funext i
    rw [levelLineSumMatrix_mulVec, levelLineSumMatrix_mulVec]
    exact congrArg (fun w : EuclideanSpace ℂ κ ↦ w i)
      (levelLineSum_comp_torusReduce hK (NeZero.pos L) hd o (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) v
        (blockCorner L j y₀) μ).symm
  have h3 : ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L (2 * N) K)) × Fin 4 ↦
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L (2 * N) K)))).dist x.1
            (blockCorner L j y₀) : ℝ) ≤ (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (j : ℕ)),
        ‖euclideanField (fun p ↦ v ((torusReduce (Fin 4) hK p.1.1, p.1.2), p.2)) x‖ ^ 2 ≤
      ((2 ^ Fintype.card (Fin 4) : ℕ) : ℝ) *
        ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
          ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
            (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1
              (torusReduce (Fin 4) hK (blockCorner L j y₀)) : ℝ) ≤
                (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (j : ℕ)),
          ‖euclideanField v x‖ ^ 2 :=
    sum_filter_dist_comp_torusReduce_le hK (q := 2)
      (by rw [towerSize_eq, towerSize_eq]; ring) (blockCorner L j y₀)
      ((Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (j : ℕ)) (fun z ↦ ‖euclideanField v z‖ ^ 2)
      (fun _ ↦ sq_nonneg _)
  rw [h1, h2]
  refine (hW _).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left h3 (by positivity)) ?_)
  dsimp only
  push_cast [Fintype.card_fin]
  ring

end LatticeGauge

/-- info:
'LatticeGauge.levelBond_mulVec_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelBond_mulVec_torusReduce

/-- info:
'LatticeGauge.sep_and_plaquette_filter_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sep_and_plaquette_filter_torusReduce

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le
