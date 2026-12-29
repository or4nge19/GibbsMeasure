/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTowerDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJetLayer
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningLocality

/-!
# Plain complex tower domains from the plaquettes of a double block

The plain complex iterate on a link `c` of level `i` and its domain read the field only on the
determining links `𝖣_{K-i}(c)` (`complexLevelAverage_congr`; T. Bałaban, CMP 98 (1985), 17, p. 24
after (43)). Here the domain on `c` follows from a plaquette bound `ε L^{-2(K-i)}` on the
rectangle of the two blocks of `c` alone (CMP 98 (52) read on that rectangle).

* `eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base`,
  `eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base`,
  `eventuallyChosenAt_complexLevelAverageDefined_of_base`: the finest-class statements of
  `MemberTowerDomain` with the plaquette bound `ε L^{-2(K-i₀)}`, at the levels `i ≥ i₀`;
* `eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette`: the domain on `c` from the
  plaquettes internal to the rectangle of the two blocks of `c`, by the fold of the field onto
  that rectangle (`StepPullback`).
* `eventuallyChosenAt_complexLevelAverageDefined_of_layer`: the same on the layered class
  `α ℓ(p)⁻²` of a separated geometry, at a link with a fine corner of layer at least `K - i`;
* the `_of_four_le` forms of the last two: `N ≥ 2` and four sites per direction on the level of
  the link; the forms at `N ≥ 4` are their corollaries.
-/

@[expose] public section

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

section Sequence

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

/-- One-step domain clauses on the levels `m ≤ j < m + k` give the domain of the `k`-fold
complex average from the level `m + k` of a sequence satisfying the averaging recursion there. -/
theorem complexLevelAverageDefined_of_sequence_Ico
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ) (m k : ℕ)
    (hW : ∀ j, m ≤ j → j < m + k → W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (hdom : ∀ j, m ≤ j → j < m + k → ∀ c,
      W (j + 1) ∈ complexBlockAverageDomain A L (towerSize L N j) c) :
    ∀ c, complexLevelAverageDefined A L N m k (W (m + k)) c := by
  induction k with
  | zero => intro c; trivial
  | succ k ih =>
    intro c
    refine (complexLevelAverageDefined_succ m k _ c).2 ⟨?_, ?_⟩
    · intro l _
      exact hdom (m + k) (by omega) (by omega) l
    · have heq : complexBlockAverage L (towerSize L N (m + k)) (W (m + (k + 1))) =
          W (m + k) := (hW (m + k) (by omega) (by omega)).symm
      rw [heq]
      exact ih (fun j h₁ h₂ ↦ hW j h₁ (by omega)) (fun j h₁ h₂ ↦ hdom j h₁ (by omega)) c

end Sequence

/-- **CMP 98 (52)-(54) at the extended tower from the plaquette bound at the level `i₀`**: if
every finest plaquette is within `εᵥ L^{-2(K-i₀)}` of `1`, every plaquette of the level
`i ∈ [i₀, K]` (of side at least three) is within `2 εᵥ L^{-2(i-i₀)}` of `1`. -/
theorem eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K i₀ : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * (K - i₀))) →
          ∀ i, i₀ ≤ i → i ≤ K → 3 ≤ towerSize L N i →
            ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) (finestAverageTower L 𝓐 N K U i) p :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                  2 * εᵥ / (L : ℝ) ^ (2 * (i - i₀)) := by
  apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
    (Q := fun L rB εB εᵥ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K i₀ : ℕ) [NeZero N],
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap rB εB
          (thresholdOfTolerance (Fin 4) (Fin n) L εB) L
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U q :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * (K - i₀))) →
          ∀ i, i₀ ≤ i → i ≤ K → 3 ≤ towerSize L N i →
            ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
              ‖((plaquetteHolonomy (Pi.single · 1) (finestAverageTower L 𝓐 N K U i) p :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                  2 * εᵥ / (L : ℝ) ^ (2 * (i - i₀)))
  intro L hLp
  have : NeZero L := ⟨hLp.ne'⟩
  by_cases hL : 2 ≤ L
  · filter_upwards [eventually_isBlockAverage_torusSpecialUnitaryExtendedBlockAverageMap
      (ι := Fin 4) (n := Fin n) (L := L)] with rB hrB
    filter_upwards [hrB, self_mem_nhdsWithin] with εB hεB hεB₀
    let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
    have hω : 0 < ω :=
      mul_pos (inv_pos.2 (contourToleranceFactor_pos (ι := Fin 4) (n := Fin n) L)) hεB₀
    obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
      (hεB ω hω).exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
    have hbudget : 0 < min (ϖ₀ / 2) ((1 / 3) / (C₀ + 1)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hbudget] with εᵥ hεᵥ
    intro _ _ N K i₀ _ 𝓐 U hU i hi₀ hi hside p
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hL₀ : (0 : ℝ) < L := by positivity
    have hεϖ : 2 * εᵥ ≤ ϖ₀ := by
      have h := hεᵥ.2.trans_le (min_le_left _ _)
      linarith
    have hCε : C₀ * εᵥ ≤ 1 / 3 := by
      have h := (lt_div_iff₀ (by linarith : 0 < C₀ + 1)).1
        (hεᵥ.2.trans_le (min_le_right _ _))
      nlinarith [hεᵥ.1]
    let β := εᵥ / (L : ℝ) ^ (2 * (i - i₀))
    have hβ₀ : 0 ≤ β := div_nonneg hεᵥ.1.le (pow_nonneg hL₀.le _)
    have hβε : β ≤ εᵥ := div_le_self hεᵥ.1.le (one_le_pow₀ hL₁)
    have hquot : β / (L : ℝ) ^ (2 * (K - i)) = εᵥ / (L : ℝ) ^ (2 * (K - i₀)) := by
      dsimp only [β]
      rw [div_div, ← pow_add]
      congr 2
      omega
    have hp := H N K i hi hside hside U β hβ₀
      ((mul_le_mul_of_nonneg_left hβε hC₀).trans hCε)
      ((mul_le_mul_of_nonneg_left hβε zero_le_two).trans hεϖ) p
      (fun q _ ↦ by rw [hquot]; exact hU q)
    exact hp.1.trans (hp.2.trans_eq (by dsimp only [β]; ring))
  · refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ ↦ ?_
    intro _ h
    exact False.elim (hL h)

/-- **The extended tower is the plain complex tower from the plaquette bound at the level `i₀`**:
on the class `εᵥ L^{-2(K-i₀)}`, the actual extended background of every level `i ∈ [i₀, K]` is the
native plain complex average of the finest field. -/
theorem eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base
    (n : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K i₀ : ℕ) [NeZero N], 2 ≤ N →
        let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary
          (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
        let 𝒯 := finestAverageTower L 𝓐
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * (K - i₀))) →
          ∀ i, i₀ ≤ i → i ≤ K →
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ 𝒯 N K U i) =
              fun c ↦ finestComplexAverage L N K i
                (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) c := by
  let P := fun (L : ℕ) (rB εB εᵥ : ℝ) ↦ ∀ [NeZero L], 0 ≤ εᵥ ∧
    ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * εᵥ) →
        ∀ c,
          (torusSpecialUnitaryExtendedBlockAverageMap rB εB
            (thresholdOfTolerance (Fin 4) (Fin n) L εB) L N U c :
              Matrix (Fin n) (Fin n) ℂ) =
            (complexBlockAverage L N
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) c :
                Matrix (Fin n) (Fin n) ℂ)
  have HP : EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ @P L 𝔭.rBary 𝔭.εBary εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := P)
    intro L hLp
    have : NeZero L := ⟨hLp.ne'⟩
    filter_upwards
      [eventually_coe_torusSpecialUnitaryExtendedBlockAverageMap_eq_complexBlockAverage
        (ι := Fin 4) (n := Fin n) (L := L)] with rB hrB
    filter_upwards [hrB, self_mem_nhdsWithin] with εB hεB hεB₀
    let ω := thresholdOfTolerance (Fin 4) (Fin n) L εB
    have hω : 0 < ω :=
      mul_pos (inv_pos.2 (contourToleranceFactor_pos (ι := Fin 4) (n := Fin n) L)) hεB₀
    obtain ⟨κ, hκ, hκ₀⟩ := ((hεB ω hω).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT (half_pos hκ₀)] with εᵥ hεᵥ
    intro _
    refine ⟨hεᵥ.1.le, fun N _ U hU c ↦ hκ N U (fun p ↦ ?_) c⟩
    exact (hU p).trans (by linarith [hεᵥ.2])
  refine (HP.and
    (eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K i₀ _ hN 𝓐 𝒯 U hU i hi₀ hi
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  revert hi₀
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _
    funext c
    rw [finestComplexAverage_self]
    apply Units.ext
    change (𝒯 N K U K c : Matrix (Fin n) (Fin n) ℂ) = (U c : Matrix (Fin n) (Fin n) ℂ)
    exact congrArg (fun u : Matrix.specialUnitaryGroup (Fin n) ℂ ↦
      (u : Matrix (Fin n) (Fin n) ℂ))
        (finestAverage_self_apply_of_map U c (fun j ↦ 𝓐 (towerSize L N j)))
  | of_succ j hj ih =>
    intro hj₀
    have hrec : 𝒯 N K U j = 𝓐 (towerSize L N j) (𝒯 N K U (j + 1)) :=
      finestAverage_succ (by omega) U (fun j ↦ 𝓐 (towerSize L N j))
    have hcoarse :
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
          𝒯 N K U j) =
        complexBlockAverage L (towerSize L N j)
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
            𝒯 N K U (j + 1)) := by
      rw [hrec]
      funext c
      apply Units.ext
      apply (@h.1 hinst).2 (towerSize L N j) (𝒯 N K U (j + 1)) _ c
      intro p
      have hside : 3 ≤ towerSize L N (j + 1) := by
        rw [towerSize_eq]
        have hp : L ^ 1 ≤ L ^ (j + 1) :=
          pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
        simp only [pow_one] at hp
        nlinarith
      have hb := @h.2 hinst hL N K i₀ _ U hU (j + 1) (by omega) (by omega) hside p
      exact hb.trans (div_le_self (mul_nonneg zero_le_two (@h.1 hinst).1)
        (one_le_pow₀ hL₁))
    exact hcoarse.trans ((congrArg (complexBlockAverage L (towerSize L N j))
      (ih (by omega))).trans (finestComplexAverage_succ (by omega)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)).symm)

/-- **The plain complex domain at the levels above `i₀` from the plaquette bound at `i₀`**: on the
class `εᵥ L^{-2(K-i₀)}`, the native plain complex average from the finest level `K` to every level
`i ∈ [i₀, K]` is defined on every link (the actual extended backgrounds discharge every one-step
domain clause). -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_base (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K i₀ : ℕ) [NeZero N], 2 ≤ N →
        ∀ U : LevelField (Fin 4) (Fin n) L N K,
          (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
            ‖((plaquetteHolonomy (Pi.single · 1) U p :
              Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
                εᵥ / (L : ℝ) ^ (2 * (K - i₀))) →
          ∀ i (hi : i ≤ K), i₀ ≤ i →
            let Uc := cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
            ∀ c, complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ)
              L N i (K - i) Uc c := by
  let P := fun (L : ℕ) (εᵥ : ℝ) ↦ ∀ [NeZero L], 0 ≤ εᵥ ∧
    ∀ (N : ℕ) [NeZero N],
      ∀ U : LatticeLink (Fin 4 → ZMod (L * N)) (Fin 4) →
        Matrix.specialUnitaryGroup (Fin n) ℂ,
        (∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
          ‖((plaquetteHolonomy (Pi.single · 1) U p :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * εᵥ) →
        ∀ c, (Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) ∈
            complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ) L N c
  have HP : EventuallyChosenAt fun L _ εᵥ _ ↦ P L εᵥ := by
    apply EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv
      (Q := fun L _ _ εᵥ ↦ P L εᵥ)
    intro L hL
    have : NeZero L := ⟨hL.ne'⟩
    obtain ⟨δ, hδ, r, hr, C, _, H⟩ :=
      exists_analyticOnNhd_straighteningStep_of_plaquette_le
        (ι := Fin 4) (n := Fin n) (L := L)
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with εᵥ hεᵥ
    intro _
    refine ⟨hεᵥ.1.le, fun N _ U hU c ↦ ?_⟩
    have hb : ∀ p : LatticePlaquette (Fin 4 → ZMod (L * N)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1)
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘ U) p :
            unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ δ := by
      intro p
      rw [coe_plaquetteHolonomy_comp_toUnitary]
      exact (hU p).trans (by linarith [hεᵥ.2])
    exact ((H N (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘ U) hb).2 0
      (by simpa only [mem_ball_zero_iff, norm_zero] using hr)).1 c |>.1
  refine (HP.and
    ((eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base n).and
      (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n))).mono
        fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K i₀ _ hN U hU i hi hi₀ Uc c
  let 𝓐 := torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
    𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L
  let 𝒯 := finestAverageTower L 𝓐
  let Uu := Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U
  let W := fun j c ↦ finestComplexAverage L N K j Uu c
  have hrec (j : ℕ) (hj : j < K) :
      W j = complexBlockAverage L (towerSize L N j) (W (j + 1)) :=
    finestComplexAverage_succ (by omega) Uu
  have hdom (j : ℕ) (hj₀ : i₀ ≤ j) (hj : j < K) : ∀ c,
      W (j + 1) ∈ complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ)
        L (towerSize L N j) c := by
    have heq := @h.2.2 hinst hL N K i₀ _ hN U hU (j + 1) (by omega) (by omega)
    refine (congrArg (fun V : LatticeLink (Fin 4 → ZMod (L * towerSize L N j)) (Fin 4) →
      (Matrix (Fin n) (Fin n) ℂ)ˣ ↦ ∀ c, V ∈
        complexBlockAverageDomain (Matrix (Fin n) (Fin n) ℂ) L (towerSize L N j) c) heq).mp ?_
    apply (@h.1 hinst).2 (towerSize L N j) (𝒯 N K U (j + 1))
    intro p
    have hside : 3 ≤ towerSize L N (j + 1) := by
      rw [towerSize_eq]
      have hp : L ^ 1 ≤ L ^ (j + 1) :=
        pow_le_pow_right₀ (by omega : 1 ≤ L) (by omega)
      simp only [pow_one] at hp
      nlinarith
    have hb := @h.2.1 hinst hL N K i₀ _ U hU (j + 1) (by omega) (by omega) hside p
    exact hb.trans (div_le_self (mul_nonneg zero_le_two (@h.1 hinst).1)
      (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))))
  have hf := complexLevelAverageDefined_of_sequence_Ico W i (K - i)
    (fun j h₁ h₂ ↦ hrec j (by omega)) (fun j h₁ h₂ ↦ hdom j (by omega) (by omega)) c
  have htop : W K = Uu := funext fun l ↦ finestComplexAverage_self Uu l
  have hcast {s t : ℕ} (ht : s = t) : W s =
      cast (congrArg (fun q ↦ LatticeLink (Fin 4 → ZMod (towerSize L N q)) (Fin 4) →
        (Matrix (Fin n) (Fin n) ℂ)ˣ) ht.symm) (W t) := by subst ht; rfl
  rw [hcast (Nat.add_sub_cancel' hi), htop] at hf
  exact hf

/-- **The plain complex domain on one link from the plaquettes of its two blocks** (the domain
premise of T. Bałaban, CMP 99 (1985), 389, (3.115) on one link): for `N ≥ 2` and at least four
sites per direction on the level `i` of the link `c`, if every plaquette internal to the rectangle
`a + ∏_κ [0, q κ]` of the two blocks of `c` (`a` the fine corner of the block of `c.site`,
`q = 2 L^{K-i} - 1` along `c` and `L^{K-i} - 1` across) is within `εᵥ L^{-2(K-i)}` of `1`, the
plain complex average from the level `K` is defined on `c`. Nothing is assumed on the other
plaquettes. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
        ∀ (U : LevelField (Fin 4) (Fin n) L N K) (i : ℕ) (hi : i ≤ K), 4 ≤ towerSize L N i →
          ∀ c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4),
          (∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
            (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            ‖((plaquetteHolonomy (Pi.single · 1) U
              ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * (K - i))) →
          complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N i (K - i)
            (cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) c := by
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine ((eventuallyChosenAt_complexLevelAverageDefined_of_base n).and Hpos).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN U i hi hM4 c hloc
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
  have hVdom := @h.1 hinst hL N K i _ (by omega) V hV i hi le_rfl c
  -- the cast of a field along an equality of sides reads it through `castLink`
  have hgen : ∀ {a b : ℕ} (e : a = b)
      (F : LatticeLink (Fin 4 → ZMod a) (Fin 4) → (Matrix (Fin n) (Fin n) ℂ)ˣ)
      (l₀ : LatticeLink (Fin 4 → ZMod a) (Fin 4)),
      cast (congrArg (fun s ↦ LatticeLink (Fin 4 → ZMod s) (Fin 4) →
        (Matrix (Fin n) (Fin n) ℂ)ˣ) e) F (castLink a b l₀) = F l₀ := by
    intro a b e F l₀
    subst e
    rw [castLink_self]
    rfl
  have he : towerSize L N K = towerSize L N (i + (K - i)) := by rw [Nat.add_sub_cancel' hi]
  refine ((complexLevelAverage_congr (A := Matrix (Fin n) (Fin n) ℂ) i (K - i)
    (U := cast (levelFieldUnits_cast_eq L N hi)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V))
    (U' := cast (levelFieldUnits_cast_eq L N hi)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
    (c := c) fun l hl ↦ ?_).2).1 hVdom
  obtain ⟨l₀, rfl⟩ : ∃ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      castLink (towerSize L N K) (towerSize L N (i + (K - i))) l₀ = l :=
    ⟨castLink _ _ l, castLink_castLink he.symm l⟩
  obtain ⟨h1, h2⟩ := (castLink_mem_determiningLinks_iff hi c l₀).1 hl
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
  have hVU : V l₀ = U l₀ := by
    rw [hVdef, hl₀]
    exact (stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hj hjl)).trans
      (congrArg (fun x ↦ U ⟨x, l₀.dir⟩) (rectFold_add_natCast hq hj))
  exact (hgen he (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ V)
    l₀).trans ((congrArg (fun u ↦ Unitary.toUnits
      (Matrix.specialUnitaryGroup.toUnitary (n := Fin n) u)) hVU).trans
        (hgen he (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
          l₀).symm)

open Multiscale in
/-- **The plain complex domain on one link of a layered geometry** (the per-row domain premise of
`ward` on the layered plaquette class): for `N ≥ 2`, at least four sites per direction on the
level `i` of the link `c`, nested domains separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, a fine corner
`x₀` of `c` of layer at least `K - i`, and `L² α ≤ εᵥ`: if the plaquettes based within
`(d + 1) L^{K-i}` of `x₀` are within `α ℓ(p)⁻²` of `1`, the plain complex average from the level
`K` is defined on `c`. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ (i : ℕ) (hi : i ≤ K), 4 ≤ towerSize L N i →
      ∀ (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4))
        (x₀ : Fin 4 → ZMod (towerSize L N K)), (x₀ = towerCorner L N K i c.site ∨
          x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        torusDist x₀ p.site ≤ (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N i (K - i)
        (cast (levelFieldUnits_cast_eq L N hi)
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) c := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hΩ ϱ hϱ hsep U α hα hαε i hi hM4 c x₀ hx₀ hlay hU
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

/-- The case `N ≥ 4` of
`eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le` (every level then has
`4 ≤ L^i N` sites per direction). -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
        ∀ (U : LevelField (Fin 4) (Fin n) L N K) (i : ℕ) (hi : i ≤ K)
          (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4)),
          (∀ (j : Fin 4 → ℕ) (μ ν : Fin 4) (h : μ < ν),
            (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
            ‖((plaquetteHolonomy (Pi.single · 1) U
              ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
                Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
              εᵥ / (L : ℝ) ^ (2 * (K - i))) →
          complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N i (K - i)
            (cast (levelFieldUnits_cast_eq L N hi)
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) c := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le n).mono
    fun L _ _ _ h ↦ ?_
  intro hinst hL N K _ hN U i hi c hloc
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i)
  exact @h hinst hL N K _ (by omega) U i hi (by omega) c hloc

open Multiscale in
/-- The case `N ≥ 4` of
`eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le`. -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_layer (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ (i : ℕ) (hi : i ≤ K) (c : LatticeLink (Fin 4 → ZMod (towerSize L N i)) (Fin 4))
        (x₀ : Fin 4 → ZMod (towerSize L N K)), (x₀ = towerCorner L N K i c.site ∨
          x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        torusDist x₀ p.site ≤ (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N i (K - i)
        (cast (levelFieldUnits_cast_eq L N hi)
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) c := by
  refine (eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le n).mono
    fun L _ _ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hΩ ϱ hϱ hsep U α hα hαε i hi c x₀ hx₀ hlay hU
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i)
  exact @h hinst hL N K _ (by omega) k Ω hΩ ϱ hϱ hsep U α hα hαε i hi (by omega) c x₀ hx₀
    hlay hU
end LatticeGauge

/-- info:
'LatticeGauge.complexLevelAverageDefined_of_sequence_Ico'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.complexLevelAverageDefined_of_sequence_Ico

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_norm_plaquetteHolonomy_finestAverageTower_extended_le_of_base

/-- info:
'LatticeGauge.eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_base

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_layer

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_rect_plaquette_of_four_le

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le
