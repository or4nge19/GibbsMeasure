/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MeanContourFrameNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLinkGlobal
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowGauge

/-!
# The rows of the straightened average at a small field

At a special unitary field ALL of whose plaquettes are within `2 ε L^{-2j}` of `1` and ALL of
whose links are within `d L^j 2 ε L^{-2j}` of `1`, the levels `K - j < t ≤ K` of the extended
tower are near `1` on every link (`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette`
at the extended block average), equal to the complex tower, and the straightened iterate of
T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.19), at the averaged contour variables of CMP 109
(1987), 249, (0.10)–(0.12), from the level `K` to the level `K - j` is defined near the zero
form with every block of its derivative at most `3 L^{-3j}`
(`eventuallyChosenAt_exists_rowDerivative_of_small`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

/-- **The links of the levels at a small field, along the extended block average**, at the
constants of the order of choice (`IsBlockAverage.exists_norm_finestAverage_sub_one_le_of_plaquette`
at `eventuallyChosenAt_isBlockAverage_extended`). -/
theorem eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_plaquette (N : ℕ) :
    EventuallyChosenAt fun L 𝔭 _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ (N' K : ℕ) [NeZero N'], 3 ≤ L * N' →
      ∀ (U : LevelField (Fin 4) (Fin N) L N' K) (j : ℕ), j ≤ K →
      ∀ a : ℝ, 0 ≤ a → c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1 →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' K)) (Fin 4),
        ‖((U l : Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * a) →
      ∀ i, K - j < i → i ≤ K → ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N' i)) (Fin 4),
        ‖((finestAverage L N' i U l fun m (V : LevelField (Fin 4) (Fin N) L N' (m + 1)) ↦
            torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
              (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L N' m) V :
          Matrix.specialUnitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card (Fin 4) * (L : ℝ) ^ j * a) +
            c₁ * ((L : ℝ) ^ (2 * (K - i)) * a) :=
  (eventuallyChosenAt_isBlockAverage_extended N).mono fun L 𝔭 _ _ h ↦ by
    intro hL0 hL
    obtain ⟨c₀, c₁, h0, h1, H⟩ := (@h hL0).exists_norm_finestAverage_sub_one_le_of_plaquette hL
    exact ⟨c₀, c₁, h0, h1, fun N' K _ hN ↦ H N' K hN hN⟩

/-- The regime of `eventuallyChosenAt_exists_rowDerivative_of_small` from one product bound:
`ε B ≤ 1` with `B = 2 c₀ + 4 Θ (r⁻¹ + n + 1 + 2 r_st⁻¹ + κ) + 2 εᵥ⁻¹ + 1`. -/
theorem rowDerivative_regime {c₀ Θ r n rst κ εᵥ ε : ℝ} (hc₀ : 0 ≤ c₀) (hΘ : 0 ≤ Θ) (hr : 0 < r)
    (hn : 0 ≤ n) (hrst : 0 < rst) (hκ : 0 ≤ κ) (hεᵥ : 0 < εᵥ) (hε : 0 ≤ ε)
    (h : ε * (2 * c₀ + 4 * Θ * (r⁻¹ + n + 1 + 2 * rst⁻¹ + κ) + 2 * εᵥ⁻¹ + 1) ≤ 1) :
    c₀ * (2 * ε) ≤ 1 ∧ Θ * (2 * ε) ≤ r ∧ Θ * (2 * ε) ≤ 1 / 2 ∧ n * (Θ * (2 * ε)) ≤ 1 ∧
      2 * (Θ * (2 * ε)) < rst ∧ κ * (2 * (Θ * (2 * ε))) ≤ 1 ∧ 2 * ε ≤ εᵥ := by
  have hrinv : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hsinv : 0 ≤ rst⁻¹ := inv_nonneg.2 hrst.le
  have hvinv : 0 ≤ εᵥ⁻¹ := inv_nonneg.2 hεᵥ.le
  have hΘε : 0 ≤ Θ * ε := mul_nonneg hΘ hε
  have e1 : 2 * c₀ * ε ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + n + 1 + 2 * rst⁻¹ + κ), mul_nonneg hε hvinv]
  have e2 : 4 * (Θ * ε) * r⁻¹ ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ n + 1 + 2 * rst⁻¹ + κ), mul_nonneg hε hvinv, mul_nonneg hc₀ hε]
  have e3 : 4 * (Θ * ε) * n ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + 1 + 2 * rst⁻¹ + κ), mul_nonneg hε hvinv, mul_nonneg hc₀ hε]
  have e4 : 4 * (Θ * ε) ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + n + 2 * rst⁻¹ + κ), mul_nonneg hε hvinv, mul_nonneg hc₀ hε]
  have e5 : 8 * (Θ * ε) * rst⁻¹ ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + n + 1 + κ), mul_nonneg hε hvinv, mul_nonneg hc₀ hε]
  have e6 : 4 * (Θ * ε) * κ ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + n + 1 + 2 * rst⁻¹), mul_nonneg hε hvinv, mul_nonneg hc₀ hε]
  have e7 : 2 * ε * εᵥ⁻¹ ≤ 1 := by nlinarith [mul_nonneg hΘε (by positivity :
    (0 : ℝ) ≤ r⁻¹ + n + 1 + 2 * rst⁻¹ + κ), mul_nonneg hc₀ hε]
  refine ⟨by linarith, ?_, by linarith, by nlinarith, ?_, by nlinarith, ?_⟩
  · have := (mul_le_mul_of_nonneg_right e2 hr.le)
    rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, one_mul] at this
    linarith
  · have := (mul_le_mul_of_nonneg_right e5 hrst.le)
    rw [mul_assoc, inv_mul_cancel₀ hrst.ne', mul_one, one_mul] at this
    linarith
  · have := (mul_le_mul_of_nonneg_right e7 hεᵥ.le)
    rw [mul_assoc, inv_mul_cancel₀ hεᵥ.ne', mul_one, one_mul] at this
    exact this

/-- The complex average at a level written `K'` with `K' = K` is the cast of the field. -/
theorem finestComplexAverage_eq_cast {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N K K' : ℕ} (h : K' = K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) :
    (fun b ↦ finestComplexAverage L N K K' W b) =
      cast (congrArg (fun s ↦ LatticeLink (ι → ZMod (towerSize L N s)) ι → (Matrix n n ℂ)ˣ)
        h.symm) W := by
  subst h
  exact funext fun b ↦ finestComplexAverage_self W b

/-- **The rows of the straightened average at a small field**: far enough along the order of
choice, for `L ≥ 2` there is `ε₁ > 0` such that on every torus with `N ≥ 2`, for `j ≤ K` and
`0 ≤ ε ≤ ε₁`, if every plaquette of the special unitary field `W` is within `2 ε L^{-2j}` of `1`
and every link within `d L^j 2 ε L^{-2j}`, the straightened iterate from the level `K` to the
level `K - j` is defined at every link for all forms near `0`, and every block of its derivative
at `0` is at most `3 L^{-3j}`. -/
theorem eventuallyChosenAt_exists_rowDerivative_of_small (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (W : LevelField (Fin 4) (Fin n) L N K) (j : ℕ), j ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * ε / (L : ℝ) ^ (2 * j)) →
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((W l : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * (2 * ε / (L : ℝ) ^ (2 * j))) →
      (∀ᶠ a in 𝓝 (0 : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j)))))),
        ∀ c, straightenedIterateDefined L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) a c) ∧
      ∀ (c : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j))) (Fin 4))
        (e : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j))))) (Fin 4))
        (v : tracelessSubmodule (Fin n)),
        ‖fderiv ℂ (fun a ↦ straightenedIterate L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) a c) 0
            (Pi.single e v)‖ ≤ 3 * ((L : ℝ) ^ j)⁻¹ ^ 3 * ‖v‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have Hpos : EventuallyChosenAt fun _ _ εᵥ _ ↦ 0 < εᵥ :=
    EventuallyChosenAt.of_forall_pos_eventually_rBary_εBary_εv (Q := fun _ _ _ εᵥ ↦ 0 < εᵥ)
      fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ self_mem_nhdsWithin
  refine (((eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_plaquette n).and
    (eventuallyChosenAt_finestAverageTower_extended_eq_finestComplexAverage_of_base n)).and
      Hpos).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨c₀, c₁, hc₀, hc₁, H⟩ := @h.1.1 hinst hL
  have hεv : 0 < εᵥ := h.2
  obtain ⟨r, hr, hstep⟩ := exists_pos_straighteningStepDefined (ι := Fin 4) (n := Fin n) L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hrst : 0 < straighteningRadius (Fintype.card (Fin 4)) L := straighteningRadius_pos _ L
  have hK0 : 0 ≤ straighteningKernelConstant (Fintype.card (Fin 4)) L := by
    unfold straighteningKernelConstant
    positivity
  have hΘ0 : (0 : ℝ) ≤ Fintype.card (Fin 4) + c₁ := add_nonneg (Nat.cast_nonneg _) hc₁
  have hκ0 : 0 ≤ (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hK0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * c₀ + 4 * ((Fintype.card (Fin 4) : ℝ) + c₁) *
      (r⁻¹ + (Fintype.card (Fin n) : ℝ) + 1 +
        2 * (straighteningRadius (Fintype.card (Fin 4)) L)⁻¹ +
        (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L) + 2 * εᵥ⁻¹ + 1 :=
    ⟨_, rfl⟩
  have hs0 : 0 ≤ r⁻¹ + (Fintype.card (Fin n) : ℝ) + 1 +
      2 * (straighteningRadius (Fintype.card (Fin 4)) L)⁻¹ +
      (L : ℝ) ^ 3 * straighteningKernelConstant (Fintype.card (Fin 4)) L := by
    have h1 := inv_nonneg.2 hr.le
    have h2 := inv_nonneg.2 hrst.le
    have h3 : (0 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := Nat.cast_nonneg _
    linarith
  have hB0 : 0 < B := by
    rw [hB]
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΘ0) hs0
    have h2 := inv_nonneg.2 hεv.le
    linarith
  refine ⟨B⁻¹, inv_pos.2 hB0, ?_⟩
  intro N K _ hN W j hj ε hε0 hε hp hl
  have hεB : ε * B ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hε hB0.le
    rwa [inv_mul_cancel₀ hB0.ne'] at this
  rw [hB] at hεB
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := rowDerivative_regime hc₀ hΘ0 hr (Nat.cast_nonneg _)
    hrst hκ0 hεv hε0 hεB
  -- the levels of the extended tower
  have hLN : 3 ≤ L * N := by nlinarith
  have hpow : (0 : ℝ) < (L : ℝ) ^ (2 * j) := pow_pos hL0 _
  have ha0 : 0 ≤ 2 * ε / (L : ℝ) ^ (2 * j) := div_nonneg (by linarith) hpow.le
  have hLa : (L : ℝ) ^ (2 * j) * (2 * ε / (L : ℝ) ^ (2 * j)) = 2 * ε :=
    mul_div_cancel₀ _ hpow.ne'
  have hTb := H N K hLN W j hj _ ha0 (by rw [hLa]; exact g1) hp hl
  obtain ⟨hδle, hδsum⟩ := levelBound_le_and_sum_le hL hj (d := (Fintype.card (Fin 4) : ℝ))
    (Nat.cast_nonneg _) hc₁ (by linarith : (0 : ℝ) ≤ 2 * ε)
  -- the extended tower is the complex tower
  have hid := @h.1.2 hinst hL N K (K - j) _ hN W (fun p ↦ (hp p).trans (by
    rw [Nat.sub_sub_self hj]
    exact div_le_div_of_nonneg_right g7 hpow.le))
  -- the backgrounds
  have hWs : ∀ t < K - j + (K - (K - j)),
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
      complexBlockAverage L (towerSize L N t) (fun b ↦ finestComplexAverage L N K (t + 1)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) :=
    fun t ht ↦ finestComplexAverage_succ (by omega) _
  have hWt : ∀ t, K - j < t → t ≤ K →
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
      Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
        finestAverageTower L (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L) N K W t :=
    fun t ht htK ↦ (hid t ht.le htK).symm
  -- logarithms of the backgrounds
  have hX : ∀ t, ∃ Z : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N t)), K - j < t → t ≤ K →
      (fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) =
        expField (fun l ↦ (Z l : Matrix (Fin n) (Fin n) ℂ)) ∧
      ‖Z‖ ≤ 2 * ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j)))) := by
    intro t
    by_cases ht : K - j < t ∧ t ≤ K
    · obtain ⟨h0, h1⟩ := hδle t ht.1 ht.2
      have hη : (L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
          (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
            (2 * ε / (L : ℝ) ^ (2 * j))) ≤ ((Fintype.card (Fin 4) : ℝ) + c₁) * (2 * ε) := h1
      obtain ⟨Z, hZ1, hZ2⟩ := exists_form_eq_expField_of_norm_sub_one_le (Y := Fin 4 → ZMod
        (towerSize L N t)) (V := finestAverageTower L
          (torusSpecialUnitaryExtendedBlockAverageMap (ι := Fin 4) (n := Fin n)
          𝔭.rBary 𝔭.εBary (thresholdOfTolerance (Fin 4) (Fin n) L 𝔭.εBary) L) N K W t)
        (hη.trans g3) ((mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans g4)
        (fun l ↦ hTb t ht.1 ht.2 l)
      refine ⟨Z, fun _ _ ↦ ⟨(hWt t ht.1 ht.2).trans hZ1, ?_⟩⟩
      exact (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two h0)).2 hZ2
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ ht⟩
  choose X hXf using hX
  -- the domain near `0`
  have hkey : ∀ g : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r →
      ‖((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g) :
          (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r ∧
        ‖(↑(Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g))⁻¹ :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r := fun g hg ↦ by
    refine ⟨hg, ?_⟩
    rw [← map_inv Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary g),
      Unitary.val_toUnits_apply, CStarRing.norm_coe_unitary_inv_sub_one]
    exact hg
  have hWr : ∀ t, K - j < t → t ≤ K - j + (K - (K - j)) →
      ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N t)) (Fin 4),
      ‖((fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) l :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r ∧
      ‖(↑((fun b ↦ finestComplexAverage L N K t
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) l)⁻¹ :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ r := by
    intro t ht htK l
    have e := congrFun (hWt t ht (by omega)) l
    simp only [Function.comp_apply] at e
    beta_reduce
    rw [e]
    exact hkey _ (((hTb t ht (by omega) l).trans (hδle t ht (by omega)).2).trans g2)
  have hdef := eventually_straightenedIterateDefined_of_sequence hr hstep
    (fun t b ↦ finestComplexAverage L N K t
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) hWs
    (m := K - j) hWr (K - (K - j)) le_rfl
  have hWK := finestComplexAverage_eq_cast (L := L) (N := N)
    (show K - j + (K - (K - j)) = K by omega)
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)
  refine ⟨by rw [← hWK]; exact hdef, fun c e v ↦ ?_⟩
  have hbd := norm_fderiv_straightenedIterate_single_le_of_tower (m := K - j) (k := K - (K - j))
    (fun t b ↦ finestComplexAverage L N K t
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W) b) hWs X
    (β := fun t ↦ 2 * ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j)))))
    (fun t ht htK ↦ ((hXf t) ht (by omega)).1)
    (fun t ht htK ↦ ⟨((hXf t) ht (by omega)).2,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hδle t ht (by omega)).2 zero_le_two) g5⟩)
    hdef.self_of_nhds c e v
  rw [hWK] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  -- the constant
  have hsum := hδsum
  have hIoc : Ioc (K - j) (K - j + (K - (K - j))) = Ioc (K - j) K := by
    congr 1
    omega
  rw [hIoc, Nat.sub_sub_self hj, ← mul_sum, ← mul_sum]
  have hρ : (L : ℝ) * ((L : ℝ) ^ Fintype.card (Fin 4))⁻¹ = ((L : ℝ) ^ 3)⁻¹ := by
    rw [Fintype.card_fin]
    field_simp
  rw [hρ, inv_inv, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 3 j]
  have hexp : Real.exp ((L : ℝ) ^ 3 * (straighteningKernelConstant (Fintype.card (Fin 4)) L *
      (2 * ∑ t ∈ Ioc (K - j) K, ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
        (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
          (2 * ε / (L : ℝ) ^ (2 * j))))))) ≤ 3 := by
    have harg : (L : ℝ) ^ 3 * (straighteningKernelConstant (Fintype.card (Fin 4)) L *
        (2 * ∑ t ∈ Ioc (K - j) K, ((L : ℝ) ^ (K - t) * (Fintype.card (Fin 4) * (L : ℝ) ^ j *
          (2 * ε / (L : ℝ) ^ (2 * j))) + c₁ * ((L : ℝ) ^ (2 * (K - t)) *
            (2 * ε / (L : ℝ) ^ (2 * j)))))) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (zero_le_two (α := ℝ))) hK0)
        (pow_nonneg (Nat.cast_nonneg L) 3)
      refine hm.trans (le_of_eq_of_le ?_ g6)
      ring
    exact (Real.exp_le_exp.2 harg).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hpj : (0 : ℝ) ≤ ((L : ℝ) ^ (j * 3))⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_left hexp hpj).trans_eq (mul_comm _ _)

end LatticeGauge

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eventuallyChosenAt_exists_norm_finestAverage_extended_sub_one_le_of_plaquette

/-- info:
'LatticeGauge.rowDerivative_regime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.rowDerivative_regime

/-- info:
'LatticeGauge.finestComplexAverage_eq_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.finestComplexAverage_eq_cast

/-- info:
'LatticeGauge.eventuallyChosenAt_exists_rowDerivative_of_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_exists_rowDerivative_of_small
