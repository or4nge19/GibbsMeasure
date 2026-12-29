/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefined
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitCounterexample

/-!
# (7) on the defined plaquettes for the data of a field, for every member of `IsBlockAverage`

T. Bałaban, CMP 102 (1985), 277–309; (7) on p. 278, with its explanation (Introduction), read on the
plaquettes where the print defines `(∂V)(p′)` (`MixedCurvatureSmallOnDefinedOf`), for the data of a
field on a domain sequence whose `Ω₀` need NOT be the torus, the averages by a member `𝓐` of
`IsBlockAverage`. Not at the flat background: the data of an arbitrary `SU(n)` field whose
plaquettes on `Ω₀` are small.

* `IsBlockAverage.exists_mixedCurvatureSmallOnDefinedOf_mixedData`: small plaquettes on `Ω₀` give
  the faithful condition at every `ε₁ > 2 L^{2m} θ` — CMP 98 Proposition 2 (53)/(54) TRANSFERRED
  to every member, level by level, on the plaquettes of `Λ_j`, `j ≥ 1`
  (`IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le`), and on the plaquettes of
  `Λ_0` whose four bonds are data, where the mixed holonomy is the plaquette holonomy of the
  field; witnesses at (0.4) and at the Lie mean.
* `exists_cube_nonflat_mixedCurvature_instance`: the hypotheses of these theorems are met with
  `Ω₀` a proper cube of the torus and a NON-FLAT field (one link of `SU(2)` near `1`), at any
  constants `C₀ ≥ 0`, `ϖ₀ > 0`; `IsBlockAverage.exists_nonflat_norm_mixedHolonomyOf_mixedData`:
  for every member the bound of (7) then holds at a plaquette whose mixed holonomy is not `1`.
  The instance populates `Λ_0` only (`Ω_j = ∅` for `j ≥ 1`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Member

variable {n : Type*} [Fintype n] [DecidableEq n] {L M₀ : ℕ} [NeZero L]

/-- **(7) on the defined plaquettes for the data of a field on a domain sequence, for every
member of `IsBlockAverage`** (CMP 102b (7) with its explanation, the hypothesis of Theorem 1, read
by `MixedCurvatureSmallOnDefinedOf`; CMP 98 Proposition 2 (53)/(54) TRANSFERRED to every member,
level by level; CMP 109 p. 263: "`|∂Ū^p − 1| < 2α₀′(L^nξ)²`"). Not at the flat background: `V` is
any `SU(n)` field of the finest torus. With the constants `C₀ ≥ 0`, `ϖ₀ > 0` of
`IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le` (chosen before the torus, the
depth, the domains and the field), on every domain sequence of separation `ϱ ≥ 2 d L` with `Ω₀`
ANY union of cubes, empty beyond `j = m`, whose populated levels have side `≥ M₀` and `≥ 3`, for
every field whose plaquettes on `Ω₀` (`LatticePlaquette.IsOn`) are within `θ` of `1`, with
`C₀ L^{2m} θ ≤ 1/3` and `2 L^{2m} θ ≤ ϖ₀`: the mixed data of `V` by `𝓐` satisfy (7) at every
`ε₁ > 2 L^{2m} θ` on every plaquette of `Λ_j`, `j ≥ 1` (the bound `a + 2 C₀ a² ≤ 5a/3`,
`a = L^{2j} θ ≤ L^{2m} θ`), and on every plaquette of `Λ_0` whose four bonds are data, where the
mixed holonomy is the plaquette holonomy of `V` (`≤ θ`). With `θ = α₀′ ξ²` this is the print's
`2 α₀′ (L^m ξ)²`. The full condition `MixedCurvatureSmallOf` does NOT follow when `Ω₀` is a proper
subset of the torus (`LargeField.not_forall_mixedCurvatureSmallOf_mixedData_of_flat`).

This is the SINGLE-SCALE form of CMP 109 p. 263 (one uniform `θ` on the plaquettes lying on `Ω₀`,
`ε₁ > 2 L^{2m} θ`), NOT the remark of CMP 102b Intro p. 278 ("by Proposition 2 [4] the
configuration V satisfies (7) with ε₁ = O(ε₀)", the layered class `ε₀ L^{-2j}` on `Ω_j`, uniform in
the depth): at `θ = ε₀` it loses the factor `L^{2m}`. -/
theorem IsBlockAverage.exists_mixedCurvatureSmallOnDefinedOf_mixedData
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      M₀ ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ ε₁ : ℝ, 2 * ((L : ℝ) ^ (2 * m) * θ) < ε₁ →
        LargeField.MixedCurvatureSmallOnDefinedOf Ω ε₁
          (fun i b ↦ LargeField.mixedData Ω V i b
            fun j (W : LevelField ι n L N (j + 1)) ↦
              𝓐 (towerSize L N j) W)
          (fun j (W : LevelField ι n L N (j + 1)) ↦
            𝓐 (towerSize L N j) W) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ := h𝓐.exists_norm_mixedHolonomyOf_mixedData_sub_one_le hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀,
    fun N _ K Mc ϱ Ω hΩ hϱ m hmK hm hM hM3 V θ hθ hCθ hϖθ hV ε₁ hε₁ i p hp hdef ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hX : 0 ≤ (L : ℝ) ^ (2 * m) * θ := by positivity
  have hθX : θ ≤ (L : ℝ) ^ (2 * m) * θ := le_mul_of_one_le_left hθ (one_le_pow₀ hL1)
  rcases Nat.lt_or_ge (i : ℕ) K with hlt | hge
  · have hKi : K - (i : ℕ) ≤ m := by
      by_contra hlt'
      push Not at hlt'
      have hempty := hm (K - i) hlt'
      rcases hp.1 with h | h | h | h <;> rw [hempty] at h <;> simp at h
    have hb := H N K Mc ϱ Ω hΩ hϱ m hmK hm hM hM3 V θ hθ hCθ hϖθ hV i p hp (Or.inl hlt)
    have ha : 0 ≤ (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ := by positivity
    have haX : (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ ≤ (L : ℝ) ^ (2 * m) * θ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hθ
    have hCa : C₀ * ((L : ℝ) ^ (2 * (K - (i : ℕ))) * θ) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left haX hC₀).trans hCθ
    generalize (L : ℝ) ^ (2 * (K - (i : ℕ))) * θ = a at hb ha haX hCa
    generalize (L : ℝ) ^ (2 * m) * θ = X at hX haX hε₁
    refine lt_of_le_of_lt hb ?_
    nlinarith [mul_le_mul_of_nonneg_right hCa ha]
  · have hiK : (i : ℕ) = K := le_antisymm (Nat.le_of_lt_succ i.isLt) hge
    have hall := hdef.resolve_left (by omega)
    obtain rfl : i = Fin.last K := Fin.ext hiK
    rw [LargeField.mixedHolonomyOf_mixedData_last_of_forall_mem (K := K) hall]
    exact lt_of_le_of_lt (hV p (LargeField.isOn_of_forall_mem_retainedBonds_last (K := K) hall))
      (by linarith)

/-- **Witness at the double-contour average (0.4) of CMP 109** (the member at `M₀ = 1`,
`isBlockAverage_torusSpecialUnitaryBlockAverageMap`): (7) on the defined plaquettes for the data
of a field on a domain sequence with any `Ω₀`, by the average (0.4). -/
theorem exists_mixedCurvatureSmallOnDefinedOf_mixedData_torusSpecialUnitaryBlockAverageMap
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      1 ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ ε₁ : ℝ, 2 * ((L : ℝ) ^ (2 * m) * θ) < ε₁ →
        LargeField.MixedCurvatureSmallOnDefinedOf Ω ε₁
          (fun i b ↦ LargeField.mixedData Ω V i b
            fun j (W : LevelField ι n L N (j + 1)) ↦
              torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W)
          (fun j (W : LevelField ι n L N (j + 1)) ↦
            torusSpecialUnitaryBlockAverageMap L (towerSize L N j) W) :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
    (L := L)).exists_mixedCurvatureSmallOnDefinedOf_mixedData hL

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at a threshold `ω` of `IsLieMeanThreshold`,
which exists at every rank `n ≥ 1`; `M₀ = 3`): (7) on the defined plaquettes for the data of a
field on a domain sequence with any `Ω₀`, by `lieMeanExtendedBlockAverageMap ω L`, the maps of the
steps of the existence leaf O6. -/
theorem exists_mixedCurvatureSmallOnDefinedOf_mixedData_lieMeanExtendedBlockAverageMap
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K Mc : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ m, m ≤ K → (∀ j, m < j → Ω j = ∅) →
      3 ≤ towerSize L N (K - m) → 3 ≤ towerSize L N (K - m) →
      ∀ (V : LevelField ι n L N K) (θ : ℝ), 0 ≤ θ → C₀ * ((L : ℝ) ^ (2 * m) * θ) ≤ 1 / 3 →
      2 * ((L : ℝ) ^ (2 * m) * θ) ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        q.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ θ) →
      ∀ ε₁ : ℝ, 2 * ((L : ℝ) ^ (2 * m) * θ) < ε₁ →
        LargeField.MixedCurvatureSmallOnDefinedOf Ω ε₁
          (fun i b ↦ LargeField.mixedData Ω V i b
            fun j (W : LevelField ι n L N (j + 1)) ↦
              lieMeanExtendedBlockAverageMap ω L (towerSize L N j) W)
          (fun j (W : LevelField ι n L N (j + 1)) ↦
            lieMeanExtendedBlockAverageMap ω L (towerSize L N j) W) :=
  IsBlockAverage.exists_mixedCurvatureSmallOnDefinedOf_mixedData
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT) hL

end Member

section Instance

/-- **The hypotheses of (7) for the data on a proper first domain are met by a non-flat field**
(the witness of `IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le` and
`IsBlockAverage.exists_mixedCurvatureSmallOnDefinedOf_mixedData` at `K = m = 0`). For directions
`μ < ν`, every block factor `L`, every torus of side `N ≥ 3` and any constants `C₀ ≥ 0`,
`ϖ₀ > 0`: the sequence with `Ω₀` the cube of side `2` at the origin and `Ω_j = ∅` for `j ≥ 1` is a
domain sequence at every separation, `Ω₀` is NOT the torus, and there are `θ > 0` with
`C₀ θ ≤ 1/3`, `2 θ ≤ ϖ₀` and an `SU(2)` field `V` (the identity except one link
`⟨0, μ⟩`, within `θ / 4` of `1` and different from `1`) whose plaquettes are all within `θ` of
`1`, and a plaquette `p` of `Λ_0` with its four corners in `Ω₀` at which `V(∂p) ≠ 1`; for every
family `A` of one-step maps the mixed holonomy of the data of `V` at `p` is `V(∂p)`. -/
theorem exists_cube_nonflat_mixedCurvature_instance {μ ν : ι} (hμν : μ < ν) {L N : ℕ}
    [NeZero L] [NeZero N] (hN : 3 ≤ N) {C₀ ϖ₀ : ℝ} (hC₀ : 0 ≤ C₀) (hϖ₀ : 0 < ϖ₀) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), (∀ ϱ, IsDomainSequence L N 0 2 ϱ Ω) ∧
      (∀ j, 0 < j → Ω j = ∅) ∧ Ω 0 ≠ Finset.univ ∧
      ∃ (V : LevelField ι (Fin 2) L N 0) (θ : ℝ), 0 < θ ∧ C₀ * θ ≤ 1 / 3 ∧ 2 * θ ≤ ϖ₀ ∧
        (∀ q : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ) ∧
        ∃ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
          LargeField.IsMixedPlaquette Ω (Fin.last 0) p ∧
          (∀ x ∈ p.corners (Pi.single · 1), x ∈ (Ω 0).image (towerIndex L N 0 (Fin.last 0))) ∧
          plaquetteHolonomy (Pi.single · 1) V p ≠ 1 ∧
          ∀ A : (j : ℕ) → LevelField ι (Fin 2) L N (j + 1) → LevelField ι (Fin 2) L N j,
            LargeField.mixedHolonomyOf Ω (fun i b ↦ LargeField.mixedData Ω V i b A) A
              (Fin.last 0) p = plaquetteHolonomy (Pi.single · 1) V p := by
  have hT : towerSize L N 0 = N := rfl
  have : Fact (1 < towerSize L N 0) := ⟨by omega⟩
  have h10 : (1 : ZMod (towerSize L N 0)) ≠ 0 := one_ne_zero
  have hνμ : ν ≠ μ := hμν.ne'
  obtain ⟨Ω, hΩ, hΩ0⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)),
      (∀ k, 1 ≤ k → Ω k = ∅) ∧ Ω 0 = Finset.univ.filter fun x ↦ ∀ κ, (x κ).val / 2 = 0 :=
    ⟨fun k ↦ if k = 0 then Finset.univ.filter fun x ↦ ∀ κ, (x κ).val / 2 = 0 else ∅,
      fun k hk ↦ by simp [show k ≠ 0 by omega], by simp⟩
  have hseq : ∀ ϱ, IsDomainSequence L N 0 2 ϱ Ω := fun ϱ ↦
    (LargeField.isDomainSequence_iff_of_forall_eq_empty hΩ).2 fun x y hxy hx ↦ by
      rw [hΩ0, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ y, fun κ ↦ (hxy κ).symm.trans (hx.2 κ)⟩
  have hin : ∀ x : ι → ZMod (towerSize L N 0), (∀ κ, x κ = 0 ∨ x κ = 1) → x ∈ Ω 0 := by
    intro x hx
    rw [hΩ0, Finset.mem_filter]
    refine ⟨Finset.mem_univ x, fun κ ↦ Nat.div_eq_of_lt ?_⟩
    rcases hx κ with h | h
    · rw [h, ZMod.val_zero]
      omega
    · rw [h, ZMod.val_one]
      omega
  have hs01 : ∀ κ κ' : ι,
      (Pi.single κ' (1 : ZMod (towerSize L N 0)) : ι → ZMod (towerSize L N 0)) κ = 0 ∨
      (Pi.single κ' (1 : ZMod (towerSize L N 0)) : ι → ZMod (towerSize L N 0)) κ = 1 := by
    intro κ κ'
    rcases eq_or_ne κ κ' with rfl | h
    · exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne h _)
  have hset : ∀ x : ι → ZMod (towerSize L N 0), x ∈ ({0, 0 + Pi.single μ 1, 0 + Pi.single ν 1,
      0 + Pi.single μ 1 + Pi.single ν 1} : Set (ι → ZMod (towerSize L N 0))) → x ∈ Ω 0 := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    refine hin x fun κ ↦ ?_
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [zero_add]
      exact hs01 κ μ
    · rw [zero_add]
      exact hs01 κ ν
    · rw [zero_add, Pi.add_apply]
      rcases eq_or_ne κ μ with rfl | h
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hμν.ne, add_zero]
        exact Or.inr rfl
      · rw [Pi.single_eq_of_ne h, zero_add]
        exact hs01 κ ν
  have hnu : Ω 0 ≠ Finset.univ := by
    intro h
    have hx : Pi.single μ ((2 : ℕ) : ZMod (towerSize L N 0)) ∈ Ω 0 := by
      rw [h]
      exact Finset.mem_univ _
    rw [hΩ0, Finset.mem_filter] at hx
    have h' := hx.2 μ
    rw [Pi.single_eq_same, ZMod.val_natCast_of_lt (show 2 < towerSize L N 0 by omega)] at h'
    norm_num at h'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (1 / (3 * (C₀ + 1))) (ϖ₀ / 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min (div_pos one_pos (by linarith)) (by linarith)
  have hθ1 : θ ≤ 1 / (3 * (C₀ + 1)) := by
    rw [hθ]
    exact min_le_left _ _
  have hθ2 : θ ≤ ϖ₀ / 2 := by
    rw [hθ]
    exact min_le_right _ _
  have hCθ : C₀ * θ ≤ 1 / 3 := by
    have h3 : (C₀ + 1) * θ ≤ 1 / 3 := by
      calc (C₀ + 1) * θ ≤ (C₀ + 1) * (1 / (3 * (C₀ + 1))) :=
            mul_le_mul_of_nonneg_left hθ1 (by linarith)
        _ = 1 / 3 := by
          rw [mul_one_div, div_eq_iff (show (3 * (C₀ + 1) : ℝ) ≠ 0 by intro h; linarith)]
          ring
    nlinarith
  obtain ⟨w, hw0, hwθ⟩ :=
    Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt (show 0 < θ / 4 by linarith)
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι (Fin 2) L N 0,
      V = fun l ↦ if l = ⟨0, μ⟩ then w else 1 := ⟨_, rfl⟩
  have hV1 : V ⟨0, μ⟩ = w := by
    rw [hV]
    simp
  have hVo : ∀ l, l ≠ ⟨0, μ⟩ → V l = 1 := fun l hl ↦ by
    rw [hV]
    exact ite_eq_right_iff.2 fun h ↦ absurd h hl
  have hVl : ∀ l, ‖((V l : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ / 4 := by
    intro l
    by_cases hl : l = ⟨0, μ⟩
    · rw [hl, hV1]
      exact hwθ.le
    · rw [hVo l hl, show ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = 1 from rfl, sub_self, norm_zero]
      linarith
  have hbound : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ θ := by
    intro q
    have h := norm_coe_squareHolonomy_sub_one_le (Pi.single · 1)
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l)) q.site q.dir1 q.dir2
    have hmap : Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) V q) =
        squareHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l))
          q.site q.dir1 q.dir2 := by
      simp only [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [← hmap] at h
    simp only [Matrix.specialUnitaryGroup.coe_toUnitary] at h
    linarith [hVl ⟨q.site, q.dir1⟩, hVl ⟨q.site + Pi.single q.dir1 1, q.dir2⟩,
      hVl ⟨q.site + Pi.single q.dir2 1, q.dir1⟩, hVl ⟨q.site, q.dir2⟩]
  have hne2 : (⟨Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hνμ (congrArg LatticeLink.dir h)
  have hne3 : (⟨Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) ≠ ⟨0, μ⟩ := by
    intro h
    have h' : (Pi.single ν (1 : ZMod (towerSize L N 0)) : ι → ZMod (towerSize L N 0)) ν =
        (0 : ι → ZMod (towerSize L N 0)) ν := congrFun (congrArg LatticeLink.site h) ν
    rw [Pi.single_eq_same, Pi.zero_apply] at h'
    exact h10 h'
  have hne4 : (⟨0, ν⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hνμ (congrArg LatticeLink.dir h)
  have hVp : plaquetteHolonomy (Pi.single · 1) V
      (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι) = w := by
    simp only [plaquetteHolonomy, squareHolonomy, zero_add]
    rw [hV1, hVo _ hne2, hVo _ hne3, hVo _ hne4]
    simp
  have hp : LargeField.IsMixedPlaquette Ω (Fin.last 0)
      (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι) := by
    unfold LargeField.IsMixedPlaquette
    exact ⟨Or.inl (Finset.mem_image.2 ⟨0, hin 0 fun κ ↦ Or.inl rfl, towerIndex_self _⟩),
      Or.inl rfl⟩
  have hall : ∀ b ∈ (⟨0, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι).links
      (Pi.single · 1), b ∈ retainedBonds L N 0 Ω (Fin.last 0) := fun b hb ↦
    mem_retainedBonds_of_isMixedPlaquette_of_mem_image (hseq 0) (Fin.val_last 0) hp hb
      (Or.inl (Finset.mem_image.2
        ⟨b.site, hset _ (endpoints_mem_corners hb).1, towerIndex_self _⟩))
  refine ⟨Ω, hseq, fun j hj ↦ hΩ j hj, hnu, V, θ, hθ0, hCθ, by linarith, hbound,
    ⟨0, μ, ν, hμν⟩, hp, fun x hx ↦ Finset.mem_image.2
      ⟨x, hset x (mem_cornerSet_of_mem_corners hx), towerIndex_self x⟩, ?_,
    fun A ↦ LargeField.mixedHolonomyOf_mixedData_last_of_forall_mem (K := 0) hall⟩
  intro h
  rw [hVp] at h
  subst h
  simp at hw0

variable {L M₀ : ℕ} [NeZero L]

/-- **The non-vacuous instance of (7) on a proper first domain, for every member** (`SU(2)`,
`K = m = 0`): with the constants `C₀`, `ϖ₀` of
`IsBlockAverage.exists_norm_mixedHolonomyOf_mixedData_sub_one_le`, on every torus of side
`N ≥ max M₀ 3` there are a domain sequence of separation `2 d L` with `Ω₀` a cube that is not the
torus, a field `V` whose plaquettes are within `θ > 0` of `1`, and a plaquette `p` of `Λ_0` with
`V(∂p) ≠ 1` at which the mixed holonomy of the data of `V` by `𝓐` is NOT `1` and is within
`θ + 2 C₀ θ²` of `1` — the theorem bounds a non-zero quantity. -/
theorem IsBlockAverage.exists_nonflat_norm_mixedHolonomyOf_mixedData
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))) (V : LevelField ι (Fin 2) L N 0) (θ : ℝ)
        (p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι),
        IsDomainSequence L N 0 2 (2 * (Fintype.card ι : ℝ) * L) Ω ∧ Ω 0 ≠ Finset.univ ∧
        0 < θ ∧ LargeField.IsMixedPlaquette Ω (Fin.last 0) p ∧
        plaquetteHolonomy (Pi.single · 1) V p ≠ 1 ∧
        0 < ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
            (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) (Fin.last 0) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ∧
        ‖((LargeField.mixedHolonomyOf Ω
            (fun i b ↦ LargeField.mixedData Ω V i b
              fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W)
            (fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W) (Fin.last 0) p :
          Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          θ + 2 * C₀ * θ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ := h𝓐.exists_norm_mixedHolonomyOf_mixedData_sub_one_le hL
  refine ⟨C₀, hC₀, fun N _ hM hN3 ↦ ?_⟩
  obtain ⟨Ω, hseq, hΩ, hnu, V, θ, hθ, hCθ, hϖθ, hbound, p, hp, hcorners, hnf, hA⟩ :=
    exists_cube_nonflat_mixedCurvature_instance (L := L) hμν hN3 hC₀ hϖ₀
  have hb := H N 0 2 (2 * (Fintype.card ι : ℝ) * L) Ω (hseq _) le_rfl 0 le_rfl hΩ hM hN3 V θ
    hθ.le (by simpa using hCθ) (by simpa using hϖθ) (fun q _ ↦ hbound q) (Fin.last 0) p hp
    (Or.inr hcorners)
  have hval := hA fun j (W : LevelField ι (Fin 2) L N (j + 1)) ↦ 𝓐 (towerSize L N j) W
  refine ⟨Ω, V, θ, p, hseq _, hnu, hθ, hp, hnf, ?_, by simpa using hb⟩
  rw [hval]
  exact norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hnf (Subtype.ext h))

end Instance

end LatticeGauge
