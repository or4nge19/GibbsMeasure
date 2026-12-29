/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondCover
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondNearLayer
public import
  GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondWardLayer
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondWard
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainPlaquette

/-!
# The fields of the rows of a domain from the plaquettes of the domain

The four fields of `IsLevelBondRowsOn S` for the rows of the straightened average on the bonds
meeting `S ⊇ Ω₁`, assuming (3.35) only on the plaquettes of `S` (T. Bałaban, CMP 99 (1985), 389,
p. 396, `Ω₀ = S`). A row of level `0` does not read the field; a row of a positive level reads the
box of side `2 L^j` at its corner, whose plaquettes are plaquettes of `S`; on a torus with fewer
than four sites per direction on the level of a row, `S` is the whole torus.

* `straightenedIterate_congr_of_eq_zero`, `levelBond_apply_congr_of_eq_zero`: rows of level `0`;
* `mem_of_towerSize_lt_four`: the small tori;
* `norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem`,
  `exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_box`: the box of a row;
* `eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_mem` (`entry`),
  `eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_mem` (`near`),
  `eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem`,
  `eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem` (the premises of `ward`).
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

/-- **The straightened iterate of zero steps does not read the field**, at every expression `k`
of the number of steps with `k = 0`. -/
theorem straightenedIterate_congr_of_eq_zero {m k : ℕ} (hk : k = 0)
    (U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) :
    straightenedIterate L N m k U = straightenedIterate L N m k U' := by
  subst hk
  rfl

/-- **The ordered scalar transport of zero steps is `1`**, at every expression `k = 0`. -/
theorem scalarTransport_of_eq_zero {m k : ℕ} (hk : k = 0)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (x : ι → ZMod (towerSize L N (m + k))) : scalarTransport L N m k U x = 1 := by
  subst hk
  rfl

/-- **The complex iterate of zero steps is defined**, at every expression `k = 0`. -/
theorem complexLevelAverageDefined_of_eq_zero {A : Type*} [CStarAlgebra A] {m k : ℕ}
    (hk : k = 0) (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    complexLevelAverageDefined A L N m k U c := by
  subst hk
  trivial

end LatticeGauge.LargeField

namespace LatticeGauge.Multiscale

open LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {cβ : ℂ}

omit [Fintype κ] [DecidableEq κ] in
/-- **A row of level `0` does not read the field**: the rows of the straightened average at two
fields agree on every bond of the level `0` (the iterate of zero steps is the identity). -/
theorem levelBond_apply_congr_of_eq_zero {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule n))
    (V V' : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q Q' : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) V) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (hQ' : Q' = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) V') a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) (hc : (c.1.1.1 : ℕ) = 0)
    (i : κ) (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) : Q (c, i) p = Q' (c, i) p := by
  subst hQ hQ'
  simp only [Matrix.of_apply]
  rw [straightenedIterate_congr_of_eq_zero (L := L) (N := N) (m := K - (c.1.1.1 : ℕ))
    (k := K - (K - (c.1.1.1 : ℕ))) (by omega)
    (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ))) V)
    (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ))) V')]

end LatticeGauge.Multiscale

namespace LatticeGauge

open LargeField Multiscale

/-- **A bond of a positive level on a torus with fewer than four sites per direction on its level
fills `S`**: for `L, N ≥ 2`, nested domains separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, and `S ⊇ Ω₁`
separated from `Ω₁` by `ϱ`, a bond of the level `j ≥ 1` with `L^{K-j} N < 4` is at the top level
`j = K` on a torus of side at most `3 L^K`, so every site lies in `S`. -/
theorem mem_of_towerSize_lt_four {L N K k : ℕ} [NeZero L] [NeZero N] (hN : 2 ≤ N)
    {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))} (hkK : k ≤ K)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {ϱ : ℝ}
    (hϱ : 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    {S : Finset (Fin 4 → ZMod (towerSize L N K))} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hL : 2 ≤ L) {T : Finset (Fin 4 → ZMod (towerSize L N K))} {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) {y : Fin 4 → ZMod (towerSize L N K)} {μ : Fin 4}
    (hb : IsLevelBond T L k Ω j y μ) (h4 : towerSize L N (K - j) < 4)
    (x : Fin 4 → ZMod (towerSize L N K)) : x ∈ S := by
  have hL0 : 0 < L := NeZero.pos L
  have hKj : K - j = 0 := by
    by_contra hne
    have hLp : L ≤ L ^ (K - j) :=
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (K - j) := pow_le_pow_right₀ hL0 (by omega)
    rw [towerSize_eq] at h4
    nlinarith
  have hN3 : N ≤ 3 := by
    rw [towerSize_eq, hKj, pow_zero, one_mul] at h4
    omega
  obtain ⟨z, hz⟩ : ∃ z, layer k Ω z = j :=
    hb.2.2.2.1.elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩)
  refine mem_of_torusDist_le_of_one_le_layer hΩ hsep hS hSsep (z := z) (by omega) ?_
  have hd2 : torusDist z x ≤ 4 * ((towerSize L N K : ℝ) / 2) := by
    rw [torusDist]
    calc ∑ ν, (((z ν - x ν).valMinAbs.natAbs : ℕ) : ℝ) ≤
          ∑ _ν : Fin 4, ((towerSize L N K : ℝ) / 2) :=
        Finset.sum_le_sum fun ν _ ↦ by
          have h' : ((towerSize L N K / 2 : ℕ) : ℝ) ≤ (towerSize L N K : ℝ) / 2 :=
            Nat.cast_div_le
          exact (Nat.cast_le.2 (ZMod.natAbs_valMinAbs_le (z ν - x ν))).trans h'
      _ = 4 * ((towerSize L N K : ℝ) / 2) := by simp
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
  rw [hz, show j - 1 = K - 1 by omega]
  have hP : (0 : ℝ) < (L : ℝ) ^ (K - 1) := by positivity
  have h1 : 10 * (L : ℝ) * (L : ℝ) ^ (K - 1) ≤ ϱ * (L : ℝ) ^ (K - 1) :=
    mul_le_mul_of_nonneg_right hϱ' hP.le
  have h2 : (0 : ℝ) < (L : ℝ) * (L : ℝ) ^ (K - 1) := mul_pos (by positivity) hP
  linarith

open Multiscale in
/-- **One row of the straightened average from the plaquettes of its box**: the conclusion of
`exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer` for the link `(y, μ)` of the level `j`
(`y` a corner of side `L^j`, `4 ≤ L^{K-j} N`), assuming only that the plaquettes of the box of side
`2 L^j` at `y` are within `L² α L^{-2j}` of `1`. -/
theorem exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_box {n : ℕ} [NeZero n] {L : ℕ}
    [NeZero L] {ε₁ Cε : ℝ}
    (H : ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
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
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) -
          straightenedLinearization L N (K - j) (K - (K - j)) 1).restrictScalars ℝ)) : ℝ) ≤
        ((L : ℝ) ^ j)⁻¹ ^ 3 * (Real.exp (Cε * ε) - 1))
    {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {C C' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : tracelessSubmodule (Fin n),
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)‖ ≤ C * ‖X‖)
    (hC' : ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • tracelessComplexBasis β i‖ ≤ C' * ‖w‖)
    {N K : ℕ} [NeZero N] (hN : 2 ≤ N) {j : ℕ} (hjK : j ≤ K)
    (hM4 : 4 ≤ towerSize L N (K - j))
    {o : List (Fin 4)} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LevelField (Fin 4) (Fin n) L N K) {α : ℝ} (hα : 0 ≤ α) (hαε : (L : ℝ) ^ 2 * α ≤ ε₁)
    {y : Fin 4 → ZMod (towerSize L N K)} (hyb : blockCorner L j y = y) (μ : Fin 4)
    (hbox : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox y (2 * L ^ j) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * j)) :
    ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ,
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr
          ((((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4)) •
          fderiv ℂ (fun a ↦ straightenedIterate L N (K - j) (K - (K - j))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
            ⟨towerIndex L N K (K - j) y, μ⟩) 0
          (fun l ↦ ∑ i, v (((castLink (towerSize L N (K - j +
            (K - (K - j)))) (towerSize L N K) l).site, l.dir), i) •
              tracelessComplexBasis β i))) -
        (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (levelLineSum o L j (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) v y μ)‖ ^ 2 ≤
      (C * ((((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4)) *
          (((L : ℝ) ^ j)⁻¹ ^ 3 * (Real.exp (Cε * ((L : ℝ) ^ 2 * α)) - 1))) * C' +
        (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j *
          ((4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
            ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖) *
            (Fintype.card (Fin 4) * ((2 * L ^ j : ℕ) : ℝ) *
              ((L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * j)))) * (L : ℝ) ^ j) ^ 2 *
      (2 * Fintype.card (Fin 4) * (((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4))) *
      ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 y : ℝ) ≤
            (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j),
        ‖euclideanField v x‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hy : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hyb)
  have hT2 : towerSize L N K = L ^ (j : ℕ) * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have hs0 : 0 < L ^ (j : ℕ) := pow_pos (NeZero.pos L) _
  have hℓ : 2 * (2 * L ^ (j : ℕ) - 1) < towerSize L N K := by
    rw [hT2]
    have := Nat.mul_le_mul_left (L ^ (j : ℕ)) hM4
    omega
  have hpow : (0 : ℝ) < (L : ℝ) ^ (2 * (j : ℕ)) := pow_pos hL0 _
  have hε0 : 0 ≤ (L : ℝ) ^ 2 * α := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 2) hα
  have hδ : 0 ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ)) := div_nonneg hε0 hpow.le
  -- the fold of `U` onto the box and its axial gauge
  obtain ⟨V, hV⟩ : ∃ V : LevelField (Fin 4) (Fin n) L N K, V = stepPullback (Pi.single · 1)
      (rectFold y fun _ ↦ 2 * L ^ (j : ℕ) - 1)
      (rectFoldSign y fun _ ↦ 2 * L ^ (j : ℕ) - 1) U := ⟨_, rfl⟩
  obtain ⟨u, hWl, hWp, hVU, -, -⟩ := exists_cornerBoxFold_axialGauge
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hℓ (List.nodup_finRange 4)
    (fun μ ↦ List.mem_finRange μ) y U hδ
    (fun p hp ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hbox p hp)
  rw [← hV] at hWl hWp hVU
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup (Fin n) ℂ,
      g = u ∘ rectFold y fun _ ↦ 2 * L ^ (j : ℕ) - 1 := ⟨_, rfl⟩
  rw [← hg] at hWl hWp
  -- the small-field bound at the gauged fold
  obtain ⟨hdefW, hθW⟩ := H N K (by omega)
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) j hjK
    ((L : ℝ) ^ 2 * α) hε0 hαε
    (fun p ↦ by
      have := hWp p
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      exact this.trans (div_le_div_of_nonneg_right (by linarith) hpow.le))
    (fun l ↦ by
      have := hWl l
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      refine this.trans (le_of_eq ?_)
      push_cast
      ring)
  -- the fold agrees with `U` on the determining links of the row
  have hVU' : ∀ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      castLink (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) l₀ ∈
        determiningLinks L N (K - j) (K - (K - j)) ⟨towerIndex L N K (K - j) y, μ⟩ →
      V l₀ = U l₀ := by
    intro l₀ hl
    obtain ⟨h1, h2⟩ := (castLink_mem_determiningLinks_iff (Nat.sub_le K j) _ l₀).1 hl
    have hj1 : ∀ κ, (l₀.site κ - y κ).val ≤ 2 * L ^ (j : ℕ) - 1 := by
      intro κ
      have h3 := val_sub_towerCorner_le_of_towerIndex (Nat.sub_le K j) (by omega)
        (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j)))
          (Fin 4)) h1 κ
      dsimp only at h3
      rw [Nat.sub_sub_self hjK, hy] at h3
      refine h3.trans ?_
      split_ifs <;> omega
    have hj2 : (l₀.site l₀.dir - y l₀.dir).val < 2 * L ^ (j : ℕ) - 1 := by
      have h3 := val_sub_towerCorner_lt_of_towerIndex (Nat.sub_le K j) (by omega)
        (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j)))
          (Fin 4)) l₀ h1 h2
      dsimp only at h3
      rw [Nat.sub_sub_self hjK, hy] at h3
      refine lt_of_lt_of_le h3 ?_
      split_ifs <;> omega
    have hl₀ : l₀ = ⟨y + fun κ ↦ (((l₀.site κ - y κ).val : ℕ) : ZMod (towerSize L N K)),
        l₀.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl₀]
    exact hVU _ hj1 _ hj2
  -- the links of `U` in the gauge `g` on the box
  have hboxU : ∀ (z : Fin 4 → ZMod (towerSize L N K)) (ν : Fin 4),
      (∀ ν', (z ν' - y ν').val < 2 * L ^ (j : ℕ)) → (z ν - y ν).val + 1 < 2 * L ^ (j : ℕ) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨z, ν⟩ :
        Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        Fintype.card (Fin 4) * ((2 * L ^ (j : ℕ) : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ))) := by
    intro z ν hz hzν
    have hz' : z = y + fun κ ↦ (((z κ - y κ).val : ℕ) : ZMod (towerSize L N K)) := by
      funext κ
      simp
    have hUV : U ⟨z, ν⟩ = V ⟨z, ν⟩ := by
      rw [hz']
      exact (hVU _ (fun κ ↦ by have := hz κ; omega) _ (by omega)).symm
    have e : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨z, ν⟩ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V ⟨z, ν⟩ := by
      simp only [gaugeTransform_apply, hUV]
    rw [e]
    have := hWl ⟨z, ν⟩
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at this
  have hR : 2 * L ^ (j : ℕ) ≤ towerSize L N K := by omega
  refine ⟨Matrix.tracelessAdjointColour β hβ hcβ
    (star (Matrix.specialUnitaryGroup.toUnitary (g (castSite (Fin 4)
      (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K)
        (levelEmbedN L N (K - j + (K - (K - j))) (K - j) (towerIndex L N K (K - j) y))))) *
      Matrix.specialUnitaryGroup.toUnitary (g y)), fun v ↦ ?_⟩
  exact norm_levelBondRow_sub_levelLineSum_sq_le_of_cast β hβ hcβ hC0 hC hC'
    (Nat.add_sub_cancel' (Nat.sub_le K j)) (Nat.sub_sub_self hjK)
    (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) ho ho' U V g hyb μ hVU' hdefW hθW hR
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hδ) hboxU v


/-- **The plaquettes of the box of a bond of a positive level, from the plaquettes of `S`**: for
nested domains separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, `S ⊇ Ω₁` separated from `Ω₁` by `ϱ`, and
a special unitary field whose plaquettes of `S` are within `α ℓ(p)⁻²` of `1`, the plaquettes of
the box of side `2 L^j` at the corner of a bond of the level `j ≥ 1` are within `L² α L^{-2j}`
of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem {n L N K k : ℕ} [NeZero L]
    [NeZero N] {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {ϱ : ℝ}
    (hϱ : 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    {S : Finset (Fin 4 → ZMod (towerSize L N K))} (hS : Ω 1 ⊆ S)
    (hSsep : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
      (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LevelField (Fin 4) (Fin n) L N K) {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
        ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2)
    {T : Finset (Fin 4 → ZMod (towerSize L N K))} {j : ℕ} (hj1 : 1 ≤ j)
    {y : Fin 4 → ZMod (towerSize L N K)} {μ : Fin 4} (hb : IsLevelBond T L k Ω j y μ)
    (p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4))
    (hp : p.InCornerBox y (2 * L ^ j)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * j) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hmapP : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) =
        plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U) q :=
    fun q ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hd := torusDist_site_le_of_inCornerBox hp
  have h4 : ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4 := by simp
  have h2 : (((2 * L ^ j : ℕ)) : ℝ) = 2 * (L : ℝ) ^ j := by push_cast; ring
  rw [h4, h2] at hd
  have hd' : torusDist p.site y ≤ (8 : ℝ) * (L : ℝ) ^ j := by
    nlinarith [pow_pos hL0 j]
  have hϱ' : ((8 : ℝ) + 2) * L ≤ ϱ := by
    have := hϱ
    simp only [Fintype.card_fin] at this
    push_cast at this
    linarith
  have key := Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_mem
    (A := Matrix (Fin n) (Fin n) ℂ) hΩ hsep (NeZero.pos L) (by norm_num) hϱ' hS hSsep
    (U := Matrix.specialUnitaryGroup.toUnitary ∘ U) hα
    (fun q hq ↦ by
      rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary]
      exact hU q hq) hj1 hb p hd'
  rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary] at key
  rwa [← pow_mul, mul_comm j 2] at key

open scoped _root_.Matrix in
/-- **The field `entry` from the plaquettes of a domain**: the conclusion of
`eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le` for every bond of the levels,
at `ϱ ≥ 2 (d + 1) L`, with the plaquette bound `α ℓ(p)⁻²` only on the plaquettes of a domain
`S ⊇ Ω₁` separated from `Ω₁` by `ϱ` (T. Bałaban, CMP 99 (1985), 389, (3.35) on `Ω₀ = S`). -/
theorem eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_mem (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n))), ∃ KQ : ℝ, 0 ≤ KQ ∧
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₁ →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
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
  refine ((eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_two_le n).and
    (eventuallyChosenAt_norm_fderiv_straightenedIterate_single_le_of_cube n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, H⟩ := @h.1 hinst hL
  obtain ⟨ε₂, hε₂, Hc⟩ := @h.2 hinst hL
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {κ} _ _ β ↦ ?_⟩
  obtain ⟨KQ, hKQ, HQ⟩ := H β
  obtain ⟨Cβ, hCβ, HC⟩ := (tracelessComplexBasis β).exists_norm_of_repr_apply_le
  refine ⟨max KQ (3 * Cβ), le_max_of_le_left hKQ,
    fun N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε S hS hSsep hU Q hQ c x ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hα₁ : (L : ℝ) ^ 2 * α ≤ ε₁ := hαε.trans (min_le_left _ _)
  have hα₂ : (L : ℝ) ^ 2 * α ≤ ε₂ := hαε.trans (min_le_right _ _)
  have hϱ9 : 9 * (L : ℝ) ≤ ϱ := by
    have := hϱ
    simp only [Fintype.card_fin] at this
    push_cast at this
    linarith
  have hKL : KQ * (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ max KQ (3 * Cβ) * (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL0.le _)
  have hjK : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hkK
  rcases Nat.eq_zero_or_pos (c.1.1.1 : ℕ) with hj0 | hj1
  · -- level `0`: the row of the flat field
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K)))
        L k Ω × κ) (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ, Q₁ = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
                    (1 : LevelField (Fin 4) (Fin n) L N K)))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) := ⟨_, rfl⟩
    have hflat : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) (1 : LevelField (Fin 4) (Fin n) L N K) p :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2 := fun p ↦ by
      have e : plaquetteHolonomy (Pi.single · 1) (1 : LevelField (Fin 4) (Fin n) L N K) p = 1 := by
        simp [plaquetteHolonomy, squareHolonomy]
      rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      positivity
    have hrow : (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) =
        Matrix.of fun i i' : κ ↦ Q₁ (c, i) (x, i') := by
      ext i i'
      exact Multiscale.levelBond_apply_congr_of_eq_zero (tracelessComplexBasis β) _ _
        (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q Q₁ hQ hQ₁ c hj0 i (x, i')
    rw [hrow]
    exact (HQ N K hN k Ω hgeom hkK ϱ hϱ9 hsep 1 α hα hα₁ hflat Q₁ hQ₁ c x).trans hKL
  by_cases h4 : 4 ≤ towerSize L N (K - (c.1.1.1 : ℕ))
  · -- a positive level with four sites per direction: the box of the row
    have hy : towerCorner L N K (K - (c.1.1.1 : ℕ)) (towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2)
        = c.1.1.2 :=
      towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _)
        (by rw [Nat.sub_sub_self hjK]; exact c.2.1)
    have hD := Hc N K hN U (c.1.1.1 : ℕ) hjK h4
      ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ ((L : ℝ) ^ 2 * α)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 2) hα) hα₂
      (fun p (hp : p.InCornerBox (towerCorner L N K (K - (c.1.1.1 : ℕ))
          (towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2)) (2 * L ^ (c.1.1.1 : ℕ))) ↦
        norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem hgeom.nested hϱ hsep
          hS hSsep U hα hU hj1 c.2 p (hy ▸ hp))
    let T : tracelessSubmodule (Fin n) →ₗ[ℂ] tracelessSubmodule (Fin n) :=
      (fderiv ℂ (fun a ↦ straightenedIterate L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
          (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          a ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0).toLinearMap.comp
        (LinearMap.single ℂ (fun _ ↦ tracelessSubmodule (Fin n))
          (castLink (towerSize L N K)
            (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ))))) ⟨x.1, x.2⟩))
    have hT : ∀ X, ‖T X‖ ≤ 3 * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ ^ 3 * ‖X‖ := fun X ↦
      hD (castLink (towerSize L N K)
        (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ))))) ⟨x.1, x.2⟩) X
    have hblock := HC T _ (by positivity) hT
    have hQb : (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) =
        ((L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) • Matrix.of fun i h : κ ↦
          (tracelessComplexBasis β).repr (T (tracelessComplexBasis β h)) i := by
      rw [hQ]
      ext i h
      rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right KQ (3 * Cβ))
      (pow_nonneg hL0.le _))
    rw [hQb, norm_smul, norm_pow, Complex.norm_natCast]
    calc (L : ℝ) ^ (4 * (c.1.1.1 : ℕ)) * ‖Matrix.of fun i h : κ ↦
          (tracelessComplexBasis β).repr (T (tracelessComplexBasis β h)) i‖ ≤
          (L : ℝ) ^ (4 * (c.1.1.1 : ℕ)) * (Cβ * (3 * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_left hblock (by positivity)
      _ = 3 * Cβ * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
          have hLj : (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 := (pow_pos hL0 _).ne'
          rw [show 4 * (c.1.1.1 : ℕ) = (c.1.1.1 : ℕ) * 4 from mul_comm _ _, pow_mul, inv_pow]
          have e : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 3)⁻¹ =
              (L : ℝ) ^ (c.1.1.1 : ℕ) := by
            rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero 3 hLj)]
            ring
          linear_combination (3 * Cβ) * e
  · -- fewer than four sites per direction on the level of the row: `S` is the torus
    have hSu := mem_of_towerSize_lt_four hN hkK hgeom.nested hϱ hsep hS hSsep hL hj1
      (Nat.le_of_lt_succ c.1.1.1.2) c.2 (lt_of_not_ge h4)
    exact (HQ N K hN k Ω hgeom hkK ϱ hϱ9 hsep U α hα hα₁
      (fun p ↦ hU p (mem_filter.2 ⟨mem_univ _, fun l _ ↦ Or.inl (hSu _)⟩)) Q hQ c x).trans hKL

/-- **The plain complex domain on the coarse link of every bond of the levels, from the plaquettes
of a domain**: the conclusion of
`eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le` with the plaquette bound
`α ℓ(p)⁻²` only on the plaquettes of a domain `S ⊇ Ω₁` separated from `Ω₁` by `ϱ` (the iterate of
zero steps is defined; the plaquettes read at a positive level are plaquettes of `S`). -/
theorem eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω,
        complexLevelAverageDefined (Matrix (Fin n) (Fin n) ℂ) L N (K - (c.1.1.1 : ℕ))
          (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ := by
  refine ((eventuallyChosenAt_complexLevelAverageDefined_of_layer_of_four_le n).and
    (eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_two_le n)).mono
      fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε S hS hSsep hU c
  have hϱ5 : ((Fintype.card (Fin 4) : ℝ) + 1 + 1) * L ≤ ϱ := by
    have := hϱ
    simp only [Fintype.card_fin] at this ⊢
    push_cast at this ⊢
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hloc : ∀ (x₀ : Fin 4 → ZMod (towerSize L N K)) (m : ℕ), 1 ≤ m → m ≤ layer k Ω x₀ →
      ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        torusDist x₀ p.site ≤ (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ m →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2 :=
    fun x₀ m hm hmx p hp ↦ hU p (Multiscale.mem_filter_of_torusDist_le_of_le_layer hgeom.nested
      hsep (NeZero.pos L) (by positivity) hϱ5 hS hSsep hm hmx p hp)
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.2
  have hjK : (j : ℕ) ≤ K := hjk.trans hkK
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj1
  · exact complexLevelAverageDefined_of_eq_zero (k := K - (K - (j : ℕ))) (by omega) _ _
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
        (le_of_eq (by rw [Nat.sub_sub_self hjK, hl]))
        (hloc y _ (by omega) (le_of_eq (by rw [Nat.sub_sub_self hjK, hl])))
    · exact @h.1 hinst hL N K _ hN k Ω hgeom.nested ϱ hϱ hsep U α hα hαε (K - j)
        (Nat.sub_le K j) h4 ⟨towerIndex L N K (K - j) y, μ⟩ _ (Or.inr hy'.symm)
        (le_of_eq (by rw [Nat.sub_sub_self hjK, hl]))
        (hloc _ _ (by omega) (le_of_eq (by rw [Nat.sub_sub_self hjK, hl])))
  · have hSu := mem_of_towerSize_lt_four hN hkK hgeom.nested hϱ hsep hS hSsep hL hj1 hjk hlb
      (lt_of_not_ge h4)
    exact @h.2 hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε
      (fun p ↦ hU p (mem_filter.2 ⟨mem_univ _, fun l _ ↦ Or.inl (hSu _)⟩)) ⟨⟨⟨j, y⟩, μ⟩, hlb⟩

/-- **The ordered scalar transports are unitary on every cell, from the plaquettes of a domain**:
the conclusion of `eventuallyChosenAt_scalarTransport_mem_unitary_of_layer` on every cell of a
multiscale geometry, with the plaquette bound `α ℓ(p)⁻²` only on the plaquettes of a domain
`S ⊇ Ω₁` separated from `Ω₁` by `ϱ` (a transport of zero steps is `1`; the plaquettes near a cell
of positive layer are plaquettes of `S`). -/
theorem eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem (n : ℕ) :
    EventuallyChosenAt fun L _ εᵥ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ c x, layerCorner L k Ω c = c → layerCorner L k Ω x = c →
        scalarTransport L N (K - layer k Ω c) (K - (K - layer k Ω c))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
          (castSite (Fin 4) (towerSize L N K)
            (towerSize L N (K - layer k Ω c + (K - (K - layer k Ω c)))) x) ∈
          unitary (Matrix (Fin n) (Fin n) ℂ) := by
  refine (eventuallyChosenAt_scalarTransport_mem_unitary_of_layer n).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL N K _ hN k Ω hgeom hkK ϱ hϱ hsep U α hα hαε S hS hSsep hU c x hc hx
  have hlK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  rcases Nat.eq_zero_or_pos (layer k Ω c) with h0 | h1
  · rw [scalarTransport_of_eq_zero (m := K - layer k Ω c) (k := K - (K - layer k Ω c))
      (by omega)]
    exact one_mem _
  have hϱ5 : ((Fintype.card (Fin 4) : ℝ) + 1 + 1) * L ≤ ϱ := by
    have := hϱ
    simp only [Fintype.card_fin] at this ⊢
    push_cast at this ⊢
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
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
  exact @h hinst hL N K _ hN k Ω hgeom.nested ϱ hϱ hsep U α hα hαε (K - layer k Ω c)
    (Nat.sub_le K _) (towerIndex L N K (K - layer k Ω c) c) hlc
    (fun p hp ↦ hU p (Multiscale.mem_filter_of_torusDist_le_of_le_layer hgeom.nested hsep
      (NeZero.pos L) (by positivity) hϱ5 hS hSsep (by omega) hlc p hp)) x hxz

open scoped _root_.Matrix in
/-- **The field `near` from the plaquettes of a domain**: the conclusion of
`eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le` for every bond of the
levels, at `ϱ ≥ 2 (d + 1) L`, with the plaquette bound `α ℓ(p)⁻²` only on the plaquettes of a
domain `S ⊇ Ω₁` separated from `Ω₁` by `ϱ` (T. Bałaban, CMP 99 (1985), 389, (3.35) on
`Ω₀ = S`). -/
theorem eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_mem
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
      ∀ ϱ : ℝ, 2 * (Fintype.card (Fin 4) + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
      ∀ S : Finset (Fin 4 → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4) ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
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
  refine ((eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_two_le n).and
    (eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small n)).mono fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, hε₁, Hn⟩ := @h.1 hinst hL
  obtain ⟨ε₂, Cε, hε₂, hCε, H⟩ := @h.2 hinst hL
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {κ} _ _ cβ β hβ hcβ q hq ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hε₀₁, Hn₀⟩ := Hn β hβ hcβ q hq
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_repr_le (tracelessComplexBasis β)
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_sum_smul_le (tracelessComplexBasis β)
  have hCβ : 0 ≤ 4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
      ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖ := by positivity
  have hA : 0 ≤ 3 * (2 * C * C' * Cε + 40 * (4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
      ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0)
      hC'0) hCε) (mul_nonneg (by norm_num) hCβ))
  have hA1 : (0 : ℝ) < 3 * (2 * C * C' * Cε + 40 * (4 * ∑ i, ∑ i', ‖cβ‖⁻¹ *
      Fintype.card (Fin n) * ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) + 1 := by linarith
  have hCε1 : (0 : ℝ) < Cε + 1 := by linarith
  refine ⟨min ε₀ (min ε₂ (min (1 / (Cε + 1)) (q / (3 * (2 * C * C' * Cε + 40 * (4 * ∑ i,
      ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) * ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) + 1)))),
    lt_min hε₀ (lt_min hε₂ (lt_min (one_div_pos.2 hCε1) (div_pos hq hA1))),
    le_min ((min_le_left _ _).trans hε₀₁) ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε S hS hSsep hU Q hQ c
  have hα₀ : (L : ℝ) ^ 2 * α ≤ ε₀ := hαε.trans (min_le_left _ _)
  have hα₂ : (L : ℝ) ^ 2 * α ≤ ε₂ := hαε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϱ9 : 9 * (L : ℝ) ≤ ϱ := by
    have := hϱ
    simp only [Fintype.card_fin] at this
    push_cast at this
    linarith
  have hjK : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hkK
  rcases Nat.eq_zero_or_pos (c.1.1.1 : ℕ) with hj0 | hj1
  · -- level `0`: the row and the line sum of the flat field
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K)))
        L k Ω × κ) (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ, Q₁ = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
                    (1 : LevelField (Fin 4) (Fin n) L N K)))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) := ⟨_, rfl⟩
    have hflat : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) (1 : LevelField (Fin 4) (Fin n) L N K) p :
          Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2 := fun p ↦ by
      have e : plaquetteHolonomy (Pi.single · 1) (1 : LevelField (Fin 4) (Fin n) L N K) p = 1 := by
        simp [plaquetteHolonomy, squareHolonomy]
      rw [e, OneMemClass.coe_one, sub_self, _root_.norm_zero]
      positivity
    obtain ⟨Wc, hW⟩ := Hn₀ N K hN k Ω hgeom hkK ϱ hϱ9 hsep o ho ho' 1 α hα hα₀ hflat Q₁ hQ₁ c
    refine ⟨Wc, fun v ↦ ?_⟩
    have h1 : (fun i ↦ (Q *ᵥ v) (c, i)) = fun i ↦ (Q₁ *ᵥ v) (c, i) := by
      funext i
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Multiscale.levelBond_apply_congr_of_eq_zero (tracelessComplexBasis β) _ _
        (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) Q Q₁ hQ hQ₁ c hj0 i p]
    have h2 : (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ
          v) (c, i)) = fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary
          ((1 : LevelField (Fin 4) (Fin n) L N K) l))) *ᵥ v) (c, i) := by
      funext i
      simp only [levelLineSumMatrix_mulVec]
      rw [hj0, Multiscale.levelLineSum_zero_congr o L _ (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary
          ((1 : LevelField (Fin 4) (Fin n) L N K) l)))]
    rw [h1, h2]
    exact hW v
  by_cases h4 : 4 ≤ towerSize L N (K - (c.1.1.1 : ℕ))
  · -- a positive level with four sites per direction: the box of the row
    obtain ⟨Wc, hW⟩ := exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_box H β hβ hcβ hC0 hC
      hC' hN hjK h4 ho ho' U hα hα₂ c.2.1 c.1.2
      (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem hgeom.nested hϱ hsep
        hS hSsep U hα hU hj1 c.2 p hp)
    refine ⟨Wc, fun v ↦ ?_⟩
    have e1 : WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) =
        WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr
        ((((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) ^ Fintype.card (Fin 4)) •
          fderiv ℂ (fun a ↦ straightenedIterate L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0
          (fun l ↦ ∑ i, v (((castLink (towerSize L N (K - (c.1.1.1 : ℕ) +
            (K - (K - (c.1.1.1 : ℕ))))) (towerSize L N K) l).site, l.dir), i) •
              tracelessComplexBasis β i))) := by
      congr 1
      funext i
      rw [levelBond_mulVec_apply_eq_fderiv_straightenedIterate (tracelessComplexBasis β)
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (fun r ↦ (L : ℂ) ^ (4 * (r.1.1.1 : ℕ))) Q hQ v c i, LinearMapClass.map_smul_of_tower,
        Finsupp.smul_apply, Complex.real_smul, Fintype.card_fin]
      push_cast
      ring
    have e2 : WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ
          v) (c, i)) = levelLineSum o L c.1.1.1 (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) v c.1.1.2 c.1.2 := by
      have h : (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
          Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ
            v) (c, i)) = fun i ↦ levelLineSum o L c.1.1.1 (fun l ↦
              Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l)))
                v c.1.1.2 c.1.2 i :=
        funext fun i ↦ levelLineSumMatrix_mulVec _ _ _ _ _ _ v (c, i)
      rw [h]
    rw [e1, e2]
    refine (hW v).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact near_constant_le (NeZero.pos L) hC0 hC'0 hCε hCβ hα
      ((mul_le_mul_of_nonneg_left (hαε.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) hCε).trans
        (by rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) hCε1.le))
      ((mul_le_mul_of_nonneg_right (hαε.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))) hA1.le).trans
        (le_of_eq (div_mul_cancel₀ q hA1.ne')))
  · -- fewer than four sites per direction on the level of the row: `S` is the torus
    have hSu := mem_of_towerSize_lt_four hN hkK hgeom.nested hϱ hsep hS hSsep hL hj1
      (Nat.le_of_lt_succ c.1.1.1.2) c.2 (lt_of_not_ge h4)
    exact Hn₀ N K hN k Ω hgeom hkK ϱ hϱ9 hsep o ho ho' U α hα hα₀
      (fun p ↦ hU p (mem_filter.2 ⟨mem_univ _, fun l _ ↦ Or.inl (hSu _)⟩)) Q hQ c

end LatticeGauge

/-- info:
'LatticeGauge.LargeField.straightenedIterate_congr_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straightenedIterate_congr_of_eq_zero

/-- info:
'LatticeGauge.LargeField.scalarTransport_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.scalarTransport_of_eq_zero

/-- info:
'LatticeGauge.LargeField.complexLevelAverageDefined_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.complexLevelAverageDefined_of_eq_zero


/-- info:
'LatticeGauge.mem_of_towerSize_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_of_towerSize_lt_four

/-- info:
'LatticeGauge.exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_box' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_box

/-- info:
'LatticeGauge.Multiscale.levelBond_apply_congr_of_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelBond_apply_congr_of_eq_zero

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_block_le_of_layer_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_complexLevelAverageDefined_of_isLevelBond_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_scalarTransport_mem_unitary_of_layer_of_mem

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_mem' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer_of_mem
