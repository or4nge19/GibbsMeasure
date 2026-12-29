/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary
public import GibbsMeasure.Model.LatticeGauge.NewAverageTransfer
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto
public import GibbsMeasure.Model.LatticeGauge.AverageStokes

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint

/-!
# Equal new averages give gauge-equivalent special unitary data

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §F, F.md:93 ("we get an open set of configurations
`A′` … and the above equalities"), in `SU(n)`; CMP 98 (1985) 17, (63), (89)–(91), (105). The data
clause of the chart (`exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`) gives a `U(n)`
gauge function `w`, built from the quotients `G_i = a_i(W₁) a_i(W)⁻¹` of the normalisers of the new
averages. The leaf's fields, gauge transformations and data are special unitary (CMP 102b (2), (4),
(6)). This file checks the determinant phase and transfers the clause to the leaf's data:

* `trace_stepNewGauge_eq_zero`: **the correction of a step is traceless** when the relative
  contour variables `V(Γ) V₀(Γ)⁻¹` of the block are special unitary and within `ρ` (where
  `log = i arg`) and `2 / n` of `1`.
* `towerNewNormalizer_mem_range_toUnitary`: **the normalisers `a_i` are special unitary** when the
  averaged fields of the background and of the field are, and the relative contour variables of
  every level are small (induction down the tower: `a_i(z) = a_{i+1}(c(z)) exp (i θ(z))`).
* `exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq_of_forall_mem`: the data clause of
  the chart with the gauge function taking values in any subgroup `S` that contains the quotients
  `G_i(z)` (same explicit `w` as the `U(n)` statement: `G_i` at the sites of `Λ_{K-i}`, `1` off
  `Ω₀`).
* `LargeField.exists_gaugeTransform_mixedData_eq_of_towerNewAverage_eq`: **the data clause for the
  leaf's data.** There is `ρ > 0` depending on `n` only such that for every contour choice, every
  domain sequence separated by `ϱ ≥ 2 d L`, and `SU(n)` fields `U₀` (background), `W`, `W₁` whose
  `U(n)` towers have every loop of the double-contour average within `2 / n` of `1` and whose
  relative contour variables at `U₀` are within `min ρ (2 / n)` of `1`: equal new averages on every
  retained bond give an `SU(n)` gauge transformation `u` of the finest torus with
  `mixedData Ω (W^u) = mixedData Ω W₁`.
* Witness: `LargeField.exists_ne_one_hypotheses_mixedData_transfer` (a pure gauge `U ≠ 1` at every
  depth satisfies the loop and relative-variable hypotheses with `U₀ = W = W₁ = U`).

**Properties of the root average used** (RV81 ruling 1): the root average is the carrier's CMP 109
(0.4) (`torusBlockAverageMap`, iterated by `levelFieldN`); the proofs use its gauge covariance
(`levelFieldN_gaugeTransform`), that its loops close at the block centre
(`pathEnd_blockLoopWord`, for the loop norms of a gauge transform), the slice-1 identification of
the `SU(n)` and `U(n)` towers (generator = weighted sum of loop arguments, two-block locality), and
the centred block geometry of the tower (`towerIndex`, `torusBlockCenter`, retained bonds). The
contour choice `F` enters only through the normaliser (`stepNewGauge`), as in the `U(n)` clause;
the linear part of the new average is not used.
-/

@[expose] public section

open Complex Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Special unitary corrections and normalisers -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ}
  (F : (ι → ℤ) → Finset (List (ι × Bool)))

/-- **The correction of a new average is traceless on small special unitary relative contour
variables** (CMP 98 (63), (105), in `SU(n)`): if `log = i arg` on the unitaries within `ρ` of `1`
and every relative contour variable `V(Γ) V₀(Γ)⁻¹` from the centre of the block of `z` (offsets of
the block, contours `F`) is special unitary and within `ρ` and within `2 / n` of `1`, the exponent
`θ(z)` of the correction is traceless. -/
theorem trace_stepNewGauge_eq_zero {M : ℕ}
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary (Matrix n n ℂ)) (z : ι → ZMod M) {ρ : ℝ}
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (h : ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m, ∀ r : unitary (Matrix n n ℂ),
      r = pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ →
      (r : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ ∧ ‖(r : Matrix n n ℂ) - 1‖ < ρ ∧
        ‖(r : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    ((stepNewGauge F L M V₀ V z : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0 := by
  have hx : (relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)).trace = 0 := by
    simp only [relativeLogAverage, contourAverage, Matrix.trace_sum, Matrix.trace_smul]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.sum_eq_zero fun Γ hΓ ↦ ?_, smul_zero]
    obtain ⟨hsu, hρ, h2⟩ := h m hm Γ hΓ _ rfl
    rw [hlog _ hρ, Matrix.trace_smul,
      Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt hsu h2, smul_zero, smul_zero]
  have hy : (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V
      (torusBlockCenter L M z))).trace = 0 := by
    rw [Matrix.trace_neg, Matrix.trace_smul, hx, smul_zero, neg_zero]
  unfold stepNewGauge
  change ((selfAdjointPart ℝ (-(I • relativeLogAverage F L (Pi.single · 1) V₀ V
    (torusBlockCenter L M z))) : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ).trace = 0
  change ((selfAdjointPartL ℝ (Matrix n n ℂ) _ : selfAdjoint (Matrix n n ℂ)) :
    Matrix n n ℂ).trace = 0
  rw [Matrix.trace_selfAdjointPartL, hy, Complex.zero_re, Complex.ofReal_zero]

variable [NeZero L] [NeZero N]

/-- **The normalisers of the new averages are special unitary** (CMP 98 (89)–(91), in `SU(n)`):
if `log = i arg` within `ρ` of `1`, the averaged fields of the background `U` and of the field `W`
take values in `SU(n)` on the levels `j ≤ K`, and on every level `j < K` every relative contour
variable of the step (the new average of level `j + 1` against the background, along the contours
`F` from the centre of a block) is within `min ρ (2 / n)` of `1`, then every normaliser
`a_j(W)(z)` is special unitary. -/
theorem towerNewNormalizer_mem_range_toUnitary
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) {ρ : ℝ}
    (hlog : ∀ u : unitary (Matrix n n ℂ), ‖(u : Matrix n n ℂ) - 1‖ < ρ →
      localLog ℂ (Matrix n n ℂ) u = I • (Unitary.argSelfAdjoint u : Matrix n n ℂ))
    (hU : ∀ j ≤ K, ∀ l, levelFieldN (Matrix n n ℂ) L N K U j l ∈
      (Matrix.specialUnitaryGroup.toUnitary (n := n)).range)
    (hW : ∀ j ≤ K, ∀ l, levelFieldN (Matrix n n ℂ) L N K W j l ∈
      (Matrix.specialUnitaryGroup.toUnitary (n := n)).range)
    (hr : ∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ < min ρ (2 / Fintype.card n))
    (j : ℕ) (z : ι → ZMod (towerSize L N j)) :
    towerNewNormalizer F U W j z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
  set S := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range with hSdef
  have key : ∀ d j, K ≤ j + d → ∀ z : ι → ZMod (towerSize L N j),
      towerNewNormalizer F U W j z ∈ S := by
    intro d
    induction d with
    | zero =>
      intro j hj z
      rw [towerNewNormalizer_of_le F U W (by omega)]
      exact S.one_mem
    | succ d ih =>
      intro j hj z
      rcases le_or_gt K j with hKj | hjK
      · rw [towerNewNormalizer_of_le F U W hKj]
        exact S.one_mem
      rw [towerNewNormalizer_of_lt F U W hjK]
      refine S.mul_mem (ih (j + 1) (by omega) _) ?_
      -- the new average of level `j + 1` is special unitary
      have hV : ∀ l, towerNewAverage F U W (j + 1) l ∈ S := by
        intro l
        rw [towerNewAverage_eq_gaugeTransform, gaugeTransform_apply]
        exact S.mul_mem (S.mul_mem (S.inv_mem (ih (j + 1) (by omega) _)) (hW (j + 1) hjK l))
          (S.inv_mem (S.inv_mem (ih (j + 1) (by omega) _)))
      have hθ : ((stepNewGauge F L (towerSize L N j) (levelFieldN (Matrix n n ℂ) L N K U (j + 1))
          (towerNewAverage F U W (j + 1)) z : selfAdjoint (Matrix n n ℂ)) :
            Matrix n n ℂ).trace = 0 := by
        refine trace_stepNewGauge_eq_zero F _ _ z hlog fun m hm Γ hΓ r hr' ↦ ?_
        have hmin : ‖(r : Matrix n n ℂ) - 1‖ < min ρ (2 / Fintype.card n) := by
          rw [hr']
          exact hr j hjK z m hm Γ hΓ
        have hrS : r ∈ S := by
          rw [hr']
          exact S.mul_mem (pathHolonomy_mem_of_forall_mem_pathLinks _ S fun l _ ↦ hV l)
            (S.inv_mem (pathHolonomy_mem_of_forall_mem_pathLinks _ S
              fun l _ ↦ hU (j + 1) hjK l))
        obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hrS
        refine ⟨?_, hmin.trans_le (min_le_left _ _), hmin.trans_le (min_le_right _ _)⟩
        rw [← hg]
        exact g.2
      exact MonoidHom.mem_range.2
        ⟨_, Matrix.specialUnitaryGroup.toUnitary_expTracelessPart_of_trace_eq_zero hθ⟩
  exact key (K - j) j (by omega) z

end SpecialUnitary

/-! ### The data clause with a gauge function in a subgroup -/

section Subgroup

variable {A : Type*} [CStarAlgebra A] {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) [NeZero L] [NeZero N]

/-- **The data clause of the chart with the gauge function in a subgroup** (CMP 102b F.md:93; CMP
98 (89)–(91), (105)): under the hypotheses of
`exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`, if the quotients
`G_j(z) = a_j(W₁)(z) a_j(W)(z)⁻¹` of the normalisers lie in a subgroup `S` on every level `j ≤ K`,
the gauge function can be taken with values in `S` (it is `G_j` at the sites of the `Λ` and `1`
off `Ω₀`). -/
theorem exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq_of_forall_mem
    (hF : IsContourChoice F) {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (S : Subgroup (unitary A))
    (hS : ∀ j ≤ K, ∀ z : ι → ZMod (towerSize L N j),
      towerNewNormalizer F U W₁ j z * (towerNewNormalizer F U W j z)⁻¹ ∈ S)
    (hN : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F U W i b.1 = towerNewAverage F U W₁ i b.1) :
    ∃ w : (ι → ZMod (towerSize L N K)) → unitary A, (∀ x, w x ∈ S) ∧
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i b.1 =
          levelFieldN A L N K W₁ i b.1 := by
  set G : (j : ℕ) → (ι → ZMod (towerSize L N j)) → unitary A :=
    fun j z ↦ towerNewNormalizer F U W₁ j z * (towerNewNormalizer F U W j z)⁻¹ with hG
  set w : (ι → ZMod (towerSize L N K)) → unitary A := fun x ↦
    if x ∈ Ω 0 then G (K - Multiscale.layer K Ω x) (towerIndex L N K (K - Multiscale.layer K Ω x) x)
    else 1 with hw
  have key (x : ι → ZMod (towerSize L N K)) :
      ∀ j (hj : j = K - Multiscale.layer K Ω x),
        G j (towerIndex L N K j x) =
          G (K - Multiscale.layer K Ω x) (towerIndex L N K (K - Multiscale.layer K Ω x) x) := by
    rintro j rfl
    rfl
  -- the value at the embedded sites of the `Λ`
  have hint : ∀ j ≤ K, ∀ z ∈ levelSites L N K Ω j, w (levelEmbedN L N K j z) = G j z := by
    intro j hj z hz
    have ht : towerIndex L N K j (levelEmbedN L N K j z) = z := towerIndex_levelEmbedN hj z
    have hx := (mem_levelSites_towerIndex_iff hΩ hj (levelEmbedN L N K j z)).1
      (by rw [ht]; exact hz)
    have e : j = K - Multiscale.layer K Ω (levelEmbedN L N K j z) := by omega
    simp only [hw, hx.1, ↓reduceIte]
    rw [← key _ j e, ht]
  refine ⟨w, fun x ↦ ?_,
    levelFieldN_gaugeTransform_eq_of_towerNewAverage_eq F U Ω W W₁ w hN ?_⟩
  · by_cases hx : x ∈ Ω 0
    · simp only [hw, hx, ↓reduceIte]
      exact hS _ (Nat.sub_le _ _) _
    · simp only [hw, hx, ↓reduceIte]
      exact S.one_mem
  intro i b z hz
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  by_cases hzs : z ∈ levelSites L N K Ω i
  · exact hint i hiK z hzs
  rcases Nat.lt_or_ge (i : ℕ) K with hlt | hge
  · rcases mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hlt b.2 z hz with h | hblk
    · exact absurd h hzs
    set c := torusBlockCenter L (towerSize L N i) z with hc
    have hcz : towerIndex L N ((i : ℕ) + 1) i c = z :=
      (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) c).trans
        (torusBlockIndex_torusBlockCenter z)
    have hcs : c ∈ levelSites L N K Ω ((i : ℕ) + 1) := hblk c hcz
    rw [← levelEmbedN_succ_torusBlockCenter hlt z, ← hc, hint _ hlt c hcs]
    refine (towerNewNormalizer_mul_inv_of_stepNewGauge_eq F U W W₁ hlt z ?_).symm
    refine stepNewGauge_congr F _ _ _ z fun n hn Γ hΓ ↦ pathHolonomy_congr fun l hl ↦ ?_
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    have hK1 : (i : ℕ) + 1 < K + 1 := by omega
    have hs : l.site ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
      hblk _ ((towerIndex_succ_self_eq_torusBlockIndex _ _).trans h₁)
    have ht : l.target (Pi.single · 1) ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
      hblk _ ((towerIndex_succ_self_eq_torusBlockIndex _ _).trans h₂)
    have hmem : l ∈ retainedBonds L N K Ω (⟨(i : ℕ) + 1, hK1⟩ : Fin (K + 1)) :=
      mem_retainedBonds.2 ⟨Or.inl hs, notMem_levelInnerSites_of_mem_levelSites hΩ hlt hs,
        notMem_levelInnerSites_of_mem_levelSites hΩ hlt ht⟩
    exact hN ⟨(i : ℕ) + 1, hK1⟩ ⟨l, hmem⟩
  · -- the finest level: the normalisers are `1`, and an end point outside `Λ_0` is outside `Ω₀`
    have hG1 : towerNewNormalizer F U W₁ i z * (towerNewNormalizer F U W i z)⁻¹ = 1 := by
      simp only [towerNewNormalizer_of_le F U _ hge, Pi.one_apply, inv_one, mul_one]
    rw [hG1]
    have hout : levelEmbedN L N K i z ∉ Ω 0 := by
      intro h0
      have ht : towerIndex L N K i (levelEmbedN L N K i z) = z := towerIndex_levelEmbedN hiK z
      rcases Nat.eq_zero_or_pos (Multiscale.layer K Ω (levelEmbedN L N K i z)) with hl | hl
      · exact hzs (ht ▸ (mem_levelSites_towerIndex_iff hΩ hiK _).2 ⟨h0, by omega⟩)
      · have hin := (mem_levelInnerSites_towerIndex_iff hΩ hiK _).2 ⟨h0, by omega⟩
        rw [ht] at hin
        obtain ⟨-, h₁, h₂⟩ := mem_retainedBonds.1 b.2
        rcases hz with rfl | rfl
        · exact h₁ hin
        · exact h₂ hin
    simp only [hw, hout, ↓reduceIte]

end Subgroup

/-! ### The leaf's data -/

namespace LargeField

variable {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Equal new averages give gauge-equivalent special unitary data** (CMP 102b F.md:93 and (6), in
`SU(n)`; CMP 98 (89)–(91), (105); CMP 99a (1.30)–(1.32)): there is `ρ > 0`, depending on `n` only,
such that for every contour choice `F`, every domain sequence `Ω` separated by `ϱ ≥ 2 d L` and
`SU(n)` fields `U₀` (the background), `W`, `W₁` of the finest torus with `U(n)` images `Y₀`, `Y`,
`Y₁`, if every loop of the double-contour average of every level `j < K` of the `U(n)` towers of
`Y₀`, `Y`, `Y₁` is within `2 / n` of `1`, every relative contour variable of `Y` and `Y₁` at `Y₀`
(the new average of level `j + 1` against the averaged background, along the contours `F` from the
centre of a block of level `j`) is within `min ρ (2 / n)` of `1`, and `Y`, `Y₁` have the same new
averages at `Y₀` on every retained bond, then an `SU(n)` gauge transformation `u` of the finest
torus gives `W^u` the data of `W₁`: `mixedData Ω (W^u) = mixedData Ω W₁` (the leaf's data, CMP 109
(0.4) in `SU(n)`). -/
theorem exists_gaugeTransform_mixedData_eq_of_towerNewAverage_eq :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → 2 * Fintype.card ι * L ≤ ϱ →
    ∀ (U₀ W W₁ : LevelField ι n L N K)
      (Y₀ Y Y₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)),
      toUnitaryLevelField U₀ = Y₀ → toUnitaryLevelField W = Y → toUnitaryLevelField W₁ = Y₁ →
      (∀ X ∈ ({Y₀, Y, Y₁} : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (Matrix n n ℂ))), ∀ j < K,
        ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
          ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K X (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) →
      (∀ X ∈ ({Y, Y₁} : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (Matrix n n ℂ))), ∀ j < K,
        ∀ z : ι → ZMod (towerSize L N j), ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F Y₀ X (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K Y₀ (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1‖ < min ρ (2 / Fintype.card n)) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        towerNewAverage F Y₀ Y i b.1 = towerNewAverage F Y₀ Y₁ i b.1) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
          mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
            i b = mixedData Ω W₁ i b := by
  obtain ⟨ρ, hρ, -, hlog⟩ := exists_ball_localLog_unitary (Matrix n n ℂ)
  refine ⟨ρ, hρ, fun F hF M ϱ Ω hΩ hϱ U₀ W W₁ Y₀ Y Y₁ hY₀ hY hY₁ hloop hrel hN ↦ ?_⟩
  set S := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range with hSdef
  -- the averaged fields of the three fields are special unitary
  have hlev : ∀ (V : LevelField ι n L N K) X, toUnitaryLevelField V = X →
      X ∈ ({Y₀, Y, Y₁} : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (Matrix n n ℂ))) →
      ∀ j ≤ K, ∀ l, levelFieldN (Matrix n n ℂ) L N K X j l ∈ S := by
    intro V X hVX hX j hj l
    have hV := toUnitaryLevelField_finestAverage_eq_levelFieldN V hj
      fun j' _ hj' c t ht ↦ by
        rw [hVX]
        exact hloop X hX j' hj' c t ht
    rw [← hVX, ← hV]
    simp only [toUnitaryLevelField]
    exact MonoidHom.mem_range.2 ⟨_, rfl⟩
  have hnorm : ∀ X ∈ ({Y, Y₁} : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (Matrix n n ℂ))), ∀ (V : LevelField ι n L N K), toUnitaryLevelField V = X →
      ∀ j z, towerNewNormalizer F Y₀ X j z ∈ S := by
    intro X hX V hVX j z
    have hX' : X ∈ ({Y₀, Y, Y₁} : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary (Matrix n n ℂ))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX ⊢
      tauto
    exact towerNewNormalizer_mem_range_toUnitary F _ _ hlog (hlev U₀ Y₀ hY₀ (by simp))
      (hlev V X hVX hX') (hrel X hX) j z
  have hS : ∀ j ≤ K, ∀ z : ι → ZMod (towerSize L N j),
      towerNewNormalizer F Y₀ Y₁ j z * (towerNewNormalizer F Y₀ Y j z)⁻¹ ∈ S :=
    fun j _ z ↦ S.mul_mem (hnorm Y₁ (by simp) W₁ hY₁ j z) (S.inv_mem (hnorm Y (by simp) W hY j z))
  obtain ⟨w, hwS, hw⟩ := exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq_of_forall_mem
    F Y₀ hF hΩ hϱ Y Y₁ S hS hN
  choose u hu using fun x ↦ MonoidHom.mem_range.1 (hwS x)
  refine ⟨u, fun i b ↦ ?_⟩
  have hT : toUnitaryLevelField
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w Y := by
    rw [← hY]
    funext l
    simp [toUnitaryLevelField, gaugeTransform_apply, hu]
  refine Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective ?_
  rw [toUnitary_mixedData_eq_levelFieldN Ω _ i b ?_, toUnitary_mixedData_eq_levelFieldN Ω W₁ i b ?_,
    hT, hw i b, hY₁]
  · intro j _ hj c _ _ t ht
    rw [hY₁]
    exact hloop Y₁ (by simp) j hj c t ht
  · -- the loops of `W^u` are conjugates of those of `W`
    intro j _ hj c _ _ t ht
    rw [hT, levelFieldN_gaugeTransform _ _ (show j + 1 ≤ K by omega)]
    exact (norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one _ _ _ _ ht).trans_lt
      (hloop Y (by simp) j hj c t ht)

/-- **Witness of the loop and relative-variable hypotheses of
`exists_gaugeTransform_mixedData_eq_of_towerNewAverage_eq` at a field `U ≠ 1`, at every depth `K`**:
for two distinct colours, a torus of side `N ≥ 2` and every `ρ > 0`, the pure gauge `U ≠ 1` of
`exists_ne_one_forall_norm_pathHolonomy_levelFieldN_sub_one_lt`, with `U(n)` image `Y`, taken as
`U₀ = W = W₁ = U` satisfies the loop hypothesis (every loop is `1`), the relative-variable
hypothesis for every contour family `F` (at the background the new averages are the averaged
fields, `towerNewAverage_self`, so every relative contour variable is `1`), and trivially the
equality of the new averages. It does not exhibit `W ≠ W₁` (see
`exists_towerNewAverage_eq_ne_of_retained` for that, at depth `0` and `A = ℂ`). -/
theorem exists_ne_one_hypotheses_mixedData_transfer {a a' : n} (haa : a ≠ a') [Nonempty ι]
    (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U : LevelField ι n L N K, U ≠ 1 ∧
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ),
        toUnitaryLevelField U = Y →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
          ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K Y (j + 1))
            (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) ∧
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), ∀ j < K,
        ∀ z : ι → ZMod (towerSize L N j), ∀ m ∈ blockOffsets L, ∀ Γ ∈ F m,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F Y Y (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K Y (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) - 1‖ < min ρ (2 / Fintype.card n) := by
  obtain ⟨U, hU1, hloop⟩ :=
    exists_ne_one_forall_norm_pathHolonomy_levelFieldN_sub_one_lt (ι := ι) (L := L) (K := K) haa
      hN
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  refine ⟨U, hU1, fun Y hY ↦ ⟨fun j hj c t ht ↦ ?_, fun F j hj z m hm Γ hΓ ↦ ?_⟩⟩
  · rw [← hY]
    exact hloop j hj c t ht
  · rw [towerNewAverage_self, mul_inv_cancel]
    have h0 : ‖((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ = 0 := by simp
    rw [h0]
    exact lt_min hρ (div_pos two_pos hc)

end LargeField

end LatticeGauge
