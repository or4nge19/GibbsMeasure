/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryVacuum
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepPairDescent
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityNormalizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.TripleSymmetry
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealitySpecial

/-!
# Conjugation reality through the actual step and the real progression

YM3_main.tex (upstream `5d883a6`). Definition II-16-13 (L37263–37277): a function on a core is
conjugation real if `E(P^𝔠) = conj E(P)` whenever both triples lie in the core. Proposition
II-147-20 (L43800–43873): the terms of the real progression (eq:real-progression-recursion,
L43788–43798) are conjugation real on their cores, since "each operation preserves … conjugation
reality" (L43871–43873). Theorem II-203-9 (iii) (L62866–62868) repeats it for the regular terms.

This file carries the reality through the operations that ASSEMBLE the step and the progression;
it proves no reality of the step's ingredients.

* `triplePair_tripleConj`: **the pair of `P^𝔠` is `Θ 𝐩(P)`** (`configPairConj`), as `U` is
  unitary (`unitsConjHom_toUnits`) and `Θ e^{iηA′} = e^{iηA′⋆}` (`unitsConjHom_expUnit`).
* `pairDescent_triplePair_tripleConj`: the pair descent (II-16-13) of a function of the pair that
  is conjugation real on its core is conjugation real at the pairs of the core.
* The normalizer (II-44-14, II-44-16, II-44-18, II-44-21, L38458–38579):
  `normalizerDiagonal_map_conj` (`f_b(Ā) = conj f_b(A)`, the centre being real),
  `normalizerDifference_conj`, `normalizerLocalSeries_map_conj`,
  `normalizerUnnormalizedOn_map_conj`, `normalizerUnnormalizedOn_congr` (only the forms of the
  regions `S_N(b) ⊆ Y ⊆ X` of the nonpivot bonds `b` and the pivot terms of the pivots of `X` are
  read), `tentPointed_conj` (real tents), `normalizerBondOn_conj`; at the actual forms
  `normalizerPointed_succ_conj`: `𝐍^{(k+1)}(X, Q′, z) = conj 𝐍^{(k+1)}(X, Q, z)` if
  `𝖠_Y(Q′) = conj 𝖠_Y(Q)` for those `Y` and `z_c(Q′) = conj z_c(Q)` for every `c` with `X = X(c)`
  (at `d = 3`, `SU(2)`, odd `L`, the vacuum terms are real: `normalizerForm_one_zero_map_conj`,
  `pairPivotTerm_vacuum`); `normalizerPointed_succ_tripleConj_of_det`: at the pairs of `P^𝔠` and
  `P`, the pivot premise reduced to the source domain of the iterate, `𝒪′_c` and the branch cut at
  the pivots of `X` (`pairPivotTerm_configPairConj_of_det`);
  `normalizerPointed_succ_tripleConj_of_domain`: the normalizer-form premise PROVED as well
  (`normalizerForm_configPairConj_of_det`) where the local maps of the maximal towers over the
  regions `S_N(b) ⊆ Y ⊆ X` exist at `𝐩(P)` — (N) reduced to the domains of the local maps at `P`.
* The step (II-53-25 at `τ = 1`, L42298–42307): `realStepOutput_succ_tripleConj`,
  `actualStep_succ_tripleConj`: the slot `k + 1` of the step is conjugation real at a triple of
  its core whose conjugate lies in the core, if the normalizer is, if the fluctuation term
  `𝐅[𝕍′]` is conjugation real there and if it is a function of the pair on the core (PROVED at
  height `0`: `isPairFunction_realFluctuationAt_zero`).
* The progression, by the induction of Proposition II-147-20 (L43838–43873):
  `prescribedProgression_tripleConj` (on an admitted prefix, every slot is conjugation real on its
  core if the step maps every array satisfying the hypotheses of the conjugation clause of
  II-128-31 (L42312–42317) that the induction supplies — coupling above the floor, bounded
  increments, zero unpointed families, slots of a slot property `G` and real on their cores — to
  a real slot), with the witness `prescribedProgression_earlierArray` (the arrays of the
  progression are such arrays), `regularFinite_tripleConj` and, at the analytic cores,
  `regularFinite_tripleConj_analyticCore` (`G` = the bound (II-144-27), slice holomorphy and gauge
  invariance on the cores, L43803–43811; premises: the normalizer, and on those arrays the
  fluctuation term).

These are reductions: the premises are the conjugation reality of the step ingredients (the
normalizer on the core — reduced to the forms `𝖠_Y` and pivot terms `z_c` at a general pair by
`normalizerPointed_succ_conj` — and the fluctuation term with its Gaussian data, potentials, shift
and fourth potential) and, at heights `≥ 1`, the pair-function property of the fluctuation term
(`isPairFunction_realFluctuationAt_of_logDefined`); owed, lgt Divergences YM3-STEP-PROGRAMME
(YM3-REAL r3, r4).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The pair of the conjugate triple -/

section Triple

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- **`Θ` fixes the unitary units**: `(u⋆)⁻¹ = u` for `u` unitary. -/
theorem unitsConjHom_toUnits {A : Type*} [CStarAlgebra A] (u : unitary A) :
    unitsConjHom (Unitary.toUnits u) = Unitary.toUnits u := by
  ext
  rw [unitsConjHom_apply, Units.coe_star_inv]
  change star ((star u : unitary A) : A) = (u : A)
  rw [Unitary.coe_star, star_star]

/-- **The pair of the conjugate triple is the conjugate pair** (YM3 L37136, II-16-9, II-16-13):
`𝐩(P^𝔠) = Θ 𝐩(P)`, i.e. `e^{iηA′⋆} U = ((e^{iηA′} U)⋆)⁻¹` for the unitary `U`, and the current
`𝐉⋆`. -/
theorem triplePair_tripleConj {X : Type*} [AddCommGroup X] (η : ℝ) (P : Triple ι n X) :
    triplePair η (tripleConj P) = configPairConj (triplePair η P) := by
  refine Prod.ext (funext fun l ↦ ?_) rfl
  change expUnit ((η : ℂ) • Complex.I • star ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) *
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l)) =
    unitsConjHom (expUnit ((η : ℂ) • Complex.I • ((P.2.1 l : tracelessSubmodule n) :
      Matrix n n ℂ)) * Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l)))
  rw [map_mul, unitsConjHom_expUnit, unitsConjHom_toUnits]
  congr 2
  rw [star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    smul_neg, neg_neg]

/-- **The pair descent is conjugation real** (II-16-13): if `E` is a function of the pair on `𝒰`
and `E(P^𝔠) = conj E(P)` for a triple `P` of `𝒰` whose conjugate lies in `𝒰`, its descent satisfies
`Ẽ(𝐩(P^𝔠)) = conj Ẽ(𝐩(P))`. -/
theorem pairDescent_triplePair_tripleConj {X : Type*} [AddCommGroup X]
    {𝒰 : Set (Triple ι n X)} {η : ℝ} {E : Triple ι n X → ℂ} (hE : IsPairFunction ι n 𝒰 η E)
    {P : Triple ι n X} (hP : P ∈ 𝒰) (hPc : tripleConj P ∈ 𝒰)
    (hc : E (tripleConj P) = conj (E P)) :
    pairDescent 𝒰 η E (triplePair η (tripleConj P)) =
      conj (pairDescent 𝒰 η E (triplePair η P)) := by
  rw [pairDescent_triplePair hE hPc, pairDescent_triplePair hE hP, hc]

end Triple

/-! ### The normalizer -/

section Normalizer

/-- **The local normalizer series of the conjugate form is the conjugate series** (II-44-14,
L38508–38514): `f_b(Ā) = conj f_b(A)`, the centre `c` and the coefficients `(q + 1)⁻¹` being
real. -/
theorem normalizerDiagonal_map_conj {B κ : Type*} [Fintype B] [DecidableEq B] [Fintype κ]
    [DecidableEq κ] (c : ℝ) (A : Matrix (B × κ) (B × κ) ℂ) (b : B) :
    normalizerDiagonal c (A.map conj) b = conj (normalizerDiagonal c A b) := by
  have hM : (1 - (c : ℂ)⁻¹ • A).map conj = 1 - (c : ℂ)⁻¹ • A.map conj := by
    ext i j
    simp [Matrix.one_apply, apply_ite conj]
  symm
  unfold normalizerDiagonal
  rw [map_sub, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2
  funext q
  rw [map_mul, map_inv₀, map_natCast, map_sum, ← hM]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Matrix.map_pow]
  rfl

/-- **The connected difference commutes with conjugation** (II-44-16: integer coefficients). -/
theorem normalizerDifference_conj {C : Type*} [DecidableEq C] (f : Finset C → ℂ)
    (S X : Finset C) :
    normalizerDifference (fun Y ↦ conj (f Y)) S X = conj (normalizerDifference f S X) := by
  simp only [normalizerDifference, map_sum, map_zsmul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K M k : ℕ} [NeZero L] [NeZero N]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The local normalizer series of the conjugate regional form** (II-44-14): the compression
to the deep bonds commutes with the entrywise conjugation. -/
theorem normalizerLocalSeries_map_conj (r : ℕ) (cN : ℝ) (Y : Region ι L N K M (k + 1))
    (A : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerLocalSeries L N K M k r cN Y (A.map conj) b =
      conj (normalizerLocalSeries L N K M k r cN Y A b) := by
  unfold normalizerLocalSeries
  split_ifs
  · rw [Matrix.submatrix_map, normalizerDiagonal_map_conj]
  · rw [map_zero]

/-- **The unnormalised normalizer term of conjugate forms and pivot terms is the conjugate term**
(L38573–38577): `N^{un}(Ā, z̄) = conj N^{un}(A, z)`. -/
theorem normalizerUnnormalizedOn_map_conj (r : ℕ) (cN : ℝ)
    (A : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (z : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ)
    (X : Region ι L N K M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerUnnormalizedOn L N K M k r cN (fun Y ↦ (A Y).map conj) (fun c ↦ conj (z c)) X b =
      conj (normalizerUnnormalizedOn L N K M k r cN A z X b) := by
  have hD : normalizerDifference
      (fun Y ↦ normalizerLocalSeries L N K M k r cN Y ((A Y).map conj) b)
      (normalizerNeighbourhood L N K M k r b) X =
      conj (normalizerDifference (fun Y ↦ normalizerLocalSeries L N K M k r cN Y (A Y) b)
        (normalizerNeighbourhood L N K M k r b) X) := by
    rw [← normalizerDifference_conj]
    simp only [normalizerLocalSeries_map_conj]
  unfold normalizerUnnormalizedOn
  rw [map_add, map_sum, apply_ite conj, map_zero, map_mul, hD]
  simp only [apply_ite conj, map_zero, map_neg, map_div₀, map_one, map_ofNat]

/-- **The unnormalised normalizer term reads only the forms of the regions between `S_N(b)` and
`X` at a nonpivot bond, and the pivot terms of the pivots of `X`** (L38573–38577): `N^{un}(X, b)`
depends on `Y ↦ 𝖠_Y` only at the regions `S_N(b) ⊆ Y ⊆ X` and only if `b` is nonpivot
(II-44-16; such `Y` are nonempty, `cubeIndex_site_mem_normalizerNeighbourhood`), and on
`c ↦ z_c` only at the coarse bonds with `X = X(c)`. -/
theorem normalizerUnnormalizedOn_congr (r : ℕ) (cN : ℝ)
    {A A' : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    {z z' : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ}
    (X : Region ι L N K M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)
    (hA : b ∉ levelPivotLinks L N K k → ∀ Y ⊆ X, normalizerNeighbourhood L N K M k r b ⊆ Y →
      A Y = A' Y)
    (hz : ∀ c, X = linkCubes L N K M (k + 1) c → z c = z' c) :
    normalizerUnnormalizedOn L N K M k r cN A z X b =
      normalizerUnnormalizedOn L N K M k r cN A' z' X b := by
  have hD : (if b ∉ levelPivotLinks L N K k ∧ normalizerNeighbourhood L N K M k r b ⊆ X then
      -(1 / 2) * normalizerDifference (fun Y ↦ normalizerLocalSeries L N K M k r cN Y (A Y) b)
        (normalizerNeighbourhood L N K M k r b) X else 0) =
      if b ∉ levelPivotLinks L N K k ∧ normalizerNeighbourhood L N K M k r b ⊆ X then
        -(1 / 2) * normalizerDifference (fun Y ↦ normalizerLocalSeries L N K M k r cN Y (A' Y) b)
          (normalizerNeighbourhood L N K M k r b) X else 0 := by
    split_ifs with hb
    · unfold normalizerDifference
      refine congrArg _ (Finset.sum_congr rfl fun Y hY ↦ ?_)
      beta_reduce
      rw [hA hb.1 Y (Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1)
        (Finset.mem_filter.1 hY).2]
    · rfl
  have hZ : (∑ c, if b = levelPivotLink L N K k c ∧ X = linkCubes L N K M (k + 1) c then z c
      else 0) = ∑ c, if b = levelPivotLink L N K k c ∧ X = linkCubes L N K M (k + 1) c then z' c
      else 0 :=
    Finset.sum_congr rfl fun c _ ↦ by
      split_ifs with h
      exacts [hz c h.2, rfl]
  unfold normalizerUnnormalizedOn
  rw [hD, hZ]

/-- **The tent pointing commutes with conjugation** (II-44-21: the tents `h_z(b)` are real). -/
theorem tentPointed_conj (F : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → ℂ)
    (z : ι → ZMod (towerSize L N (K - (k + 1)))) :
    tentPointed L N K k (fun b ↦ conj (F b)) z = conj (tentPointed L N K k F z) := by
  simp only [tentPointed, map_sum, map_mul, Complex.conj_ofReal]

end Normalizer

section NormalizerBond

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N K M : ℕ} [NeZero L] [NeZero N]

/-- **The normalizer bond terms are conjugation real** (II-44-18, L38573–38579): if the regional
forms `𝖠_Y` of `Q′` at the regions `S_N(b) ⊆ Y ⊆ X` (`b` nonpivot) and its pivot terms at the
pivots of `X` are the conjugates of those of `Q`, and those of `P₀ = (𝟏, 0)` are real, then
`N(X, b; Q′) = conj N(X, b; Q)` (`normalizerUnnormalizedOn_congr`: no other form or pivot term is
read). -/
theorem normalizerBondOn_conj {k r : ℕ} {cN : ℝ}
    {A : Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    {Q Q' : Pair ι n (BareSite ι L N K)} (X : Region ι L N K M (k + 1))
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)
    (hA : b ∉ levelPivotLinks L N K k → ∀ Y ⊆ X, normalizerNeighbourhood L N K M k r b ⊆ Y →
      A Q' Y = (A Q Y).map conj)
    (hz : ∀ c, X = linkCubes L N K M (k + 1) c →
      pairPivotTerm L N K k Q' c = conj (pairPivotTerm L N K k Q c))
    (hA₀ : b ∉ levelPivotLinks L N K k → ∀ Y ⊆ X, normalizerNeighbourhood L N K M k r b ⊆ Y →
      (A ((1, 0) : Pair ι n (BareSite ι L N K)) Y).map conj =
        A ((1, 0) : Pair ι n (BareSite ι L N K)) Y)
    (hz₀ : ∀ c, X = linkCubes L N K M (k + 1) c →
      conj (pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K)) c) =
        pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K)) c) :
    normalizerBondOn L N K M k r cN A X b Q' = conj (normalizerBondOn L N K M k r cN A X b Q) := by
  have h₁ : normalizerUnnormalizedOn L N K M k r cN (A Q') (pairPivotTerm L N K k Q') X b =
      conj (normalizerUnnormalizedOn L N K M k r cN (A Q) (pairPivotTerm L N K k Q) X b) :=
    (normalizerUnnormalizedOn_congr r cN X b hA hz).trans
      (normalizerUnnormalizedOn_map_conj r cN (A Q) (pairPivotTerm L N K k Q) X b)
  have h₀ : normalizerUnnormalizedOn L N K M k r cN (A ((1, 0) : Pair ι n (BareSite ι L N K)))
      (pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K))) X b =
      conj (normalizerUnnormalizedOn L N K M k r cN (A ((1, 0) : Pair ι n (BareSite ι L N K)))
        (pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K))) X b) :=
    (normalizerUnnormalizedOn_congr r cN X b (fun hb Y hY hS ↦ (hA₀ hb Y hY hS).symm)
      fun c hc ↦ (hz₀ c hc).symm).trans (normalizerUnnormalizedOn_map_conj r cN _ _ X b)
  unfold normalizerBondOn
  rw [map_sub, h₁, ← h₀]

/-- **The pointed normalizer at the actual forms is conjugation real** (II-44-21, II-45-65, the
reality clause L59285–59286 at a general pair): at `d = 3`, `G = SU(2)` and odd `L`, if
`𝖠_Y(Q′) = conj 𝖠_Y(Q)` for the coarse regions `S_N(b) ⊆ Y ⊆ X` of the nonpivot bonds `b` and
`z_c(Q′) = conj z_c(Q)` for the coarse bonds `c` with `X = X(c)` (the only forms and pivot terms
read, `normalizerUnnormalizedOn_congr`), then `𝐍^{(k+1)}(X, Q′, z) = conj 𝐍^{(k+1)}(X, Q, z)`; the
vacuum terms are real (`normalizerForm_one_zero_map_conj`, `pairPivotTerm_vacuum`). -/
theorem normalizerPointed_succ_conj (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (hL : Odd D.L)
    (hι : Fintype.card ι = 3) (hn : Fintype.card n = 2) (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ) {Q Q' : Pair ι n (BareSite ι D.L N K)}
    (hA : ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
        normalizerForm D N K β k Q' Y = (normalizerForm D N K β k Q Y).map conj)
    (hz : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      pairPivotTerm D.L N K k Q' c = conj (pairPivotTerm D.L N K k Q c)) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g Q' =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g Q) := by
  have hb (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :
      normalizerBond D N K γ Ca δa β k X b Q' = conj (normalizerBond D N K γ Ca δa β k X b Q) :=
    normalizerBondOn_conj X b (hA b) hz
      (fun _ Y _ _ ↦ normalizerForm_one_zero_map_conj D N K β k Y)
      (fun c _ ↦ by rw [pairPivotTerm_vacuum hL hι hn, map_mul, map_ofNat, Complex.conj_ofReal])
  rw [normalizerPointed_succ, normalizerPointed_succ]
  simp only [tentPointed, map_sum, map_mul, Complex.conj_ofReal, hb]

/-- **The pointed normalizer at the pairs of `P^𝔠` and `P` is conjugation real at `SU(2)`**
(II-44-21, II-45-65 at a general pair, L38529–38531, L38573–38579; `d = 3`, odd `L`): if the
regional forms of the regions `S_N(b) ⊆ Y ⊆ X` of the nonpivot bonds `b` (the only forms read,
`normalizerUnnormalizedOn_congr`) at the two pairs are conjugate, and at every pivot `c` of
`X` (`X = X(c)`) the iterate `𝓜^k 𝐔` of the pair `𝐔 = e^{iηA′} U` is in its source domain at the
coarse links under the read links of `c`, `V = 𝓜^k 𝐔 ∈ 𝒪′_c` and `det (L m_c(V))` is off the
branch cut of `Log` (`pairPivotTerm_configPairConj_of_det`; the pair is special,
`det (e^{iηA′} U) = 1`, `det_coe_triplePair_fst`). -/
theorem normalizerPointed_succ_tripleConj_of_det (D : ConstructionData ι (Fin 2)) [NeZero D.L]
    (N K : ℕ) [NeZero N] (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    (hL : Odd D.L) (hι : Fintype.card ι = 3) (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g η : ℝ)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hA : ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
        normalizerForm D N K β k (triplePair η (tripleConj P)) Y =
          (normalizerForm D N K β k (triplePair η P) Y).map conj)
    (hit : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      ∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
          (fun l ↦ (triplePair η P).1 (castLink _ _ l)) (castLink _ _ l))
    (hV : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      stepField D.L N K k (complexLevelAverage D.L N (K - k) k
        fun l ↦ (triplePair η P).1 (castLink _ _ l)) ∈
          complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) D.L
            (towerSize D.L N (K - (k + 1))) c)
    (harg : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      (LinearMap.det ((D.L : ℂ) • (pivotCoefficient D.L _ (stepField D.L N K k
        (complexLevelAverage D.L N (K - k) k fun l ↦ (triplePair η P).1 (castLink _ _ l))) c :
          Module.End ℂ (tracelessSubmodule (Fin 2))))).arg ≠ Real.pi) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g (triplePair η (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g (triplePair η P)) := by
  rw [triplePair_tripleConj]
  rw [triplePair_tripleConj] at hA
  exact normalizerPointed_succ_conj D N K γ Ca δa β hL hι (by simp) k X z g hA
    fun c hc ↦ pairPivotTerm_configPairConj_of_det k _ (det_coe_triplePair_fst η P) c (hit c hc)
      (hV c hc) (harg c hc)

open Classical in
/-- **The pointed normalizer at the pairs of `P^𝔠` and `P` is conjugation real where the local
maps exist** (II-44-21, II-44-37, II-45-65 at a general pair, L38453–38457, L38529–38531,
L38573–38579; `d = 3`, odd `L`, `SU(2)`): `normalizerPointed_succ_tripleConj_of_det` with its
normalizer-form premise PROVED (`normalizerForm_configPairConj_of_det` at `𝐩(P)`, special by
`det_coe_triplePair_fst`) from the local domains (`hdom`) of the maximal towers over the regions
`S_N(b) ⊆ Y ⊆ X` of the nonpivot bonds `b` — the complex iterates at the tops, the physical
constraint near `0`, and the iterate and `𝒪′_c` at the coarse links of the step read by the
regional form ("These definitions are made wherever the local maps exist", L19288–19290) — and
the pivot premises `hit`, `hV`, `harg` of `normalizerPointed_succ_tripleConj_of_det`. -/
theorem normalizerPointed_succ_tripleConj_of_domain (D : ConstructionData ι (Fin 2))
    [NeZero D.L] (N K : ℕ) [NeZero N] (γ Ca δa : ℝ)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    (hL : Odd D.L) (hι : Fintype.card ι = 3) (k : ℕ) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g η : ℝ)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hdom : ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
      (∀ y : TopIndex ι D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))), ∃ μ : ι,
        finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k y.1
          (fun l ↦ (triplePair η P).1 (castLink _ (towerSize D.L N K) l)) ⟨y.2.1, μ⟩) ∧
      (∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
            tracelessSubmodule (Fin 2)),
        physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
          (fun l ↦ (triplePair η P).1 (castLink _ (towerSize D.L N K) l)) A) ∧
      ∀ c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι,
        ((∃ l ∈ doubleBlockLinks D.L _ c, l ∈ blockIncidentLinks D.L
            (towerSize D.L N (K - (k + 1))) (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
              (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))) ∨
          pivotLink D.L _ c ∈ blockIncidentLinks D.L (towerSize D.L N (K - (k + 1)))
            (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
              (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) ∨
          c.site ∈ regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) →
        (∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
          complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
            (fun l ↦ (triplePair η P).1 (castLink _ (towerSize D.L N K) l))
            (castLink _ (towerSize D.L N (K - k)) l)) ∧
        pairStepField D.L N K k (triplePair η P) ∈ complexBlockAverageDomain
          (Matrix (Fin 2) (Fin 2) ℂ) D.L (towerSize D.L N (K - (k + 1))) c)
    (hit : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      ∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
          (fun l ↦ (triplePair η P).1 (castLink _ _ l)) (castLink _ _ l))
    (hV : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      stepField D.L N K k (complexLevelAverage D.L N (K - k) k
        fun l ↦ (triplePair η P).1 (castLink _ _ l)) ∈
          complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) D.L
            (towerSize D.L N (K - (k + 1))) c)
    (harg : ∀ c, X = linkCubes D.L N K D.M (k + 1) c →
      (LinearMap.det ((D.L : ℂ) • (pivotCoefficient D.L _ (stepField D.L N K k
        (complexLevelAverage D.L N (K - k) k fun l ↦ (triplePair η P).1 (castLink _ _ l))) c :
          Module.End ℂ (tracelessSubmodule (Fin 2))))).arg ≠ Real.pi) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g (triplePair η (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g (triplePair η P)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hι]; norm_num)
  refine normalizerPointed_succ_tripleConj_of_det D N K γ Ca δa β hL hι k X z g η
    (fun b hb Y hY hN ↦ ?_) hit hV harg
  rw [triplePair_tripleConj]
  exact normalizerForm_configPairConj_of_det D N K β k Y (det_coe_triplePair_fst η P)
    (hdom b hb Y hY hN).1 (hdom b hb Y hY hN).2.1 (hdom b hb Y hY hN).2.2

end NormalizerBond

/-! ### The step -/

section Step

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- **The real step output is conjugation real at its slot** (II-53-25 at `τ = 1`, L42298–42307;
II-16-13): at a triple `P` of the core `𝒰°_{k+1}(X; α₀, α₁)` whose conjugate lies in the core,
`E^{(k+1)}(X, 𝐩(P^𝔠), z) = conj E^{(k+1)}(X, 𝐩(P), z)` if the normalizer is conjugation real
there, the fluctuation term is a function of the pair on the core and `𝐅(P^𝔠) = conj 𝐅(P)`. -/
theorem realStepOutput_succ_tripleConj (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t γ Ca δa : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D oc aorb N K A (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
    (hPc : tripleConj P ∈ analyticCoreTriple D oc aorb N K A (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
    (hE : IsPairFunction ι n (analyticCoreTriple D oc aorb N K A (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
      (levelSpacing D.L (k + 1)) (realFluctuationAt D N K k t b 𝔥 V' X z))
    (hN : normalizerPointed D N K γ Ca δa b (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa b (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)))
    (hF : realFluctuationAt D N K k t b 𝔥 V' X z (tripleConj P) =
      conj (realFluctuationAt D N K k t b 𝔥 V' X z P)) :
    realStepOutput D oc aorb N K A k t γ Ca δa b 𝔥 V' (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (realStepOutput D oc aorb N K A k t γ Ca δa b 𝔥 V' (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)) := by
  rw [realStepOutput_succ, realStepOutput_succ, map_add, hN,
    pairDescent_triplePair_tripleConj hE hP hPc hF]

/-- **The actual step is conjugation real at its slot** (II-53-25 at `τ = 1`; Proposition
II-147-20, "each operation preserves … conjugation reality", L43871–43873), on a source torus:
reduction to the normalizer, the pair-function property and the conjugation reality of the
fluctuation term `𝐅[𝕍′[𝔤]]` at the actual shift and the fourth potential of the earlier array. -/
theorem actualStep_succ_tripleConj (D : ConstructionData ι n)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) [NeZero D.L] (N K k : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t : ℝ)
    (old : EarlierArray ι n D.L N K D.M k) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ) {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
    (hPc : tripleConj P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
    (hE : IsPairFunction ι n (analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
      (levelSpacing D.L (k + 1)) (realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z))
    (hN : normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv)
        b (k + 1) X z g (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca
        (connectedFormRate D.L D.δcv) b (k + 1) X z g (triplePair (levelSpacing D.L (k + 1)) P)))
    (hF : realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z (tripleConj P) =
      conj (realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z P)) :
    actualStep D b N K k t old (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (actualStep D b N K k t old (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)) := by
  rw [actualStep_eq]
  exact realStepOutput_succ_tripleConj D _ _ N K _ k t _ _ _ b _ _ X z g hP hPc hE hN hF

end Step

/-! ### The progression -/

section Progression

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N K M : ℕ}

/-- **The arrays of the progression satisfy the per-step premise's hypotheses** (witness for the
per-step premise of `prescribedProgression_tripleConj`; L43790–43797, L43838–43848): on an admitted
prefix `(x₀, …, x_{j+1})` (floor `T`, increments `|b_i| ≤ B`) whose slots `i ≤ j + 1` have a
property `G`, the array read by the last step has coupling `x_{j+1} ≥ T`, increments
`|b_i| ≤ B`, zero unpointed families and slots `1, …, j + 1` of property `G`. -/
theorem prescribedProgression_earlierArray
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M)
    (G : (i : ℕ) → (Region ι L N K M i → (ι → ZMod (towerSize L N (K - i))) → ℝ →
      Pair ι n (BareSite ι L N K) → ℂ) → Prop) {B T : ℝ} {j : ℕ} {p : Prefix (j + 1)}
    (hp : AdmissiblePrefix (L : ℝ) B T (j + 1) p)
    (hG : ∀ i, 1 ≤ i → i ≤ j + 1 → G i (prescribedProgression L step (j + 1) p i)) :
    T ≤ p (Fin.last _) ∧ (∀ l : Fin (j + 1), |(L : ℝ)⁻¹ * p l.castSucc - p l.succ| ≤ B) ∧
      ∀ i, 1 ≤ i → i ≤ j + 1 → G i (prescribedProgression L step j (Fin.init p) i) :=
  ⟨hp.1 _, hp.2, fun i h1 hi ↦ by
    have h := hG i h1 hi
    rwa [prescribedProgression_succ_of_ne step j p (by omega)] at h⟩

/-- **The real progression is conjugation real on its cores** (eq:real-progression-recursion,
L43788–43798; Proposition II-147-20, L43800–43806), by the induction of its proof (L43838–43873),
for domains `𝒟 i` with cores `𝒮 i X`, spacings `η i`, a property `G i` of the slots of level `i`
(at the analytic cores: the bound (II-144-27), slice holomorphy and gauge invariance of the
induction hypothesis, `regularFinite_tripleConj_analyticCore`), the increment bound `B` and the
floor `T`. The per-step premise `hstep` is the conjugation clause of the step (II-128-31,
L42312–42317) at the arrays satisfying its hypotheses that the induction supplies
(L43838–43857): at a height `h < k`, a coupling `t ≥ T` and an array `(E^{(i)}, b_i)_{i ≤ h}` with
`|b_i| ≤ B`, zero unpointed families and slots `1, …, h` of property `G` and conjugation real on
their cores, the step's slot `h + 1` is conjugation real on its core ("Each operation preserves …
conjugation reality", L43871–43873). Then on an admitted prefix whose slots `i ≤ j`, `i < k` have
property `G`, every slot `1 ≤ i ≤ min (j + 1) k` is conjugation real on its core. -/
theorem prescribedProgression_tripleConj
    (step : (h : ℕ) → ℝ → EarlierArray ι n L N K M h → Pointed ι n L N K M)
    (𝒟 : (i : ℕ) → Region ι L N K M i → Prop)
    (𝒮 : (i : ℕ) → Region ι L N K M i → Set (Triple ι n (BareSite ι L N K))) (η : ℕ → ℝ)
    (G : (i : ℕ) → (Region ι L N K M i → (ι → ZMod (towerSize L N (K - i))) → ℝ →
      Pair ι n (BareSite ι L N K) → ℂ) → Prop) (B T : ℝ) (k : ℕ)
    (hstep : ∀ h < k, ∀ (t : ℝ) (old : EarlierArray ι n L N K M h), T ≤ t →
      (∀ l, |old.2.1 l| ≤ B) → old.2.2 = 0 → (∀ i, 1 ≤ i → i ≤ h → G i (old.1 i)) →
      (∀ i, 1 ≤ i → i ≤ h → ∀ X, 𝒟 i X → ∀ z g, ∀ P ∈ 𝒮 i X, tripleConj P ∈ 𝒮 i X →
        old.1 i X z g (triplePair (η i) (tripleConj P)) =
          conj (old.1 i X z g (triplePair (η i) P))) →
      ∀ X, 𝒟 (h + 1) X → ∀ z g, ∀ P ∈ 𝒮 (h + 1) X, tripleConj P ∈ 𝒮 (h + 1) X →
        step h t old (h + 1) X z g (triplePair (η (h + 1)) (tripleConj P)) =
          conj (step h t old (h + 1) X z g (triplePair (η (h + 1)) P))) :
    ∀ (j : ℕ) (p : Prefix j), AdmissiblePrefix (L : ℝ) B T j p →
      (∀ i, 1 ≤ i → i ≤ j → i < k → G i (prescribedProgression L step j p i)) →
      ∀ i, 1 ≤ i → i ≤ j + 1 → i ≤ k → ∀ X, 𝒟 i X → ∀ z g, ∀ P ∈ 𝒮 i X,
        tripleConj P ∈ 𝒮 i X →
        prescribedProgression L step j p i X z g (triplePair (η i) (tripleConj P)) =
          conj (prescribedProgression L step j p i X z g (triplePair (η i) P))
  | 0, p, hp, _, i, h1, hi, hik, X, hX, z, g, P, hP, hPc => by
    obtain rfl : i = 1 := by omega
    exact hstep 0 (by omega) (p 0) (emptyArray ι n L N K M) (hp.1 0) (fun l ↦ l.elim0) rfl
      (fun i h1 hi ↦ by omega) (fun i h1 hi ↦ by omega) X hX z g P hP hPc
  | j + 1, p, hp, hG, i, h1, hi, hik, X, hX, z, g, P, hP, hPc => by
    have hG' (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ j + 1) (hik : i < k) :
        G i (prescribedProgression L step j (Fin.init p) i) := by
      have h := hG i h1 hi hik
      rwa [prescribedProgression_succ_of_ne step j p (by omega)] at h
    by_cases hij : i = j + 2
    · subst hij
      rw [prescribedProgression_succ_last]
      exact hstep (j + 1) (by omega) (p (Fin.last _))
        (prescribedProgression L step j (Fin.init p),
          fun l ↦ (L : ℝ)⁻¹ * p l.castSucc - p l.succ, 0) (hp.1 _) hp.2 rfl
        (fun i h1 hi ↦ hG' i h1 hi (by omega))
        (fun i h1 hi ↦ prescribedProgression_tripleConj step 𝒟 𝒮 η G B T k hstep j (Fin.init p)
          hp.init (fun i h1 hi hik ↦ hG' i h1 (by omega) hik) i h1 (by omega) (by omega))
        X hX z g P hP hPc
    · rw [prescribedProgression_succ_of_ne step j p hij]
      exact prescribedProgression_tripleConj step 𝒟 𝒮 η G B T k hstep j (Fin.init p) hp.init
        (fun i h1 hi hik ↦ hG' i h1 (by omega) hik) i h1 (by omega) hik X hX z g P hP hPc

end Progression

section Regular

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- **The regular families are conjugation real on their cores if the actual step preserves
reality at the arrays of its conjugation clause** (reduction of II-203-9 (iii), L62866–62868, the
clause "conjugation real", to the induction step of Proposition II-147-20, L43838–43873): every
slot `1 ≤ i ≤ min (j + 1) k` of `regularFinite` (the progression of the actual step on admitted
prefixes, `0` elsewhere), with the per-step premise of `prescribedProgression_tripleConj` at the
actual step (the conjugation clause of II-128-31, L42312–42317, at the arrays satisfying its
hypotheses that the induction supplies), the run's floor `γ⁻²` and the increment bound `B♯` of
`AdmissiblePrefix`, if the slots `i ≤ j`, `i < k` have the property `G`. -/
theorem regularFinite_tripleConj (D : ConstructionData ι n)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (N K : ℕ)
    (𝒟 : (i : ℕ) → Region ι D.L N K D.M i → Prop)
    (𝒮 : (i : ℕ) → Region ι D.L N K D.M i → Set (Triple ι n (BareSite ι D.L N K)))
    (η : ℕ → ℝ)
    (G : (i : ℕ) → (Region ι D.L N K D.M i → (ι → ZMod (towerSize D.L N (K - i))) → ℝ →
      Pair ι n (BareSite ι D.L N K) → ℂ) → Prop) (k : ℕ)
    (hstep : ∀ h < k, ∀ (t : ℝ) (old : EarlierArray ι n D.L N K D.M h), D.γ⁻¹ ^ 2 ≤ t →
      (∀ l, |old.2.1 l| ≤ D.incrementBound) → old.2.2 = 0 →
      (∀ i, 1 ≤ i → i ≤ h → G i (old.1 i)) →
      (∀ i, 1 ≤ i → i ≤ h → ∀ X, 𝒟 i X → ∀ z g, ∀ P ∈ 𝒮 i X, tripleConj P ∈ 𝒮 i X →
        old.1 i X z g (triplePair (η i) (tripleConj P)) =
          conj (old.1 i X z g (triplePair (η i) P))) →
      ∀ X, 𝒟 (h + 1) X → ∀ z g, ∀ P ∈ 𝒮 (h + 1) X, tripleConj P ∈ 𝒮 (h + 1) X →
        actualStep D b N K h t old (h + 1) X z g (triplePair (η (h + 1)) (tripleConj P)) =
          conj (actualStep D b N K h t old (h + 1) X z g (triplePair (η (h + 1)) P)))
    (j : ℕ) (p : Prefix j) (hG : ∀ i, 1 ≤ i → i ≤ j → i < k → G i (regularFinite D b j p N K i))
    (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ j + 1) (hik : i ≤ k) (X : Region ι D.L N K D.M i)
    (hX : 𝒟 i X) (z : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ)
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ 𝒮 i X) (hPc : tripleConj P ∈ 𝒮 i X) :
    regularFinite D b j p N K i X z g (triplePair (η i) (tripleConj P)) =
      conj (regularFinite D b j p N K i X z g (triplePair (η i) P)) := by
  by_cases hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p
  · rw [regularFinite_of_admissible D b hp] at hG ⊢
    exact prescribedProgression_tripleConj _ 𝒟 𝒮 η G _ _ k hstep j p hp hG i h1 hi hik X hX z g
      P hP hPc
  · rw [regularFinite_of_not D b hp]
    exact (map_zero _).symm

/-- **The actual step is zero off the source tori** (II-53-25: no torus with cubes of level
`k`). -/
theorem actualStep_eq_zero (D : ConstructionData ι n)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (hc : ¬(cubeCount (towerSize D.L N K) D.w D.L k ≠ 0 ∧
      cubeCount (towerSize D.L N K) D.M D.L k ≠ 0)) (t : ℝ)
    (old : EarlierArray ι n D.L N K D.M k) :
    actualStep D b N K k t old = 0 := by
  unfold actualStep
  exact dite_eq_right fun h ↦ hc ⟨h.2.2.1, h.2.2.2⟩

/-- **The regular families are conjugation real on the analytic cores if the normalizer and the
fluctuation term are** (reduction of II-203-9 (iii), L62866–62868, at the localization domains
`𝒟_i` and the cores `𝒰°_i(X; α₀, α₁)` of the progression, II-147-20 L43805–43806, to the
operations of the step, L43871–43873): `regularFinite_tripleConj` at the slot property `G` of the
induction hypothesis (L43803–43811) — the bound (II-144-27) on the cores `𝒰°_i`, holomorphy on
the slices of the cores and gauge invariance there (the slots are local terms, Def II-16-29,
II-16-31, L37280–37298) — given on the slots `h + 1 ≤ j`, `h + 1 < k` (`hG`), with the per-step
premise split by `actualStep_succ_tripleConj` into
* (hN) the normalizer `𝐍^{(h+1)}` (independent of the array and of `t`, L42306–42307) is
  conjugation real on the core, and
* (hfl) at the arrays satisfying the hypotheses of the conjugation clause of II-128-31
  (L42312–42317; the local input of II-53-12 (iv), L41468–41481, and the pair dependence of
  II-53-39, L41583–41589) that the induction supplies (L43842–43857) — coupling `t ≥ γ⁻²`,
  increments `|b_i| ≤ B♯`, zero unpointed families, slots `1, …, h` bounded by (II-144-27),
  conjugation real, holomorphic on the slices and gauge invariant on their cores — the
  fluctuation term `𝐅[𝕍′[𝔤]]` at the actual shift and at the fourth potential of the array is a
  function of the pair on the core at heights `h ≥ 1` (at `h = 0` it is one:
  `isPairFunction_realFluctuationAt_zero`) and is conjugation real there. -/
theorem regularFinite_tripleConj_analyticCore (D : ConstructionData ι n) [NeZero D.L]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (N K : ℕ) [NeZero N] (k : ℕ)
    (hN : ∀ h < k, ∀ X : Region ι D.L N K D.M (h + 1),
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (h + 1)) X →
      ∀ (z : ι → ZMod (towerSize D.L N (K - (h + 1)))) (g : ℝ),
      ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀,
      tripleConj P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀ →
      normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv) b
          (h + 1) X z g (triplePair (levelSpacing D.L (h + 1)) (tripleConj P)) =
        conj (normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca
          (connectedFormRate D.L D.δcv) b (h + 1) X z g
          (triplePair (levelSpacing D.L (h + 1)) P)))
    (hfl : ∀ h < k, ∀ X : Region ι D.L N K D.M (h + 1),
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (h + 1)) X →
      ∀ z : ι → ZMod (towerSize D.L N (K - (h + 1))),
      ∀ [NeZero (cubeCount (towerSize D.L N K) D.w D.L h)]
      [NeZero (cubeCount (towerSize D.L N K) D.M D.L h)] (t : ℝ)
      (old : EarlierArray ι n D.L N K D.M h), D.γ⁻¹ ^ 2 ≤ t →
      (∀ l, |old.2.1 l| ≤ D.incrementBound) → old.2.2 = 0 →
      (∀ i, 1 ≤ i → i ≤ h → ∀ Y : Region ι D.L N K D.M i,
        IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) Y →
        ∀ (y : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ),
        ∀ Q ∈ analyticCore D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀,
        ‖old.1 i Y y g Q‖ ≤ D.E₀ * Real.exp (-(D.κ + 1) *
          (EuclideanSpace.torusTreeLengthIn EuclideanSpace.cubeSkeleton
            (cubeCount (towerSize D.L N K) D.M D.L i) Y).toReal)) →
      (∀ i, 1 ≤ i → i ≤ h → ∀ Y : Region ι D.L N K D.M i,
        IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) Y →
        ∀ (y : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ),
        ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀,
        tripleConj P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀ →
        old.1 i Y y g (triplePair (levelSpacing D.L i) (tripleConj P)) =
          conj (old.1 i Y y g (triplePair (levelSpacing D.L i) P))) →
      (∀ i, 1 ≤ i → i ≤ h → ∀ Y : Region ι D.L N K D.M i,
        IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) Y →
        ∀ (y : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ),
        IsSliceAnalyticOn (fun P ↦ old.1 i Y y g (triplePair (levelSpacing D.L i) P))
          (analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
            (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀) ∧
        ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀,
        ∀ u : (ι → ZMod (towerSize D.L N K)) → Matrix.specialUnitaryGroup n ℂ,
        tripleGaugeTransform (fun a ↦ Pi.single a 1) u P ∈
          analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
            (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀ →
        old.1 i Y y g (triplePair (levelSpacing D.L i)
            (tripleGaugeTransform (fun a ↦ Pi.single a 1) u P)) =
          old.1 i Y y g (triplePair (levelSpacing D.L i) P)) →
      (h ≠ 0 → IsPairFunction ι n (analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N)
        (h + 1) (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀)
        (levelSpacing D.L (h + 1)) (realFluctuationAt D N K h t b (actualShift D N K h)
          (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
            (stepMean D N) h t b old (actualShift D N K h)) X z)) ∧
      ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀,
      tripleConj P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀ →
      realFluctuationAt D N K h t b (actualShift D N K h)
          (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
            (stepMean D N) h t b old (actualShift D N K h)) X z (tripleConj P) =
        conj (realFluctuationAt D N K h t b (actualShift D N K h)
          (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
            (stepMean D N) h t b old (actualShift D N K h)) X z P))
    (j : ℕ) (p : Prefix j)
    (hG : ∀ h, h + 1 ≤ j → h + 1 < k → ∀ X : Region ι D.L N K D.M (h + 1),
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L (h + 1)) X →
      ∀ (z : ι → ZMod (towerSize D.L N (K - (h + 1)))) (g : ℝ),
      (∀ P ∈ analyticCore D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀,
        ‖regularFinite D b j p N K (h + 1) X z g P‖ ≤ D.E₀ * Real.exp (-(D.κ + 1) *
          (EuclideanSpace.torusTreeLengthIn EuclideanSpace.cubeSkeleton
            (cubeCount (towerSize D.L N K) D.M D.L (h + 1)) X).toReal)) ∧
      IsSliceAnalyticOn (fun P ↦ regularFinite D b j p N K (h + 1) X z g
          (triplePair (levelSpacing D.L (h + 1)) P))
        (analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
          (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀) ∧
      ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
        (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀,
      ∀ u : (ι → ZMod (towerSize D.L N K)) → Matrix.specialUnitaryGroup n ℂ,
      tripleGaugeTransform (fun a ↦ Pi.single a 1) u P ∈
        analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (h + 1)
          (domainSites (towerSize D.L N K) D.M D.L (h + 1) X) D.α₀ D.α₁ D.α₀ →
      regularFinite D b j p N K (h + 1) X z g (triplePair (levelSpacing D.L (h + 1))
          (tripleGaugeTransform (fun a ↦ Pi.single a 1) u P)) =
        regularFinite D b j p N K (h + 1) X z g (triplePair (levelSpacing D.L (h + 1)) P))
    (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ j + 1) (hik : i ≤ k) (X : Region ι D.L N K D.M i)
    (hX : IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) X)
    (z : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ) {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
      (domainSites (towerSize D.L N K) D.M D.L i X) D.α₀ D.α₁ D.α₀)
    (hPc : tripleConj P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
      (domainSites (towerSize D.L N K) D.M D.L i X) D.α₀ D.α₁ D.α₀) :
    regularFinite D b j p N K i X z g (triplePair (levelSpacing D.L i) (tripleConj P)) =
      conj (regularFinite D b j p N K i X z g (triplePair (levelSpacing D.L i) P)) := by
  refine regularFinite_tripleConj D b N K
    (fun i X ↦ IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) X)
    (fun i X ↦ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
      (domainSites (towerSize D.L N K) D.M D.L i X) D.α₀ D.α₁ D.α₀) (levelSpacing D.L)
    (fun i F ↦ (∀ Y : Region ι D.L N K D.M i,
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) Y →
      ∀ (y : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ),
      ∀ Q ∈ analyticCore D (combOrder ι) D.aorb N K (stepMean D N) i
        (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀,
      ‖F Y y g Q‖ ≤ D.E₀ * Real.exp (-(D.κ + 1) *
        (EuclideanSpace.torusTreeLengthIn EuclideanSpace.cubeSkeleton
          (cubeCount (towerSize D.L N K) D.M D.L i) Y).toReal)) ∧
      ∀ Y : Region ι D.L N K D.M i,
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L i) Y →
      ∀ (y : ι → ZMod (towerSize D.L N (K - i))) (g : ℝ),
      IsSliceAnalyticOn (fun P ↦ F Y y g (triplePair (levelSpacing D.L i) P))
        (analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀) ∧
      ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
        (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀,
      ∀ u : (ι → ZMod (towerSize D.L N K)) → Matrix.specialUnitaryGroup n ℂ,
      tripleGaugeTransform (fun a ↦ Pi.single a 1) u P ∈
        analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) i
          (domainSites (towerSize D.L N K) D.M D.L i Y) D.α₀ D.α₁ D.α₀ →
      F Y y g (triplePair (levelSpacing D.L i)
          (tripleGaugeTransform (fun a ↦ Pi.single a 1) u P)) =
        F Y y g (triplePair (levelSpacing D.L i) P))
    k ?_ j p ?_ i h1 hi hik X hX z g hP hPc
  · intro h hh t old ht hb h0 hG' hR X' hX' z' g' P' hP' hPc'
    by_cases hc : cubeCount (towerSize D.L N K) D.w D.L h ≠ 0 ∧
        cubeCount (towerSize D.L N K) D.M D.L h ≠ 0
    · have : NeZero (cubeCount (towerSize D.L N K) D.w D.L h) := ⟨hc.1⟩
      have : NeZero (cubeCount (towerSize D.L N K) D.M D.L h) := ⟨hc.2⟩
      have hf := hfl h hh X' hX' z' t old ht hb h0 (fun i h1 hi ↦ (hG' i h1 hi).1) hR
        fun i h1 hi ↦ (hG' i h1 hi).2
      refine actualStep_succ_tripleConj D b N K h t old X' z' g' hP' hPc' ?_
        (hN h hh X' hX' z' g' P' hP' hPc') (hf.2 P' hP' hPc')
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · exact isPairFunction_realFluctuationAt_zero D N K t b old X' z' _
      · exact hf.1 hpos.ne'
    · rw [actualStep_eq_zero D b N K h hc t old]
      exact (map_zero _).symm
  · intro i h1 hi hik
    obtain ⟨h, rfl⟩ : ∃ h, i = h + 1 := ⟨i - 1, by omega⟩
    exact ⟨fun Y hY y g ↦ (hG h hi hik Y hY y g).1, fun Y hY y g ↦ (hG h hi hik Y hY y g).2⟩

end Regular

end LatticeGauge.LargeField
