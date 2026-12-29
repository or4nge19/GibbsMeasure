/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFirstActivity

/-!
# The second localization at the weakened fluctuation field

NLM1 §5.2–5.3 (eq:rgnl-GW through eq:rgnl-F-bound) on the generators `FirstLeg` of the first
localization (unit labels `Ψ` and activity legs `ψ^#`), with the fluctuation generators `W` labelled
by the unit labels `B₁ × s`.

* `weakenedFluctuationField`, `barWeakenedFluctuationField`: the shifts
  `ψ^# ↦ ψ^# + W_k^#(s'', B) W`, `ψ̄^# ↦ ψ̄^# + W̄_k^#(s'', B) W̄` of `secondFamily`, as the
  matrices of `ExteriorAlgebra.pairMap`: `fromCols 0 (evalMatrix (H(s'') Γ(s'')) δ_{U_B})` and
  `fromCols 0 (evalMatrix H̄(s'') δ_{U_{-B}})` (no shift of the unit labels).
* `polymerVolume_cubeIndex_singleton_le`: a cube has chamber volume at most `M³`.
* `differentiable_weakenedFluctuationField_apply`,
  `differentiable_barWeakenedFluctuationField_apply`: their entries are entire in `s''`.
* `weightedCoeffNorm_weakenedSecondActivity_le` (reduction of NLM1 eq:rgnl-F-bound to
  eq:rgnl-E3-bound, `E_{≤3}` an argument; with `E_{≤3}` the reconstructed first activity of
  `weightedCoeffNorm_reconstructedFirstActivity_le` the composite is
  `weightedCoeffNorm_reconstructedSecondActivity_le`): the second
  localization of `G_{≤3}^W + G₄ + G₅` with these fields and the local interaction terms
  `I(X) = 𝓔(X) - [X = □] m' ⟨ψ̄, ψ⟩_□` (`localInteraction` on the ordinary generators
  `ordinaryGen`) has
  `‖F(Y)‖_{(h/4; w_W)} ≤ H_cl e^{-(κ - 2κ₀ - 2) d_M(Y)}`, given `E_{≤3}` at
  eq:rgnl-E3-bound, `‖𝓔(X)‖_h ≤ 12 e^{1/4-7ε} e^{-κ d_M(X)}`, `|m'| ≤ 8 e^{3/4-8ε}` and NLM1's
  `112 C_w² c_γ e^{2ε} ≤ 3` at the explicit constants of eq:rgnl-W-bound
  (`sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (eq:rgnl-GW,
  eq:rgnl-finite-activity) and §5.3 (Proposition 5.4, eq:rgnl-F-bound).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Metric ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm Localization
open scoped Kronecker

/-- **The rows of `fromCols 0 X`** at a column: zero at the left columns, the rows of `Xᵀ` at the
right ones. -/
theorem Matrix.sum_norm_fromCols_zero_apply_le {m n₁ n₂ : Type*} [Fintype m]
    {X : Matrix m n₂ ℂ} {c : ℝ} (hc : 0 ≤ c) (hX : ∀ j, ∑ k, ‖Xᵀ j k‖ ≤ c) (i : n₁ ⊕ n₂) :
    ∑ k, ‖fromCols (0 : Matrix m n₁ ℂ) X k i‖ ≤ c := by
  rcases i with i | i
  · simpa using hc
  · simpa using hX i

/-- **The entries of an evaluation matrix are differentiable** when those of the field are. -/
theorem AffineSignedPerm.differentiable_evalMatrix_apply {E C V Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype C] {H : E → Matrix C V ℂ} (δ : Matrix Q C ℂ)
    (hH : ∀ i j, Differentiable ℂ fun t ↦ H t i j) (j : V) (i : C ⊕ Q) :
    Differentiable ℂ fun t ↦ evalMatrix (H t) δ j i := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a j
  · simp only [evalMatrix, fromCols_apply_inr, transpose_apply, Matrix.mul_apply]
    exact Differentiable.fun_sum fun x _ ↦ (hH x j).const_mul _

/-- **The single cube has size zero**: `d_M({c}) = 0`. -/
theorem AbelianGauge.Polymer.size_singleton {N : ℕ} (c : Fin 3 → ZMod N) :
    AbelianGauge.Polymer.size N {c} = 0 := by
  rw [AbelianGauge.Polymer.size, ENNReal.toReal_eq_zero_iff]
  left
  refine le_antisymm ?_ bot_le
  have hZ : ({fun i ↦ (ZMod.intCast_surjective (c i)).choose} : Finset (Fin 3 → ℤ)).image
      (fun n i ↦ (n i : ZMod N)) = {c} := by
    rw [Finset.image_singleton]
    exact congrArg _ (funext fun i ↦ (ZMod.intCast_surjective (c i)).choose_spec)
  refine (EuclideanSpace.torusFreeTreeLength_le_treeLength hZ).trans (le_of_eq ?_)
  rw [Finset.coe_singleton, Set.image_singleton,
    treeLength_singleton ⟨_, Set.mem_univ _, EuclideanSpace.toLp_mem_unitCube _⟩]

namespace AbelianGauge

open Extraction

variable {n Nc K sc : ℕ} [NeZero n] [NeZero Nc] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B B₁ Bc : Type*}
  [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * Nc))) (β : (Fin 3 → ZMod (n * Nc)) → B) (L : ℕ)
  [NeZero L] (β₁ : (Fin 3 → ZMod (n * Nc)) → B₁) (m : ℝ)
  (A₀ : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ)
  (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (n * Nc)) → ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
  (π : B₁ → Bc) (ψc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) → B₁ → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The fluctuation field** `W_k^#(s'', B)` (NLM1 §5.2, `W_k^# = H_k^# Γ̃_k`) on the generators
`FirstLeg` of the second localization: the matrix `fromCols 0 (evalMatrix (H(s'') Γ(s'')) δ_{U_B})`
of `pairMap`, whose column at a leg is the row of `H_k^#(s'', B) Γ_k(s'', B)` there (ordinary legs
and Hölder pairs, weights `d_X^α`, `d_X = max(|c - c'|_∞, η_k)`, QED3.tex 31a47c5 l.6781, 8563),
and which does not shift the unit labels. -/
def weakenedFluctuationField (c' : ℝ) (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ)
    (s'' : (Fin 3 → ZMod K) → ℂ) : Matrix (B₁ × s) (FirstLeg (n * Nc) sc s B₁) ℂ :=
  fromCols 0 (evalMatrix
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'' *
      weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) s'')
    (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)))

/-- **The barred fluctuation field** `W̄_k^#(s'', B) = H̄_k^#(s'', B)` (NLM1 §5.2,
`Γ̃_k (W, W̄) = (Γ_k W, W̄)`): `fromCols 0 (evalMatrix H̄(s'') δ_{U_{-B}})`,
`H̄ = (1 ⊗ V') H(-B) (1 ⊗ V)` (`barWeakenedMeanField`). -/
def barWeakenedFluctuationField (V V' : Matrix s s ℂ)
    (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    Matrix (B₁ × s) (FirstLeg (n * Nc) sc s B₁) ℂ :=
  fromCols 0 (evalMatrix
    (barWeakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
      (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) V V' s'')
    (holderQuotient (s := s) (fun x : HolderPair (n * Nc) sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ℓ₁) ^ α)
      (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)))

/-- **The fluctuation field is entire in `s''`** (at any coarse phases `ψ_c`). -/
theorem differentiable_weakenedFluctuationField_apply (c' : ℝ)
    (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (k : B₁ × s)
    (i : FirstLeg (n * Nc) sc s B₁) :
    Differentiable ℂ fun s'' ↦ weakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ π
      ψc q a b' α ℓ₁ c' Bl s'' k i := by
  rcases i with i | i
  · simp only [weakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    exact differentiable_const _
  · simp only [weakenedFluctuationField, fromCols_apply_inr]
    refine differentiable_evalMatrix_apply _ (fun x k' ↦ ?_) k i
    simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun j _ ↦ (differentiable_weakenedMeanField_apply γ w ρ p L ℓ₁ β₁
        (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π
        (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) x j).mul
      (differentiable_weakenedCovariance_apply γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π (ψc fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) a b' c'
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) j k')

/-- **The barred fluctuation field is entire in `s''`** (at any coarse phases `ψ_c`). -/
theorem differentiable_barWeakenedFluctuationField_apply (V V' : Matrix s s ℂ)
    (Bl : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ) (k : B₁ × s)
    (i : FirstLeg (n * Nc) sc s B₁) :
    Differentiable ℂ fun s'' ↦ barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ p L β₁ m Γ τ
      π ψc q a b' α ℓ₁ V V' Bl s'' k i := by
  rcases i with i | i
  · simp only [barWeakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply]
    exact differentiable_const _
  · simp only [barWeakenedFluctuationField, fromCols_apply_inr]
    refine differentiable_evalMatrix_apply _ (fun x k' ↦ ?_) k i
    simp only [barWeakenedMeanField]
    exact differentiable_mul_mul_apply (fun x j ↦ differentiable_weakenedMeanField_apply _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ x j) _ _ x k'

/-- **The chamber volume of one cube**: on the fine torus `(ℤ/N)³`, `N = s_c K`, with cubes of side
`s_c` and site measure `ν` with `ν · 48 s_c³ = M³` (`ν = η³/48`, `s_c = M/η`), a cube has volume at
most `M³` (`48` signed permutations over at most `s_c³` sites). -/
theorem polymerVolume_cubeIndex_singleton_le {N sc K : ℕ} [NeZero N] (hNK : sc * K = N)
    {ν M : ℝ} (hν : 0 ≤ ν) (hvol : ν * (48 * sc ^ 3) = M ^ 3) (c : Fin 3 → ZMod K) :
    polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) ν {c} ≤ M ^ 3 := by
  subst hNK
  have e : sitesOver (fun x : ChamberSite (sc * K) ↦ cubeIndex sc K x.1) {c} =
      (univ.filter fun y : Fin 3 → ZMod (sc * K) ↦ cubeIndex sc K y = c) ×ˢ
        (univ : Finset (SignedPerm (Fin 3))) := by
    ext ⟨y, g⟩
    simp [sitesOver]
  have h1 := card_filter_cubeIndex_eq_le (ι := Fin 3) (Mc := sc) (K := K) c
  rw [Fintype.card_fin] at h1
  have h2 : Fintype.card (SignedPerm (Fin 3)) = 48 := by
    rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  rw [← hvol, polymerVolume, e, card_product, card_univ, h2]
  refine mul_le_mul_of_nonneg_left ?_ hν
  have h1' : ((#(univ.filter fun y : Fin 3 → ZMod (sc * K) ↦ cubeIndex sc K y = c) : ℕ) : ℝ) ≤
      (sc : ℝ) ^ 3 := by exact_mod_cast h1
  push_cast
  linarith

omit [NeZero K] [DecidableEq B₁] [Fintype B₁] in
/-- **The local interaction terms are even** when the activities are. -/
theorem localInteraction_mem_even [LinearOrder (FirstLeg (n * Nc) sc s B₁)] {ν' : ℝ}
    {Er : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)}
    (hEre : ∀ X, Er X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))) (m' : ℂ)
    (X : Finset (Fin 3 → ZMod K)) :
    localInteraction (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1)
        (ordinaryGen (n * Nc) sc s B₁ 0) (ordinaryGen (n * Nc) sc s B₁ 1) ν' m' Er X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)) := by
  rw [localInteraction]
  refine Subalgebra.sub_mem _ (hEre X) ?_
  split_ifs
  · refine Subalgebra.smul_mem _ ?_ m'
    rw [diagBilin]
    exact Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun β _ ↦
      Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_even _ _) _
  · exact Subalgebra.zero_mem _

omit [NeZero K] [DecidableEq B₁] in
/-- **NLM1's input bound of `G₄ + G₅`** (proof of Proposition 5.4): with
`‖𝓔(X)‖_h ≤ 12 e^{1/4-7ε} e^{-κ d_M(X)}`, `|m'| ≤ 8 e^{3/4-8ε}`, the chamber measure
`ν · 48 s_c³ = M³` and at most four spins, the local interaction terms have
`‖I(X)‖_h ≤ (12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε}) e^{-(κ-κ₀-1) d_M(X)}` (`d_M(□) = 0`). -/
theorem weightedCoeffNorm_localInteraction_le_secondInput
    [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    {e ε M CT ν' κd : ℝ} (he : 0 < e) (hCT : 1 ≤ CT) (hν' : 0 ≤ ν') (hNK : sc * K = n * Nc)
    (hvol : ν' * (48 * sc ^ 3) = M ^ 3) (hs4 : Fintype.card s ≤ 4) {m' : ℂ}
    (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (Er : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hEr : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (Er X) ≤
        12 * e ^ (1 / 4 - 7 * ε) * Real.exp (-κd * Polymer.size K X))
    (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
        (localInteraction (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1)
          (ordinaryGen (n * Nc) sc s B₁ 0) (ordinaryGen (n * Nc) sc s B₁ 1) ν' m' Er X) ≤
      (12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) *
        Real.exp (-(κd - Polymer.decay₀ - 1) *
          (EuclideanSpace.torusFreeTreeLength K X).toReal) := by
  have hCT0 : 0 < CT := zero_lt_one.trans_le hCT
  have hM3 : 0 ≤ M ^ 3 := by rw [← hvol]; positivity
  refine (weightedCoeffNorm_localInteraction_le
    (cube := fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1)
    (ψ := ordinaryGen (n * Nc) sc s B₁ 0) (ψb := ordinaryGen (n * Nc) sc s B₁ 1)
    (w := legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
    (legWeight_nonneg (by positivity) (by positivity) (by positivity)) (h := e ^ (-1 / 4 : ℝ))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hν' m' Er X).trans ?_
  have hdec : Real.exp (-κd * Polymer.size K X) ≤ Real.exp (-(κd - Polymer.decay₀ - 1) *
      (EuclideanSpace.torusFreeTreeLength K X).toReal) := by
    have h0 := Polymer.decay₀_nonneg
    have hd0 : 0 ≤ Polymer.size K X := Polymer.size_nonneg X
    rw [Real.exp_le_exp]
    change -κd * Polymer.size K X ≤ -(κd - Polymer.decay₀ - 1) * Polymer.size K X
    nlinarith
  have hE := (hEr X).trans (mul_le_mul_of_nonneg_left hdec (by positivity))
  have hM0 : 0 ≤ 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) := by positivity
  split_ifs with hX1
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hX1
    have hs0 : (EuclideanSpace.torusFreeTreeLength K {c}).toReal = 0 :=
      Polymer.size_singleton c
    rw [hs0, mul_zero, Real.exp_zero, mul_one] at hE
    rw [hs0, mul_zero, Real.exp_zero, mul_one]
    have hsq : (e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε) = e ^ (1 / 4 - 8 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
      congr 1
      push_cast
      ring
    have hV0 : 0 ≤ polymerVolume (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1) ν' {c} :=
      mul_nonneg hν' (Nat.cast_nonneg _)
    have hs4' : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs4
    have hmass : ‖m'‖ * (polymerVolume (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1) ν'
        {c} * (e ^ (-1 / 4 : ℝ)) ^ 2 * Fintype.card s) ≤ 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) :=
      calc _ ≤ 8 * e ^ (3 / 4 - 8 * ε) * (M ^ 3 * (e ^ (-1 / 4 : ℝ)) ^ 2 * 4) :=
            mul_le_mul hm' (mul_le_mul (mul_le_mul_of_nonneg_right
              (polymerVolume_cubeIndex_singleton_le hNK hν' hvol c) (sq_nonneg _)) hs4'
              (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = 32 * M ^ 3 * ((e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε)) := by ring
        _ = 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε) := by rw [hsq]
    linarith
  · rw [add_zero, add_mul]
    linarith [mul_nonneg hM0 (Real.exp_pos (-(κd - Polymer.decay₀ - 1) *
      (EuclideanSpace.torusFreeTreeLength K X).toReal)).le]

/-- **Reduction of NLM1 eq:rgnl-F-bound to eq:rgnl-E3-bound** (Proposition 5.4, `E_{≤3}` an
argument; the composite with `weightedCoeffNorm_reconstructedFirstActivity_le` is
`weightedCoeffNorm_reconstructedSecondActivity_le`): the second
localization (`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl`, parameters the partition
`M`-cubes) of `G_{≤3}^W + G₄ + G₅`, the shifts being `weakenedFluctuationField` and
`barWeakenedFluctuationField` at `B = A + 𝒞` and the local terms
`I(X) = 𝓔(X) - [X = □] m' ⟨ψ̄, ψ⟩_□` (`localInteraction` on the ordinary legs), has
`‖F(Y)‖_{(h/4; w_W)} ≤ H_cl e^{-(κ - 2κ₀ - 2) d_M(Y)}`, `H_cl = 36 c_X² K₀² e^{1/4-5ε}`. The
inputs: constants with `WeakenedHolderGaugeBounds` and `WeakenedCovarianceGaugeBounds` and their
data, NLM1's charge conditions, `B` within `θ₁` of `A₀`, `w_W ≤ 7` and NLM1's
`112 C_w² c_γ e^{2ε} ≤ 3` as `112 C_w max(C_Γ c_γ, 1) e^{2ε} ≤ 3` at the constants of
eq:rgnl-W-bound (`sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le`), `E_{≤3}` at
eq:rgnl-E3-bound in the weights `(C_T h_{k,1}; h/2)`,
`‖𝓔(X)‖_{(C_T h_{k,1}; h)} ≤ 12 e^{1/4-7ε} e^{-κ d_M(X)}`, `|m'| ≤ 8 e^{3/4-8ε}`, the chamber
measure `ν · 48 s_c³ = M³`, at most four spin components, `C_T ≥ 1` and NLM1's radius condition.
The weights of `F` are `(C_T h_{k,1} / 4; h / 4)` on the old generators (unit labels; ordinary
and Hölder legs) and `w_W` on the fluctuation generators. The fluctuation fields are at the fine
and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` (`τ = τ_f + τ_c ∘ β₁` the transported map, `τ_c`
real of length `Λ_c`; `AffineSignedPerm.coarseTransportMap_frame_conditions` at the source data);
the frame factor `ρ_c = e^{|q| Λ_c θ₁}` multiplies `C_w` in the condition
`112 ρ_c C_w max(C_Γ c_γ, 1) e^{2ε} ≤ 3` only, not the conclusion (Divergences
DEF-CHAMBER-HK-PHASE). At `τ_c = 0`, `Λ_c = 0` the fields are at coarse phases `1`. -/
theorem weightedCoeffNorm_weakenedSecondActivity_le [LinearOrder (FirstLeg (n * Nc) sc s B₁)]
    [LinearOrder (B₁ × s)] {L : ℕ} [NeZero L] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = n * Nc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ n * Nc) (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (n * Nc)) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (n * Nc)) → Fin 3 → ZMod (n * Nc)} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (n * Nc)) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * Nc)) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (n * Nc)) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {e ε M CT : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCT : 1 ≤ CT) (hq : |q| = e)
    (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    {wW : ℝ} (hwW : 0 < wW) (hwW7 : wW ≤ 7)
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    {A Cc : LatticeLink (Fin 3 → ZMod (n * Nc)) (Fin 3) → ℂ}
    (hBA : ∀ c, ‖(A + Cc) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤ θ₁)
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {κd : ℝ} (hκ : Polymer.decay₀ ≤ κd - Polymer.decay₀ - 1) {R : ℝ} (hRr : R ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R - 1)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (y₃ : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hy₃e : ∀ X, y₃ X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (hy₃ : ∀ X ∈ 𝒳, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2)) (y₃ X) ≤
        8 * Polymer.sizeConst * Polymer.count₀ * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κd - Polymer.decay₀ - 1) * (EuclideanSpace.torusFreeTreeLength K X).toReal))
    {ν' : ℝ} (hν' : 0 ≤ ν')
    (hvol : ν' * (48 * sc ^ 3) = M ^ 3)
    (hs4 : Fintype.card s ≤ 4) {m' : ℂ} (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (Er : Finset (Fin 3 → ZMod K) → ExteriorAlgebra ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ))
    (hEre : ∀ X, Er X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2 → ℂ)))
    (hEr : ∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (Er X) ≤
        12 * e ^ (1 / 4 - 7 * ε) * Real.exp (-κd * Polymer.size K X))
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ ((B₁ × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (n * Nc) sc s B₁ ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) (legWeight (CT * e ^ (-1 / 4 : ℝ) / 4)
        (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)) (ofLex g))
      (localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) (secondFamily
        (fun s'' ↦ (fluctuationShift (pairMap
          (weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁
            c' (A + Cc) s'')
          (barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a b' α
            ℓ₁ V V' (A + Cc) s''))).toLinearMap)
        (fun X ↦ map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _) (y₃ X))
        (fun X ↦ map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1)
            (ordinaryGen (n * Nc) sc s B₁ 0) (ordinaryGen (n * Nc) sc s B₁ 1) ν' m' Er X))) Y) ≤
      36 * Polymer.sizeConst ^ 2 * Polymer.count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κd - 2 * Polymer.decay₀ - 2) *
          (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  -- NLM1's charge conditions give the transport smallness of `H^#`
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hBA (linkEquiv (0, 0)))
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hLp : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.one_le_rpow (by exact_mod_cast hL1) (by linarith)
  have hMe0 : 0 ≤ 160 * M * e ^ ε := by
    have := zero_le_one.trans hM
    positivity
  have hMe : 160 * M * e ^ ε ≤ 1 :=
    calc 160 * M * e ^ ε = 1 * (160 * M * e ^ ε) := (one_mul _).symm
      _ ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * (160 * M * e ^ ε) := mul_le_mul_of_nonneg_right hLp hMe0
      _ = 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by ring
      _ ≤ 1 := h160
  have hMa : e ^ ε ≤ M * e ^ ε := le_mul_of_one_le_left hea.le hM
  have he4 : e ^ ε ≤ 1 / 4 := by linarith only [hMe, hMa]
  have h3M : 3 * M * e ^ ε ≤ 1 := by linarith only [hMe, hMe0]
  obtain ⟨hqs, hql, h2⟩ := transport_hypotheses_le he hε he4 hM h3M hsmall hL1 h160 hq hθ₀ℓ hθ₁
    hθ₁ℓ hscM hΛL
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hpd : ∀ s'' : (Fin 3 → ZMod K) → ℂ, s'' ∈ Set.univ.pi (fun _ ↦ ball (0 : ℂ) R) →
      ∀ i, ‖s'' i‖ ≤ r := fun s'' hs i ↦
    (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs i)).le.trans hRr
  -- eq:rgnl-W-bound and the barred rows `|H̄_k^#|_{1,∞} ≤ 4 C_w`
  have hWr := fun (s'' : (Fin 3 → ZMod K) → ℂ) (hs : ∀ i, ‖s'' i‖ ≤ r) ↦
    (sum_norm_evalMatrix_weakenedMeanField_mul_weakenedCovariance_le γ w ρ hα0 hα1 hC hbd hcov
      (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m
      hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q τ ctr
        Λ hΛ hctr
      hτd hτr hτb τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁
      hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql dY D hd htri Rπ hπ cγ hcγ (A + Cc) hBA s'' hs).2
  have hWbr := fun (s'' : (Fin 3 → ZMod K) → ℂ) (hs : ∀ i, ‖s'' i‖ ≤ r) ↦
    (sum_norm_evalMatrix_weakenedMeanField_le γ w ρ hα0 hα1 hC hbd (n * Nc) p hp ℓ₁ β hβt β₁ hβ₁t
      hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (Fin 3 → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb τf τc Λc
      hfr hτcr hτcb A₀ ν θ₀ θ₁
      hθ₀ hA₀ h2 e₀ hey hei h1 hvG hrq hqs hql (A + Cc) hBA s'' hs).2 V V' hV hV'
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  -- the frame factor `ρ_c = e^{|q| Λ_c θ₁}` joins `C_w`
  have hCw0 : 0 ≤ Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
      ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) := by
    have := Real.pi_pos
    positivity
  set Cw := Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
    ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) with hCwdef
  set KG := 2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
    Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
    Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ)) with hKGdef
  set CW := wW * (4 * Cw * max (KG * cγ) 1) with hCWdef
  have h4Cw : 0 ≤ 4 * Cw := mul_nonneg (by norm_num) hCw0
  have hc0 : 0 ≤ 4 * Cw * max (KG * cγ) 1 :=
    mul_nonneg h4Cw (zero_le_one.trans (le_max_right _ _))
  have hCW28 : CW ≤ 28 * (Cw * max (KG * cγ) 1) := by
    calc CW = wW * (4 * (Cw * max (KG * cγ) 1)) := by rw [hCWdef]; ring
      _ ≤ 7 * (4 * (Cw * max (KG * cγ) 1)) :=
          mul_le_mul_of_nonneg_right hwW7 (by rw [← mul_assoc]; exact hc0)
      _ = 28 * (Cw * max (KG * cγ) 1) := by ring
  obtain ⟨hCWh, hr₄, hhh⟩ := fluctuationWeight_le he he1 hε hε' hM hsmall hCW28 hCW
  have hh1 : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  have hh2 : 0 < e ^ (-1 / 4 + ε) := Real.rpow_pos_of_pos he _
  have hCTh : e ^ (-1 / 4 : ℝ) ≤ CT * e ^ (-1 / 4 : ℝ) := le_mul_of_one_le_left hh1.le hCT
  have hCT0 : 0 < CT := zero_lt_one.trans_le hCT
  have hw3 : 0 < CT * e ^ (-1 / 4 : ℝ) := mul_pos hCT0 hh1
  have : Fact (∀ g, 0 < Sum.elim (fun _ : (B₁ × s) ×ₗ Fin 2 ↦ wW)
      (legWeight (N := n * Nc) (sc := sc) (s := s) (B₁ := B₁) (CT * e ^ (-1 / 4 : ℝ) / 4)
        (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)) (ofLex g)) := ⟨fun g ↦ by
    rcases ofLex g with _ | g
    · exact hwW
    · simp only [Sum.elim_inr, legWeight]
      rcases (ofLex g).1 with _ | _ | _ <;>
        simp only [activityLegWeight, Sum.elim_inl, Sum.elim_inr] <;> positivity⟩
  refine Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl (n := K)
    (wt := legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (w₁ := legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
    (w₂ := legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) hwW.le
    (legWeight_nonneg (by positivity) (by positivity) (by positivity)) he he1 hε hε' hM hsmall 𝒳
    h𝒳 (fun s'' ↦ weakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a
      b' α ℓ₁ c' (A + Cc) s'')
    (fun s'' ↦ barWeakenedFluctuationField (sc := sc) γ w ρ p L β₁ m Γ τf π (expPhaseC q τc) q a
      b' α ℓ₁ V V' (A + Cc) s'') (R := R) (CW := CW)
    (fun k i ↦ (differentiable_weakenedFluctuationField_apply γ w ρ p L β₁ m Γ τf π
      (expPhaseC q τc) q a b' α ℓ₁ c' (A + Cc) k i).differentiableOn)
    (fun k i ↦ (differentiable_barWeakenedFluctuationField_apply γ w ρ p L β₁ m Γ τf π
      (expPhaseC q τc) q a b' α ℓ₁ V V' (A + Cc) k i).differentiableOn)
    (fun s'' hs i ↦ mul_le_mul_of_nonneg_left (Matrix.sum_norm_fromCols_zero_apply_le hc0
      (fun j ↦ ((hWr s'' (hpd s'' hs) j).trans_eq (by rw [hCwdef]; ring)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h4Cw)) i) hwW.le)
    (fun s'' hs i ↦ mul_le_mul_of_nonneg_left (Matrix.sum_norm_fromCols_zero_apply_le hc0
      (fun j ↦ ((hWbr s'' (hpd s'' hs) j).trans_eq (by rw [hCwdef])).trans
        (le_mul_of_one_le_right h4Cw (le_max_right _ _))) i) hwW.le)
    (fun g ↦ ?_) (fun g ↦ ?_) y₃
    (localInteraction (fun x : ChamberSite (n * Nc) ↦ cubeIndex sc K x.1)
      (ordinaryGen (n * Nc) sc s B₁ 0) (ordinaryGen (n * Nc) sc s B₁ 1) ν' m' Er) hy₃e
    (fun X ↦ ?_) hy₃ (fun X _ ↦ ?_) hκ hR' Y hY
  · -- `h/4 + C_W ≤ h/2`
    simp only [legWeight, one_mul]
    rcases (ofLex g).1 with _ | _ | _ <;>
      simp only [activityLegWeight, Sum.elim_inl, Sum.elim_inr] <;> linarith
  · -- `h/4 + r₄ C_W ≤ h`
    simp only [legWeight]
    rcases (ofLex g).1 with _ | _ | _ <;>
      simp only [activityLegWeight, Sum.elim_inl, Sum.elim_inr] <;> linarith
  · exact localInteraction_mem_even hEre m' X
  · exact weightedCoeffNorm_localInteraction_le_secondInput he hCT hν' hNK hvol hs4 hm' Er hEr X

end AbelianGauge
