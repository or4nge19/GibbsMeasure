/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm

/-!
# The one-cell free logarithm `ℓ₀`: evenness and reality

QED3.tex 31a47c5 prop:interacting-one-cell l.18197–18202: "`ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`,
`N₀(t) = e^{ℓ₀(t)}`, analytic on `|t| < t_x^+`. It is independent of `c` and of the admitted
placement, is even and real on the real axis"; proof l.18343–18352 ("Evenness and reality follow
from the corresponding fine determinant symmetries").

* `Extraction.accumulatedDeterminant_neg`, `Extraction.conj_accumulatedDeterminant_star`: the
  accumulated determinant activities are even and real when every local determinant term is and
  every scaling commutes with the negation and the conjugation.
* `sum_accumulatedDeterminant_flow_neg_mul`, `conj_sum_accumulatedDeterminant_flow_ofReal_mul`: the
  determinant part `∑_X 𝔓_k(X, t ĉ)` of `ℓ₀` is even in `t` and real for real `t`, at the probe
  flow, with no hypothesis.
* `Matrix.trace_pow_inv_mul_sub_eq_of_transpose`, `Matrix.tsum_trace_log_neg_eq_of_transpose`: the
  trace-log series of `g_D` is even when the operator obeys a charge-conjugation similarity
  `D(-t) = U D(t)ᵀ U'`, `U U' = 1`; at the coarse operator that similarity is a premise here.

Proved in later files: the similarity at the seam, discharged
(`coarseOperatorC_neg_mul_add_chamberSeamField`), and the evenness of `g_D^0` (ProbeOneCellParity);
the reality of `g_D^0` (ProbeOneCellReality); `ℓ₀` even and real on the real axis
(`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`, ProbeOneCellFreeLog); the determinant part under the
block symmetries with coordinate signs (AccumulatedDeterminantCovariance). Not stated: the
independence of `c` and of the placement (l.18350–18352).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A charge-conjugation similarity preserves the trace powers of the insertion** (the matrix
step behind the evenness of `g_D^θ`, QED3.tex 31a47c5 l.15901–15908 at the coarse operator): if
`U U' = 1`, `D₀ = U D₀ᵀ U'` and `D₂ = U D₁ᵀ U'`, then
`tr((D₀⁻¹ (D₂ - D₀))^i) = tr((D₀⁻¹ (D₁ - D₀))^i)` for every `i`. -/
theorem trace_pow_inv_mul_sub_eq_of_transpose {U U' D₀ D₁ D₂ : Matrix n n ℂ} (hU : U * U' = 1)
    (h₀ : D₀ = U * D₀ᵀ * U') (h₂ : D₂ = U * D₁ᵀ * U') (i : ℕ) :
    ((D₀⁻¹ * (D₂ - D₀)) ^ i).trace = ((D₀⁻¹ * (D₁ - D₀)) ^ i).trace := by
  have hU' : U' * U = 1 := by
    rw [← inv_eq_right_inv hU]
    exact nonsing_inv_mul (A := U) (isUnit_det_of_right_inverse hU)
  have hinv : D₀⁻¹ = U * D₀⁻¹ᵀ * U' := by
    conv_lhs => rw [h₀]
    rw [mul_inv_rev, mul_inv_rev, inv_eq_left_inv hU, inv_eq_right_inv hU,
      ← transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hdiff : D₂ - D₀ = U * (D₁ - D₀)ᵀ * U' := by
    conv_lhs => rw [h₂, h₀]
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hX : D₀⁻¹ * (D₂ - D₀) = U * ((D₁ - D₀) * D₀⁻¹)ᵀ * U' := by
    rw [hdiff]
    conv_lhs => rw [hinv]
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  have hpow : ∀ (Z : Matrix n n ℂ) (j : ℕ), (U * Z * U') ^ j = U * Z ^ j * U' := by
    intro Z j
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U' U, hU', Matrix.one_mul]
  rw [hX, hpow, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul, ← transpose_pow,
    trace_transpose, trace_mul_pow_comm]

/-- **The trace-log series is even under a charge-conjugation similarity**: for a family
`D : ℂ → Matrix n n ℂ` with `D(-t) = U D(t)ᵀ U'` for every `t` and `U U' = 1`, the series
`g(t) = ∑_i (-1)^{i+1} tr((D(0)⁻¹ (D(t) - D(0)))^i) / i` of `g_D` (QED3.tex 31a47c5
eq:interacting-free-coarse-log l.18169–18172) satisfies `g(-t) = g(t)`, term by term (no
summability is needed). At the coarse operator `D(t) = D_*(c_θ + t ĉ)` the similarity is the charge
conjugation of l.15901–15906 at the coarse level (`coarseOperatorC_inv_eq` gives it once the link
and block phases at `c_θ - t ĉ` are the inverses of those at `c_θ + t ĉ`, as at the antiperiodic
seam): a PREMISE here, discharged at the seam by `coarseOperatorC_neg_mul_add_chamberSeamField`
(ProbeOneCellParity). -/
theorem tsum_trace_log_neg_eq_of_transpose (D : ℂ → Matrix n n ℂ) {U U' : Matrix n n ℂ}
    (hU : U * U' = 1) (hD : ∀ t, D (-t) = U * (D t)ᵀ * U') (t : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) * (((D 0)⁻¹ * (D (-t) - D 0)) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) * (((D 0)⁻¹ * (D t - D 0)) ^ i).trace / i := by
  have h₀ : D 0 = U * (D 0)ᵀ * U' := by simpa only [neg_zero] using hD 0
  refine tsum_congr fun i ↦ ?_
  rw [trace_pow_inv_mul_sub_eq_of_transpose hU h₀ (hD t) i]

end Matrix

namespace AbelianGauge.Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The accumulated determinant activities are even** (QED3.tex 31a47c5 l.17957–17962 with the
evenness of `E_j^d`, l.8292): if every scaling is odd and every local determinant term is even,
`𝔓_j(X, -c) = 𝔓_j(X, c)` at every level. -/
theorem accumulatedDeterminant_neg (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (hs : ∀ j c, scale j (-c) = -scale j c)
    (hE : ∀ j X a, Ed j X (-a) = Ed j X a) (j : ℕ) :
    ∀ (X : Finset (C j)) (c : A j),
      accumulatedDeterminant 𝒳 cls scale Ed j X (-c) =
        accumulatedDeterminant 𝒳 cls scale Ed j X c := by
  induction j with
  | zero => exact fun _ _ ↦ rfl
  | succ j ih =>
    intro X c
    simp only [accumulatedDeterminant_succ, externalStep, externalDeterminant, hs, ih, hE]

/-- **The accumulated determinant activities are real** (QED3.tex 31a47c5 l.17957–17962 with the
reality of `E_j^d`, l.8292, `conj E^d(X, Ā) = E^d(X, A)`): if every scaling commutes with the
conjugation and `conj E_j^d(X, ā) = E_j^d(X, a)`, then `conj 𝔓_j(X, c̄) = 𝔓_j(X, c)`. -/
theorem conj_accumulatedDeterminant_star [∀ j, StarAddMonoid (A j)]
    (𝒳 : ∀ j, Finset (Finset (C j))) (cls : ∀ j, Finset (C j) → Finset (C (j + 1)))
    (scale : ∀ j, A (j + 1) → A j) (Ed : ∀ j, Finset (C j) → A j → ℂ)
    (hs : ∀ j c, scale j (star c) = star (scale j c))
    (hE : ∀ j X a, starRingEnd ℂ (Ed j X (star a)) = Ed j X a) (j : ℕ) :
    ∀ (X : Finset (C j)) (c : A j),
      starRingEnd ℂ (accumulatedDeterminant 𝒳 cls scale Ed j X (star c)) =
        accumulatedDeterminant 𝒳 cls scale Ed j X c := by
  have hE0 : ∀ j (X : Finset (C j)), starRingEnd ℂ (Ed j X 0) = Ed j X 0 := fun j X ↦ by
    simpa only [star_zero] using hE j X 0
  induction j with
  | zero => exact fun _ _ ↦ map_zero _
  | succ j ih =>
    intro X c
    simp only [accumulatedDeterminant_succ, externalStep, externalDeterminant, hs, map_sum,
      map_add, map_sub, ih, hE, hE0]

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section OneCellSymmetry

/-- **The determinant part of `ℓ₀` is even** (QED3.tex 31a47c5 prop:interacting-one-cell
l.18200–18202, "is even", for the term `∑_X 𝔓_*(X, t ĉ_c)` of l.18197), a THEOREM with no
hypothesis: at the probe flow, for every level `k`, masses, charges, characters (the local terms
`E_j^d` are symmetrized, `chamberDeterminantTerm_neg`; the connection scaling is odd) and every
real link field `ĉ`, `∑_X 𝔓_k(X, -t ĉ) = ∑_X 𝔓_k(X, t ĉ)`. The evenness of `g_D^0` and of
`ℓ₀`, at the seam of a coarse character with `χ² = 1`:
`tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_neg_mul`,
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`. -/
theorem sum_accumulatedDeterminant_flow_neg_mul (ρ : ℝ) (L : ℕ) [NeZero L] (m T K k : ℕ)
    (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) (t : ℂ) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
              k X (fun l ↦ -t * (ĉ l : ℂ)) =
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
              k X (fun l ↦ t * (ĉ l : ℂ)) := by
  refine sum_congr rfl fun X _ ↦ ?_
  have e : (fun l ↦ -t * (ĉ l : ℂ)) = -fun l ↦ t * (ĉ l : ℂ) := by
    funext l
    simp only [Pi.neg_apply, neg_mul]
  rw [e]
  refine accumulatedDeterminant_neg (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j c ↦ ?_) (fun j X a ↦ ?_) k X _
  · by_cases h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
    · simp only [dite_eq_left h]
      funext l
      simp only [connectionScale, Pi.neg_apply, mul_neg]
    · simp only [dite_eq_right h, neg_zero]
  · exact chamberDeterminantTerm_neg j (mj j) (ej j) (αχ j) X a

/-- **The determinant part of `ℓ₀` is real on the real axis** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18202, "real on the real axis", for the term
`∑_X 𝔓_*(X, t ĉ_c)` of l.18197), a THEOREM with no hypothesis: at the probe flow, for real `t`
and a real link field `ĉ`, `conj (∑_X 𝔓_k(X, t ĉ)) = ∑_X 𝔓_k(X, t ĉ)`, i.e. the value is real
(`conj_chamberDeterminantTerm_star`; the scaling factor `L^{1/2}` is real). The reality of
`g_D^0` and of `ℓ₀`: `conj_tsum_trace_log_coarseOperatorC_chamberGamma_chamberSeamField_ofReal`,
`oneCellFreeLog_neg_eq_and_conj_ofReal_eq`. -/
theorem conj_sum_accumulatedDeterminant_flow_ofReal_mul (ρ : ℝ) (L : ℕ) [NeZero L]
    (m T K k : ℕ) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ) (t : ℝ) :
    starRingEnd ℂ (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
              k X (fun l ↦ (t : ℂ) * (ĉ l : ℂ))) =
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
              k X (fun l ↦ (t : ℂ) * (ĉ l : ℂ)) := by
  rw [map_sum]
  refine sum_congr rfl fun X _ ↦ ?_
  have e : star (fun l ↦ (t : ℂ) * (ĉ l : ℂ)) = fun l ↦ (t : ℂ) * (ĉ l : ℂ) := by
    funext l
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  conv_lhs => rw [← e]
  refine conj_accumulatedDeterminant_star
    (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j c ↦ ?_) (fun j X a ↦ ?_) k X _
  · by_cases h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
    · simp only [dite_eq_left h]
      funext l
      simp only [connectionScale, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    · simp only [dite_eq_right h, star_zero]
  · exact conj_chamberDeterminantTerm_star j (mj j) (ej j) (αχ j) X a

end OneCellSymmetry

end AbelianGauge
