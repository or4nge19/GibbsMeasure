/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows
public import GibbsMeasure.Model.LatticeGauge.BlockAverageNull

/-!
# The pair transport of the last bond

The evaluated pair legs at the boundary pairs `(x, x^{(3)})` of the last bond are the Hölder
quotient `holderQuotientC` of the reconstruction rows (QED3.tex 31a47c5 l.9070–9086: "the type-3
pairs leaving `Y`, which are admissible boundary pairs of length `η_k`"; l.11404–11408:
`(δ_{α,B} H_k)((x, x'), u) = d_X(x, x')^{-α} (U_B(x, x') H_k(x', u) - H_k(x, u))`). On a pair of
neighbouring photon sites the six coordinate-order contours are the single link:

* `LatticeGauge.Abelian.contourSumₗ_units_smul_single`: the contour average along a unit offset
  `±e_ν` is the field on the link (`-` the field on the link behind);
* `LatticeGauge.Abelian.torusOffset_add_units_smul_single`: on `(ℤ/T)^ι`, `T ≥ 3`, the offset of
  `c ± e_ν` from `c` is `±e_ν`;
* `AbelianGauge.pairTransport_chamberNeighbor_last`: `U_B(x, x^{(3)})` is the bond phase
  `bondPhaseC` of the link field `e^{iqB}` on the last bond;
* `AbelianGauge.torusSupDist_chamberNeighbor_last_le_one`: the photon sites of `x` and `x^{(3)}`
  are at sup distance at most `1`, so `d_X(x, x^{(3)}) = η_k`;
* `AbelianGauge.chamberPairQuotient_lastBond`: the row of `chamberPairQuotient` at the pair
  `(x, x^{(3)})` is the row of `holderQuotientC` at `x`, with the scale `η_k^α = (1/L^k)^α`.

These are the matching (i) of the route step B2 (the reconstruction identity of the evaluation
maps): the print's hypothesis "`χ = δ_{α,B} ψ` on these boundary pairs" (l.10918–10921) holds for
the carrier's evaluation of the pair legs.

## References

* QED3.tex 31a47c5: l.9040–9052 (the row, the last bond), l.9064–9086, l.11376–11408.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [DecidableEq ι]

/-- **The contour average along a unit offset** `±e_ν`: every coordinate-order contour is the
single step along `ν`, so the average is `A` on the link `⟨x, ν⟩` (forward) or `-A` on the link
`⟨x - e ν, ν⟩` (backward). -/
theorem contourSumₗ_units_smul_single (e : ι → X) (x : X) (ν : ι) (ε : ℤˣ)
    (A : LatticeLink X ι → ℝ) :
    contourSumₗ e x ((ε : ℤ) • Pi.single ν 1) A =
      if ε = 1 then A ⟨x, ν⟩ else -A ⟨x - e ν, ν⟩ := by
  have hw : ∀ w ∈ contourFamily ((ε : ℤ) • Pi.single ν (1 : ℤ)),
      pathSum e A x w = pathSum e A x [(ν, decide (0 ≤ (ε : ℤ)))] := by
    intro w hw
    obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw
    rw [axialWord_eq_replicate ho (ho' ν) fun μ hμ ↦ by simp [hμ]]
    simp
  rw [contourSumₗ_apply, sum_congr rfl hw, sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (card_contourFamily_pos _).ne'), one_mul, pathSum_cons,
    pathSum_nil, add_zero]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · have h : (-1 : ℤˣ) ≠ 1 := fun h ↦ absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) h) (by norm_num)
    simp [h]

omit [Fintype ι] in
/-- **The offset of a unit step** on `(ℤ/T)^ι`, `T ≥ 3`: the offset of `c ± e_ν` from `c` is
`±e_ν`. -/
theorem torusOffset_add_units_smul_single {T : ℕ} [NeZero T] (hT : 3 ≤ T) (c : ι → ZMod T)
    (ν : ι) (ε : ℤˣ) :
    torusOffset c (c + (ε : ℤ) • Pi.single ν (1 : ZMod T)) = (ε : ℤ) • Pi.single ν 1 := by
  funext σ
  simp only [torusOffset, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, Pi.single_apply]
  split_ifs with h
  · refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Set.mem_Ioc] <;> omega
  · simp

end LatticeGauge.Abelian

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

variable {T : ℕ} [NeZero T]

/-- **The photon sites of a last bond are neighbours** (`T ≥ 3`): `x` and `x^{(3)}` are at sup
distance at most `1`, so the length `d_X(x, x^{(3)})` of the boundary pair is the mesh. -/
theorem torusSupDist_chamberNeighbor_last_le_one (hT : 3 ≤ T) (x : ChamberSite T) :
    ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 ≤ 1 := by
  rw [ZMod.torusSupDist_comm, ZMod.torusSupDist_le_iff, chamberNeighbor_last_fst,
    ZMod.torusCast_single]
  intro μ
  have h := congrFun (torusOffset_add_units_smul_single hT x.1 (x.2.right 0)
    (x.2.left (x.2.right 0))) μ
  simp only [torusOffset] at h
  rw [h]
  by_cases hμ : μ = x.2.right 0
  · subst hμ
    simp
  · simp [Pi.single_eq_of_ne hμ]

/-- **The transport of the last bond** (QED3.tex 31a47c5 l.9046–9052, l.11404–11408): for
`T ≥ 3`, the pair transport `U_B(x, x^{(3)})` of the photon sites of a chamber site `x` and of its
neighbour across the last bond is the bond phase of the link field `e^{iqB}` on that bond. -/
theorem pairTransport_chamberNeighbor_last (hT : 3 ≤ T) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : ChamberSite T) :
    pairTransport q B x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 =
      bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last 3) := by
  rw [bondPhaseC_last, bondLink, chamberNeighbor_last_fst, ZMod.torusCast_single, pairTransport,
    torusOffset_add_units_smul_single hT, LinearMap.complexExtend_apply,
    contourSumₗ_units_smul_single, contourSumₗ_units_smul_single]
  have hB : ∀ l, ((B l).re : ℂ) + Complex.I * ((B l).im : ℂ) = B l := fun l ↦ by
    rw [mul_comm]
    exact Complex.re_add_im _
  by_cases h : x.2.left (x.2.right 0) = 1
  · simp only [h, ↓reduceIte, linkPhaseC_linkEquiv]
    congr 1
    linear_combination (Complex.I * q) * hB ⟨x.1, x.2.right 0⟩
  · simp only [h, ↓reduceIte, linkPhaseC_linkEquiv, ← Complex.exp_neg]
    congr 1
    push_cast
    linear_combination (-(Complex.I * q)) * hB ⟨x.1 - Pi.single (x.2.right 0) 1, x.2.right 0⟩

/-- **The evaluated pair legs at the boundary pairs** (QED3.tex 31a47c5 l.9070–9086 with
l.11404–11408; the hypothesis "`χ = δ_{α,B} ψ` on these boundary pairs" of l.10918–10921 for the
carrier's evaluation): for `T ≥ 3`, the row of the Hölder quotient `chamberPairQuotient` at the
pair `(x, x^{(3)})` is the row at `x` of the Hölder quotient `holderQuotientC` of the
reconstruction rows, with the scale `η_k^α = (1/L^k)^α` and the link field `e^{iqB}`. -/
theorem chamberPairQuotient_lastBond (L k sc : ℕ) (hT : 3 ≤ T) (q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : ChamberSite T)
    (hx : x ≠ chamberNeighbor (ZMod.torusCast T) x (Fin.last 3) ∧
      ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 ≤ sc)
    (σ : Fin 2 ⊕ Fin 2) :
    chamberPairQuotient L k sc q α B
        ((⟨(x, chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)), hx⟩ : HolderPair T sc), σ) =
      holderQuotientC (ZMod.torusCast T) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) (linkPhaseC q B)
        (x, σ) := by
  funext b
  have hd : max (ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 : ℝ)
      1 = 1 := max_eq_right (by exact_mod_cast torusSupDist_chamberNeighbor_last_le_one hT x)
  rw [chamberPairQuotient, holderQuotientC, Matrix.holderQuotient_apply_of_scalar,
    Matrix.holderQuotient_apply_of_scalar]
  simp only [hd, pairTransport_chamberNeighbor_last hT, id]

end AbelianGauge
