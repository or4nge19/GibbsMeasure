/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSameSlabRegular
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFoldHolder
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusPhotonFold

/-!
# The first fold of the any-side chessboard: `C(n)` along `ℓ₋`, in Schatten form

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
first fold (L4496–4503): `lem:one-step` (L4375–4410) on `C(n)` along the family `ℓ¹ = x₁ - x₂`,
cross-section `⟨n e₊, n e₃⟩`, closing vector `n e₁` (sheared for odd `n`), the cuts at
`jh`, `0 ≤ j ≤ 2k - 1`, and at `n` (L4402). This file proves the operator half of the step:

`|Z_{C(n)}[∏ⱼ Yⱼ]|^{2k} ≤ ∏_{j < 2k-1} ‖𝔖^{D'(a,n,n)}[Yⱼ]‖_{2k}^{2k} ·`
`‖𝔖^{D'(a',n,n)}[Y_exc]‖_{2k}^{2k}`

(`abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_fold`), `k = K + 1`, for every
side `n = (2K + 1) 2b + (2b' + ε)` (odd included), every pair of tori `D'(a, n, n)`, `D'(a', n, n)`
and bounded measurable photon insertions `Yⱼ` of the slabs: the trace Hölder bound HOLDER-DUAL on
the one-step chain of `C(n)` (`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`, the
closing parity on the exceptional slab) and SAME-SLAB for its regular and closing slabs
(`schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular`, `…_closing`). The right side is made of
the slab operators of the folds of `D'(m/2, n, n)` (`a = m/2`, `ε = 0`) and of
`D'(k₁(h + s), n, n)` (`a' = (K + 1)(2b' + ε)`), whose Schatten norms are the folded partition
functions (`integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm`): with them
the step is eq:sides-step (L4386–4393) at the first fold.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2; archived `QED3/OLD/` §10 (`lem:one-step`, `prop:unequal-slabs`,
  `prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

section OfEq

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  (n a₀ a : ℕ) (hSC : S ≤ cubicTorus (n : ℤ)) (hSD₀ : S ≤ diagTorus (a₀ : ℤ) (n : ℤ) (n : ℤ))
  (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (ε : ℤ)
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hSD₀ in
/-- `schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular` with the base point and the step given
up to equality (the form in which a chain presents them). -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular_of_eq [NeZero n] [NeZero a₀]
    [MeasurableSpace (Σ c : Fin 2,
      Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
        Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2,
      Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
        Fin 2))]
    {x v : PlaneCylinder S} {b k H : ℤ}
    (hx : x = planeCylinderHom S (Pi.single 0 1) + k • planeCylinderHom S diagMinusNormal)
    (hv : v = b • planeCylinderHom S diagMinusNormal) (hk : 0 ≤ k)
    (hka : 2 * k + H + 2 ≤ 2 * a₀) (hH : H = planeHeight hS v + twoClassOfs ε 0)
    (hH₀ : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1)
    (hgap : twoClassOfs ε 0 < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0 v hH hgap
        (readLinkField (planeProj hSC) x (axisCoordSeam 0 (cubicTorus_dvd n 0) *
            axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) 0 1
        (b • planeCylinderHom S diagMinusNormal) hH₀ hgap
        (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
        (planeSign hS w ρ M (twoClassOfs 0) 0) (planeRoot hS w ρ M (twoClassOfs 0) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e := by
  subst hx hv
  exact schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular hS hfin r w ρ M n a₀ a hSC hSD₀ hSD
    ε hk hka hH hH₀ hgap Y e

include hSD₀ in
/-- `schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing` with the base point given up to
equality. -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing_of_eq [NeZero n] [NeZero a₀]
    {x : PlaneCylinder S} {b k H : ℤ}
    (hx : x = planeCylinderHom S (Pi.single 0 1) + k • planeCylinderHom S diagMinusNormal)
    (hk : 0 ≤ k) (hka : 2 * k + H + 2 ≤ 2 * a₀) (v : PlaneCylinder S)
    (hvv : planeHeight hS (v - b • planeCylinderHom S diagMinusNormal) = ε)
    (hH : H = planeHeight hS v + twoClassOfs ε 0)
    (hH' : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hgap : twoClassOfs ε 0 < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0 v hH hgap
        (readLinkField (planeProj hSC) x (axisCoordSeam 0 (cubicTorus_dvd n 0) *
            axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0) fockParity
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
        (b • planeCylinderHom S diagMinusNormal) hH' hgap
        (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e := by
  subst hx
  exact schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing hS hfin r w ρ M n a₀ a hSC hSD₀ hSD ε
    hk hka v hvv hH hH' hgap Y e

end OfEq

section FoldOne

/-- **The first fold, operator form** ([LP1] `prop:fold-any-side`, first fold L4496–4503:
`lem:one-step` L4375–4410 on `C(n)` along `ℓ₋` with the cuts of L4402; `prop:unequal-slabs`
L4256–4325 for its Hölder half and SAME-SLAB L4297–4299): for every side
`n = (2K + 1) 2b + (2b' + ε)` (any parity; `b, b' ≥ 2`, `ε ≥ 0`), every pair of tori
`D'(a, n, n)`, `D'(a', n, n)` containing the cross-section `S = ⟨n e₊, n e₃⟩` of `C(n)` along
`ℓ₋`, `w ≥ 0`, `|ρ| ≤ 1`, and bounded measurable photon insertions `Y l` of the `2K + 2` slabs
of the one-step chain of `C(n)` from `e₁` (steps `b m₋`, exceptional closing step
`n e₁ - (2K + 1) b m₋` of height `2b' + ε`; the observable `G` is their product),
`|Z_{C(n)}[G]|^{2(K+1)}` is at most the product of the `2(K+1)`-th powers of the Schatten norms of
the fold slab operators: `𝔖^{D'(a,n,n)}[Y j]` (step `b m₋`, `twoClassOfs 0`) for the `2K + 1`
regular slabs and `𝔖^{D'(a',n,n)}[Y_exc]` (step `b' m₋`, `twoClassOfs ε`) for the exceptional one
(HOLDER-DUAL `abs_integral_photonFermionWeight_pow_le_prod_schattenNorm` on the one-step chain,
SAME-SLAB `schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular_of_eq`, `…_closing_of_eq` with
the diagonal seam of `D'(n, n, n)` off every window). -/
theorem abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_fold {n : ℕ} [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
    (a a' : ℕ) (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))
    (hSD' : S ≤ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {b b' ε : ℤ}
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]
    (hb : 2 ≤ b) (hb' : 2 ≤ b') (hε : 0 ≤ ε)
    (hn : (n : ℤ) = (2 * K + 1) * (2 * b) + (2 * b' + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ j : Fin (2 * K + 1),
      H j.castSucc = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1)
    (hg₀ : ∀ j : Fin (2 * K + 1), twoClassOfs 0 0 < H j.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (b' • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₁ : twoClassOfs ε 0 < H (Fin.last (2 * K + 1)))
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε 0) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain (planeCylinderHom S (Pi.single 0 1))
            (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
              l.castSucc) (twoClassOfs ε 0) (H l) x)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) c * G (fieldStrength _ r 1 c)| ^ (2 * (K + 1)) ≤
      (∏ j : Fin (2 * K + 1), (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S)
          hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) 0 1
          (b • planeCylinderHom S diagMinusNormal) (hH₀ j) (hg₀ j)
          (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs 0) 0) (planeRoot hS w ρ M (twoClassOfs 0) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y j.castSucc D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1))) *
        (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b' • planeCylinderHom S diagMinusNormal) hH₁ hg₁
          (readLinkField (planeProj hSD') (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a' n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * K + 1)) D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (twoClassOfs ε) (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
  have hh : ∀ v, planeHeight hS (planeCylinderHom S v) = v 0 - v 1 := fun v ↦ by
    rw [planeHeight_planeCylinderHom, diagMinusNormal_dotProduct, diagMinusNormal_dotProduct]
    simp [diagMinusNormal]
  have hb2 := planeHeight_zsmul_diagMinusNormal hS b
  have hb2' := planeHeight_zsmul_diagMinusNormal hS b'
  have hgn : planeHeight hS (planeCylinderHom S ![(n : ℤ), 0, 0]) = n := by
    rw [hh]
    simp
  have hcl := closing_cubicTorus_diagMinus_anySide (n : ℤ)
  have hsec := planeProj_chain_of_closing hSec hcl.1 hcl.2
    (oneStepChain_last_sub (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K)
  have hSD₀ : S ≤ diagTorus (n : ℤ) (n : ℤ) (n : ℤ) := fun v hv ↦
    ((isSection_cubicTorus_diagMinus_anySide (n : ℤ) (n : ℤ) v).1 ((hSec v).1 hv)).1
  have hs : ∀ l : Fin (2 * K + 2), oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
        l.castSucc = planeCylinderHom S (Pi.single 0 1) +
          (((l : ℕ) : ℤ) * b) • planeCylinderHom S diagMinusNormal := fun l ↦ by
    rw [oneStepChain_castSucc, ← natCast_zsmul, smul_smul]
  have hvreg : ∀ j : Fin (2 * K + 1), oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
        j.castSucc.succ - oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
        j.castSucc.castSucc = b • planeCylinderHom S diagMinusNormal := fun j ↦
    oneStepChain_sub_of_ne _ _ _ K (Fin.castSucc_lt_last j).ne
  have hvexc : planeHeight hS (oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
        (Fin.last (2 * K + 1)).succ - oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
        (Fin.last (2 * K + 1)).castSucc - b' • planeCylinderHom S diagMinusNormal) = ε := by
    rw [oneStepChain_sub_last, map_sub, map_sub, map_nsmul, nsmul_eq_mul, hgn, hb2, hb2']
    push_cast
    linarith
  have hHall : ∀ l : Fin (2 * K + 2), H l = planeHeight hS
      (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (b • planeCylinderHom S diagMinusNormal)
        (planeCylinderHom S ![(n : ℤ), 0, 0]) K l.succ -
      oneStepChain (planeCylinderHom S (Pi.single 0 1)) (b • planeCylinderHom S diagMinusNormal)
        (planeCylinderHom S ![(n : ℤ), 0, 0]) K l.castSucc) + twoClassOfs ε 0 := by
    intro l
    induction l using Fin.lastCases with
    | last =>
      rw [hH₁]
      have e1 : twoClassOfs ε 1 = ε := rfl
      have e0 : twoClassOfs ε 0 = 0 := rfl
      rw [e1, e0]
      rw [map_sub] at hvexc
      linarith
    | cast j =>
      rw [hH₀ j, hvreg j]
      rfl
  have hHg : ∀ l : Fin (2 * K + 2), twoClassOfs ε 0 < H l := by
    intro l
    induction l using Fin.lastCases with
    | last => exact hg₁
    | cast j => exact hg₀ j
  have hgap : ∀ j : Fin (2 * K + 2),
      planeHeight hS (oneStepChain (planeCylinderHom S (Pi.single 0 1))
        (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
          j.castSucc) + twoClassOfs ε 0 + 2 <
      planeHeight hS (oneStepChain (planeCylinderHom S (Pi.single 0 1))
        (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
          j.succ) + twoClassOfs ε 0 := fun j ↦ by
    have h1 := oneStepChain_gap (planeHeight hS) (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
      (twoClassOfs ε 0) 1 (by rw [hb2]; omega) (by rw [hgn, hb2]; linarith) j
    linarith
  have key := abs_integral_photonFermionWeight_pow_le_prod_schattenNorm (planeCylinderHom S)
    (planeProj (le_of_isSection hSec)) hfin r (K := K)
    (s := oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K)
    (twoClassOfs ε) (q := fun _ ↦ 0) (normalFrame diagMinusNormal) w ρ M
    (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
      axisCoordSeam 2 (cubicTorus_dvd n 2))
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr
    diagMinusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two) (surjective_planeProj _) hsec.1
    hsec.2 rfl hgap (fun l ↦ slabCross_diagMinus hS w ρ M hw hρ ε _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ) (fun _ ↦ 1 / 4)
    (fun l ↦ oneStepChain (planeCylinderHom S (Pi.single 0 1))
      (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K l.succ -
      oneStepChain (planeCylinderHom S (Pi.single 0 1)) (b • planeCylinderHom S diagMinusNormal)
        (planeCylinderHom S ![(n : ℤ), 0, 0]) K l.castSucc) H (fun _ ↦ rfl) hHall hHg
    (fun l ↦ readLinkField (planeProj (le_of_isSection hSec))
      (oneStepChain (planeCylinderHom S (Pi.single 0 1)) (b • planeCylinderHom S diagMinusNormal)
        (planeCylinderHom S ![(n : ℤ), 0, 0]) K l.castSucc)
      (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
        axisCoordSeam 2 (cubicTorus_dvd n 2))) (fun _ _ _ ↦ rfl) (Y := Y) hYm
    (by norm_num : (0 : ℝ) < 1 / 4) hC
    (fun l D ↦ (mul_le_mul_of_nonneg_right (hYb l D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num)
        (fun _ ↦ by norm_num) D) hC)) (G := G) hYG B
  have hint : (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
      (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli
        w ρ M (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
          axisCoordSeam 2 (cubicTorus_dvd n 2)) c * G (fieldStrength _ r 1 c)) =
      ∫ c : Configuration (fun μ ↦ ((planeProj (le_of_isSection hSec)).comp
        (planeCylinderHom S)) (Pi.single μ 1)) r 1, photonFermionWeight
          ((planeProj (le_of_isSection hSec)).comp (planeCylinderHom S))
          (normalFrame diagMinusNormal) w ρ M (axisCoordSeam 0 (cubicTorus_dvd n 0) *
            axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)) c *
            G (fieldStrength _ r 1 c) :=
    integral_congr_ae (ae_of_all _ fun c ↦ congrArg (· * G (fieldStrength _ r 1 c))
      (photonFermionWeight_normalFrame diagMinusNormal _ w ρ M _ c).symm)
  rw [hint]
  refine key.trans_eq ((Fin.prod_univ_castSucc _).trans ?_)
  have hKb : 0 ≤ (K : ℤ) * b := mul_nonneg (by positivity) (by omega)
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right (Fin.castSucc_lt_last j).ne]
    have hj : ((j : ℕ) : ℤ) ≤ 2 * K := by
      have := j.isLt
      omega
    have hjb : ((j : ℕ) : ℤ) * b ≤ (2 * K) * b := mul_le_mul_of_nonneg_right hj (by omega)
    have hHj : H j.castSucc = 2 * b := by
      rw [hH₀ j, hb2]
      exact add_zero _
    have hka : 2 * ((((j.castSucc : Fin (2 * K + 2)) : ℕ) : ℤ) * b) + H j.castSucc + 2 ≤
        2 * ((n : ℕ) : ℤ) := by
      rw [Fin.val_castSucc, hHj]
      linarith
    exact congrArg (· ^ (2 * (K + 1)))
      (schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular_of_eq hS hfin r w ρ M n n a
        (le_of_isSection hSec) hSD₀ hSD ε (hs j.castSucc) (hvreg j)
        (mul_nonneg (by positivity) (by omega)) hka (hHall j.castSucc) (hH₀ j)
        (hHg j.castSucc) (Y j.castSucc) _)
  · rw [ite_eq_left rfl]
    have hHl : H (Fin.last (2 * K + 1)) = 2 * b' + ε := by
      rw [hH₁, hb2']
      rfl
    have hka : 2 * ((((Fin.last (2 * K + 1) : Fin (2 * K + 2)) : ℕ) : ℤ) * b) +
        H (Fin.last (2 * K + 1)) + 2 ≤ 2 * ((n : ℕ) : ℤ) := by
      rw [Fin.val_last, hHl]
      push_cast
      linarith
    exact congrArg (· ^ (2 * (K + 1)))
      (schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing_of_eq hS hfin r w ρ M n n a'
        (le_of_isSection hSec) hSD₀ hSD' ε (hs (Fin.last (2 * K + 1)))
        (mul_nonneg (by positivity) (by omega)) hka _ hvexc (hHall (Fin.last (2 * K + 1))) hH₁
        (hHg (Fin.last (2 * K + 1))) (Y (Fin.last (2 * K + 1))) _)

/-- **The first fold, as printed in power form** ([LP1] `prop:fold-any-side`, first fold
L4496–4503: eq:sides-step L4386–4393 of `lem:one-step` on `C(n)` along `ℓ₋`, raised to the power
`2k₁`, `k₁ = K + 1`): under the hypotheses of
`abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_fold` with `a = m/2 = (K + 1) 2b`,
`a' = k₁(h + s) = (K + 1)(2b' + ε)`, `ε ≤ 1`, the exceptional slab without insertion (`Y_exc = 1`,
the indices lie in the regular slabs, L4496) and each regular insertion `Y j` the class-`0` member
of a family `F j` reflected into the class `1` by the mirror of the fold (`hF1`), whose fold
observable on `D'(m/2, n, n)` is `G' j` (`hYG'`, the array `𝔑₁^{j,2k₁}` of L4366–4373):
`|Z_{C(n)}[G]|^{2k₁} ≤ ∏ⱼ Z_{D'(m/2,n,n)}[G' j] · Z_{D'(k₁(h+s),n,n)}[1]`
(eq:sides-slab-norm `integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm` for
the regular slabs at `ε = 0` and `integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm`
for the exceptional one). Every factor on the right is `≥ 0` (a `2k₁`-th power of a Schatten
norm), so this is eq:sides-step after the `2k₁`-th root. -/
theorem abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold {n : ℕ} [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (a a' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ))]
    (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    {K : ℕ} {b b' ε : ℤ} (hb : 2 ≤ b) (hb' : 2 ≤ b') (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hn : (n : ℤ) = (2 * K + 1) * (2 * b) + (2 * b' + ε))
    (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + 0)) (ha' : (a' : ℤ) = ((K : ℤ) + 1) * (2 * b' + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ j : Fin (2 * K + 1),
      H j.castSucc = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1)
    (hg₀ : ∀ j : Fin (2 * K + 1), twoClassOfs 0 0 < H j.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) =
      planeHeight hS (b' • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₁ : twoClassOfs ε 0 < H (Fin.last (2 * K + 1))) {H₁ : ℤ}
    (hH₁f : H₁ = planeHeight hS ((b + 0) • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 0)
    (hg₁f : twoClassOfs 0 1 < H₁) (hoH : twoClassOfs 0 0 + H₁ = 2 * (b + 0))
    (hHo : ∀ j : Fin (2 * K + 1), H j.castSucc + twoClassOfs 0 1 = 2 * (b + 0))
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε 0) (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C)
    (F : Fin (2 * K + 1) → (c : Fin 2) → (H : ℤ) →
      SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs 0 c) H →
        ℝ)
    (hYF : ∀ j D, Y j.castSucc D = F j 0 (H j.castSucc) D)
    (hF1 : ∀ j D, F j 1 H₁ D = F j 0 (H j.castSucc)
      (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) r
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + 0)) hoH (hHo j) D))
    (hY1 : ∀ D, Y (Fin.last (2 * K + 1)) D = 1)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain (planeCylinderHom S (Pi.single 0 1))
            (b • planeCylinderHom S diagMinusNormal) (planeCylinderHom S ![(n : ℤ), 0, 0]) K
              l.castSucc) (twoClassOfs ε 0) (H l) x))
    {G' : Fin (2 * K + 1) →
      (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG' : ∀ j x, G' j (torusField r (fun i ↦ ((planeProj hSD).comp (planeCylinderHom S))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * K + 2), F j (foldChainClass K l.castSucc)
          (if Even (l : ℕ) then H j.castSucc else H₁)
          (readSlab (planeProj hSD) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b 0 K l.castSucc)
            (twoClassOfs 0 (foldChainClass K l.castSucc))
            (if Even (l : ℕ) then H j.castSucc else H₁) x)) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) c * G (fieldStrength _ r 1 c)| ^ (2 * (K + 1)) ≤
      (∏ j : Fin (2 * K + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
            (diagTorusBackground a n n 1 0 1) c * G' j (fieldStrength _ r 1 c)) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a' : ℤ) (n : ℤ) (n : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a' : ℤ)
            (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a' n n 1 0 1) c := by
  classical
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o
      H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin o H
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hSecA : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
    fun v ↦ (hSec v).trans (mem_planeSection.symm.trans
      (isSection_cubicTorus_diagMinus_anySide (a : ℤ) (n : ℤ) v))
  have hSecA' : ∀ v, v ∈ S ↔ v ∈ diagTorus (a' : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
    fun v ↦ (hSec v).trans (mem_planeSection.symm.trans
      (isSection_cubicTorus_diagMinus_anySide (a' : ℤ) (n : ℤ) v))
  have hop := abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_fold hSec hS hfin a a'
    hSD (le_of_isSection hSecA') r w ρ M hb hb' hε hn hr hw hρ H hH₀ hg₀ hH₁ hg₁ hYm hC hYb hYG
  refine hop.trans_eq ?_
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hFm : Measurable (F j 0 (H j.castSucc)) := by
      have e : Y j.castSucc = F j 0 (H j.castSucc) := funext (hYF j)
      rw [← e]
      exact hYm j.castSucc
    have hFb : ∀ D, |F j 0 (H j.castSucc) D| ≤ C := fun D ↦ by
      rw [← hYF j D]
      exact hYb j.castSucc D
    simp only [hYF j]
    exact (integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm hSecA hS hfin r w
      ρ M (hH₀ j) (hg₀ j) hH₁f hg₁f hoH (hHo j) (K := K) hb le_rfl zero_le_one ha hr hw hρ (F j)
      hFm hC hFb (hF1 j) (hYG' j)).symm
  · simp only [hY1, Complex.ofReal_one, map_one]
    exact (integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm hSecA' hS hfin r w ρ M
      hH₁ hg₁ (K := K) hb' hε hε1 ha' hr hw hρ).symm

end FoldOne

/-! ### The instance at the printed scale and an odd side -/

section Witness

/-- **The first fold at the printed scale `h = 18`, `m = 72`, at the odd side `n = 73`** (`K = 1`,
`b = b' = 9`, `ε = 1`: three regular slabs of height `18` and the exceptional slab of odd height
`19 = h + s`; the replacement tori `D'(36, 73, 73) = D'(m/2, n, n)` and
`D'(38, 73, 73) = D'(k₁(h + s), n, n)`), the instance of
`abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold` with empty insertions:
`Z_{C(73)}[1]^4 ≤ Z_{D'(36,73,73)}[1]^3 · Z_{D'(38,73,73)}[1]`. -/
theorem abs_integral_photonFermionWeight_cubicTorus_seventyThree_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus ((73 : ℕ) : ℤ)))
          pauli w ρ M (axisCoordSeam 0 (cubicTorus_dvd 73 0) *
            axisCoordSeam 1 (cubicTorus_dvd 73 1) * axisCoordSeam 2 (cubicTorus_dvd 73 2)) c * 1| ^
              (2 * (1 + 1)) ≤
      (∏ _j : Fin (2 * 1 + 1), ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((73 : ℕ) : ℤ)
            ((73 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 73 73 1 0 1) c * 1) *
        ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((38 : ℕ) : ℤ)
          ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((38 : ℕ) : ℤ) ((73 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 38 73 73 1 0 1) c := by
  have hSec : ∀ v, v ∈ planeSection (cubicTorus ((73 : ℕ) : ℤ)) diagMinusNormal ↔
      v ∈ cubicTorus ((73 : ℕ) : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have h9 := planeHeight_zsmul_diagMinusNormal hS 9
  have h90 := planeHeight_zsmul_diagMinusNormal hS (9 + 0)
  have hH₀ : ∀ j : Fin (2 * 1 + 1),
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagMinusNormal) + twoClassOfs 0 1 :=
    fun j ↦ by
      have := j.isLt
      dsimp only
      rw [h9, Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
      rfl
  have hHo : ∀ j : Fin (2 * 1 + 1),
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc +
        twoClassOfs 0 1 = 2 * (9 + 0) := fun j ↦ by
    have := j.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
    rfl
  have hg₀ : ∀ j : Fin (2 * 1 + 1), twoClassOfs 0 0 <
      (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) j.castSucc := fun j ↦ by
    have := j.isLt
    dsimp only
    rw [Fin.val_castSucc, ite_eq_right (show (j : ℕ) ≠ 3 by omega)]
    decide
  have hH₁ : (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18)
      (Fin.last (2 * 1 + 1)) =
        planeHeight hS ((9 : ℤ) • planeCylinderHom _ diagMinusNormal) + twoClassOfs 1 1 := by
    rw [h9]
    rfl
  have hH₁f : (18 : ℤ) = planeHeight hS (((9 : ℤ) + 0) • planeCylinderHom _ diagMinusNormal) +
      twoClassOfs 0 0 := by
    rw [h90]
    rfl
  exact abs_integral_photonFermionWeight_cubicTorus_diagMinus_pow_le_prod_fold hSec hS hfin 36 38
    (planeSection_cubicTorus_diagMinus_le_diagTorus 36 73) r w ρ M (K := 1) (b := 9) (b' := 9)
    (ε := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) hr hw hρ (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (19 : ℤ) else 18) hH₀
    hg₀ hH₁ (by decide) hH₁f (by decide) (by decide) hHo
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) zero_le_one (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (G := fun _ ↦ 1)
    (fun _ ↦ Finset.prod_const_one.symm) (G' := fun _ _ ↦ 1) (fun _ _ ↦ Finset.prod_const_one.symm)

end Witness

end AbelianGauge
