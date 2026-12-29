/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFoldChain
public import GibbsMeasure.Model.AbelianGauge.DualChainHolder

/-!
# The fold Hölder bound along `ℓ₋` at the empty slab, at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`
(L4256–4287): the two displays `eq:sides-slab-norm` (L4275–4277) and `eq:sides-holder`
(L4278–4281) composed, for the empty slab along `ℓ₋ = x₁ - x₂` on the replacement torus
`𝕋(Ξ₁; 2(K + 1) t) = D'((K + 1) t, n, n)` of the cubic torus `C(n)` (every side `n`, every slab
height `t = 2b + ε`, odd included).

* `integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm`: `eq:sides-slab-norm` as
  printed for the empty slab, `Z_{D'}[1] = ‖𝔖[1]‖_{2(K+1)}^{2(K+1)}` (the trace form
  `integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow` and
  `ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`); in particular `≥ 0`.
* `abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow`: the composition of
  HOLDER-DUAL (`abs_integral_photonFermionWeight_le_prod_rpow_of_fold`) with this fold identity
  on the alternating chain of `D'` itself — the witness that the hypothesis `hZ` of
  eq:sides-holder is discharged by a fold identity with no restatement (the odd slabs carry
  `𝔖[1]⋆`, `ContinuousLinearMap.schattenNorm_adjoint`).
* `abs_integral_photonFermionWeight_diagTorus_five_seven_le_prod_rpow`: the instance at the odd
  side `n = 7` with the odd slab height `5` (`K = 0`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `prop:unequal-slabs`, `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge
open scoped InnerProductSpace

namespace AbelianGauge

section FoldHolder

variable {a n : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq (PlaneCylinder S)]
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ j, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {b ε : ℤ} {H₀ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hg₀ : twoClassOfs ε 0 < H₀)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **eq:sides-slab-norm for the empty slab along `ℓ₋`, as printed** ([LP1] `prop:unequal-slabs`,
`eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`, at `Gⱼ = 1` on
`𝕋ⱼ = D'((K + 1)(2b + ε), n, n)`, `2k = 2(K + 1)`): for every side `n`, `b ≥ 2`, `ε ∈ {0, 1}`,
`w ≥ 0`, `|ρ| ≤ 1`, `Z_{D'}[1] = ‖𝔖[1]‖_{2(K+1)}^{2(K+1)}`, `𝔖[1]` the dual slab operator of the
slab from the level `0` to the level `b m` (offset `ε`) in the transverse seam read from `[e₁]`
(`integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow`; it is Hilbert–Schmidt,
`tsum_enorm_dualSlabOp_apply_sq_ne_top`). -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm {K : ℕ}
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun _ ↦ 1)).schattenNorm (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (twoClassOfs ε) (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
  have hb2 : planeHeight hS (b • planeCylinderHom S diagMinusNormal) = 2 * b :=
    planeHeight_zsmul_diagMinusNormal hS b
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hb2]; rfl)
  have hHS := tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) diagMinusNormal_dvd_two hr (c := 0) (c' := 1)
    (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
    (by rw [hH₀']; change (0 : ℤ) + 2 < 2 * b + ε; omega)
    (by rw [hb2]; change ε + 2 < 2 * b + 0; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n))) (fun _ ↦ 1 / 4)
    (G := fun _ ↦ 1) (fun _ ↦ measurable_const) (κ := 1 / 4) (CG := 1) (by norm_num)
    zero_le_one (fun D K' ↦ norm_repr_one_mul_le (slabWeight_nonneg (r := r) _ D)
      (by
        rw [abs_one, one_mul, one_mul]
        exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D) K') B
  exact ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner B hHS
    (Nat.succ_ne_zero K) (integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow hSec
      hS hfin r w ρ M hH₀ hg₀ hb hε hε1 ha hr hw hρ B)

end FoldHolder

/-! ### The composition of HOLDER-DUAL with the fold identity -/

section Compose

/-- The assembly of `abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow` with the
heights `H₀ = 2b + ε`, `H₁ = 2(b + ε)` of the two slabs and the order of the torus sites given
(the data are discharged there). -/
theorem abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow_of_heights {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) {K : ℕ} {b ε H₀ H₁ : ℤ}
    (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₀ : twoClassOfs ε 0 < H₀)
    (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hg₁ : twoClassOfs ε 1 < H₁) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε)) (hH₀' : H₀ = 2 * b + ε) (hH₁' : H₁ = 2 * (b + ε))
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c ∧
      |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c| ≤
        ∏ _j : Fin (2 * K + 2), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
              (diagTorusBackground a n n 1 0 1) c) ^ (1 / ((2 * (K + 1) : ℕ) : ℝ)) := by
  classical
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
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (twoClassOfs ε) (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
  have hτinv := reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus hS (le_of_isSection hSec)
    (dvd_two_of_mem_diagTorus a n n) (b + ε) (planeCylinderHom S (Pi.single 0 1))
  have hcl := closing_diagTorus_diagMinus_anySide (a : ℤ) (n : ℤ) (n : ℤ)
  have hlast : diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K
      (Fin.last (2 * K + 2)) - diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K 0 =
        planeCylinderHom S ![(a : ℤ), -(a : ℤ), 0] := by
    rw [diagMinusFoldChain_last_sub, ← ha, ← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal]
  have hch := planeProj_chain_of_closing hSec hcl.1 hcl.2 hlast
  have hv : ∀ l : Fin (2 * K + 2),
      diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.succ -
        diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc =
      if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
        else (b + ε) • planeCylinderHom S diagMinusNormal := fun l ↦ by
    rw [diagMinusFoldChain_sub, ite_smul]
  have hH : ∀ l : Fin (2 * K + 2), (if Even (l : ℕ) then H₀ else H₁) =
      planeHeight hS (if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
        else (b + ε) • planeCylinderHom S diagMinusNormal) +
      twoClassOfs ε (foldChainClass K (finRotate (2 * K + 2) l).castSucc) := fun l ↦ by
    rw [foldChainClass_finRotate]
    by_cases he : Even (l : ℕ)
    · simp only [he, ↓reduceIte]
      exact hH₀
    · simp only [he, ↓reduceIte]
      exact hH₁
  have hHg : ∀ l : Fin (2 * K + 2),
      twoClassOfs ε (foldChainClass K l.castSucc) < if Even (l : ℕ) then H₀ else H₁ := fun l ↦ by
    rw [foldChainClass_castSucc]
    by_cases he : Even (l : ℕ)
    · simp only [he, ↓reduceIte]
      exact hg₀
    · simp only [he, ↓reduceIte]
      exact hg₁
  have hZ1 := integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm hSec hS hfin r w ρ
    M hH₀ hg₀ (K := K) hb hε hε1 ha hr hw hρ
  have key := abs_integral_photonFermionWeight_le_prod_rpow_of_fold
    (planeCylinderHom S) (planeProj (le_of_isSection hSec)) hfin r (K := K)
    (s := diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K) (twoClassOfs ε)
    (q := foldChainClass K) (normalFrame diagMinusNormal) w ρ M (diagTorusBackground a n n 1 0 1)
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr
    diagMinusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two) (surjective_planeProj _) hch.1
    hch.2 (foldChainClass_last K) (diagMinusFoldChain_gap hS _ hb hε K)
    (fun l ↦ slabCross_diagMinus hS w ρ M hw hρ ε _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ) (fun _ ↦ 1 / 4)
    (fun l ↦ if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
      else (b + ε) • planeCylinderHom S diagMinusNormal)
    (fun l ↦ if Even (l : ℕ) then H₀ else H₁) hv hH hHg
    (fun l ↦ if l = Fin.last (2 * K + 1) then
      readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1))
      else readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
    (fun l c hc ↦ readLinkField_diagTorusBackground_diagMinusFoldChain hSec hS hfin hb hε ha
      hH₀' hH₁' l hc)
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one
    (fun l D ↦ by
      beta_reduce
      rw [abs_one, one_mul, one_mul]
      exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
    (G := fun _ ↦ 1) (fun _ ↦ Finset.prod_const_one.symm) B
    (fun _ ↦ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c)
    (fun l ↦ hZ1.trans (Eq.trans (by
        by_cases he : Even (l : ℕ)
        · rw [ite_eq_left he]
        · rw [ite_eq_right he, ContinuousLinearMap.schattenNorm_adjoint]) (congrArg
      (fun T ↦ ContinuousLinearMap.schattenNorm T (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)))
      (dualSlabOp_diagMinusFoldChain hS hfin r w ρ M hr hb hε hε1 hH₀ hg₀ hH₁ hg₁ hoH hHo
        _ hτinv l (hH l) (hHg l))).symm))
  refine ⟨key.1 0, Eq.trans_le ?_ key.2⟩
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact (photonFermionWeight_normalFrame diagMinusNormal _ _ _ _ _ c).symm.trans (mul_one _).symm

/-- **eq:sides-holder composed with eq:sides-slab-norm at the empty slab along `ℓ₋`, at every
side** ([LP1] `prop:unequal-slabs` L4256–4287: `eq:sides-holder` L4278–4281 through the reduction
`abs_integral_photonFermionWeight_le_prod_rpow_of_fold` (HOLDER-DUAL), its hypothesis `hZ`
discharged by `eq:sides-slab-norm` L4275–4277 for the empty slab,
`integral_photonFermionWeight_diagTorus_diagMinus_eq_schattenNorm`, on the alternating chain of
`2(K + 1)` slabs of `D'((K + 1)(2b + ε), n, n)` itself): for every side `n`, `b ≥ 2`, `ε ∈ {0, 1}`,
`w ≥ 0`, `|ρ| ≤ 1`, the folded partition function `Z_{D'}[1]` is `≥ 0` and
`|Z_{D'}[1]| ≤ ∏ⱼ Z_{D'}[1]^{1/(2(K+1))}` (here an equality: every slab of the chain is the slab
of the fold). The witness that HOLDER-DUAL composes with a fold identity with no restatement. -/
theorem abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))] (r : ℝ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {K : ℕ} {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε)) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) :
    0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c ∧
      |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c| ≤
        ∏ _j : Fin (2 * K + 2), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
              (diagTorusBackground a n n 1 0 1) c) ^ (1 / ((2 * (K + 1) : ℕ) : ℝ)) := by
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hSec : ∀ v, v ∈ planeSection (cubicTorus (n : ℤ)) diagMinusNormal ↔
      v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 :=
    isSection_cubicTorus_diagMinus_anySide a n
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  have : Countable (PlaneCylinder (planeSection (cubicTorus (n : ℤ)) diagMinusNormal)) :=
    Quotient.countable
  let _ : Encodable ((PlaneCylinder (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) := Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have hb2 := planeHeight_zsmul_diagMinusNormal hS b
  have hH₁' : planeHeight hS ((b + ε) • planeCylinderHom
      (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) diagMinusNormal) + twoClassOfs ε 0 =
        2 * (b + ε) := by
    rw [planeHeight_zsmul_diagMinusNormal hS (b + ε)]
    exact add_zero _
  exact abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow_of_heights hSec hS
    hfin r w ρ M rfl (by rw [hb2]; change (0 : ℤ) < 2 * b + ε; omega) rfl
    (by rw [hH₁']; change ε < 2 * (b + ε); omega) (by rw [hH₁']; exact zero_add _)
    (by rw [hb2]; change 2 * b + ε + ε = _; ring) (by rw [hb2]; rfl) hH₁' hb hε hε1 ha hr hw hρ

end Compose

/-! ### The instance at an odd side -/

section Witness

/-- **The composition at the odd side `n = 7` with the odd slab height `5`** (`b = 2`, `ε = 1`,
`K = 0`, `a = 5`, on the cross-section of `C(7)` along `ℓ₋`, which is that of `D'(5, 7, 7)`): every
hypothesis of `abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow` holds, so
`Z_{D'(5,7,7)}[1] ≥ 0` and `|Z_{D'(5,7,7)}[1]| ≤ Z_{D'(5,7,7)}[1]^{1/2} Z_{D'(5,7,7)}[1]^{1/2}`. -/
theorem abs_integral_photonFermionWeight_diagTorus_five_seven_le_prod_rpow
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ)
        ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 5 7 7 1 0 1) c ∧
      |∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ)
        ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 5 7 7 1 0 1) c| ≤
        ∏ _j : Fin (2 * 0 + 2), (∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)
            ((7 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 5 7 7 1 0 1) c) ^
              (1 / ((2 * (0 + 1) : ℕ) : ℝ)) := by
  exact abs_integral_photonFermionWeight_diagTorus_diagMinus_le_prod_rpow r w ρ M (K := 0)
    (b := 2) (ε := 1) le_rfl zero_le_one le_rfl (by norm_num) hr hw hρ

end Witness

end AbelianGauge
