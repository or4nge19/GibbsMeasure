/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalSameSlab

/-!
# The third fold of the any-side chessboard: `D(a, b, n)` along `x₃`

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, the
third fold (L4517–4523): `lem:one-step` (L4375–4410) on `D(m/2, m, n)` along the coordinate family
`x₃`, cross-section `⟨(m/2) e₋, m e₊⟩`, closing vector `n e₃` (character `-1`), the link-plane
cuts `x₃ = c₃ + j h` (`c₃ ∈ ℤ + 1/2`, L4423–4424) for `0 ≤ j ≤ 2k₃ - 1` and the closing cut at
`c₃ + n` (L4402). In the coordinates `y = (x₃, x₁, x₂)` of the rotated torus `rot D(a, b, n)`
(`diagTorusRot`) the cuts are the link planes along `e₁` of the standard link slabs. The slabs of
the one-step chain from `0` (steps `t e₁`, the exceptional closing step `t' e₁`,
`n = (2K + 1) t + t'`) are read in the transverse seams of `rot D(a, b, n)` and the seam of
`y₁ mod n`; the seam lies on the window of the closing slab only, where it is the gauge of `-1`
above its top level and cancels the closing parity (`axisLinkSlabOp_closing_algebraMap`). The
transverse seams do not see the period (SAME-SLAB `readLinkField_diagTorusRotSeam_eq_of_le`), so
the slab operators are those of the folds of `rot D(a, b, c)` and `rot D(a, b, c')`; with
HOLDER-DUAL (`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`):

* `abs_integral_photonFermionWeight_diagTorusRot_pow_le_fold` (operator form, on the rotated torus);
* `abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold` (eq:sides-step at the
  third fold in power form on `D(a, b, n)` itself, through eq:sides-slab-norm
  `integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm` on `D(a, b, (2K + 2) t)`
  and `D(a, b, (2K + 2) t')`, for observables `G ∘ φ*`, `φ = diagTorusRotIsometry`);
* the instance at the printed scale `h = 18`, `m = 72` and the odd side `n = 73`
  (`abs_integral_photonFermionWeight_diagTorus_seventyThree_axisThree_pow_le_prod_fold`:
  `D(36, 72, 73) → D(36, 72, 72), D(36, 72, 76)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.3; archived `QED3/OLD/` §10 (`lem:one-step`, `prop:unequal-slabs`,
  `prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

section OfEq

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq (PlaneCylinder S)]
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]

/-- **The link slab operator with its step, background read and matrix given up to equality**:
the dual slab operator along `e₁` with the link-level offset `1` and the weights of the link
levels is determined by the step, the background read and the matrix (for the steps and reads of
the one-step chain, which enter the types of the heights). -/
theorem dualSlabOp_axisLink_congr {v v₀ : PlaneCylinder S} (hv : v = v₀) {H : ℤ}
    (hH : H = planeHeight hS v + unitOfs 1 ()) (hH₀ : H = planeHeight hS v₀ + unitOfs 1 ())
    (hg : unitOfs 1 () < H) {u u₀ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle}
    (hu : u = u₀)
    {P P₀ : Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
      Fin 2)) (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
        Fin 2)) ℂ} (hP : P = P₀)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (unitOfs 1 ()) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ())
        H ×ₗ Fin 2 → ℂ)) :
    dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () v hH hg u (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) P
        (fun _ ↦ 1 / 4) G =
      dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () v₀ hH₀ hg u₀ (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) P₀
        (fun _ ↦ 1 / 4) G := by
  subst hv hu hP
  rfl

/-- **The closing slab of a one-step chain of link planes** (`axisLinkSlabOp_closing_algebraMap`
with the height given up to equality): in the background `τ' · dg`, `g = -1` above the height
`2 t`, with the closing parity, the link slab operator of a scalar insertion is that of `τ'`
without parity. -/
theorem dualSlabOp_axisLink_closing_of_eq {t : ℤ} (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) {H : ℤ}
    (hH : H = planeHeight hS (axisStep (S := S) t) + unitOfs 1 ()) (hg : unitOfs 1 () < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (unitOfs 1 ()) H →
      ℝ) :
    dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t) hH hg
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t)))
        (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) fockParity (fun _ ↦ 1 / 4)
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) =
      dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t) hH hg τ' (axisLinkSign hS w ρ M 1)
        (axisLinkRoot hS w ρ M 1) 1 (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) := by
  subst hH
  exact axisLinkSlabOp_closing_algebraMap hS hfin r (zero_lt_one.trans ht1) w ρ M ht1 τ' Y

/-- **eq:sides-slab-norm along `x₃` with the height of the slab given up to equality**
(`integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm`, [LP1] L4275–4277 on
`D(a, b, (2k + 2) t)`): for an insertion `Y` of the link slab of height `H = 2 t + 1`, typed at
`H`, and an observable `G` of the rotated torus reading its fold,
`Z_{D(a,b,c)}[G ∘ φ*] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`. -/
theorem integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm_of_eq {a b c : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b c ∧ axisNormal ⬝ᵥ v = 0)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {t : ℤ} (ht1 : 1 < t) {k : ℕ} (hc : (c : ℤ) = (2 * k + 2) * t) (ea eb : ℤ) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {H : ℤ}
    (hH : H = planeHeight hS (axisStep (S := S) t) + unitOfs 1 ()) (hg : unitOfs 1 () < H)
    (hoH : 1 + H = 2 * (t + 1)) (hHo : H + 1 = 2 * (t + 1))
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1 H → ℝ}
    (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C) (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hGm : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), slabFoldIns (slabMirrorVar (axisSlabRefl hS (t + 1)) r
          (planeHeight_axisSlabRefl hS) hoH hHo) id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 ((l : ℕ) • axisStep t) 1 H x)) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea eb 1) ω *
            G (pullback (diagTorusRotIsometry a b c).toFun (diagTorusRotIsometry a b c).dirs
              (diagTorusRotIsometry a b c).sign (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                (b : ℤ) (c : ℤ))) (Pi.single μ 1)) (1 + 1) (fieldStrength _ r 1 ω)) =
      (dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t) hH hg
        (readLinkField (planeProj (le_of_isSection hSec)) 0 (diagTorusRotSeam a b c ea eb))
        (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) 1 (fun _ ↦ 1 / 4)
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm (2 * ((k + 1 : ℕ) : ℝ)) ^
          (2 * (k + 1)) := by
  subst hH
  exact integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm hSec hS hfin r w ρ M
    ht1 hc ea eb hr hw hρ hYm hC hYb hGm hYG

end OfEq

section FoldThree

/-- **The third fold, operator form** ([LP1] `prop:fold-any-side`, third fold L4517–4523:
`lem:one-step` L4375–4410 on `D(a, b, n)` along `x₃`, read on the rotated torus `rot D(a, b, n)`
along `e₁`, with the cuts of L4402; HOLDER-DUAL and SAME-SLAB L4297–4299): for every side
`n = (2K + 1) t + t'` (`t, t' > 1`), all sides `a`, `b`, `c`, `c'` (the cross-section `S` of
`rot D(a, b, n)` along `e₁` lies in `rot D(a, b, c)` and in `rot D(a, b, c')`), the characters
`(-1)^{ea}`, `(-1)^{eb}`, `-1` on `a e₋`, `b e₊`, `n e₃`, `w ≥ 0`, `|ρ| ≤ 1`, and bounded
measurable photon insertions `Y l` of the `2K + 2` link slabs of the one-step chain from `0`
(steps `t e₁`, the exceptional closing step `t' e₁`; the observable `G` is their product),
`|Z_{rot D(a,b,n)}[G]|^{2(K+1)}` is at most the product of the `2(K+1)`-th powers of the Schatten
norms of the link slab operators of `rot D(a, b, c)` (step `t e₁`) for the `2K + 1` regular slabs
and of `rot D(a, b, c')` (step `t' e₁`) for the exceptional one, read at `0` in their transverse
seams (`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`, `readLinkField_axisFold_of_lt`,
`readLinkField_axisFold_last`, `dualSlabOp_axisLink_closing_of_eq`,
`readLinkField_diagTorusRotSeam_eq_of_le`). -/
theorem abs_integral_photonFermionWeight_diagTorusRot_pow_le_fold {a b n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorusRot a b n)] [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorusRot a b n)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorusRot a b n) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b n ∧ axisNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    (c c' : ℕ) (hSD : S ≤ diagTorusRot a b c) (hSD' : S ≤ diagTorusRot a b c') (r : ℝ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (ea eb : ℤ) {K : ℕ} {t t' : ℤ} (ht : 1 < t) (ht' : 1 < t')
    (hn : (n : ℤ) = (2 * K + 1) * t + t') (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (axisStep (S := S) t) + unitOfs 1 ())
    (hg₀ : ∀ i : Fin (2 * K + 1), unitOfs 1 () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) = planeHeight hS (axisStep (S := S) t') + unitOfs 1 ())
    (hg₁ : unitOfs 1 () < H (Fin.last (2 * K + 1)))
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 1 (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b n) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) 1 (H l) x)) :
    |∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b n)) (Pi.single μ 1)) r
        1, photonFermionWeight (QuotientAddGroup.mk' (diagTorusRot a b n)) pauli w ρ M
          (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 (dvd_zero_of_mem_diagTorusRot a b n)) ω *
            G (fieldStrength _ r 1 ω)| ^ (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), (dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r
          frameGamma w ρ M (unitOfs 1) () () (axisStep t) (hH₀ i) (hg₀ i)
          (readLinkField (planeProj hSD) 0 (diagTorusRotSeam a b c ea eb))
          (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ (Y i.castSucc D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1))) *
        (dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
          (unitOfs 1) () () (axisStep t') hH₁ hg₁
          (readLinkField (planeProj hSD') 0 (diagTorusRotSeam a b c' ea eb))
          (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * K + 1)) D : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))
  have hSΓ := le_of_isSection hSec
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht
  have hKt : (0 : ℤ) ≤ (2 * K + 1) * t := mul_nonneg (by positivity) ht0.le
  have hdvd := dvd_zero_of_mem_diagTorusRot a b n
  -- the closing vector `n e₁`
  have hgv : ((n : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) = ![(n : ℤ), 0, 0] := by
    funext i
    fin_cases i <;> simp
  have hgmem : ((n : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) ∈ diagTorusRot a b n := by
    rw [hgv, mem_diagTorusRot, mem_diagTorus]
    simp
  have hgΓ : ∀ γ ∈ diagTorusRot a b n,
      axisNormal ⬝ᵥ ((n : ℤ) • Pi.single 0 1 : Fin 3 → ℤ) ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hdvd γ hγ
  have hlast : oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K (Fin.last (2 * K + 2)) -
      oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K 0 = axisStep (n : ℤ) :=
    oneStepChain_last_sub _ _ _ K
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ k : ℤ, x = k • (oneStepChain 0 (axisStep (S := S) t)
      (axisStep (n : ℤ)) K (Fin.last (2 * K + 2)) - oneStepChain 0 (axisStep (S := S) t)
        (axisStep (n : ℤ)) K 0) := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hgmem hgΓ x hx
    refine ⟨k, ?_⟩
    rw [hlast]
    exact hk
  have hπ : planeProj hSΓ (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
      (Fin.last (2 * K + 2)) - oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K 0) =
        0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hgmem
  -- the levels, steps and heights of the chain
  have hs : ∀ l : Fin (2 * K + 2), oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
      l.castSucc = axisStep (((l : ℕ) : ℤ) * t) := fun l ↦ by
    rw [oneStepChain_castSucc, zero_add, nsmul_axisStep]
  have hvreg : ∀ i : Fin (2 * K + 1), oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
      i.castSucc.succ - oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
        i.castSucc.castSucc = axisStep t := fun i ↦
    oneStepChain_sub_of_ne _ _ _ K (Fin.castSucc_lt_last i).ne
  have hvexc : oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
      (Fin.last (2 * K + 1)).succ - oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
        (Fin.last (2 * K + 1)).castSucc = axisStep t' := by
    rw [oneStepChain_sub_last, nsmul_axisStep, axisStep_sub_axisStep]
    congr 1
    push_cast
    linarith
  have hHall : ∀ l : Fin (2 * K + 2), H l = planeHeight hS
      (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.succ -
        oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) + unitOfs 1 () := by
    intro l
    induction l using Fin.lastCases with
    | last => rw [hH₁, hvexc]
    | cast i => rw [hH₀ i, hvreg i]
  have hHg : ∀ l : Fin (2 * K + 2), unitOfs 1 () < H l := by
    intro l
    induction l using Fin.lastCases with
    | last => exact hg₁
    | cast i => exact hg₀ i
  have hgap : ∀ l : Fin (2 * K + 2),
      planeHeight hS (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) +
        unitOfs 1 () + 2 <
      planeHeight hS (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.succ) +
        unitOfs 1 () := fun l ↦ by
    have h1 := oneStepChain_gap (planeHeight hS) 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
      (unitOfs 1 ()) 1 (by rw [planeHeight_axisStep]; omega)
      (by rw [planeHeight_axisStep, planeHeight_axisStep]; linarith) l
    linarith
  -- the background: transverse seams and the seam of `y₁ mod n`
  have hτt := readLinkField_cellTranslate_axisStep_of_transverse hSΓ
    (diagTorusRotSeam_transverse a b n ea eb)
  have hτc : ∀ z ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb) z = 1 := fun z hz ↦
    readLinkField_eq_one_of_mem_cutCells_one hS hSΓ (diagTorusRotSeam_linkEquiv_zero a b n ea eb)
      hz
  have hu : ∀ l : Fin (2 * K + 2), ∀ z ∈ slabWindowCells (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 0 (unitOfs 1 ()) (H l) 1,
      readLinkField (planeProj hSΓ) (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
        l.castSucc) (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 hdvd) z =
      (fun l : Fin (2 * K + 2) ↦ if l = Fin.last (2 * K + 1) then
        readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t'))
        else readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb)) l z := by
    intro l z hz
    by_cases hl : l = Fin.last (2 * K + 1)
    · simp only [hl, ↓reduceIte]
      have h0 : (0 : ℤ) ≤ ((Fin.last (2 * K + 1) : ℕ) : ℤ) * t := mul_nonneg (by positivity) ht0.le
      refine readLinkField_axisFold_last hS hSΓ _ hτt hdvd (hs _) ?_ ?_ ?_ (hl ▸ hz)
      · rw [Fin.val_last]
        push_cast
        linarith
      · dsimp only [unitOfs]
        linarith
      · rw [hH₁, planeHeight_axisStep]
        dsimp only [unitOfs]
        omega
    · simp only [hl, ↓reduceIte]
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hl
      have hi : (((i.castSucc : Fin (2 * K + 2)) : ℕ) : ℤ) ≤ 2 * K := by
        rw [Fin.val_castSucc]
        have := i.isLt
        omega
      have hit := mul_le_mul_of_nonneg_right hi ht0.le
      have h0 : (0 : ℤ) ≤ (((i.castSucc : Fin (2 * K + 2)) : ℕ) : ℤ) * t :=
        mul_nonneg (by positivity) ht0.le
      refine readLinkField_axisFold_of_lt hS hSΓ _ hτt hdvd (hs _) ?_ ?_ hz
      · dsimp only [unitOfs]
        linarith
      · rw [hH₀ i, planeHeight_axisStep]
        dsimp only [unitOfs]
        linarith
  -- the crossings of every level split symmetrically
  have hsucc : ∀ l : Fin (2 * K + 2), ∃ B' : ℤ, oneStepChain 0 (axisStep (S := S) t)
      (axisStep (n : ℤ)) K l.succ = axisStep B' ∧ ¬(n : ℤ) ∣ B' + 1 := by
    intro l
    induction l using Fin.lastCases with
    | last =>
      refine ⟨n, by rw [Fin.succ_last, oneStepChain_last, zero_add], fun hd ↦ ?_⟩
      have h1 : (n : ℤ) ∣ 1 := (dvd_add_right (dvd_refl _)).1 hd
      have := Int.le_of_dvd one_pos h1
      linarith
    | cast i =>
      refine ⟨(((i : ℕ) : ℤ) + 1) * t, ?_, fun hd ↦ ?_⟩
      · rw [Fin.succ_castSucc, oneStepChain_castSucc, zero_add, nsmul_axisStep, Fin.val_succ,
          Nat.cast_add, Nat.cast_one]
      · have hi : ((i : ℕ) : ℤ) + 1 ≤ 2 * K + 1 := by
          have := i.isLt
          omega
        have hit := mul_le_mul_of_nonneg_right hi ht0.le
        have h0 : (0 : ℤ) ≤ (((i : ℕ) : ℤ) + 1) * t := mul_nonneg (by positivity) ht0.le
        have := Int.le_of_dvd (by linarith) hd
        linarith
  have hαβ : ∀ l : Fin (2 * K + 2), slabCross (planeHeight hS) axisNormal (planeCylinderHom S)
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
      (readLinkField (planeProj hSΓ) (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K
        l.castSucc) (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 hdvd))
      (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.succ -
        oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) (o' := 1) =
      axisLinkRoot hS w ρ M 1 * axisLinkSign hS w ρ M 1 := fun l ↦ by
    obtain ⟨B', hB', hdB⟩ := hsucc l
    refine slabCross_axisLink_eq_mul hS hfin w ρ M hw hρ _ fun z hz ↦ ?_
    change readLinkField (planeProj hSΓ) _ (diagTorusRotSeam a b n ea eb) (cellTranslate _ z) *
      readLinkField (planeProj hSΓ) _ (axisCoordSeam 0 hdvd) (cellTranslate _ z) = 1
    simp only [readLinkField, cellTranslate_cellTranslate]
    rw [sub_add_cancel, hB']
    have e1 := readLinkField_nsmul_axisStep hSΓ (diagTorusRotSeam a b n ea eb) hτt
      (v := axisStep B') rfl z
    have e2 := readLinkField_axisCoordSeam_of_mem_cutCells hS hSΓ hfin hdvd hdB hz
    simp only [readLinkField] at e1 e2
    rw [e1, e2, mul_one]
    exact hτc z hz
  have key := abs_integral_photonFermionWeight_pow_le_prod_schattenNorm (planeCylinderHom S)
    (planeProj hSΓ) hfin r (K := K)
    (s := oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K) (unitOfs 1)
    (q := fun _ ↦ ()) pauliFrame w ρ M (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 hdvd)
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    hgap hαβ isHermitian_pauliFrame (fun _ ↦ 1 / 4)
    (fun l ↦ oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.succ -
      oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) H (fun _ ↦ rfl)
    hHall hHg
    (fun l : Fin (2 * K + 2) ↦ if l = Fin.last (2 * K + 1) then
      readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb) *
        gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t'))
      else readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb)) hu (Y := Y) hYm
    (by norm_num : (0 : ℝ) < 1 / 4) hC
    (fun l D ↦ (mul_le_mul_of_nonneg_right (hYb l D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num)
        (fun _ ↦ by norm_num) D) hC)) (G := G) hYG B
  have hint : (∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b n))
      (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorusRot a b n)) pauli
        w ρ M (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 hdvd) ω *
          G (fieldStrength _ r 1 ω)) =
      ∫ ω : Configuration (fun μ ↦ ((planeProj hSΓ).comp (planeCylinderHom S)) (Pi.single μ 1))
        r 1, photonFermionWeight ((planeProj hSΓ).comp (planeCylinderHom S)) pauliFrame w ρ M
          (diagTorusRotSeam a b n ea eb * axisCoordSeam 0 hdvd) ω * G (fieldStrength _ r 1 ω) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (· * G (fieldStrength _ r 1 ω))
      (photonFermionWeight_pauliFrame _ w ρ M _ ω).symm)
  rw [hint]
  refine key.trans_eq ((Fin.prod_univ_castSucc _).trans (congrArg₂ (· * ·) ?_ ?_))
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact congrArg (fun T ↦ ContinuousLinearMap.schattenNorm T (2 * ((K + 1 : ℕ) : ℝ)) ^
      (2 * (K + 1))) (dualSlabOp_axisLink_congr hS hfin r w ρ M (hvreg i) (hHall i.castSucc)
        (hH₀ i) (hHg i.castSucc) ((ite_eq_right (Fin.castSucc_lt_last i).ne).trans
          (readLinkField_diagTorusRotSeam_eq_of_le hSΓ hSD ea eb 0))
        (ite_eq_right (Fin.castSucc_lt_last i).ne) _)
  · exact congrArg (fun T ↦ ContinuousLinearMap.schattenNorm T (2 * ((K + 1 : ℕ) : ℝ)) ^
      (2 * (K + 1))) ((dualSlabOp_axisLink_congr hS hfin r w ρ M hvexc
        (hHall (Fin.last (2 * K + 1))) hH₁ (hHg _) (ite_eq_left rfl) (ite_eq_left rfl) _).trans
      ((dualSlabOp_axisLink_closing_of_eq hS hfin r w ρ M ht'
        (readLinkField (planeProj hSΓ) 0 (diagTorusRotSeam a b n ea eb)) hH₁ (hHg _)
        (Y (Fin.last (2 * K + 1)))).trans
      (dualSlabOp_axisLink_congr hS hfin r w ρ M rfl hH₁ hH₁ (hHg _)
        (readLinkField_diagTorusRotSeam_eq_of_le hSΓ hSD' ea eb 0) rfl _)))

/-- **The third fold, as printed in power form** ([LP1] `prop:fold-any-side`, third fold
L4517–4523: eq:sides-step L4386–4393 of `lem:one-step` on `D(a, b, n)` along `x₃`, raised to the
power `2k₃`, `k₃ = K + 1`): under the hypotheses of
`abs_integral_photonFermionWeight_diagTorusRot_pow_le_fold` with `c = (2K + 2) t` (`D_m` at
`t = h`, `c = m`) and `c' = (2K + 2) t'` (`D(m/2, m, 2k₃(h + s))` at `t' = h + s`), the exceptional
slab without insertion (`Y_exc = 1`), a measurable observable `G` of `rot D(a, b, n)` and the
measurable fold observables `G' i` of the regular insertions on `rot D(a, b, c)` (`hYG'`, the array
`𝔑₃`: `Y` on the even slabs, `Y ∘ Θ` on the odd ones, L4366–4373), read on `D(a, b, ·)` through the
coordinate rotation `φ` (`diagTorusRotIsometry`):
`|Z_{D(a,b,n)}[G ∘ φ*]|^{2k₃} ≤ ∏ᵢ Z_{D(a,b,c)}[G' i ∘ φ*] · Z_{D(a,b,c')}[1]` (the transport
`integral_photonFermionWeight_mul_comp_pullback`; eq:sides-slab-norm
`integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm_of_eq`). Every factor on
the right is `≥ 0`, so this is eq:sides-step after the `2k₃`-th root. -/
theorem abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold {a b n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (n : ℤ))] {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b n ∧ axisNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    (c c' : ℕ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c' : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c' : ℤ))]
    (hSD : S ≤ diagTorusRot a b c) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (ea eb : ℤ) {K : ℕ}
    {t t' : ℤ} (ht : 1 < t) (ht' : 1 < t') (hn : (n : ℤ) = (2 * K + 1) * t + t')
    (hc : (c : ℤ) = (2 * K + 2) * t) (hc' : (c' : ℤ) = (2 * K + 2) * t') (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (H : Fin (2 * K + 2) → ℤ)
    (hH₀ : ∀ i : Fin (2 * K + 1),
      H i.castSucc = planeHeight hS (axisStep (S := S) t) + unitOfs 1 ())
    (hg₀ : ∀ i : Fin (2 * K + 1), unitOfs 1 () < H i.castSucc)
    (hH₁ : H (Fin.last (2 * K + 1)) = planeHeight hS (axisStep (S := S) t') + unitOfs 1 ())
    (hg₁ : unitOfs 1 () < H (Fin.last (2 * K + 1)))
    (hoH : ∀ i : Fin (2 * K + 1), 1 + H i.castSucc = 2 * (t + 1))
    (hHo : ∀ i : Fin (2 * K + 1), H i.castSucc + 1 = 2 * (t + 1))
    {Y : (l : Fin (2 * K + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 1 (H l) → ℝ} (hYm : ∀ l, Measurable (Y l)) {C : ℝ} (hC : 0 ≤ C)
    (hYb : ∀ l D, |Y l D| ≤ C) (hY1 : ∀ D, Y (Fin.last (2 * K + 1)) D = 1)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b n) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hGm : Measurable G)
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l, Y l (readSlab (planeProj (le_of_isSection hSec))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          (oneStepChain 0 (axisStep (S := S) t) (axisStep (n : ℤ)) K l.castSucc) 1 (H l) x))
    {G' : Fin (2 * K + 1) →
      (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorusRot a b c) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hG'm : ∀ i, Measurable (G' i))
    (hYG' : ∀ i x, G' i (torusField r (fun μ ↦ (QuotientAddGroup.mk' (diagTorusRot a b c))
      (Pi.single μ 1)) x) =
        ∏ l : Fin (2 * K + 2), slabFoldIns (slabMirrorVar (axisSlabRefl hS (t + 1)) r
          (planeHeight_axisSlabRefl hS) (hoH i) (hHo i)) id (Y i.castSucc) l
          (readSlab (planeProj hSD) (fun μ ↦ planeCylinderHom S (Pi.single μ 1)) hfin 0
            ((l : ℕ) • axisStep t) 1 (H i.castSucc) x)) :
    |∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a b n ea eb 1) ω *
            G (pullback (diagTorusRotIsometry a b n).toFun (diagTorusRotIsometry a b n).dirs
              (diagTorusRotIsometry a b n).sign (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
                (b : ℤ) (n : ℤ))) (Pi.single μ 1)) (1 + 1) (fieldStrength _ r 1 ω))| ^
          (2 * (K + 1)) ≤
      (∏ i : Fin (2 * K + 1), ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
            (diagTorusBackground a b c ea eb 1) ω *
          G' i (pullback (diagTorusRotIsometry a b c).toFun (diagTorusRotIsometry a b c).dirs
            (diagTorusRotIsometry a b c).sign (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ)
              (b : ℤ) (c : ℤ))) (Pi.single μ 1)) (1 + 1) (fieldStrength _ r 1 ω))) *
        ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c' : ℤ)))
          (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
            (b : ℤ) (c' : ℤ))) pauli w ρ M (diagTorusBackground a b c' ea eb 1) ω := by
  classical
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot a b n) :=
    Finite.of_equiv _ (diagTorusRotIsometry a b n).toEquiv.symm
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorusRot a b n) := Fintype.ofFinite _
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorusRot a b n) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (k : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin k
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hSecC : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b c ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    (hSec v).trans ⟨fun h ↦ ⟨planeSection_diagTorusRot_le (mem_planeSection.2 h), h.2⟩,
      fun h ↦ ⟨planeSection_diagTorusRot_le (mem_planeSection.2 h), h.2⟩⟩
  have hSecC' : ∀ v, v ∈ S ↔ v ∈ diagTorusRot a b c' ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    (hSec v).trans ⟨fun h ↦ ⟨planeSection_diagTorusRot_le (mem_planeSection.2 h), h.2⟩,
      fun h ↦ ⟨planeSection_diagTorusRot_le (mem_planeSection.2 h), h.2⟩⟩
  have hoH' : 1 + H (Fin.last (2 * K + 1)) = 2 * (t' + 1) := by
    rw [hH₁, planeHeight_axisStep]
    dsimp only [unitOfs]
    ring
  have hHo' : H (Fin.last (2 * K + 1)) + 1 = 2 * (t' + 1) := by
    rw [hH₁, planeHeight_axisStep]
    dsimp only [unitOfs]
    ring
  rw [integral_photonFermionWeight_mul_comp_pullback (diagTorusRotIsometry a b n) hr w ρ M _ hGm,
    pullbackLinkField_diagTorusRotIsometry_diagTorusBackground]
  have hop := abs_integral_photonFermionWeight_diagTorusRot_pow_le_fold hSec hS hfin c c'
    (le_of_isSection hSecC) (le_of_isSection hSecC') r w ρ M ea eb ht ht' hn hr hw hρ H hH₀ hg₀
    hH₁ hg₁ hYm hC hYb hYG
  refine hop.trans_eq (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) ?_)
  · exact (integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm_of_eq hS hfin r w
      ρ M hSecC ht hc ea eb hr hw hρ (hH₀ i) (hg₀ i) (hoH i) (hHo i) (hYm i.castSucc) hC
      (hYb i.castSucc) (hG'm i) (hYG' i)).symm
  · simp only [hY1]
    have e := integral_photonFermionWeight_diagTorus_axisThree_fold_eq_schattenNorm_of_eq hS hfin r
      w ρ M hSecC' ht' hc' ea eb hr hw hρ hH₁ hg₁ hoH' hHo' (Y := fun _ ↦ 1) measurable_const
      zero_le_one (fun _ ↦ by simp) (G := fun _ ↦ 1) measurable_const
      (fun _ ↦ (Finset.prod_eq_one fun l _ ↦ by unfold slabFoldIns; split_ifs <;> rfl).symm)
    exact e.symm.trans (integral_congr_ae (ae_of_all _ fun ω ↦ mul_one _))

end FoldThree

/-! ### The instance at the printed scale and an odd side -/

section Witness

/-- **The third fold at the printed scale `h = 18`, `m = 72`, at the odd side `n = 73`**
(`K = 1`, `t = 18`, `t' = 19`: three regular link slabs of height `18` along `x₃` and the
exceptional slab of height `19 = h + s`; the replacement tori `D(36, 72, 72) = D_m` and
`D(36, 72, 76) = D(m/2, m, 2k₃(h + s))`), the instance of
`abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold` with empty insertions:
`Z_{D(36,72,73)}[1]^4 ≤ Z_{D(36,72,72)}[1]^3 · Z_{D(36,72,76)}[1]`. -/
theorem abs_integral_photonFermionWeight_diagTorus_seventyThree_axisThree_pow_le_prod_fold
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    |∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
        ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli w ρ M
            (diagTorusBackground 36 72 73 1 1 1) ω * 1| ^ (2 * (1 + 1)) ≤
      (∏ _i : Fin (2 * 1 + 1), ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((72 : ℕ) : ℤ))) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ)
            ((72 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 72 72 1 1 1) ω * 1) *
        ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((76 : ℕ) : ℤ))) pauli
            w ρ M (diagTorusBackground 36 72 76 1 1 1) ω := by
  have : Finite ((Fin 3 → ℤ) ⧸ diagTorusRot 36 72 73) :=
    Finite.of_equiv _ (diagTorusRotIsometry 36 72 73).toEquiv.symm
  have hSec : ∀ v, v ∈ planeSection (diagTorusRot 36 72 73) axisNormal ↔
      v ∈ diagTorusRot 36 72 73 ∧ axisNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have h18 := planeHeight_axisStep hS 18
  have h19 := planeHeight_axisStep hS 19
  have hreg : ∀ i : Fin (2 * 1 + 1),
      (if ((i.castSucc : Fin (2 * 1 + 2)) : ℕ) = 3 then (39 : ℤ) else 37) = 37 := by
    intro i
    have := i.isLt
    rw [Fin.val_castSucc, ite_eq_right (show (i : ℕ) ≠ 3 by omega)]
  exact abs_integral_photonFermionWeight_diagTorus_axisThree_pow_le_prod_fold hSec hS hfin 72 76
    (planeSection_diagTorusRot_le (c' := 72)) r w ρ M 1 1 (K := 1) (t := 18) (t' := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr hw hρ
    (fun l : Fin (2 * 1 + 2) ↦ if (l : ℕ) = 3 then (39 : ℤ) else 37)
    (fun i ↦ by rw [hreg i, h18]; rfl) (fun i ↦ by rw [hreg i]; decide) (by rw [h19]; rfl)
    (by decide) (fun i ↦ by rw [hreg i]; rfl) (fun i ↦ by rw [hreg i]; rfl)
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) zero_le_one (fun _ _ ↦ by simp) (fun _ ↦ rfl)
    (G := fun _ ↦ 1) measurable_const (fun _ ↦ Finset.prod_const_one.symm) (G' := fun _ _ ↦ 1)
    (fun _ ↦ measurable_const)
    (fun _ _ ↦ (Finset.prod_eq_one fun l _ ↦ by unfold slabFoldIns; split_ifs <;> rfl).symm)

end Witness

end AbelianGauge
