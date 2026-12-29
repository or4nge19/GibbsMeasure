/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusFold
public import GibbsMeasure.Model.AbelianGauge.DualChainHolder
public import GibbsMeasure.Model.AbelianGauge.ReplacementTorus

/-!
# The fold of a photon insertion along `ℓ₊` on `D(a, b, c)` at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`,
`eq:sides-slab-norm` (L4275–4277, proof L4297–4308): for a bounded scalar function `G` of the
curvatures of one slab (L4268–4269) and its fold `fold_ℓ G` by successive reflections in the
planes `ℓ = c_{j-1} + i h_j` (L4271–4273), on the replacement torus `𝕋(Ξ₂; 2k t) = D(a, k t, c)`
of the cross-section `Ξ₂ = ⟨a e₋, c e₃⟩` along `ℓ₊ = x₁ + x₂` (both characters `-1`),

  `Z_{D}[fold G] = Tr (𝔖[G]⋆ 𝔖[G])^k = ‖𝔖[G]‖_{2k}^{2k} ≥ 0`,

for all sides `a`, `c` (any parity) and every even slab height `t = 2j ≥ 4`. These are the
replacement tori of the second fold `D'(m/2, n, n) → D(m/2, m, n)` of `prop:fold-any-side`
(L4507–4516): `𝕋₂ = D(m/2, m, n)` (`t = h`, `k = k₂ = m/h`) and `𝕋₂^exc = D(m/2, k₂(h + 2s), n)`
(`t = h + 2s`), at every cubic side `n`; both heights are even (`h` is even, L4421).

The chain of the fold is the straight chain of `2k` standard slabs of step `j m` (`m = e₁ + e₂`)
from a point of height `1`, one class of offset `0`; its closing vector `k t e₊` has the
character `-1`, so the seam gauge of the last slab cancels the closing parity (as along `ℓ₋`):
no parity operator enters the fold identity (the parity operator `U_f` of `eq:slab-trace`
belongs to the trace of the ORIGINAL torus `D'(m/2, n, n)`, L4509–4511, `χ(n e₊) = +1`). A photon
insertion is real, so its Grassmann reflection is itself (`slabReflectIns_algebraMap`).

* `integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_tsum_inner`: the trace form
  (`integral_photonFermionWeight_slabFold_eq_tsum_inner`, `dualSlabOp_diagPlus_reflect`,
  `dualSlabOp_diagPlus_closing`); the Grassmann form is
  `chamberFunctional_diagTorus_diagPlus_fold_eq_tsum_inner`.
* `integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm`: `eq:sides-slab-norm` as
  printed, `Z_D[fold Y] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`, in particular `≥ 0`; the empty slab
  `integral_photonFermionWeight_diagTorus_diagPlus_eq_schattenNorm` (`Z_D[1]`).
* `exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg`: the witness with the
  non-constant insertion `sin F(σ₀)`, at all sides; its instances on the two replacement tori of
  the second fold at the printed scale `h = 18`, `m = 72` and the odd cubic side `n = 73`
  (`D(36, 72, 73)`, `D(36, 80, 73)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §4.2 `eq:slab-operator-rules`, §10 `prop:unequal-slabs`,
  `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The fold of a photon insertion along `ℓ₊` at any side -/

section FoldTrace

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  {j : ℤ} (hj : 1 < j) {k : ℕ} (hb : (b : ℤ) = (2 * k + 2) * j) (x₀ : PlaneCylinder S)
  {v : PlaneCylinder S} (hv : v = j • planeCylinderHom S diagPlusNormal) {H : ℤ}
  (hH : H = planeHeight hS v + diagOfs ()) (hg : diagOfs () < H) (ea ec : ℤ)

include hSec hj hb hv in
/-- **FOLD-TRACE along `ℓ₊` for a photon insertion, at every side** ([LP1] `prop:unequal-slabs`,
`eq:sides-slab-norm` L4275–4277 in its trace form, proof L4297–4308: the fold `fold_ℓ G`
(L4271–4273) of a bounded scalar insertion `G` of one slab (L4268–4269) on the replacement torus
`𝕋(Ξ₂; 2(k + 1) t) = D(a, (k + 1) t, c)`, `t = 2j`, of the fold `D'(m/2, n, n) → D(m/2, m, n)`
of `prop:fold-any-side` L4507–4516): on the cylinder of the cross-section `S` of `D(a, b, c)`
along `ℓ₊`, `b = (2k + 2) j`, `j > 1`, for all sides `a`, `c`, the characters `(-1)^{ea}`, `-1`,
`(-1)^{ec}` on `a e₋`, `b e₊`, `c e₃`, `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion `Y` (the
source's `G_j`) of the standard slab from the level `0` to the level `2j` with `|Y| ≤ C`, and an
observable `G` of the torus (the source's `fold_ℓ G_j`) reading the fold insertions of `Y`
(`slabFoldIns`: `Y` on the even slabs, `Y ∘ μ` on the odd ones, `μ` the reflection in the plane
`j`) on the straight chain `x₀ + l v`, `v = j m`, from a point `x₀` of height `1`,
`Z_D[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})` in every countable Hilbert basis of the dual mirror space,
`𝔖[Y]` the dual slab operator of the standard slab in the background `τ'` (the read from `x₀` of
the background with `+1` on `b e₊`) (`integral_photonFermionWeight_slabFold_eq_tsum_inner`,
`dualSlabOp_diagPlus_reflect`, `dualSlabOp_diagPlus_closing`). The printed tori `D(·, ·, ·)` are
`ea = ec = 1`. -/
theorem integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_tsum_inner (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1)
    (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ()) H → ℝ}
    (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C) (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), slabFoldIns (slabMirrorVar
          (planeSlabRefl diagPlusNormal_dvd_two hS j) r
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo) id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H x))
    {ι' : Type*} [Countable ι'] (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod (Measure.count :
        Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
          (diagOfs c) ×ₗ Fin 2)))))) :
    ((∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea 1 ec) ω *
            G (fieldStrength _ r 1 ω) : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagPlusNormal
          (planeCylinderHom S) hfin r (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ ((Y D : ℝ) : ℂ))) *
        dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
          (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ ((Y D : ℝ) : ℂ))) ^ (k + 1)) (B i)⟫_ℂ := by
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hSΓ := le_of_isSection hSec
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hH2 : H = 2 * j := by rw [hH, hv2]; simp only [diagOfs, add_zero]
  have hch := planeProj_diagPlus_chain hSec hb x₀ hv
  -- the transverse background `τ'` and its symmetries
  have hsplit : readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) =
      readLinkField (planeProj hSΓ) x₀ (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) ^ ea *
        readLinkField (planeProj hSΓ) x₀
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) ^ ec := by
    funext ℓ
    simp only [readLinkField, diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, mul_one]
  have hτr : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j)
      (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec)) =
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) := by
    rw [hsplit, reflectLinkField_mul, reflectLinkField_zpow, reflectLinkField_zpow,
      reflectLinkField_planeSlabRefl_diagCoordSeam, reflectLinkField_planeSlabRefl_axisCoordSeam]
  have hτ : ∀ n : ℕ, readLinkField (planeProj hSΓ) (x₀ + n • v)
      (diagTorusBackground a b c ea 0 ec) =
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) := fun n ↦ by
    have e : n • v = planeCylinderHom S (((n : ℤ) * j) • diagPlusNormal) := by
      rw [hv, map_zsmul, mul_smul, natCast_zsmul]
    rw [e]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ diagTorusBackground_zero_linkEquiv_add ea ec x _ ν) x₀
  have hxl : ∀ n : ℕ, planeHeight hS (x₀ + n • v) = 2 * j * n + 1 := fun n ↦ by
    rw [map_add, map_nsmul, hv2, hx₀, nsmul_eq_mul]
    ring
  -- the reads of `D` on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ ℓ ∈ slabWindowCells
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (diagOfs ()) H 1,
      readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
        (diagTorusBackground a b c ea 1 ec) ℓ =
      (if l = Fin.last (2 * k + 1) then
        readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1))
        else readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec)) ℓ :=
    fun l ℓ hℓ ↦ by
      rw [hH2] at hℓ
      rw [diagTorusBackground_one_eq_mul]
      change readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
          (diagTorusBackground a b c ea 0 ec) ℓ *
        readLinkField (planeProj hSΓ) (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v)
          (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ = _
      rw [hτ]
      split_ifs with hl
      · rw [readLinkField_antidiagCoordSeam_diagPlus_high hS hSΓ hj.le (K := 2 * k + 2)
          (by omega) hb (by rw [hxl, hl, Fin.val_castSucc, Fin.val_last]; push_cast; ring) hℓ,
          hH2]
        rfl
      · rw [readLinkField_antidiagCoordSeam_diagPlus_low hS hSΓ hj.le (K := 2 * k + 2)
          (l := ((l : ℕ) : ℤ)) (by positivity) (by have := Fin.val_lt_last hl; omega) hb
          (by rw [hxl, Fin.val_castSucc]) hℓ, mul_one]
  have hgap : ∀ i : Fin (2 * k + 2), planeHeight hS (x₀ + ((i.castSucc : Fin (2 * k + 2 + 1)) :
      ℕ) • v) + diagOfs () + 2 < planeHeight hS (x₀ + ((i.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) +
        diagOfs () := fun i ↦ by
    simp only [map_add, map_nsmul, hv2, Fin.val_succ, Fin.val_castSucc, nsmul_eq_mul, diagOfs]
    push_cast
    nlinarith
  have hstep : ∀ l : Fin (2 * k + 2), (x₀ + ((l.succ : Fin (2 * k + 2 + 1)) : ℕ) • v) -
      (x₀ + ((l.castSucc : Fin (2 * k + 2 + 1)) : ℕ) • v) = v := fun l ↦ by
    rw [Fin.val_succ, Fin.val_castSucc, succ_nsmul, add_sub_add_left_eq_sub, add_sub_cancel_left]
  -- the fold insertions: measurable and bounded
  have hθ := planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j
  have hμ := measurable_slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin) (δ := 0) (k := 1) hoH hHo
  have hdom : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) v (diagOfs ()) D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4) v
          (diagOfs ()) D := fun D ↦
    (mul_le_mul_of_nonneg_right (hYb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  have hYF : ∀ (l : ℕ) D, |slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j)
      r hθ hoH hHo) id Y l D| ≤ C := fun l D ↦ by
    unfold slabFoldIns
    split_ifs
    · exact hYb D
    · exact hYb _
  have hrefl := dualSlabOp_diagPlus_reflect hS hfin r w ρ M hr hj hv hH hg hoH hHo _ hτr
    (G := fun D ↦ algebraMap ℂ _ ((Y D : ℝ) : ℂ))
    (fun K ↦ measurable_repr_algebraMap (f := fun D ↦ ((Y D : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hYm) K) (κ := 1 / 4) (CG := C) (by norm_num) hC
    (fun D K ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hdom D) K)
  simp only [slabReflectIns_algebraMap, Complex.conj_ofReal] at hrefl
  refine Eq.trans ?_ (integral_photonFermionWeight_slabFold_eq_tsum_inner (planeCylinderHom S)
    (planeProj hSΓ) hfin r diagOfs (normalFrame diagPlusNormal) w ρ M
    (diagTorusBackground a b c ea 1 ec) (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs)
    hr diagPlusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two) (surjective_planeProj _)
    (k := k) (s := fun i : Fin (2 * k + 2 + 1) ↦ x₀ + (i : ℕ) • v) hch.1 hch.2 () hgap
    (fun l ↦ slabCross_diagPlus hS w ρ M hw hρ _ _ ())
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ) (fun _ ↦ 1 / 4) (v := v) (H := H) hstep
    hH hg (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec))
    (readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1))) hu
    (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo) Y hrefl
    (dualSlabOp_diagPlus_closing hS hfin r w ρ M hj hv hH hg _ _ _
      fun _ ↦ (AlgHom.commutes _ _).symm)
    (fun l ↦ slabFoldIns (slabMirrorVar (planeSlabRefl diagPlusNormal_dvd_two hS j) r hθ hoH hHo)
      id Y l) (fun _ ↦ rfl) (fun l ↦ measurable_slabFoldIns hμ measurable_id hYm l)
    (by norm_num : (0 : ℝ) < 1 / 4) hC
    (fun l D ↦ (mul_le_mul_of_nonneg_right (hYF l D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)) hYG B)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact congrArg (· * G (fieldStrength _ r 1 ω))
    (photonFermionWeight_normalFrame diagPlusNormal _ _ _ _ _ ω).symm

include hSec hj hb hv in
/-- **eq:sides-slab-norm along `ℓ₊` for a photon insertion, as printed, at every side** ([LP1]
`prop:unequal-slabs`, `eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`,
`2k = 2(k + 1)`, on `𝕋ⱼ = D(a, (k + 1) 2j, c)`; the replacement tori `D(m/2, m, n)`,
`D(m/2, k₂(h + 2s), n)` of `prop:fold-any-side` L4507–4516 are `a = m/2`, `c = n`, `ea = ec = 1`,
`2j = h`, resp. `h + 2s`, `k + 1 = k₂`): under the hypotheses of
`integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_tsum_inner`,
`Z_D[G] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}` (`𝔖[Y]` is Hilbert–Schmidt,
`tsum_enorm_dualSlabOp_apply_sq_ne_top`;
`ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`), in particular `Z_D[G] ≥ 0`. -/
theorem integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1)
    (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (diagOfs ()) H → ℝ}
    (hYm : Measurable Y) {C : ℝ} (hC : 0 ≤ C) (hYb : ∀ D, |Y D| ≤ C)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l : Fin (2 * k + 2), slabFoldIns (slabMirrorVar
          (planeSlabRefl diagPlusNormal_dvd_two hS j) r
            (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo) id Y l
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (x₀ + (l : ℕ) • v) (diagOfs ()) H x)) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea 1 ec) ω *
            G (fieldStrength _ r 1 ω) =
      (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
          (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ ((Y D : ℝ) : ℂ))).schattenNorm
            (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    diagOfs (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs c) ×ₗ Fin 2))
  have hv2 : planeHeight hS v = 2 * j := by rw [hv]; exact planeHeight_zsmul_diagPlusNormal hS j
  have hdom : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) v (diagOfs ()) D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4) v
          (diagOfs ()) D := fun D ↦
    (mul_le_mul_of_nonneg_right (hYb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  have hHS := tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r
    (normalGamma diagPlusNormal) w ρ M diagOfs (planeRoot hS w ρ M diagOfs)
    (planeSign hS w ρ M diagOfs) diagPlusNormal_dvd_two hr (c := ()) (c' := ()) v hH hg
    (by rw [hH, hv2]; change (0 : ℤ) + 2 < 2 * j + 0; omega)
    (by rw [hv2]; change (0 : ℤ) + 2 < 2 * j + 0; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) x₀ (diagTorusBackground a b c ea 0 ec))
    (fun _ ↦ 1 / 4) (G := fun D ↦ algebraMap ℂ _ ((Y D : ℝ) : ℂ))
    (fun K ↦ measurable_repr_algebraMap (f := fun D ↦ ((Y D : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hYm) K) (κ := 1 / 4) (CG := C) (by norm_num) hC
    (fun D K ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hdom D) K) B
  exact ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner B hHS
    (Nat.succ_ne_zero k) (integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_tsum_inner hSec
      hS hfin r w ρ M hj hb x₀ hv hH hg ea ec hr hw hρ hx₀ hoH hHo hYm hC hYb hYG B)

include hSec hj hb hv in
/-- **eq:sides-slab-norm along `ℓ₊` for the empty slab** ([LP1] `eq:sides-slab-norm` L4275–4277
at `G_j = 1`: the empty slab of `lem:one-step`, L4402–4409, whose replacement torus in the second
fold is `𝕋₂^exc = D(m/2, k₂(h + 2s), n)`, L4513–4515): `Z_D[1] = ‖𝔖[1]‖_{2(k+1)}^{2(k+1)}` on
`D(a, (k + 1) 2j, c)` (`integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm`
at `Y = 1`). -/
theorem integral_photonFermionWeight_diagTorus_diagPlus_eq_schattenNorm (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hx₀ : planeHeight hS x₀ = 1) :
    ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea 1 ec) ω =
      (dualSlabOp (planeHeight hS) diagPlusNormal (planeCylinderHom S) hfin r
          (normalGamma diagPlusNormal) w ρ M diagOfs () () v hH hg
          (readLinkField (planeProj (le_of_isSection hSec)) x₀
            (diagTorusBackground a b c ea 0 ec)) (planeSign hS w ρ M diagOfs ())
          (planeRoot hS w ρ M diagOfs ()) 1 (fun _ ↦ 1 / 4)
          (fun _ ↦ algebraMap ℂ _ ((1 : ℝ) : ℂ))).schattenNorm
            (2 * ((k + 1 : ℕ) : ℝ)) ^ (2 * (k + 1)) := by
  have hH2 : H = 2 * j := by
    rw [hH, hv, planeHeight_zsmul_diagPlusNormal hS j]
    exact add_zero _
  refine Eq.trans ?_ (integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm hSec
    hS hfin r w ρ M hj hb x₀ hv hH hg ea ec hr hw hρ hx₀ (by rw [hH2]; exact zero_add _)
    (by rw [hH2]; exact add_zero _) (Y := fun _ ↦ 1) measurable_const zero_le_one
    (fun _ ↦ by simp) (G := fun _ ↦ 1) fun x ↦ ?_)
  · simp only [mul_one]
  · exact (Finset.prod_eq_one fun l _ ↦ by unfold slabFoldIns; split_ifs <;> rfl).symm

end FoldTrace

/-! ### The witness: a non-constant photon insertion at any side -/

section Witness

/-- The witness `exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg` on a given
cylinder of the cross-section, from a given base point of height `1`, for a given plaquette `σ₀`
of the standard slab (the instances of the chamber chain are built in the proof). -/
theorem exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg_of_cell
    {a b c : ℕ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (ea ec : ℤ) {j : ℤ} (hj : 1 < j) {k : ℕ}
    (hb : (b : ℤ) = (2 * k + 2) * j) (x₀ : PlaneCylinder S) (hx₀ : planeHeight hS x₀ = 1)
    {H : ℤ} (hH : H = planeHeight hS (j • planeCylinderHom S diagPlusNormal) + diagOfs ())
    (hg : diagOfs () < H) (hoH : diagOfs () + H = 2 * j) (hHo : H + diagOfs () = 2 * j)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (σ₀ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1))
    (hσ₀ : σ₀ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 (diagOfs ())
      H (1 + 1)) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea 1 ec)
              ω * G (fieldStrength _ r 1 ω) := by
  classical
  let _ (j' : ℤ) : Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) j') :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin j'
    Fintype.ofFinite _
  let _ (o H' : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o
      H') :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin o H'
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS)
      diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hθσ₀ := cellMap_mem_slabWindowCells (planeSlabRefl diagPlusNormal_dvd_two hS j)
    (planeHeight_planeSlabRefl diagPlusNormal_dvd_two hS j) hoH hHo hσ₀
  obtain ⟨G, hG⟩ : ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3)
      (1 + 1) → ℝ) → ℝ, G = fun F ↦ ∏ l : Fin (2 * k + 2), Real.sin (if Even (l : ℕ) then
        F (cellProj (planeProj (le_of_isSection hSec)) (cellTranslate
          (x₀ + (l : ℕ) • (j • planeCylinderHom S diagPlusNormal)) σ₀))
        else (cellSign (planeSlabRefl diagPlusNormal_dvd_two hS j) σ₀ : ℝ) *
          F (cellProj (planeProj (le_of_isSection hSec)) (cellTranslate
            (x₀ + (l : ℕ) • (j • planeCylinderHom S diagPlusNormal))
            ((planeSlabRefl diagPlusNormal_dvd_two hS j).cellMap σ₀)))) := ⟨_, rfl⟩
  have key := integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm hSec hS hfin r
    w ρ M hj hb x₀ rfl hH hg ea ec hr hw hρ hx₀ hoH hHo
    (Y := fun D ↦ Real.sin (slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D σ₀))
    (Real.continuous_sin.measurable.comp (measurable_slabField_apply _ hfin 0 r σ₀))
    zero_le_one (fun D ↦ Real.abs_sin_le_one _) (G := G)
    (fun x ↦ by
      rw [hG]
      beta_reduce
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases he : Even (l : ℕ)
      · rw [ite_eq_left he, slabFoldIns_of_even _ _ _ he]
        rw [slabField_readSlab (fun _ ↦ rfl) _ x hσ₀]
        rfl
      · rw [ite_eq_right he, slabFoldIns_of_not_even _ _ _ he]
        beta_reduce
        rw [slabField_slabMirrorVar _ r _ hoH hHo _ hσ₀,
          slabField_readSlab (fun _ ↦ rfl) _ x hθσ₀]
        rfl)
  have h1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi one_pos (lt_of_lt_of_le one_lt_two Real.two_le_pi)).ne'
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hG]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
  · rw [hG]
    beta_reduce
    refine Finset.prod_ne_zero_iff.2 fun l _ ↦ ?_
    split_ifs
    · simpa only [Pi.one_apply] using h1
    · rcases cellSign_eq_one_or (planeSlabRefl diagPlusNormal_dvd_two hS j) σ₀ with hs | hs
      · simpa only [Pi.one_apply, mul_one, hs, Int.cast_one] using h1
      · simpa only [Pi.one_apply, mul_one, hs, Int.cast_neg, Int.cast_one, Real.sin_neg,
          neg_ne_zero] using h1
  · rw [key]
    exact pow_nonneg ENNReal.toReal_nonneg _

/-- **The fold of a non-constant photon insertion along `ℓ₊` has a nonnegative partition function,
at every side** (the witness of
`integral_photonFermionWeight_diagTorus_diagPlus_fold_eq_schattenNorm` with a non-constant
insertion; [LP1] `eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] ≥ 0`): for all sides `a`, `c`
(any parity), `b = (2k + 2) j`, `j > 1`, the characters `(-1)^{ea}`, `-1`, `(-1)^{ec}`, `r > 0`,
`w ≥ 0`, `|ρ| ≤ 1`, the insertion `Y = sin F(σ₀)` of the curvature of the plaquette
`σ₀ = [m; e₁, e₃]` of the standard slab (height `2` in `[0, 2j]`, from the base point `e₁` of
height `1`) and its reflection on the odd slabs give an observable `G` of `D(a, b, c)`, the fold
of `Y`, which is not constant (`G 0 = 0`, `G 1 ≠ 0`) and has `Z_D[G] ≥ 0`. -/
theorem exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg {a b c : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] (r : ℝ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) (ea ec : ℤ) {j : ℤ} (hj : 1 < j) {k : ℕ} (hb : (b : ℤ) = (2 * k + 2) * j)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ)
          (c : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M (diagTorusBackground a b c ea 1 ec)
              ω * G (fieldStrength _ r 1 ω) := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal ↔
      v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0 :=
    isSection_diagTorus_diagPlus_anySide a b b c
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagPlusNormal_dvd_two hSec
  have : Countable (PlaneCylinder (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
      diagPlusNormal)) :=
    Quotient.countable
  let _ : Encodable ((PlaneCylinder (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
      diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) := Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
      diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have hj2 := planeHeight_zsmul_diagPlusNormal hS j
  have hx₀ : planeHeight hS (planeCylinderHom (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
      diagPlusNormal) (Pi.single 0 1)) = 1 := by
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀ : CubicalCell (PlaneCylinder (planeSection (diagTorus (a : ℤ)
      (b : ℤ) (c : ℤ)) diagPlusNormal)) (Fin 3) (1 + 1), σ₀ = ⟨planeCylinderHom (planeSection
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal) diagPlusNormal,
          ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩⟩ :=
    ⟨_, rfl⟩
  have hsite : planeHeight hS σ₀.site = 2 := by
    rw [hσ₀def]
    dsimp only
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp [diagPlusNormal]
  have hσ₀ : σ₀ ∈ slabWindowCells (fun i ↦ planeCylinderHom (planeSection (diagTorus (a : ℤ)
      (b : ℤ) (c : ℤ)) diagPlusNormal) (Pi.single i 1)) hfin 0 (diagOfs ())
        (planeHeight hS (j • planeCylinderHom (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))
          diagPlusNormal) diagPlusNormal) + diagOfs ()) (1 + 1) := by
    rw [slabWindowCells, mem_windowCells]
    have h1 := heightMin_le_site (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal) (Pi.single i 1)) σ₀
    have h2 := site_le_heightMax (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal) (Pi.single i 1)) σ₀
    have h3 := (heightMax_sub_heightMin_le (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal) (Pi.single i 1)) σ₀).trans
      (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two)
    rw [hsite] at h1 h2
    rw [hj2]
    change 0 - 0 ≤ _ ∧ _ ≤ 2 * j + 0 + 0
    constructor <;> omega
  exact exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg_of_cell hSec hS hfin r
    w ρ M ea ec hj hb _ hx₀ rfl (by rw [hj2]; change (0 : ℤ) < 2 * j + 0; omega)
    (by rw [hj2]; change (0 : ℤ) + (2 * j + 0) = 2 * j; ring)
    (by rw [hj2]; change 2 * j + 0 + 0 = 2 * j; ring) hr hw hρ _ hσ₀

/-- **The regular replacement torus of the second fold at the odd cubic side `n = 73`**: the
case `D(m/2, m, n) = D(36, 72, 73)` of
`exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg` at the printed scale of
`prop:fold-any-side` ([LP1] L4421–4430: `h = 18`, `4h ∣ m`, `m = 4h = 72`, `n = 73 ≥ m`; L4507–4516:
`k₂ = m/h = 4`, a chain of `2k₂ = 8` slabs of height `t = 2j = h`), all characters `-1`. -/
theorem exists_integral_photonFermionWeight_diagTorus_diagPlus_regular_fold_nonneg
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))
        (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((72 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
              w ρ M (diagTorusBackground 36 72 73 1 1 1) ω * G (fieldStrength _ r 1 ω) :=
  exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg r w ρ M 1 1 (j := 9)
    (by norm_num) (k := 3) (by norm_num) hr hw hρ

/-- **The exceptional replacement torus of the second fold at the odd cubic side `n = 73`**: the
case `D(m/2, k₂(h + 2s), n) = D(36, 80, 73)` of
`exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg` ([LP1] L4513–4515 at
`h = 18`, `m = 72`, `n = 73`, `s = n - m = 1`, `k₂ = 4`, slab height `t = 2j = h + 2s = 20`), all
characters `-1`. -/
theorem exists_integral_photonFermionWeight_diagTorus_diagPlus_exceptional_fold_nonneg
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))
        (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ ω : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
          ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((80 : ℕ) : ℤ) ((73 : ℕ) : ℤ))) pauli
              w ρ M (diagTorusBackground 36 80 73 1 1 1) ω * G (fieldStrength _ r 1 ω) :=
  exists_integral_photonFermionWeight_diagTorus_diagPlus_fold_nonneg r w ρ M 1 1 (j := 10)
    (by norm_num) (k := 3) (by norm_num) hr hw hρ

end Witness

end AbelianGauge
