/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFoldHolder

/-!
# The fold of a photon insertion along `ℓ₋` on `D'(a, n, n)` at any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`,
`eq:sides-slab-norm` (L4275–4277, proof L4297–4308): for a bounded scalar function `G` of the
curvatures of one slab (L4268–4269) and its fold `fold_ℓ G` by successive reflections in the
planes `ℓ = c_{j-1} + i h_j` (L4271–4273), on the replacement torus `𝕋(Ξ₁; 2k t) = D'(k t, n, n)`
of the cubic torus `C(n)` along `ℓ₋ = x₁ - x₂`,

  `Z_{D'}[fold G] = Tr (𝔖[G]⋆ 𝔖[G])^k = ‖𝔖[G]‖_{2k}^{2k} ≥ 0`,

for every side `n` (any parity) and every slab height `t = 2b + ε` (`ε ∈ {0, 1}`: odd heights are
the two-class chain of DiagonalMinusFoldChain, reflected copies at the offset `ε`). This extends
`integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow` (the empty slab) to every
photon insertion; it is FOLD-TRACE along `ℓ₋` for the regular slabs of the fold
`C(n) → D'(m/2, n, n)` of `prop:fold-any-side` (L4496–4503, `t = h`, `ε = 0`) and for the
exceptional one (`t = h + s`, `ε ≡ n mod 2`).

The insertions of the slabs of the chain are one family `F c H` over the classes `c` of the
levels and the heights `H`: `F 0 H₀` is the insertion `G` of the first slab and `F 1 H₁` its
reflection `G ∘ μ` (`slabMirrorVar` in the plane `b + ε`), so the slab `l` carries
`F (class l) (height l)` with no cast. A photon insertion is real, so its Grassmann reflection is
itself (`slabReflectIns_algebraMap`).

* `dualSlabOp_diagMinusFoldChain_ins`: the slab operators of the alternating chain with the fold
  insertions alternate `𝔖[G]`, `𝔖[G]⋆` (`dualSlabOp_diagMinus_reflect`,
  `dualSlabOp_diagMinus_closing`, `dualSlabOp_congr_of_eq`).
* `measurable_foldChainIns`, `abs_foldChainIns_le`: the insertion of every slab is measurable and
  bounded by the bound of `G`.
* `integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow`: the trace form.
* `integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm`: `eq:sides-slab-norm` as
  printed, `Z_{D'}[fold G] = ‖𝔖[G]‖_{2(K+1)}^{2(K+1)}`, in particular `≥ 0` (in the statements the
  slab insertion is `Y = F 0 H₀` and the torus observable `G` is its fold).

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

/-! ### The insertions of the slabs of the alternating chain -/

section Ins

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} (r : ℝ) {ε b H₀ H₁ : ℤ}
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))
  {F : (c : Fin 2) → (H : ℤ) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ
    ℤ 1 (twoClassOfs ε c) H → ℝ}

include hoH hHo in
/-- **The insertion of every slab of the alternating chain is measurable**: `G = F 0 H₀` on the
even slabs, its reflection `F 1 H₁ = G ∘ μ` on the odd ones (`measurable_slabMirrorVar`). -/
theorem measurable_foldChainIns (hFm : Measurable (F 0 H₀))
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {K : ℕ} (l : Fin (2 * K + 2)) :
    Measurable (F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁)) := by
  by_cases he : Even (l : ℕ)
  · rw [foldChainClass_castSucc, ite_eq_left he, ite_eq_left he]
    exact hFm
  · rw [foldChainClass_castSucc, ite_eq_right he, ite_eq_right he, funext hF1]
    exact hFm.comp (measurable_slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo)

include hoH hHo in
/-- **The insertion of every slab of the alternating chain is bounded by the bound of `G`.** -/
theorem abs_foldChainIns_le {C : ℝ} (hFb : ∀ D, |F 0 H₀ D| ≤ C)
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {K : ℕ} (l : Fin (2 * K + 2)) :
    ∀ D, |F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁) D| ≤ C := by
  by_cases he : Even (l : ℕ)
  · rw [foldChainClass_castSucc, ite_eq_left he, ite_eq_left he]
    exact hFb
  · rw [foldChainClass_castSucc, ite_eq_right he, ite_eq_right he]
    exact fun D ↦ by rw [hF1 D]; exact hFb _

end Ins

/-! ### The slab operators of the alternating chain with the fold insertions -/

section Ops

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  {ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **The slab operators of the alternating chain with the fold insertions alternate `𝔖[G]`,
`𝔖[G]⋆`** ([LP1] `eq:slab-operator-rules`, L1719–1724, translation and reflection
`𝔖[Θ G] = 𝔖[G]⋆`, with the closing of `eq:slab-trace`, L1729–1734, along `ℓ₋` at any slab height
`2b + ε`): with the data of the slab `l` of the alternating chain (classes `foldChainClass`, steps
`b m`, `(b + ε) m`, heights `H₀`, `H₁`, the background `τ'` below the closing slab and `τ' · dg`
with the closing parity on it) and the photon insertion `F (class l) (height l)` — `G = F 0 H₀`
on the even slabs, `F 1 H₁ = G ∘ μ` on the odd ones (`hF1`), `G` measurable and bounded — the dual
slab operator is `𝔖[G]` for even `l` and `𝔖[G]⋆` for odd `l`, `𝔖[G]` the operator of the first
slab in `τ'`, for a background `τ'` invariant under the reflection in the plane `b + ε`
(`dualSlabOp_congr_of_eq`, `dualSlabOp_diagMinus_reflect`, `slabReflectIns_algebraMap`,
`dualSlabOp_diagMinus_closing`; the case `F = 1` is `dualSlabOp_diagMinusFoldChain`). -/
theorem dualSlabOp_diagMinusFoldChain_ins {b H₀ H₁ : ℤ} {K : ℕ} (hr : 0 < r) (hb : 2 ≤ b)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₀ : twoClassOfs ε 0 < H₀)
    (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hg₁ : twoClassOfs ε 1 < H₁) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ')
    (F : (c : Fin 2) → (H : ℤ) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε c) H → ℝ)
    (hFm : Measurable (F 0 H₀)) {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ D, |F 0 H₀ D| ≤ C)
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    (l : Fin (2 * K + 2))
    (hH : (if Even (l : ℕ) then H₀ else H₁) = planeHeight hS (if Even (l : ℕ) then
      b • planeCylinderHom S diagMinusNormal else (b + ε) • planeCylinderHom S diagMinusNormal) +
        twoClassOfs ε (foldChainClass K (finRotate (2 * K + 2) l).castSucc))
    (hg : twoClassOfs ε (foldChainClass K l.castSucc) < if Even (l : ℕ) then H₀ else H₁) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (foldChainClass K l.castSucc)
        (foldChainClass K (finRotate (2 * K + 2) l).castSucc)
        (if Even (l : ℕ) then b • planeCylinderHom S diagMinusNormal
          else (b + ε) • planeCylinderHom S diagMinusNormal) hH hg
        (if l = Fin.last (2 * K + 1) then
          τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H₁ - 1)) else τ')
        (planeSign hS w ρ M (twoClassOfs ε) (foldChainClass K l.castSucc))
        (planeRoot hS w ρ M (twoClassOfs ε) (foldChainClass K (finRotate (2 * K + 2) l).castSucc))
        (if l = Fin.last (2 * K + 1) then fockParity else 1) (fun _ ↦ 1 / 4)
        (fun D ↦ algebraMap ℂ _ ((F (foldChainClass K l.castSucc)
          (if Even (l : ℕ) then H₀ else H₁) D : ℝ) : ℂ)) =
      if Even (l : ℕ) then dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin
          r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀ τ' (planeSign hS w ρ M (twoClassOfs ε) 0)
          (planeRoot hS w ρ M (twoClassOfs ε) 1) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))
        else ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀ τ' (planeSign hS w ρ M (twoClassOfs ε) 0)
          (planeRoot hS w ρ M (twoClassOfs ε) 1) 1 (fun _ ↦ 1 / 4)
          (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))) := by
  have hdom : ∀ D, |F 0 H₀ D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D := fun D ↦
    (mul_le_mul_of_nonneg_right (hFb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  have hrefl := dualSlabOp_diagMinus_reflect hS hfin r w ρ M hr hb hε hε1 rfl rfl hH₀ hg₀ hH₁ hg₁
    hoH hHo τ' hτ' (G := fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))
    (fun S ↦ measurable_repr_algebraMap (f := fun D ↦ ((F 0 H₀ D : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hFm) S) (κ := 1 / 4) (CG := C) (by norm_num) hC
    (fun D K' ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hdom D) K')
  simp only [slabReflectIns_algebraMap, Complex.conj_ofReal, ← hF1] at hrefl
  by_cases hl : l = Fin.last (2 * K + 1)
  · have hodd : ¬Even (l : ℕ) := by
      rw [hl, Fin.val_last]
      exact Nat.not_even_two_mul_add_one K
    refine Eq.trans ?_ (ite_eq_right hodd).symm
    refine (dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w
      ρ M (twoClassOfs ε) (c₀ := 1) (c₁ := 0)
      (v₀ := (b + ε) • planeCylinderHom S diagMinusNormal) (H₀ := H₁)
      (by rw [foldChainClass_castSucc, ite_eq_right hodd])
      (by rw [foldChainClass_finRotate, ite_eq_right hodd]) (ite_eq_right hodd)
      (ite_eq_right hodd) _ _ hH₁ hg₁ (ite_eq_left hl) (planeSign hS w ρ M (twoClassOfs ε))
      (planeRoot hS w ρ M (twoClassOfs ε))
      (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
      (P₀ := fun _ ↦ fockParity) (fun _ ↦ ite_eq_left hl) (fun _ ↦ 1 / 4)
      (G := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ))
      (G₀ := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ)) (fun _ _ ↦ rfl)).trans ?_
    refine (dualSlabOp_diagMinus_closing hS hfin r w ρ M hb hε rfl hH₁ hg₁ τ'
      (fun D ↦ algebraMap ℂ _ ((F 1 H₁ D : ℝ) : ℂ)) (fun D ↦ algebraMap ℂ _ ((F 1 H₁ D : ℝ) : ℂ))
      (fun _ ↦ (AlgHom.commutes _ _).symm)).trans ?_
    exact hrefl
  · by_cases he : Even (l : ℕ)
    · refine Eq.trans ?_ (ite_eq_left he).symm
      exact dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w
        ρ M (twoClassOfs ε) (c₀ := 0) (c₁ := 1)
        (v₀ := b • planeCylinderHom S diagMinusNormal) (H₀ := H₀)
        (by rw [foldChainClass_castSucc, ite_eq_left he])
        (by rw [foldChainClass_finRotate, ite_eq_left he]) (ite_eq_left he)
        (ite_eq_left he) _ _ hH₀ hg₀ (ite_eq_right hl) (planeSign hS w ρ M (twoClassOfs ε))
        (planeRoot hS w ρ M (twoClassOfs ε))
        (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
        (P₀ := fun _ ↦ 1) (fun _ ↦ ite_eq_right hl) (fun _ ↦ 1 / 4)
        (G := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ))
        (G₀ := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ)) (fun _ _ ↦ rfl)
    · refine Eq.trans ?_ (ite_eq_right he).symm
      refine (dualSlabOp_congr_of_eq (planeCylinderHom S) hfin r (normalGamma diagMinusNormal)
        w ρ M (twoClassOfs ε) (c₀ := 1) (c₁ := 0)
        (v₀ := (b + ε) • planeCylinderHom S diagMinusNormal) (H₀ := H₁)
        (by rw [foldChainClass_castSucc, ite_eq_right he])
        (by rw [foldChainClass_finRotate, ite_eq_right he]) (ite_eq_right he)
        (ite_eq_right he) _ _ hH₁ hg₁ (ite_eq_right hl) (planeSign hS w ρ M (twoClassOfs ε))
        (planeRoot hS w ρ M (twoClassOfs ε))
        (P := fun _ ↦ if l = Fin.last (2 * K + 1) then fockParity else 1)
        (P₀ := fun _ ↦ 1) (fun _ ↦ ite_eq_right hl) (fun _ ↦ 1 / 4)
        (G := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ))
        (G₀ := fun o H D ↦ algebraMap ℂ _ ((F o H D : ℝ) : ℂ)) (fun _ _ ↦ rfl)).trans ?_
      exact hrefl

end Ops

/-! ### The fold of a photon insertion along `ℓ₋` at any side -/

section FoldTrace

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
  {b ε : ℤ} {H₀ H₁ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hg₀ : twoClassOfs ε 0 < H₀)
  (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
  (hg₁ : twoClassOfs ε 1 < H₁)
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hH₁ hg₁ in
/-- The assembly of `integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow` with
the heights `H₀ = 2b + ε`, `H₁ = 2(b + ε)` and the order of the torus sites given. -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow_of_heights
    {K : ℕ}
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hH₀' : H₀ = 2 * b + ε) (hH₁' : H₁ = 2 * (b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (F : (c : Fin 2) → (H : ℤ) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε c) H → ℝ)
    (hFm : Measurable (F 0 H₀)) {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ D, |F 0 H₀ D| ≤ C)
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l : Fin (2 * K + 2), F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁)
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc)
            (twoClassOfs ε (foldChainClass K l.castSucc)) (if Even (l : ℕ) then H₀ else H₁) x))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))) *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))) ^ (K + 1)) (B i)⟫_ℂ := by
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
  refine Eq.trans ?_ (integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate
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
    (Y := fun l ↦ F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁))
    (fun l ↦ measurable_foldChainIns hS r hoH hHo hFm hF1 l) (by norm_num : (0 : ℝ) < 1 / 4) hC
    (fun l D ↦ (mul_le_mul_of_nonneg_right (abs_foldChainIns_le hS r hoH hHo hFb hF1 l D)
      (slabWeight_nonneg (r := r) _ D)).trans (mul_le_mul_of_nonneg_left
        (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D) hC))
    (G := G) hYG _
    (fun l ↦ dualSlabOp_diagMinusFoldChain_ins hS hfin r w ρ M hr hb hε hε1 hH₀ hg₀ hH₁ hg₁ hoH
      hHo _ hτinv F hFm hC hFb hF1 l (hH l) (hHg l)) B)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact congrArg (· * G (fieldStrength _ r 1 c))
    (photonFermionWeight_normalFrame diagMinusNormal _ _ _ _ _ c).symm

include hH₁ hg₁ in
/-- **FOLD-TRACE along `ℓ₋` for a photon insertion, at every side** ([LP1] `prop:unequal-slabs`,
`eq:sides-slab-norm` L4275–4277 in its trace form, proof L4297–4308: the fold `fold_ℓ G`
(L4271–4273) of a bounded scalar insertion `G` of one slab (L4268–4269) on the replacement torus
`𝕋(Ξ₁; 2(K + 1) t) = D'((K + 1) t, n, n)`, `t = 2b + ε`, of the fold `C(n) → D'(m/2, n, n)` of
`prop:fold-any-side` L4496–4503): for every side `n` (any parity), `b ≥ 2`, `ε ∈ {0, 1}` (every
slab height `t ≥ 4`, odd included), `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion `Y = F 0 H₀` (the
source's `G_j`) of the slab from the level `0` to the level `b m` (offset `ε`) with `|Y| ≤ C`, its
reflection `F 1 H₁ = Y ∘ μ` in the plane `b + ε` (`hF1`) and an observable `G` of the torus (the
source's `fold_ℓ G_j`) reading `Y` on the even and `Y ∘ μ` on the odd slabs of the chain (`hYG`),
`Z_{D'}[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{K+1})` in every countable Hilbert basis of the dual mirror space
(`dualSlabOp_diagMinusFoldChain_ins`,
`integral_photonFermionWeight_eq_tsum_inner_pow_of_alternate`). The empty slab (`F = 1`) is
`integral_photonFermionWeight_diagTorus_diagMinus_eq_tsum_inner_pow`. -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow {K : ℕ}
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (F : (c : Fin 2) → (H : ℤ) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε c) H → ℝ)
    (hFm : Measurable (F 0 H₀)) {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ D, |F 0 H₀ D| ≤ C)
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l : Fin (2 * K + 2), F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁)
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc)
            (twoClassOfs ε (foldChainClass K l.castSucc)) (if Even (l : ℕ) then H₀ else H₁) x))
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪B i, ((ContinuousLinearMap.adjoint (dualSlabOp (planeHeight hS) diagMinusNormal
          (planeCylinderHom S) hfin r (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))) *
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))) ^ (K + 1)) (B i)⟫_ℂ := by
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [planeHeight_zsmul_diagMinusNormal hS b]; rfl)
  have hH₁' : H₁ = 2 * (b + ε) := hH₁.trans (by
    rw [planeHeight_zsmul_diagMinusNormal hS (b + ε)]
    exact add_zero _)
  exact integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow_of_heights hSec hS
    hfin r w ρ M hH₀ hg₀ hH₁ hg₁ hoH hHo hb hε hε1 ha hH₀' hH₁' hr hw hρ F hFm hC hFb hF1 hYG B

include hH₁ hg₁ in
/-- **eq:sides-slab-norm along `ℓ₋` for a photon insertion, as printed, at every side** ([LP1]
`prop:unequal-slabs`, `eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] = ‖𝔖[Gⱼ]‖_{2k}^{2k} ≥ 0`,
`2k = 2(K + 1)`, on `𝕋ⱼ = D'((K + 1)(2b + ε), n, n)`): under the hypotheses of
`integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow`,
`Z_{D'}[G] = ‖𝔖[Y]‖_{2(K+1)}^{2(K+1)}` (`𝔖[Y]` is Hilbert–Schmidt,
`tsum_enorm_dualSlabOp_apply_sq_ne_top`;
`ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner`), in particular
`Z_{D'}[G] ≥ 0`. -/
theorem integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm {K : ℕ}
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε))
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (F : (c : Fin 2) → (H : ℤ) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      ℝ ℤ 1 (twoClassOfs ε c) H → ℝ)
    (hFm : Measurable (F 0 H₀)) {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ D, |F 0 H₀ D| ≤ C)
    (hF1 : ∀ D, F 1 H₁ D = F 0 H₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      r (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo D))
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ ((planeProj (le_of_isSection hSec)).comp
      (planeCylinderHom S)) (Pi.single i 1)) x) =
        ∏ l : Fin (2 * K + 2), F (foldChainClass K l.castSucc) (if Even (l : ℕ) then H₀ else H₁)
          (readSlab (planeProj (le_of_isSection hSec)) (fun i ↦ planeCylinderHom S (Pi.single i 1))
            hfin 0 (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc)
            (twoClassOfs ε (foldChainClass K l.castSucc)) (if Even (l : ℕ) then H₀ else H₁) x)) :
    ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ)
          (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
            G (fieldStrength _ r 1 c) =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
          (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
          (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
          (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
            (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
          (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
          (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))).schattenNorm
            (2 * ((K + 1 : ℕ) : ℝ)) ^ (2 * (K + 1)) := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (twoClassOfs ε) (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))
  have hb2 : planeHeight hS (b • planeCylinderHom S diagMinusNormal) = 2 * b :=
    planeHeight_zsmul_diagMinusNormal hS b
  have hH₀' : H₀ = 2 * b + ε := hH₀.trans (by rw [hb2]; rfl)
  have hdom : ∀ D, |F 0 H₀ D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D := fun D ↦
    (mul_le_mul_of_nonneg_right (hFb D) (slabWeight_nonneg (r := r) _ D)).trans
      (mul_le_mul_of_nonneg_left (slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D)
        hC)
  have hHS := tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) diagMinusNormal_dvd_two hr (c := 0) (c' := 1)
    (b • planeCylinderHom S diagMinusNormal) hH₀ hg₀
    (by rw [hH₀']; change (0 : ℤ) + 2 < 2 * b + ε; omega)
    (by rw [hb2]; change ε + 2 < 2 * b + 0; omega)
    (readLinkField (planeProj (le_of_isSection hSec)) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n))) (fun _ ↦ 1 / 4)
    (G := fun D ↦ algebraMap ℂ _ ((F 0 H₀ D : ℝ) : ℂ))
    (fun S' ↦ measurable_repr_algebraMap (f := fun D ↦ ((F 0 H₀ D : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp hFm) S') (κ := 1 / 4) (CG := C) (by norm_num) hC
    (fun D K' ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hdom D) K') B
  exact ContinuousLinearMap.eq_schattenNorm_pow_of_ofReal_eq_tsum_inner B hHS
    (Nat.succ_ne_zero K) (integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_tsum_inner_pow
      hSec hS hfin r w ρ M hH₀ hg₀ hH₁ hg₁ hoH hHo hb hε hε1 ha hr hw hρ F hFm hC hFb hF1 hYG B)

end FoldTrace


/-! ### The witness: a non-constant photon insertion at any side -/

section Witness

/-- The witness `exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg` on a given
cylinder of the cross-section, for a given plaquette `σ₀` of the first slab (the instances of the
chamber chain are built in the proof). -/
theorem exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg_of_cell
    {a n : ℕ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    {S : AddSubgroup (Fin 3 → ℤ)}
    (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
    (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) {K : ℕ} {b ε H₀ H₁ : ℤ}
    (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hg₀ : twoClassOfs ε 0 < H₀)
    (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hg₁ : twoClassOfs ε 1 < H₁) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε)) (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε)) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (σ₀ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1))
    (hσ₀ : σ₀ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
      (twoClassOfs ε 0) H₀ (1 + 1)) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
          (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
              G (fieldStrength _ r 1 c) := by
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
  have hθσ₀ := cellMap_mem_slabWindowCells (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
    (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo hσ₀
  obtain ⟨G, hG⟩ : ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3)
      (1 + 1) → ℝ) → ℝ, G = fun F ↦ ∏ l : Fin (2 * K + 2), Real.sin (if Even (l : ℕ) then
        F (cellProj (planeProj (le_of_isSection hSec)) (cellTranslate
          (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc) σ₀))
        else (cellSign (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) σ₀ : ℝ) *
          F (cellProj (planeProj (le_of_isSection hSec)) (cellTranslate
            (diagMinusFoldChain (planeCylinderHom S (Pi.single 0 1)) b ε K l.castSucc)
            ((planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).cellMap σ₀)))) := ⟨_, rfl⟩
  have key := integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm hSec hS hfin r
    w ρ M hH₀ hg₀ hH₁ hg₁ hoH hHo (K := K) hb hε hε1 ha hr hw hρ
    (fun c H D ↦ Real.sin (if c = 0 then
      slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D σ₀
      else (cellSign (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) σ₀ : ℝ) *
        slabField (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r D
          ((planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).cellMap σ₀)))
    (by
      beta_reduce
      simp only [↓reduceIte]
      exact Real.continuous_sin.measurable.comp (measurable_slabField_apply _ hfin 0 r σ₀))
    zero_le_one (fun D ↦ Real.abs_sin_le_one _)
    (fun D ↦ by
      beta_reduce
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left rfl,
        slabField_slabMirrorVar _ r _ hoH hHo D hσ₀])
    (G := G)
    (fun x ↦ by
      rw [hG]
      beta_reduce
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases he : Even (l : ℕ)
      · have hq : foldChainClass K l.castSucc = 0 := by
          rw [foldChainClass_castSucc, ite_eq_left he]
        rw [ite_eq_left he, ite_eq_left hq, slabField_readSlab (fun _ ↦ rfl) _ x
          (o := twoClassOfs ε (foldChainClass K l.castSucc)) (H := if Even (l : ℕ) then H₀ else H₁)
          (by rw [hq, ite_eq_left he]; exact hσ₀)]
        rfl
      · have hq : foldChainClass K l.castSucc = 1 := by
          rw [foldChainClass_castSucc, ite_eq_right he]
        rw [ite_eq_right he, ite_eq_right (by rw [hq]; decide),
          slabField_readSlab (fun _ ↦ rfl) _ x
          (o := twoClassOfs ε (foldChainClass K l.castSucc)) (H := if Even (l : ℕ) then H₀ else H₁)
          (by rw [hq, ite_eq_right he]; exact hθσ₀)]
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
    · rcases cellSign_eq_one_or (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) σ₀ with hs | hs
      · simpa only [Pi.one_apply, mul_one, hs, Int.cast_one] using h1
      · simpa only [Pi.one_apply, mul_one, hs, Int.cast_neg, Int.cast_one, Real.sin_neg,
          neg_ne_zero] using h1
  · rw [key]
    exact pow_nonneg ENNReal.toReal_nonneg _

/-- **The fold of a non-constant photon insertion along `ℓ₋` has a nonnegative partition function,
at every side** (the witness of
`integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm` with a non-constant
insertion; [LP1] `eq:sides-slab-norm` L4275–4277, `Z_{𝕋ⱼ}[fold_ℓ Gⱼ] ≥ 0`):
for every side `n` (any parity), `b ≥ 2`, `ε ∈ {0, 1}`, `K`, `r > 0`, `w ≥ 0`, `|ρ| ≤ 1`, the
insertion `Y = sin F(σ₀)` of the curvature of the plaquette `σ₀ = [m; e₁, e₃]` of the first slab
(height `2` in `[0, 2b + ε]`) and its reflection on the odd slabs give an observable `G` of
`D'((K + 1)(2b + ε), n, n)`, the fold of `Y`, which is not constant (`G 0 = 0`, `G 1 ≠ 0`) and has
`Z_{D'}[G] ≥ 0`. -/
theorem exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg {a n : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))] (r : ℝ) (w : Fin 4 → ℝ)
    (ρ M : ℝ) {K : ℕ} {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : (a : ℤ) = ((K : ℤ) + 1) * (2 * b + ε)) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (n : ℤ)
          (n : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M (diagTorusBackground a n n 1 0 1) c *
              G (fieldStrength _ r 1 c) := by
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
  have hbε := planeHeight_zsmul_diagMinusNormal hS (b + ε)
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀ : CubicalCell (PlaneCylinder (planeSection (cubicTorus (n : ℤ))
      diagMinusNormal)) (Fin 3) (1 + 1), σ₀ = ⟨planeCylinderHom (planeSection (cubicTorus (n : ℤ))
        diagMinusNormal) diagMinusNormal, ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩⟩ :=
    ⟨_, rfl⟩
  have hsite : planeHeight hS σ₀.site = 2 := by
    rw [hσ₀def]
    dsimp only
    rw [planeHeight_planeCylinderHom_diagMinus]
    simp [diagMinusNormal]
  have hσ₀ : σ₀ ∈ slabWindowCells (fun i ↦ planeCylinderHom (planeSection (cubicTorus (n : ℤ))
      diagMinusNormal) (Pi.single i 1)) hfin 0 (twoClassOfs ε 0)
        (planeHeight hS (b • planeCylinderHom (planeSection (cubicTorus (n : ℤ)) diagMinusNormal)
          diagMinusNormal) + twoClassOfs ε 1) (1 + 1) := by
    rw [slabWindowCells, mem_windowCells]
    have h1 := heightMin_le_site (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) (Pi.single i 1)) σ₀
    have h2 := site_le_heightMax (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) (Pi.single i 1)) σ₀
    have h3 := (heightMax_sub_heightMin_le (planeHeight hS) (fun i ↦ planeCylinderHom
      (planeSection (cubicTorus (n : ℤ)) diagMinusNormal) (Pi.single i 1)) σ₀).trans
      (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two)
    rw [hsite] at h1 h2
    rw [hb2]
    change 0 - 0 ≤ _ ∧ _ ≤ 2 * b + ε + 0
    constructor <;> omega
  exact exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg_of_cell hSec hS hfin r
    w ρ M rfl (by rw [hb2]; change (0 : ℤ) < 2 * b + ε; omega) rfl
    (by rw [hbε]; change ε < 2 * (b + ε) + 0; omega)
    (by rw [hbε]; change (0 : ℤ) + (2 * (b + ε) + 0) = 2 * (b + ε); ring)
    (by rw [hb2]; change 2 * b + ε + ε = 2 * (b + ε); ring) hb hε hε1 ha hr hw hρ _ hσ₀

/-- **The instance at the odd side `n = 7` with the odd slab height `5`** (`b = 2`, `ε = 1`,
`K = 0`, `a = 5`) of `exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg`. -/
theorem exists_integral_photonFermionWeight_diagTorus_five_seven_fold_nonneg
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∃ G : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ)) (Fin 3)
        (1 + 1) → ℝ) → ℝ,
      G 0 = 0 ∧ G 1 ≠ 0 ∧
        0 ≤ ∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (Pi.single μ 1)) r 1, photonFermionWeight
            (QuotientAddGroup.mk' (diagTorus ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) pauli w ρ
              M (diagTorusBackground 5 7 7 1 0 1) c * G (fieldStrength _ r 1 c) :=
  exists_integral_photonFermionWeight_diagTorus_diagMinus_fold_nonneg r w ρ M (K := 0) (b := 2)
    (ε := 1) le_rfl zero_le_one le_rfl (by norm_num) hr hw hρ

end Witness

end AbelianGauge
