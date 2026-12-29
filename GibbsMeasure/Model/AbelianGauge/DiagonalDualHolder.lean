/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalDualFold
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.SlabCycle

/-!
# The fold Hölder inequality across `ℓ₊`: `Z_{D'(a, b, c)} ≤ Z_{D(a, b, c)}`

For even `b = 2j` the torus `D(a, b, c)` has the cross-section `⟨a e₋, c e₃⟩` along the normal
`m = e₁ + e₂` (the mirror family `ℓ₊`) and the closing vector `b e₊ = 2j m`, already along the
normal. The chain `s = (0, j m, 2j m)` (`diagPlusChain`) cuts it into two slabs of height `2j`
between `ℓ₊` mirrors through sites (one class, offset `0`).

* **The trace formula along the chain** (`integral_photonFermionWeight_diagPlus_eq_tsum_inner`):
  `Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` on the dual mirror spaces, for every torus `𝕋` of the cross-section closed
  by `2j m` (`integral_photonFermionWeight_eq_tsum_inner_dual`; the crossing coefficients of both
  levels split by `slabCross_level_eq_mul` in the eigenframe of the normal).
* **The first slabs agree** (`diagPlusOp_zero_eq`) for backgrounds with the same read on the
  window of the first slab (`dualKernel_congr_read`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-three-untwistings` (the operation `D'(n/2, n, n) → D(n/2, n, n)` along `ℓ₊`); §4.4
  (`subsec:slab-pressure`), `eq:slab-partition-chain`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ μ : Fin d} {m : ℕ}

/-- **The diagonal seam is invariant under the translations along `e_τ + e_σ`**: on the link
`x + v → x + v + e_ν`, `v_τ = v_σ`, it is the seam on `x → x + e_ν`. -/
theorem diagCoordSeam_linkEquiv_add (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) {v : Fin d → ℤ} (hv : v τ = v σ) (ν : Fin d) :
    diagCoordSeam τ σ hd (linkEquiv (x + (v : (Fin d → ℤ) ⧸ Γ), ν)) =
      diagCoordSeam τ σ hd (linkEquiv (x, ν)) := by
  rw [diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv, diagCoord_add_mk, hv, sub_self,
    Int.cast_zero, add_zero]

/-- **The seam of `x_μ` is invariant under the translations transverse to `e_μ`.** -/
theorem axisCoordSeam_linkEquiv_add (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (x : (Fin d → ℤ) ⧸ Γ)
    {v : Fin d → ℤ} (hv : v μ = 0) (ν : Fin d) :
    axisCoordSeam μ hΓ (linkEquiv (x + (v : (Fin d → ℤ) ⧸ Γ), ν)) =
      axisCoordSeam μ hΓ (linkEquiv (x, ν)) := by
  rw [axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv, axisCoord_add_mk, hv, Int.cast_zero,
    add_zero]

end LatticeGauge

namespace AbelianGauge

/-! ### The chain along `ℓ₊` -/

section Chain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)

/-- **The chain along `ℓ₊`** on the cylinder from the base point `x₀`: the levels at `x₀`,
`x₀ + j m` and `x₀ + 2j m`, `m = e₁ + e₂`. -/
abbrev diagPlusChain (x₀ : PlaneCylinder S) (j : ℤ) : Fin (0 + 2 + 1) → PlaneCylinder S :=
  ![x₀, x₀ + j • planeCylinderHom S diagPlusNormal,
    x₀ + (2 * j) • planeCylinderHom S diagPlusNormal]

theorem diagPlusChain_one_sub (x₀ : PlaneCylinder S) (j : ℤ) :
    diagPlusChain x₀ j 1 - diagPlusChain x₀ j 0 = j • planeCylinderHom S diagPlusNormal :=
  add_sub_cancel_left x₀ _

theorem diagPlusChain_two_sub (x₀ : PlaneCylinder S) (j : ℤ) :
    diagPlusChain x₀ j 2 - diagPlusChain x₀ j 1 = j • planeCylinderHom S diagPlusNormal := by
  change x₀ + (2 * j) • planeCylinderHom S diagPlusNormal -
    (x₀ + j • planeCylinderHom S diagPlusNormal) = _
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

theorem diagPlusChain_last_sub (x₀ : PlaneCylinder S) (j : ℤ) :
    diagPlusChain x₀ j (Fin.last (0 + 2)) - diagPlusChain x₀ j 0 =
      (2 * j) • planeCylinderHom S diagPlusNormal :=
  add_sub_cancel_left x₀ _

theorem planeHeight_zsmul_diagPlusNormal (k : ℤ) :
    planeHeight hS (k • planeCylinderHom S diagPlusNormal) = 2 * k := by
  rw [map_zsmul, planeHeight_normal diagPlusNormal_dvd_two hS, smul_eq_mul, mul_comm]

/-- **Both slabs of the chain along `ℓ₊` have the height `2j`.** -/
theorem chainHeight_diagPlusChain (x₀ : PlaneCylinder S) (j : ℤ) (l : Fin (0 + 2)) :
    chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) l = 2 * j := by
  fin_cases l
  · change planeHeight hS (diagPlusChain x₀ j 1 - diagPlusChain x₀ j 0) = _
    rw [diagPlusChain_one_sub, planeHeight_zsmul_diagPlusNormal]
  · change planeHeight hS (diagPlusChain x₀ j 2 - diagPlusChain x₀ j 1) = _
    rw [diagPlusChain_two_sub, planeHeight_zsmul_diagPlusNormal]

variable {hS}

/-- **The levels of the chain along `ℓ₊` are more than `2` apart** (`j ≥ 2`). -/
theorem diagPlusChain_gap (x₀ : PlaneCylinder S) {j : ℤ} (hj : 2 ≤ j) :
    ∀ l : Fin (0 + 2), planeHeight hS (diagPlusChain x₀ j l.castSucc) +
      diagOfs (diagClass l.castSucc) + 2 <
        planeHeight hS (diagPlusChain x₀ j l.succ) + diagOfs (diagClass l.succ) := by
  intro l
  fin_cases l
  · change planeHeight hS x₀ + 0 + 2 <
      planeHeight hS (x₀ + j • planeCylinderHom S diagPlusNormal) + 0
    rw [map_add, planeHeight_zsmul_diagPlusNormal hS]
    omega
  · change planeHeight hS (x₀ + j • planeCylinderHom S diagPlusNormal) + 0 + 2 <
      planeHeight hS (x₀ + (2 * j) • planeCylinderHom S diagPlusNormal) + 0
    rw [map_add, map_add, planeHeight_zsmul_diagPlusNormal hS,
      planeHeight_zsmul_diagPlusNormal hS]
    omega

theorem diagPlusChain_oH (x₀ : PlaneCylinder S) (j : ℤ) :
    diagOfs (diagClass 0) + (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 1 +
      diagOfs (diagClass 2)) = 2 * j := by
  change 0 + (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 1 + 0) = 2 * j
  rw [chainHeight_diagPlusChain hS]
  ring

theorem diagPlusChain_Ho (x₀ : PlaneCylinder S) (j : ℤ) :
    chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 0 + diagOfs (diagClass 1) +
      diagOfs (diagClass 1) = 2 * j := by
  change chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 0 + 0 + 0 = 2 * j
  rw [chainHeight_diagPlusChain hS]
  ring

end Chain

/-! ### The crossing coefficients of an `ℓ₊` level split symmetrically -/

section Cross

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The crossing coefficients of an `ℓ₊` level split as `√|c| (-j_σ √|c|)`**, in every link
field and at every translation (`wᵢ ≥ 0`, `|ρ| ≤ 1`; the hypothesis `hαβ` of
`integral_photonFermionWeight_eq_tsum_inner_dual`): the level is a mirror through sites
(`slabCross_level_eq_mul` with the reflection `planeRefl` and the eigenframe of the
normal). -/
theorem slabCross_diagPlus (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (u : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) (v : PlaneCylinder S) (o : Unit) :
    slabCross (planeHeight hS) diagPlusNormal (planeCylinderHom S) (normalGamma diagPlusNormal)
        w ρ M u v (o' := diagOfs o) =
      planeRoot hS w ρ M diagOfs o * planeSign hS w ρ M diagOfs o :=
  slabCross_level_eq_mul diagPlusNormal_dvd_two (planeHeight_planeCylinderHom hS)
    QuotientAddGroup.mk_surjective (signedPerm_planeRefl diagPlusNormal_dvd_two hS) ⟨0, map_zero _⟩
    (planeRefl_of_planeHeight_eq_zero diagPlusNormal_dvd_two hS)
    (spinMatrix_normalGamma diagPlusNormal) w ρ M hw hρ
    (normalSign_eq_one_or diagPlusNormal_dvd_two) u v

end Cross

/-! ### The trace formula along the chain -/

section Trace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H)]
  (x₀ : PlaneCylinder S) {j : ℤ} (hj : 2 ≤ j)
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]

/-- **The slab operators of the chain along `ℓ₊`** on the dual mirror spaces, the insertion `1`
and the split `θ = 1/4` of the collar Gaussians: `l = 0` from the level `0` to the level `j m`,
`l = 1` on to the closing level `2j m`. -/
noncomputable abbrev diagPlusOp (l : Fin (0 + 2)) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod
      (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
        (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs)).prod
        (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
          (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (boxReal r 0) Measure.count (diagOfs (diagClass l.castSucc))
      (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) l + diagOfs (diagClass l.succ)))
    (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs))
    (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
      (diagClass l.castSucc) (diagClass (finRotate (0 + 2) l).castSucc)
      (dualKernel (planeHeight hS) diagPlusNormal (planeCylinderHom S) (planeProj hSΓ) hfin r
        diagOfs (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
        (planeSign hS w ρ M diagOfs) (q := diagClass) rfl (diagPlusChain_gap x₀ hj) (fun _ ↦ 1 / 4)
        (fun _ _ ↦ 1) l))

include hj in
/-- **The trace formula along the chain `ℓ₊`** ([LP1] `eq:slab-trace` on the dual mirror spaces of
two `ℓ₊` mirrors through sites): for a torus `𝕋 = ℤ³ / Γ` of cross-section `S` along `e₁ + e₂`
closed by a period `g` of minimal height, `[g] = 2j m` on the cylinder,
`Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` in every countable Hilbert basis of the dual mirror space. -/
theorem integral_photonFermionWeight_diagPlus_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, diagPlusNormal ⬝ᵥ v = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) {g : Fin 3 → ℤ} (hg : g ∈ Γ)
    (hgΓ : ∀ γ ∈ Γ, diagPlusNormal ⬝ᵥ g ∣ diagPlusNormal ⬝ᵥ γ)
    (hgd : planeCylinderHom S g = (2 * j) • planeCylinderHom S diagPlusNormal)
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      diagOfs)).prod (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS)
        diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (0 + 2) ↦
        diagPlusOp hS hSΓ hfin r w ρ M x₀ hj τ l.rev).prod (b i)⟫_ℂ := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ diagPlusNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 hv.2⟩
  have hlast : diagPlusChain x₀ j (Fin.last (0 + 2)) - diagPlusChain x₀ j 0 =
      planeCylinderHom S g := by
    rw [diagPlusChain_last_sub, hgd]
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (diagPlusChain x₀ j
      (Fin.last (0 + 2)) - diagPlusChain x₀ j 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (diagPlusChain x₀ j (Fin.last (0 + 2)) -
      diagPlusChain x₀ j 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hY : ∀ (l : Fin (0 + 2)) (D : ChainSlabVar (planeCylinderHom S) diagOfs hfin 0
      (diagPlusChain x₀ j) diagClass l), |(1 : ℝ)| * slabWeight
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        (diagPlusChain x₀ j l.succ - diagPlusChain x₀ j l.castSucc)
        (diagOfs (diagClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagPlusChain x₀ j l.succ - diagPlusChain x₀ j l.castSucc)
        (diagOfs (diagClass (finRotate (0 + 2) l).castSucc)) D := fun l D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have key := integral_photonFermionWeight_eq_tsum_inner_dual (planeCylinderHom S)
    (planeProj hSΓ) hfin r (L := 0) (s := diagPlusChain x₀ j) diagOfs (q := diagClass)
    (normalFrame diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
      (planeSign hS w ρ M diagOfs) hr
    diagPlusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagPlusNormal_dvd_two)
    (surjective_planeProj _) hker hπ rfl (diagPlusChain_gap x₀ hj)
    (fun l ↦ slabCross_diagPlus hS w ρ M hw hρ _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ)
    (fun _ ↦ 1 / 4) (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one hY (G := fun _ ↦ 1)
    (fun _ ↦ Finset.prod_const_one.symm) b
  simp only [Complex.ofReal_one, map_one] at key
  refine Eq.trans ?_ key
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact (photonFermionWeight_normalFrame diagPlusNormal _ _ _ _ _ c).symm.trans (mul_one _).symm

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] in
/-- **The slab operators of the chain along `ℓ₊` are Hilbert–Schmidt.** -/
theorem tsum_enorm_diagPlusOp_apply_sq_ne_top (hr : 0 < r) (l : Fin (0 + 2)) {ι' : Type*}
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      diagOfs)).prod (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS)
        diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))))) :
    ∑' i, ‖diagPlusOp hS hSΓ hfin r w ρ M x₀ hj τ l (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have hY : ∀ D : ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 (diagPlusChain x₀ j)
      diagClass l, |(1 : ℝ)| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (fun _ ↦ 1 / 4) (diagPlusChain x₀ j l.succ - diagPlusChain x₀ j l.castSucc)
        (diagOfs (diagClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagPlusChain x₀ j l.succ - diagPlusChain x₀ j l.castSucc)
        (diagOfs (diagClass (finRotate (0 + 2) l).castSucc)) D := fun D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hg := measurable_sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin diagOfs)
    (diagClass l.castSucc) (diagClass (finRotate (0 + 2) l).castSucc)
    (measurable_dualKernel_apply (planeCylinderHom S) (planeProj hSΓ) hfin r diagOfs
      (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
        (planeSign hS w ρ M diagOfs) rfl
      (diagPlusChain_gap x₀ hj) (fun _ ↦ 1 / 4) (G := fun _ _ ↦ 1) (fun _ _ ↦ measurable_const) l)
  have h2 := (lintegral_transferAbsKernel_sigmaKernel_sq
    (dualMirrorMeasure (planeCylinderHom S) hfin r diagOfs) _ _ _ _).trans_ne
      (lintegral_dualKernel_sq_ne_top (m := diagPlusNormal) (planeCylinderHom S) (planeProj hSΓ)
        hfin r diagOfs (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs)
        (planeSign hS w ρ M diagOfs) hr rfl (diagPlusChain_gap x₀ hj) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1)
        (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one l
        (fun D S ↦ norm_repr_one_mul_le (slabWeight_nonneg (r := r) _ D) (hY D) S))
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2)
    (memLp_transferKernel hg h2) b

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))] in
/-- **The first slab operators of two backgrounds agree** when they read the same on the window
`[0, 2j]` of the first slab (`dualKernel_congr_read`). -/
theorem diagPlusOp_zero_eq (τ₂ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 0 + 0) 1,
        readLinkField (planeProj hSΓ) x₀ τ b = readLinkField (planeProj hSΓ) x₀ τ₂ b) :
    diagPlusOp hS hSΓ hfin r w ρ M x₀ hj τ 0 = diagPlusOp hS hSΓ hfin r w ρ M x₀ hj τ₂ 0 := by
  have h := dualKernel_congr_read (planeCylinderHom S) (planeProj hSΓ) hfin r diagOfs
    (normalGamma diagPlusNormal) w ρ M τ (planeRoot hS w ρ M diagOfs) (planeSign hS w ρ M diagOfs)
    (planeProj hSΓ) τ₂ diagPlusNormal_dvd_two rfl (diagPlusChain_gap x₀ hj) (fun _ ↦ 1 / 4)
    (fun _ _ ↦ 1) 0 hu
  exact congrArg (fun K ↦ transferOp _ _ (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S)
    hfin diagOfs) _ _ K)) h

end Trace

/-! ### Backgrounds read on the cylinder -/

section Read

variable {n : ℕ} {S Γ : AddSubgroup (Fin (n + 1) → ℤ)} (hSΓ : S ≤ Γ)

/-- **A background invariant under the translation by `[v]` reads the same on the cylinder from
`x₀` and from `x₀ + [v]`.** -/
theorem readLinkField_add_planeCylinderHom
    {u : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle} {v : Fin (n + 1) → ℤ}
    (hu : ∀ x ν, u (linkEquiv (x + (v : (Fin (n + 1) → ℤ) ⧸ Γ), ν)) = u (linkEquiv (x, ν)))
    (x₀ : PlaneCylinder S) :
    readLinkField (planeProj hSΓ) (x₀ + planeCylinderHom S v) u =
      readLinkField (planeProj hSΓ) x₀ u := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  change u (linkEquiv (planeProj hSΓ (x + (x₀ + planeCylinderHom S v)), ν)) =
    u (linkEquiv (planeProj hSΓ (x + x₀), ν))
  rw [← add_assoc, map_add (planeProj hSΓ) (x + x₀), planeProj_planeCylinderHom]
  exact hu _ _

end Read

/-! ### The transverse seams under the `ℓ₊` reflections -/

section PlusSeams

variable {S Γ : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)

/-- **The reflection in the `ℓ₊` plane `t` on the lattice**: `y ↦ y + (t - y₁ - y₂) m`. -/
theorem planeSlabRefl_diagPlus_planeCylinderHom (t : ℤ) (y : Fin 3 → ℤ) :
    (planeSlabRefl diagPlusNormal_dvd_two hS t).toFun (planeCylinderHom S y) =
      planeCylinderHom S (y + (t - (y 0 + y 1)) • diagPlusNormal) := by
  rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub,
    planeHeight_planeCylinderHom, diagPlusNormal_dotProduct_self, diagPlusNormal_dotProduct,
    show (2 : ℤ) / 2 = 1 from rfl, one_mul, ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add,
    sub_smul]
  congr 1
  abel

/-- **The diagonal coordinate of a site reflected in an `ℓ₊` plane** and moved by `-e`, read
from `y₀`: the reflection preserves `x₀ - x₁`. -/
theorem diagCoord_planeProj_planeSlabRefl {m' : ℕ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ 0 - γ 1)
    (t : ℤ) (y y₀ e : Fin 3 → ℤ) :
    diagCoord 0 1 0 hd (planeProj hSΓ ((planeSlabRefl diagPlusNormal_dvd_two hS t).toFun
        (planeCylinderHom S y)) - planeProj hSΓ (planeCylinderHom S e) +
          planeProj hSΓ (planeCylinderHom S y₀)) =
      diagCoord 0 1 0 hd ((y : (Fin 3 → ℤ) ⧸ Γ) + (y₀ : (Fin 3 → ℤ) ⧸ Γ)) +
        ((e 1 - e 0 : ℤ) : ZMod (2 * m')) := by
  rw [← map_sub, ← map_add, ← QuotientAddGroup.mk_add, planeSlabRefl_diagPlus_planeCylinderHom,
    ← map_sub, ← map_add, planeProj_planeCylinderHom,
    show y + (t - (y 0 + y 1)) • diagPlusNormal - e + y₀ =
      (y + y₀) + ((t - (y 0 + y 1)) • diagPlusNormal - e) by abel, QuotientAddGroup.mk_add,
    diagCoord_add_mk]
  congr 2
  simp [diagPlusNormal]

/-- **The transverse coordinate of a site reflected in an `ℓ₊` plane**, read from `y₀`. -/
theorem axisCoord_planeProj_planeSlabRefl {m' : ℕ} (hΓ : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ 2) (t : ℤ)
    (y y₀ : Fin 3 → ℤ) :
    axisCoord 2 hΓ (planeProj hSΓ ((planeSlabRefl diagPlusNormal_dvd_two hS t).toFun
        (planeCylinderHom S y)) + planeProj hSΓ (planeCylinderHom S y₀)) =
      axisCoord 2 hΓ ((y : (Fin 3 → ℤ) ⧸ Γ) + (y₀ : (Fin 3 → ℤ) ⧸ Γ)) := by
  rw [← map_add, ← QuotientAddGroup.mk_add, planeSlabRefl_diagPlus_planeCylinderHom, ← map_add,
    planeProj_planeCylinderHom,
    show y + (t - (y 0 + y 1)) • diagPlusNormal + y₀ =
      (y + y₀) + (t - (y 0 + y 1)) • diagPlusNormal by abel, QuotientAddGroup.mk_add,
    axisCoord_add_mk]
  simp [diagPlusNormal]

/-- **The diagonal seam read on the `ℓ₊` cylinder is invariant under the reflections in the `ℓ₊`
planes**: the reflection preserves `x₀ - x₁` and exchanges the links along `e₁` and `e₂` across a
level of `x₀ - x₁` with the orientation `-1`. -/
theorem reflectLinkField_planeSlabRefl_diagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ 0 - γ 1) (t : ℤ) (x₀ : PlaneCylinder S) :
    reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS t)
        (readLinkField (planeProj hSΓ) x₀ (diagCoordSeam 0 1 hd)) =
      readLinkField (planeProj hSΓ) x₀ (diagCoordSeam 0 1 hd) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ : ∃ y, planeCylinderHom S y = x₀ := QuotientAddGroup.mk_surjective x₀
  have hread : ∀ (v z : PlaneCylinder S) (μ : Fin 3),
      readLinkField (planeProj hSΓ) v (diagCoordSeam 0 1 hd) (linkEquiv (z, μ)) =
        diagCoordSeam 0 1 hd (linkEquiv (planeProj hSΓ (z + v), μ)) := fun _ _ _ ↦ rfl
  have hdirs : (planeSlabRefl diagPlusNormal_dvd_two hS t).dirs = Equiv.swap 0 1 := by
    rw [planeSlabRefl, LatticeReflection.translate_dirs, planeRefl_diagPlus_dirs]
  have hsign : (planeSlabRefl diagPlusNormal_dvd_two hS t).sign =
      fun i ↦ if i = 2 then 1 else -1 := by
    rw [planeSlabRefl, LatticeReflection.translate_sign, planeRefl_diagPlus_sign]
  rw [reflectLinkField_linkEquiv, hread, hread, hdirs, hsign, diagCoordSeam_linkEquiv,
    diagCoordSeam_linkEquiv]
  fin_cases ν
  · simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Equiv.swap_apply_left, one_ne_zero,
      Fin.reduceEq, ↓reduceIte, map_add, map_sub, false_and, true_and, false_or, Units.val_neg,
      Units.val_one, Int.reduceNeg, ite_pow, _root_.zpow_neg, zpow_ofNat, pow_one, inv_neg,
      inv_one, zero_ne_one, or_false]
    rw [diagCoord_planeProj_planeSlabRefl hS hSΓ hd t y y₀]
    simp [add_eq_zero_iff_eq_neg]
    rfl
  · simp only [Nat.reduceAdd, Fin.isValue, Fin.mk_one, Equiv.swap_apply_right, Fin.reduceEq,
      ↓reduceIte, map_add, map_sub, true_and, zero_ne_one, false_and, or_false, Units.val_neg,
      Units.val_one, Int.reduceNeg, ite_pow, _root_.zpow_neg, zpow_ofNat, pow_one, inv_neg,
      inv_one, one_ne_zero, false_or]
    rw [diagCoord_planeProj_planeSlabRefl hS hSΓ hd t y y₀]
    simp
    rfl
  · simp [Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide)]

/-- **The seam of `x₂` read on the `ℓ₊` cylinder is invariant under the reflections in the `ℓ₊`
planes**, which fix `x₂` and `e₃`. -/
theorem reflectLinkField_planeSlabRefl_axisCoordSeam {m' : ℕ} (hΓ : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ 2)
    (t : ℤ) (x₀ : PlaneCylinder S) :
    reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS t)
        (readLinkField (planeProj hSΓ) x₀ (axisCoordSeam 2 hΓ)) =
      readLinkField (planeProj hSΓ) x₀ (axisCoordSeam 2 hΓ) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ : ∃ y, planeCylinderHom S y = x₀ := QuotientAddGroup.mk_surjective x₀
  have hread : ∀ (v z : PlaneCylinder S) (μ : Fin 3),
      readLinkField (planeProj hSΓ) v (axisCoordSeam 2 hΓ) (linkEquiv (z, μ)) =
        axisCoordSeam 2 hΓ (linkEquiv (planeProj hSΓ (z + v), μ)) := fun _ _ _ ↦ rfl
  have hdirs : (planeSlabRefl diagPlusNormal_dvd_two hS t).dirs = Equiv.swap 0 1 := by
    rw [planeSlabRefl, LatticeReflection.translate_dirs, planeRefl_diagPlus_dirs]
  have hsign : (planeSlabRefl diagPlusNormal_dvd_two hS t).sign =
      fun i ↦ if i = 2 then 1 else -1 := by
    rw [planeSlabRefl, LatticeReflection.translate_sign, planeRefl_diagPlus_sign]
  rw [reflectLinkField_linkEquiv, hread, hread, hdirs, hsign, axisCoordSeam_linkEquiv,
    axisCoordSeam_linkEquiv]
  fin_cases ν
  · simp
  · simp
  · simp only [Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, ↓reduceIte, units_ne_neg_self,
      sub_zero, map_add, Units.val_one, ite_pow, zpow_ofNat, pow_one, true_and,
      Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
        (show (2 : Fin 3) ≠ 1 by decide)]
    rw [axisCoord_planeProj_planeSlabRefl hS hSΓ hΓ t y y₀]
    rfl

end PlusSeams

/-! ### The backgrounds of `D(a, b, c)` on the `ℓ₊` cylinder -/

section DiagTorus

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hSΓ : S ≤ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))

/-- **The background of `D(a, b, c)` with the character `+1` on `b e₊` is invariant under the
translations along `e₁ + e₂`.** -/
theorem diagTorusBackground_zero_linkEquiv_add (ea ec : ℤ)
    (x : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) (k : ℤ) (ν : Fin 3) :
    diagTorusBackground a b c ea 0 ec (linkEquiv (x + ((k • diagPlusNormal : Fin 3 → ℤ) :
      (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ)), ν)) =
      diagTorusBackground a b c ea 0 ec (linkEquiv (x, ν)) := by
  simp only [diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero, mul_one]
  rw [diagCoordSeam_linkEquiv_add _ _ (by simp [diagPlusNormal]),
    axisCoordSeam_linkEquiv_add _ _ (by simp [diagPlusNormal])]

/-- **The background of `D(a, b, c)` odd on `b e₊`** is the one even on `b e₊` times the seam of
`x₀ + x₁ mod 2b`. -/
theorem diagTorusBackground_one_eq_mul (ea ec : ℤ) :
    diagTorusBackground a b c ea 1 ec =
      diagTorusBackground a b c ea 0 ec *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c) := by
  simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  exact mul_right_comm _ _ _

/-- **The height along `ℓ₊` is `x₀ + x₁`.** -/
theorem planeHeight_planeCylinderHom_diagPlus (y : Fin 3 → ℤ) :
    planeHeight hS (planeCylinderHom S y) = y 0 + y 1 := by
  rw [planeHeight_planeCylinderHom, diagPlusNormal_dotProduct_self, diagPlusNormal_dotProduct,
    show (2 : ℤ) / 2 = 1 from rfl, one_mul]

/-- **The links in the window `[0, H]` of an `ℓ₊` slab** start at a height `≥ 0` and end at a
height `≤ H`. -/
theorem planeHeight_of_mem_slabWindowCells_diagPlus
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {H : ℤ} {x : PlaneCylinder S} {ν : Fin 3}
    (hb : linkEquiv (x, ν) ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin
      0 0 H 1) :
    0 ≤ planeHeight hS x ∧ planeHeight hS x + (if ν = 2 then 0 else 1) ≤ H := by
  obtain ⟨h1, h2⟩ := (mem_windowCells hfin).1 hb
  rw [heightMin_diagPlus hS] at h1
  rw [heightMax_diagPlus hS] at h2
  simp only [linkEquiv_apply, Set.powersetCard.val_ofCard, Finset.mem_singleton] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  fin_cases ν <;> simp at h2 ⊢ <;> omega

/-- **The antidiagonal seam read on the `ℓ₊` cylinder from `[y₁]`**, on the link `y → y + e_ν`. -/
theorem readLinkField_antidiagCoordSeam_diagPlus (y₁ y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) (planeCylinderHom S y₁)
        (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c))
        (linkEquiv (planeCylinderHom S y, ν)) =
      if (ν = 0 ∨ ν = 1) ∧ (2 * b : ℤ) ∣ y 0 + y 1 + (y₁ 0 + y₁ 1) + 1 then -1 else 1 := by
  change antidiagCoordSeam 0 1 _ (linkEquiv (planeProj hSΓ (planeCylinderHom S y +
    planeCylinderHom S y₁), ν)) = _
  rw [← map_add, planeProj_planeCylinderHom, antidiagCoordSeam_linkEquiv, antidiagCoord_mk]
  have e : ((((y + y₁) 0 + (y + y₁) 1 - 0 : ℤ)) : ZMod (2 * b)) = -1 ↔
      (2 * b : ℤ) ∣ y 0 + y 1 + (y₁ 0 + y₁ 1) + 1 := by
    rw [eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [Pi.add_apply, sub_zero]
    constructor <;> intro h <;> convert h using 1 <;> ring
  simp only [e]

/-- **The antidiagonal seam is trivial on the window of an `ℓ₊` slab below the last one**: on the
straight chain of `K` slabs of height `2j` from a point of height `1` (`b = K j`), the links of the
window of the slab `l`, `l + 1 < K`, read from its base point (of height `2jl + 1`), run between
the heights `2jl + 1` and `2j(l + 1) + 1` of `x₀ + x₁`, below the seam at `2b - 1 → 2b`. -/
theorem readLinkField_antidiagCoordSeam_diagPlus_low {j : ℤ} (hj : 1 ≤ j) {K l : ℤ} (hl : 0 ≤ l)
    (hlK : l + 1 < K) (hb : (b : ℤ) = K * j) {x : PlaneCylinder S}
    (hx : planeHeight hS x = 2 * j * l + 1) {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 (2 * j) 1) :
    readLinkField (planeProj hSΓ) x (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ =
      1 := by
  obtain ⟨⟨x', ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x' := QuotientAddGroup.mk_surjective x'
  obtain ⟨y₁, rfl⟩ : ∃ y₁, planeCylinderHom S y₁ = x := QuotientAddGroup.mk_surjective x
  have hw := planeHeight_of_mem_slabWindowCells_diagPlus hS hℓ
  rw [planeHeight_planeCylinderHom_diagPlus] at hw hx
  rw [readLinkField_antidiagCoordSeam_diagPlus, ite_eq_right_iff]
  rintro ⟨hν, k, hk⟩
  exfalso
  have hν' : (if ν = 2 then (0 : ℤ) else 1) = 1 := by rcases hν with rfl | rfl <;> rfl
  rw [hν'] at hw
  rw [hx, hb] at hk
  have hKj : 0 ≤ K * j := mul_nonneg (by linarith) (by linarith)
  have hjl : 0 ≤ j * l := mul_nonneg (by linarith) hl
  rcases le_or_gt k 0 with hk0 | hk0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hKj hk0]
  · nlinarith [mul_nonneg hKj (by linarith : (0 : ℤ) ≤ k - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ K - l - 2) (by linarith : (0 : ℤ) ≤ j)]

/-- **The antidiagonal seam on the window of the last `ℓ₊` slab is the jump of the seam gauge
from the height `2j - 1` on**: on the straight chain of `K` slabs of height `2j` from a point of
height `1` (`b = K j`), read from the base point of the last slab (of height `2j(K - 1) + 1`), the
seam `2b - 1 → 2b` of `x₀ + x₁` sits at the relative heights `2j - 2 → 2j - 1`. -/
theorem readLinkField_antidiagCoordSeam_diagPlus_high {j : ℤ} (hj : 1 ≤ j) {K : ℤ} (hK : 1 ≤ K)
    (hb : (b : ℤ) = K * j) {x : PlaneCylinder S} (hx : planeHeight hS x = 2 * j * (K - 1) + 1)
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 (2 * j) 1) :
    readLinkField (planeProj hSΓ) x (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ =
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * j - 1)) ℓ := by
  obtain ⟨⟨x', ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x' := QuotientAddGroup.mk_surjective x'
  obtain ⟨y₁, rfl⟩ : ∃ y₁, planeCylinderHom S y₁ = x := QuotientAddGroup.mk_surjective x
  have hw := planeHeight_of_mem_slabWindowCells_diagPlus hS hℓ
  rw [planeHeight_planeCylinderHom_diagPlus] at hw hx
  have hKj : 1 ≤ K * j := by nlinarith
  have key : ∀ h : ℤ, 0 ≤ h → h < 2 * j →
      ((if 2 * (K * j) ∣ h + (2 * j * (K - 1) + 1) + 1 then (-1 : Circle) else 1) =
        (if 2 * j - 1 ≤ h then (-1 : Circle) else 1)⁻¹ *
          if 2 * j - 1 ≤ h + 1 then -1 else 1) := by
    intro h h0 h1
    by_cases hh : h = 2 * j - 2
    · rw [ite_eq_left ⟨1, by rw [hh]; ring⟩, ite_eq_right (by omega), ite_eq_left (by omega),
        inv_one, one_mul]
    · have hnd : ¬2 * (K * j) ∣ h + (2 * j * (K - 1) + 1) + 1 := by
        rintro ⟨q, hq⟩
        rcases le_or_gt q 0 with hq0 | hq0
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ K * j) hq0,
            mul_nonneg (by linarith : (0 : ℤ) ≤ j) (by linarith : (0 : ℤ) ≤ K - 1)]
        rcases le_or_gt q 1 with hq1 | hq1
        · have : q = 1 := by omega
          subst this
          exact hh (by linarith)
        · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ K * j) (by linarith : (0 : ℤ) ≤ q - 2)]
      rw [ite_eq_right hnd]
      by_cases hh' : h = 2 * j - 1
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), inv_neg, inv_one, neg_mul, one_mul,
          neg_neg]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), inv_one, one_mul]
  rw [readLinkField_antidiagCoordSeam_diagPlus, gaugeLinkField_linkEquiv, hx, hb]
  simp only [planeSeamGauge]
  rw [map_add (planeHeight hS), planeHeight_single_diagPlus, planeHeight_planeCylinderHom_diagPlus]
  by_cases hν : ν = 2
  · subst hν
    rw [ite_eq_left rfl, add_zero, inv_mul_cancel]
    simp
  · have hν' : ν = 0 ∨ ν = 1 := by fin_cases ν <;> simp_all
    rw [ite_eq_right hν] at hw ⊢
    simp only [hν', true_and]
    exact key _ hw.1 (by omega)

end DiagTorus

/-! ### `|Z_{D'(a, b, c)}| ≤ Z_{D(a, b, c)}` -/

section Holder

variable {a b c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
    (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2))]
  {j : ℤ} (hj : 2 ≤ j) (hb : (b : ℤ) = 2 * j)

include hSec hj hb in
/-- **The fold Hölder inequality across `ℓ₊` for `D'(a, b, c) → D(a, b, c)`**, `b = 2j`, `j ≥ 2`,
the insertion `1`: `|Z_{D'}[1]| ≤ |Z_D[1]|`, `D'` with the character `+1` and `D` with `-1` on
`b e₊`, any characters on `a e₋` and `c e₃`. Both partition functions are traces along the chain
`[e₁] + (0, j m, 2j m)` (`integral_photonFermionWeight_diagPlus_eq_tsum_inner`) with the same first
slab operator `𝔖₀` (`diagPlusOp_zero_eq`); on `D` the seam of `x₀ + x₁ mod 2b` is the seam gauge of
the second slab and its slab operator is `𝔖₀⋆` (`transferOp_dualKernel_diagPlusChain_one`), on
`D'` it is `U 𝔖₀⋆`, `U` unitary (the closing parity,
`exists_transferOp_dualKernel_diagPlusChain_one`), so `|Z_{D'}| ≤ ‖U‖ tr (𝔖₀⋆ 𝔖₀) ≤ Z_D`
(`ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le`). -/
theorem enorm_integral_photonFermionWeight_diagTorus_diagPlus_le (ea ec : ℤ) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      diagOfs)).prod (Measure.count : Measure (Σ c : Unit, Finset (chainMode (planeHeight hS)
        diagPlusNormal (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)))))) :
    ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
          (diagTorusBackground a b c ea 0 ec) u : ℝ) : ℂ)‖ₑ ≤
      ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
          (diagTorusBackground a b c ea 1 ec) u : ℝ) : ℂ)‖ₑ := by
  classical
  -- the auxiliary orders and finite types of the chamber chain
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (k : ℤ) : Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) k) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin k
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin o H
    Fintype.ofFinite _
  have hSΓ := le_of_isSection hSec
  set x₀ : PlaneCylinder S := planeCylinderHom S (Pi.single 0 1) with hx₀
  have hj1 : 1 ≤ j := by omega
  have hx₀1 : planeHeight hS x₀ = 1 := by rw [hx₀, planeHeight_planeCylinderHom_diagPlus]; simp
  have hH : ∀ l, chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) l + 0 = 2 * j :=
    fun l ↦ by rw [chainHeight_diagPlusChain hS, add_zero]
  -- the transverse background `τ'` read from `[e₁]`, and its symmetries
  set τ' := readLinkField (planeProj hSΓ) x₀ (diagTorusBackground a b c ea 0 ec) with hτ'def
  have hsplit : τ' = readLinkField (planeProj hSΓ) x₀
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) ^ ea *
        readLinkField (planeProj hSΓ) x₀
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) ^ ec := by
    funext ℓ
    simp only [hτ'def, readLinkField, diagTorusBackground, Pi.mul_apply, Pi.pow_apply, zpow_zero,
      mul_one]
  have hτ' : reflectLinkField (planeSlabRefl diagPlusNormal_dvd_two hS j) τ' = τ' := by
    rw [hsplit, reflectLinkField_mul, reflectLinkField_zpow, reflectLinkField_zpow,
      reflectLinkField_planeSlabRefl_diagCoordSeam, reflectLinkField_planeSlabRefl_axisCoordSeam]
  have htr : readLinkField (planeProj hSΓ) (x₀ + j • planeCylinderHom S diagPlusNormal)
      (diagTorusBackground a b c ea 0 ec) = τ' := by
    rw [← map_zsmul]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ diagTorusBackground_zero_linkEquiv_add ea ec x j ν) x₀
  -- the reads of `D` on the windows of the two slabs
  have huD : ∀ ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 0 + 0) 1,
      readLinkField (planeProj hSΓ) (diagPlusChain x₀ j 0)
        (diagTorusBackground a b c ea 1 ec) ℓ = τ' ℓ := fun ℓ hℓ ↦ by
    rw [hH] at hℓ
    rw [diagTorusBackground_one_eq_mul]
    change τ' ℓ * readLinkField (planeProj hSΓ) x₀
      (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ = τ' ℓ
    rw [readLinkField_antidiagCoordSeam_diagPlus_low hS hSΓ hj1 (K := 2) (l := 0) le_rfl
      (by norm_num) hb (by rw [hx₀1]; ring) hℓ, mul_one]
  have huD' : ∀ ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 1 + 0) 1,
      readLinkField (planeProj hSΓ) (diagPlusChain x₀ j 1)
        (diagTorusBackground a b c ea 1 ec) ℓ =
      (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS
        (chainHeight (h := planeHeight hS) (diagPlusChain x₀ j) 1 + 0 - 1))) ℓ := fun ℓ hℓ ↦ by
    rw [hH] at hℓ ⊢
    rw [diagTorusBackground_one_eq_mul]
    change readLinkField (planeProj hSΓ) (x₀ + j • planeCylinderHom S diagPlusNormal)
        (diagTorusBackground a b c ea 0 ec) ℓ *
      readLinkField (planeProj hSΓ) (x₀ + j • planeCylinderHom S diagPlusNormal)
        (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) ℓ = _
    rw [htr, readLinkField_antidiagCoordSeam_diagPlus_high hS hSΓ hj1 (K := 2) (by norm_num) hb
      (by rw [map_add, hx₀1, planeHeight_zsmul_diagPlusNormal hS]; ring) hℓ]
    rfl
  -- the two traces
  have hcl := closing_diagTorus_diagPlus (a : ℤ) (b : ℤ) (c : ℤ)
  have hgd : planeCylinderHom S ![(b : ℤ), b, 0] = (2 * j) • planeCylinderHom S diagPlusNormal := by
    rw [← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagPlusNormal, hb]
  have hΓS : ∀ v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ), diagPlusNormal ⬝ᵥ v = 0 → v ∈ S :=
    fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩
  have hZ' := integral_photonFermionWeight_diagPlus_eq_tsum_inner hS hSΓ hfin r w ρ M x₀ hj
    (diagTorusBackground a b c ea 0 ec) hΓS hr hw hρ hcl.1 hcl.2 hgd B
  have hZ := integral_photonFermionWeight_diagPlus_eq_tsum_inner hS hSΓ hfin r w ρ M x₀ hj
    (diagTorusBackground a b c ea 1 ec) hΓS hr hw hρ hcl.1 hcl.2 hgd B
  -- the reflection rules
  have hY0 : ∀ D : ChainSlabVar (planeCylinderHom S) diagOfs hfin 0 (diagPlusChain x₀ j)
      diagClass 0, |(fun _ _ ↦ (1 : ℝ)) 0 D| *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (diagPlusChain x₀ j 1 - diagPlusChain x₀ j 0) 0 D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagPlusChain x₀ j 1 - diagPlusChain x₀ j 0) 0 D := fun D ↦ by
    simp only [abs_one, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hD1 : diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 1 ec) 1 =
      ContinuousLinearMap.adjoint
        (diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 1 ec) 0) := by
    have h := transferOp_dualKernel_diagPlusChain_one hS hfin (planeProj hSΓ) r w ρ M _ hr hj
      (diagPlusChain_one_sub x₀ j) (diagPlusChain_two_sub x₀ j) (diagPlusChain_gap x₀ hj)
      (diagPlusChain_oH x₀ j) (diagPlusChain_Ho x₀ j) τ' hτ' huD huD'
      (fun _ ↦ measurable_const) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one hY0
    simpa only [Complex.ofReal_one, map_one] using h
  obtain ⟨U, hU, hD'1⟩ := exists_transferOp_dualKernel_diagPlusChain_one hS hfin (planeProj hSΓ)
    r w ρ M (diagTorusBackground a b c ea 0 ec) hr hj (diagPlusChain_one_sub x₀ j)
    (diagPlusChain_two_sub x₀ j) (diagPlusChain_gap x₀ hj) (diagPlusChain_oH x₀ j)
    (diagPlusChain_Ho x₀ j) τ' hτ' (fun _ _ ↦ rfl) (fun ℓ _ ↦ congrFun htr ℓ)
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 4)
    zero_le_one hY0
  simp only [Complex.ofReal_one, map_one] at hD'1
  have h0 : diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 0 ec) 0 =
      diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 1 ec) 0 :=
    diagPlusOp_zero_eq hS hSΓ hfin r w ρ M x₀ hj _ _ fun ℓ hℓ ↦ (huD ℓ hℓ).symm
  -- the cycle of two slabs closed by `U`
  have hHS := tsum_enorm_diagPlusOp_apply_sq_ne_top hS hSΓ hfin r w ρ M x₀ hj
    (diagTorusBackground a b c ea 1 ec) hr 0 B
  refine (congrArg (‖·‖ₑ) hZ').trans_le (le_of_le_of_eq ?_ (congrArg (‖·‖ₑ) hZ).symm)
  exact ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le B
    (T := diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 0 ec))
    (T' := diagPlusOp hS hSΓ hfin r w ρ M x₀ hj (diagTorusBackground a b c ea 1 ec))
    (ContinuousLinearMap.norm_le_one_of_mem_unitary hU)
    (hD'1.trans (congrArg (fun T ↦ U * ContinuousLinearMap.adjoint T) h0)) h0 hD1 hHS

end Holder

/-! ### The second inequality of [LP1] `eq:slab-partition-chain` -/

section Chain

/-- **`Z_{D'(a, b, c)}[1] ≤ Z_{D(a, b, c)}[1]` for even `b ≥ 4`** (the second inequality of [LP1]
`eq:slab-partition-chain` at `a = n/2`, `b = c = n`, `ea = ec = 1`, every even `n ≥ 8`; the
operation `D' → D` along `ℓ₊` of `eq:slab-three-untwistings`): `D'` has the character `+1` and `D`
the character `-1` on `b e₊`, both `(-1)^{ea}` on `a e₋` and `(-1)^{ec}` on `c e₃`. The fold
Hölder inequality (`enorm_integral_photonFermionWeight_diagTorus_diagPlus_le`) on the cylinder of
the cross-section `planeSection (D(a, b, c)) (e₁ + e₂)`, and `Z_D[1] ≥ 0`. -/
theorem integral_photonFermionWeight_diagTorus_diagPlus_le {a b c : ℕ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) (c : ℤ))] (hb : 4 ≤ b) (hbe : Even b)
    (ea ec : ℤ) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) :
    ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
          (diagTorusBackground a b c ea 0 ec) u ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
          (diagTorusBackground a b c ea 1 ec) u := by
  classical
  obtain ⟨k, hk⟩ := hbe
  have hSec : ∀ v, v ∈ planeSection (diagTorus (a : ℤ) (b : ℤ) (c : ℤ)) diagPlusNormal ↔
      v ∈ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagPlusNormal_dvd_two hSec
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagPlusNormal_dvd_two hfin j
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal
      (Fin 2 ⊕ Fin 2) (diagOfs c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom _) hfin r
    diagOfs (Σ c : Unit, Finset (chainMode (planeHeight hS) diagPlusNormal (Fin 2 ⊕ Fin 2)
      (diagOfs c) ×ₗ Fin 2))
  have h := enorm_integral_photonFermionWeight_diagTorus_diagPlus_le hSec hS hfin r w ρ M (j := k)
    (by omega) (by rw [hk]; push_cast; ring) ea ec hr hw hρ B
  have hnn : 0 ≤ ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) (c : ℤ))) pauli w ρ M
        (diagTorusBackground a b c ea 1 ec) u :=
    integral_nonneg fun u ↦ photonFermionWeight_nonneg _ _ _ _ _ _ u
  have key : ∀ x y : ℝ, 0 ≤ y → ‖(x : ℂ)‖ₑ ≤ ‖(y : ℂ)‖ₑ → x ≤ y := fun x y hy hxy ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), abs_of_nonneg hy] at hxy
    exact (le_abs_self x).trans hxy
  exact key _ _ hnn h

end Chain

end AbelianGauge
