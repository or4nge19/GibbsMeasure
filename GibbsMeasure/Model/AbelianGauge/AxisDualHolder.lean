/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisDualTwist
public import GibbsMeasure.Model.AbelianGauge.AxisTwistHolder

/-!
# The fold Hölder inequality at a link plane: `Z_{D(a, 2a, c)} ≤ Z_{C(a, 4a, c)}` for odd `a`

For odd `a = 2t - 1` the straightening `D(a, 2a, c) → C(a, 4a, c)` along `x₁` folds at a link
plane. The chain site → link → site of the cylinder of the common cross-section,
`s = (0, (t - 1) e₁, (2t - 1) e₁ + d)` (`axisLinkChain`), with the site and link classes of
`AxisDualFold`, cuts both tori: `d = 0` for `C(a, 4a, c)` and `d = -a e₂` for `D(a, 2a, c)`.

* **The trace formula along the chain** (`integral_photonFermionWeight_axisLink_eq_tsum_inner`):
  `Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` on the dual mirror spaces, for every torus `𝕋` of the cross-section closed
  by `(2t - 1) e₁ + d` whose background is trivial on the links cut at the link level
  (`integral_photonFermionWeight_eq_tsum_inner_dual`; the crossing coefficients of the site level
  split by `slabCross_level_eq_mul`, those of the link level by `slabCross_link_eq_mul_norm`).
* **The first slabs agree** (`axisLinkOp_zero_eq`): the slab operators of the first slabs of two
  such chains with the same background `τ'` on the window are equal (`dualKernel_congr_read`).
* **The fold Hölder inequality at the link plane**
  (`enorm_integral_photonFermionWeight_diagTorus_axis_le_of_odd`): on `C(a, 4a, c)` the second slab
  operator is `𝔖₀⋆` (`transferOp_dualKernel_axisLink_one`), on `D(a, 2a, c)` it is `U 𝔖₀⋆`,
  `U` unitary (`exists_transferOp_dualKernel_axisLink_shear`), so
  `|Z_D[1]| = |tr (U 𝔖₀⋆ 𝔖₀)| ≤ tr (𝔖₀⋆ 𝔖₀) = Z_C[1]`
  (`ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le`). The backgrounds are read on the
  windows by `readLinkField_axisFold_of_lt`, `readLinkField_axisFold_last` (`C`) and
  `readLinkField_diagTorusAxis_of_lt`, `exists_readLinkField_diagTorusAxis_last` (`D`, after the
  axis gauge).
* **The third inequality of [LP1] `eq:slab-partition-chain`**
  (`integral_photonFermionWeight_diagTorus_axis_le`): `Z_{D(a, 2a, c)}[1] ≤ Z_{C(a, 4a, c)}[1]`
  for every `a ≥ 4`, at site walls for even `a`
  (`integral_photonFermionWeight_diagTorus_axis_le_of_eq_mul`) and through the link plane for odd
  `a` (`integral_photonFermionWeight_diagTorus_axis_le_of_odd`). With insertions, odd `a` (the
  link-plane case of `eq:slab-chessboard-coordinate`) is not stated here.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `prop:slab-fold-holder`, `eq:slab-partition-chain`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The chain site → link → site along `e₁` -/

section Chain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)

/-- **The chain site → link → site along `e₁`** on the cylinder: the site plane at `0`, the link
plane at `(t - 1) e₁` and the closing site plane at `(2t - 1) e₁ + d`. -/
abbrev axisLinkChain (t : ℤ) (d : PlaneCylinder S) : Fin (0 + 2 + 1) → PlaneCylinder S :=
  ![0, axisStep (t - 1), axisStep (2 * t - 1) + d]

theorem axisStep_sub_axisStep (t t' : ℤ) :
    axisStep (S := S) t - axisStep t' = axisStep (t - t') := by
  rw [axisStep, axisStep, axisStep, ← map_sub, ← sub_smul]

theorem axisLinkChain_one_sub (t : ℤ) (d : PlaneCylinder S) :
    axisLinkChain t d 1 - axisLinkChain t d 0 = axisStep (t - 1) :=
  sub_zero _

theorem axisLinkChain_two_sub (t : ℤ) (d : PlaneCylinder S) :
    axisLinkChain t d 2 - axisLinkChain t d 1 = axisStep t + d := by
  change axisStep (2 * t - 1) + d - axisStep (t - 1) = _
  rw [add_sub_right_comm, axisStep_sub_axisStep]
  congr 2
  ring

theorem axisLinkChain_last_sub (t : ℤ) (d : PlaneCylinder S) :
    axisLinkChain t d (Fin.last (0 + 2)) - axisLinkChain t d 0 = axisStep (2 * t - 1) + d :=
  sub_zero _

variable {hS}

/-- **The levels of the chain site → link → site are more than `2` apart** (`t ≥ 2`). -/
theorem axisLinkChain_gap {t : ℤ} (ht : 2 ≤ t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0) :
    ∀ j : Fin (0 + 2), planeHeight hS (axisLinkChain t d j.castSucc) +
      twoClassOfs 1 (twoClass j.castSucc) + 2 <
        planeHeight hS (axisLinkChain t d j.succ) + twoClassOfs 1 (twoClass j.succ) := by
  intro j
  fin_cases j
  · change planeHeight hS 0 + 0 + 2 < planeHeight hS (axisStep (t - 1)) + 1
    rw [map_zero, planeHeight_axisStep]
    omega
  · change planeHeight hS (axisStep (t - 1)) + 1 + 2 < planeHeight hS (axisStep (2 * t - 1) + d) + 0
    rw [map_add, hd, planeHeight_axisStep, planeHeight_axisStep]
    omega

theorem axisLinkChain_oH {t : ℤ} {d : PlaneCylinder S} (hd : planeHeight hS d = 0) :
    twoClassOfs 1 (twoClass 0) + (chainHeight (h := planeHeight hS) (axisLinkChain t d) 1 +
      twoClassOfs 1 (twoClass 2)) = 2 * t := by
  change 0 + (planeHeight hS (axisLinkChain t d 2 - axisLinkChain t d 1) + 0) = 2 * t
  rw [axisLinkChain_two_sub, map_add, hd, planeHeight_axisStep]
  ring

theorem axisLinkChain_Ho (t : ℤ) (d : PlaneCylinder S) :
    chainHeight (h := planeHeight hS) (axisLinkChain t d) 0 + twoClassOfs 1 (twoClass 1) +
      twoClassOfs 1 (twoClass 1) = 2 * t := by
  change planeHeight hS (axisLinkChain t d 1 - axisLinkChain t d 0) + 1 + 1 = 2 * t
  rw [axisLinkChain_one_sub, planeHeight_axisStep]
  ring

theorem chainHeight_axisLinkChain_zero (t : ℤ) (d : PlaneCylinder S) :
    chainHeight (h := planeHeight hS) (axisLinkChain t d) 0 = 2 * (t - 1) := by
  change planeHeight hS (axisLinkChain t d 1 - axisLinkChain t d 0) = _
  rw [axisLinkChain_one_sub, planeHeight_axisStep]

theorem chainHeight_axisLinkChain_one {t : ℤ} {d : PlaneCylinder S}
    (hd : planeHeight hS d = 0) :
    chainHeight (h := planeHeight hS) (axisLinkChain t d) 1 = 2 * t := by
  change planeHeight hS (axisLinkChain t d 2 - axisLinkChain t d 1) = _
  rw [axisLinkChain_two_sub, map_add, hd, planeHeight_axisStep, add_zero]

end Chain

/-! ### The transverse seams on the links cut by the link level -/

section Seams

variable {Λ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΛ : S ≤ Λ)
  {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}

include hS in
/-- **The transverse seams `σ₂ σ₃` are trivial on the links cut by the link level `1`**, which
run along `e₁` (`site_of_mem_cutCells_one`). -/
theorem readLinkField_axisCoordSeam_mul_of_mem_cutCells {m₂ m₃ : ℕ}
    (h₂ : ∀ γ ∈ Λ, (m₂ : ℤ) ∣ γ 1) (h₃ : ∀ γ ∈ Λ, (m₃ : ℤ) ∣ γ 2)
    {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1) :
    readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃) b = 1 := by
  have h0 := (site_of_mem_cutCells_one hS hb).2
  have hcard : (b.dirs : Finset (Fin 3)).card = 1 := b.dirs.2
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
  rw [hx, Finset.mem_singleton] at h0
  have hμ : ∀ μ : Fin 3, μ ≠ 0 → μ ∉ (b.dirs : Finset (Fin 3)) := fun μ hμ hm ↦ by
    rw [hx, Finset.mem_singleton, ← h0] at hm
    exact hμ hm
  change readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 h₂) b *
    readLinkField (planeProj hSΛ) 0 (axisCoordSeam 2 h₃) b = 1
  rw [readLinkField_axisCoordSeam_of_not_mem hSΛ h₂ (hμ 1 (by decide)),
    readLinkField_axisCoordSeam_of_not_mem hSΛ h₃ (hμ 2 (by decide)), mul_one]

end Seams

/-! ### The crossing coefficients of the levels of the chain split symmetrically -/

section Cross

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)]
  {T : Type*} [AddCommGroup T] (π : PlaneCylinder S →+ T) (w : Fin 4 → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin 3) 1 → Circle)

/-- **The crossing coefficients of the levels of the chain site → link → site split as
`√|c| (-j_σ √|c|)`** (the hypothesis `hαβ` of `integral_photonFermionWeight_eq_tsum_inner_dual`,
`wᵢ ≥ 0`, `|ρ| ≤ 1`): at the site level in every link field (`slabCross_level_eq_mul`), at the
link level when the background is trivial on the links it cuts (`slabCross_congr_cut`,
`slabCross_link_eq_mul_norm`). -/
theorem slabCross_axisLinkChain (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {t : ℤ}
    {d : PlaneCylinder S}
    (hcut : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField π 0 τ (cellTranslate (axisStep (t - 1)) b) = 1) (l : Fin (0 + 2)) :
    slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
        (readLinkField π (axisLinkChain t d l.castSucc) τ)
        (axisLinkChain t d l.succ - axisLinkChain t d l.castSucc)
        (o' := twoClassOfs 1 (twoClass (finRotate (0 + 2) l).castSucc)) =
      axisLinkRoot hS w ρ M (twoClass (finRotate (0 + 2) l).castSucc) *
        axisLinkSign hS w ρ M (twoClass (finRotate (0 + 2) l).castSucc) := by
  fin_cases l
  · change slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
        (readLinkField π 0 τ) (axisStep (t - 1) - 0) (o' := 1) =
      axisLinkRoot hS w ρ M 1 * axisLinkSign hS w ρ M 1
    have hodd : ∀ x, planeHeight hS x ≠ 1 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
      omega
    rw [sub_zero, slabCross_congr_cut (planeCylinderHom S) frameGamma w ρ M axisNormal_dvd_two
      (planeHeight_planeCylinderHom hS) hfin (u' := fun _ ↦ 1) _ hcut,
      slabCross_link_eq axisNormal_dvd_two (planeHeight_planeCylinderHom hS) hodd
        spinMatrix_pauliFrame_axisNormal w ρ M _ 0]
    funext q
    have key := slabCross_link_eq_mul_norm axisNormal_dvd_two (planeHeight_planeCylinderHom hS)
      hodd spinMatrix_pauliFrame_axisNormal w ρ M (hw _) hρ pauli_two_diag_eq_one_or
      (0 : PlaneCylinder S) q
    have hs := Real.mul_self_sqrt (norm_nonneg (slabCross (planeHeight hS) axisNormal
      (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q))
    change _ = (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
        (fun _ ↦ 1) 0 q‖ : ℂ) * (-frameSign (ofLex (ofLex q).1).2.1.2 *
        (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
          (fun _ ↦ 1) 0 q‖ : ℂ))
    refine key.trans ?_
    conv_lhs => rw [← hs]
    push_cast
    ring
  · exact slabCross_level_eq_mul axisNormal_dvd_two (planeHeight_planeCylinderHom hS)
      QuotientAddGroup.mk_surjective (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
      (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS) spinMatrix_pauliFrame_axisNormal
      w ρ M hw hρ
      pauli_two_diag_eq_one_or _ _

end Cross

/-! ### The trace formula along the chain site → link → site -/

section Trace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 2 ≤ t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    (twoClassOfs 1 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2))]

/-- **The slab operators of the chain site → link → site** on the dual mirror spaces, the
insertion `1` and the split `θ = 1/4` of the collar Gaussians: `l = 0` from the site level to the
link level, `l = 1` back to the closing site level. -/
noncomputable abbrev axisLinkOp (l : Fin (0 + 2)) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1))).prod
      (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1))).prod
        (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (boxReal r 0) Measure.count (twoClassOfs 1 (twoClass l.castSucc))
      (chainHeight (h := planeHeight hS) (axisLinkChain t d) l +
        twoClassOfs 1 (twoClass l.succ)))
    (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)))
    (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
      (twoClass l.castSucc) (twoClass (finRotate (0 + 2) l).castSucc)
      (dualKernel (planeHeight hS) axisNormal (planeCylinderHom S) (planeProj hSΓ) hfin r
        (twoClassOfs 1) frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M)
        (q := twoClass) rfl (axisLinkChain_gap ht hd) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) l))

include ht hd in
/-- **The trace formula along the chain site → link → site** ([LP1] `eq:slab-trace` on the dual
mirror spaces of a site plane and a link plane): for a torus `𝕋 = ℤ³ / Γ` of cross-section `S`
along `e₁` closed by a period `g` of minimal height, `[g] = (2t - 1) e₁ + d` on the cylinder (`d` of
height `0`), whose background `τ` is trivial on the links cut at the link level,
`Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` in every countable Hilbert basis of the dual mirror space. -/
theorem integral_photonFermionWeight_axisLink_eq_tsum_inner (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {g : Fin 3 → ℤ} (hg : g ∈ Γ)
    (hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ g ∣ axisNormal ⬝ᵥ γ)
    (hgd : planeCylinderHom S g = axisStep (2 * t - 1) + d)
    (hcut : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) 0 τ (cellTranslate (axisStep (t - 1)) b) = 1)
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs 1))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (0 + 2) ↦
        axisLinkOp hS hSΓ hfin r w ρ M ht hd τ l.rev).prod (b i)⟫_ℂ := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hlast : axisLinkChain (S := S) t d (Fin.last (0 + 2)) - axisLinkChain t d 0 =
      planeCylinderHom S g := by
    rw [axisLinkChain_last_sub, hgd]
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisLinkChain (S := S) t d
      (Fin.last (0 + 2)) - axisLinkChain t d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisLinkChain (S := S) t d (Fin.last (0 + 2)) -
      axisLinkChain t d 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hY : ∀ (l : Fin (0 + 2)) (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0
      (axisLinkChain t d) twoClass l), |(1 : ℝ)| * slabWeight
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        (axisLinkChain t d l.succ - axisLinkChain t d l.castSucc)
        (twoClassOfs 1 (twoClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (axisLinkChain t d l.succ - axisLinkChain t d l.castSucc)
        (twoClassOfs 1 (twoClass (finRotate (0 + 2) l).castSucc)) D := fun l D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have key := integral_photonFermionWeight_eq_tsum_inner_dual (planeCylinderHom S)
    (planeProj hSΓ) hfin r (L := 0) (s := axisLinkChain t d) (twoClassOfs 1) (q := twoClass)
    pauliFrame w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two)
    (surjective_planeProj _) hker hπ rfl (axisLinkChain_gap ht hd)
    (slabCross_axisLinkChain hS hfin (planeProj hSΓ) w ρ M τ hw hρ hcut) isHermitian_pauliFrame
    (fun _ ↦ 1 / 4) (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one hY (G := fun _ ↦ 1)
    (fun _ ↦ Finset.prod_const_one.symm) b
  simp only [Complex.ofReal_one, map_one] at key
  refine Eq.trans ?_ key
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact (photonFermionWeight_pauliFrame _ _ _ _ _ c).symm.trans (mul_one _).symm

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] in
/-- **The slab operators of the chain site → link → site are Hilbert–Schmidt.** -/
theorem tsum_enorm_axisLinkOp_apply_sq_ne_top (hr : 0 < r) (l : Fin (0 + 2)) {ι' : Type*}
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs 1))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))))) :
    ∑' i, ‖axisLinkOp hS hSΓ hfin r w ρ M ht hd τ l (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have hY : ∀ D : ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0 (axisLinkChain t d)
      twoClass l, |(1 : ℝ)| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
        (fun _ ↦ 1 / 4) (axisLinkChain t d l.succ - axisLinkChain t d l.castSucc)
        (twoClassOfs 1 (twoClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (axisLinkChain t d l.succ - axisLinkChain t d l.castSucc)
        (twoClassOfs 1 (twoClass (finRotate (0 + 2) l).castSucc)) D := fun D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hg := measurable_sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
    (twoClass l.castSucc) (twoClass (finRotate (0 + 2) l).castSucc)
    (measurable_dualKernel_apply (planeCylinderHom S) (planeProj hSΓ) hfin r (twoClassOfs 1)
      frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) rfl
      (axisLinkChain_gap ht hd) (fun _ ↦ 1 / 4) (G := fun _ _ ↦ 1) (fun _ _ ↦ measurable_const) l)
  have h2 := (lintegral_transferAbsKernel_sigmaKernel_sq
    (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)) _ _ _ _).trans_ne
      (lintegral_dualKernel_sq_ne_top (m := axisNormal) (planeCylinderHom S) (planeProj hSΓ) hfin r
        (twoClassOfs 1) frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) hr rfl
        (axisLinkChain_gap ht hd) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) (by norm_num : (0 : ℝ) < 1 / 4)
        zero_le_one l
        (fun D S ↦ norm_repr_one_mul_le (slabWeight_nonneg (r := r) _ D) (hY D) S))
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2)
    (memLp_transferKernel hg h2) b

end Trace

/-! ### The first slabs of two chains site → link → site -/

section Compare

variable {Γ Λ S : AddSubgroup (Fin 3 → ℤ)} [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ) (hSΛ : S ≤ Λ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 2 ≤ t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    (twoClassOfs 1 c) ×ₗ Fin 2))]

/-- **The first slab operators of two chains site → link → site agree** when their backgrounds
read the same on the window `[0, 2t - 1]` of the first slab: the first slab sees neither the
closing `d` nor the torus beyond its window (`dualKernel_congr_read`). -/
theorem axisLinkOp_zero_eq (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle)
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (axisLinkChain t d) 0 + 1) 1,
        readLinkField (planeProj hSΓ) 0 τ b = readLinkField (planeProj hSΛ) 0 τS b) :
    axisLinkOp hS hSΓ hfin r w ρ M ht hd τ 0 =
      axisLinkOp hS hSΛ hfin r w ρ M ht (map_zero (planeHeight hS)) τS 0 := by
  have h := dualKernel_congr_read (planeCylinderHom S) (planeProj hSΓ) hfin r (twoClassOfs 1)
    frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (planeProj hSΛ) τS
    axisNormal_dvd_two rfl (axisLinkChain_gap ht hd) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) 0 hu
  exact congrArg (fun K ↦ transferOp _ _ (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S)
    hfin (twoClassOfs 1)) _ _ K)) h

end Compare

/-! ### `Z_{D(a, 2a, c)} ≤ Z_{C(a, 4a, c)}` at odd `a` -/

section Coordinate

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    (twoClassOfs 1 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2))]
  {t : ℤ} (ht : 2 ≤ t) (ha : (a : ℤ) = 2 * t - 1)

include hSec ht ha in
/-- **The fold Hölder inequality at the link plane for the straightening `D(a, 2a, c) →
C(a, 4a, c)`**, odd `a = 2t - 1`, `t ≥ 2`, the insertion `1`: `|Z_D[1]| ≤ |Z_C[1]|`. Both
partition functions are traces along the chain site → link → site
(`integral_photonFermionWeight_axisLink_eq_tsum_inner`); on `C(a, 4a, c)` the second slab operator
is the adjoint of the first (`transferOp_dualKernel_axisLink_one`, the seam of `x₁ mod a` the
gauge of the closing parity), on `D(a, 2a, c)` it is `U 𝔖₀⋆`, `U` unitary
(`exists_transferOp_dualKernel_axisLink_shear`), with the same first slab operator `𝔖₀`
(`axisLinkOp_zero_eq`), so `|Z_D| ≤ ‖U‖ tr (𝔖₀⋆ 𝔖₀) ≤ Z_C`
(`ContinuousLinearMap.enorm_tsum_inner_comp_adjoint_comp_apply_le`). -/
theorem enorm_integral_photonFermionWeight_diagTorus_axis_le_of_odd (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs 1))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))))) :
    ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u : ℝ) : ℂ)‖ₑ ≤
      ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u : ℝ) : ℂ)‖ₑ := by
  classical
  -- the auxiliary orders and finite types of the chamber chain
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H
    Fintype.ofFinite _
  have hSΓ := le_of_isSection hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have : NeZero a := ⟨fun h0 ↦ by rw [h0] at ha; omega⟩
  have hD := diagTorus_natCast_two_mul a c
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hd0 : planeHeight hS (0 : PlaneCylinder S) = 0 := map_zero _
  have hv0 : (0 : PlaneCylinder S) = axisStep 0 := by rw [axisStep, zero_smul, map_zero]
  -- the transverse seams `τ'` of `C(a, 4a, c)` on the cylinder
  have hτt := readLinkField_axisCoordSeam_mul_cellTranslate hSΛ (coordTorus_dvd_one a c)
    (coordTorus_dvd_two a c)
  have hτ' := reflectLinkField_axisSlabRefl_of_translate hτt
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c)) t
  -- the gauged background of `D(a, 2a, c)` on the window of the second slab
  obtain ⟨G, hG, hGlow, hlast⟩ := exists_readLinkField_diagTorusAxis_last hS hSΓ hSΛ
    (coordTorus_dvd_one a c) (coordTorus_dvd_two a c) (hfin := hfin) (δ := 0) (o := 1)
    (H := chainHeight (h := planeHeight hS) (axisLinkChain t (planeCylinderHom S
      ![0, -(a : ℤ), 0])) 1 + 0) (v := axisStep (t - 1)) (t := t) (B := t - 1) rfl (by omega)
    (by omega) (by norm_num) (by rw [chainHeight_axisLinkChain_one hd]; omega)
  -- the backgrounds trivial on the links cut by the link level
  have hcutC : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 (coordTorus_dvd_one a c) *
        axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c))
        (cellTranslate (axisStep (t - 1)) b) = 1 := fun b hb ↦ by
    have hw0 : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 2 1 :=
      mem_slabWindowCells_of_mem_heightWindow le_rfl (mem_cutCells.1 hb).1
    change readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 (coordTorus_dvd_one a c) *
        axisCoordSeam 2 (coordTorus_dvd_two a c)) (cellTranslate (axisStep (t - 1)) b) *
      readLinkField (planeProj hSΛ) 0 (axisCoordSeam 0 (coordTorus_dvd_zero a c))
        (cellTranslate (axisStep (t - 1)) b) = 1
    rw [hτt, readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb, one_mul]
    have h1 := readLinkField_axisCoordSeam_of_lt hS hSΛ (coordTorus_dvd_zero a c)
      (rfl : axisStep (S := S) (t - 1) = axisStep (t - 1)) (by omega) (by omega) hw0
    simpa only [readLinkField, cellTranslate_zero] using h1
  have hcutD : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) 0 (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c)) (cellTranslate (axisStep (t - 1)) b) = 1 := fun b hb ↦ by
    have hw0 : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 2 1 :=
      mem_slabWindowCells_of_mem_heightWindow le_rfl (mem_cutCells.1 hb).1
    have h1 := readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (rfl : axisStep (S := S) (t - 1) = axisStep (t - 1)) (by omega)
      (by omega) hw0
    rw [readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb] at h1
    simpa only [readLinkField, cellTranslate_zero] using h1
  -- the two traces
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← hD] at hcl
  have hgC : planeCylinderHom S ![(a : ℤ), 0, 0] = axisStep (2 * t - 1) + 0 := by
    rw [add_zero, axisStep]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hgD : planeCylinderHom S ![(a : ℤ), -a, 0] =
      axisStep (2 * t - 1) + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hZC := integral_photonFermionWeight_axisLink_eq_tsum_inner hS hSΛ hfin r w ρ M ht hd0 _
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) hr hw hρ
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1 (closing_coordTorus_axis (a : ℤ) (c : ℤ)).2 hgC
    hcutC b
  have hZD := integral_photonFermionWeight_axisLink_eq_tsum_inner hS hSΓ hfin r w ρ M ht hd _
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) hr hw hρ
    hcl.1 hcl.2 hgD hcutD b
  -- the reads on the windows of the two slabs
  have hY0 : ∀ (d : PlaneCylinder S) (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0
      (axisLinkChain t d) twoClass 0), |(fun _ _ ↦ (1 : ℝ)) 0 D| *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisLinkChain t d 1 - axisLinkChain t d 0) 1 D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (axisLinkChain t d 1 - axisLinkChain t d 0) 1 D := fun d D ↦ by
    simp only [abs_one, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hC1 : axisLinkOp hS hSΛ hfin r w ρ M ht hd0 (axisCoordSeam 1 (coordTorus_dvd_one a c) *
      axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c)) 1 =
      ContinuousLinearMap.adjoint (axisLinkOp hS hSΛ hfin r w ρ M ht hd0
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) 0) := by
    have h := transferOp_dualKernel_axisLink_one hS hfin r (planeProj hSΛ) w ρ M _ hr ht
      (axisLinkChain_one_sub t 0) ((axisLinkChain_two_sub t 0).trans (add_zero _))
      (axisLinkChain_gap ht hd0) (axisLinkChain_oH hd0) (axisLinkChain_Ho t 0) _ hτ'
      (fun b hb ↦ readLinkField_axisFold_of_lt hS hSΛ _ hτt (coordTorus_dvd_zero a c) hv0
        (by norm_num) (by rw [chainHeight_axisLinkChain_zero]; omega) hb)
      (fun b hb ↦ readLinkField_axisFold_last hS hSΛ _ hτt (coordTorus_dvd_zero a c) rfl
        (by omega) (by omega) (by rw [chainHeight_axisLinkChain_one hd0]; omega) hb)
      (fun _ ↦ measurable_const) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one
      (hY0 0)
    simpa only [Complex.ofReal_one, map_one] using h
  obtain ⟨U, hU, hD1⟩ := exists_transferOp_dualKernel_axisLink_shear hS hfin r hd
    (planeProj hSΓ) w ρ M _ hr ht (axisLinkChain_one_sub t _) (axisLinkChain_two_sub t _)
    (axisLinkChain_gap ht hd) (axisLinkChain_oH hd) (axisLinkChain_Ho t _) _ hτ'
    (fun b hb ↦ readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) hv0 (by norm_num)
      (by rw [chainHeight_axisLinkChain_zero]; omega) hb) hG hGlow hlast
    (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 4)
    zero_le_one (hY0 _)
  simp only [Complex.ofReal_one, map_one] at hD1
  have h0 := axisLinkOp_zero_eq hS hSΓ hSΛ hfin r w ρ M ht hd
    (diagTorusBackground a (2 * a) c 1 1 1 *
      gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (diagTorusAxisGauge a c))
    (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
      axisCoordSeam 0 (coordTorus_dvd_zero a c))
    (fun b hb ↦ (readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) hv0 (by norm_num)
      (by rw [chainHeight_axisLinkChain_zero]; omega) hb).trans
      (readLinkField_axisFold_of_lt hS hSΛ _ hτt (coordTorus_dvd_zero a c) hv0
        (by norm_num) (by rw [chainHeight_axisLinkChain_zero]; omega) hb).symm)
  -- the cycle of two slabs closed by `U`
  have hHS := tsum_enorm_axisLinkOp_apply_sq_ne_top hS hSΛ hfin r w ρ M ht hd0
    (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
      axisCoordSeam 0 (coordTorus_dvd_zero a c)) hr 0 b
  simp only [photonFermionWeight_mul_gaugeLinkField] at hZD
  refine (congrArg (‖·‖ₑ) hZD).trans_le (le_of_le_of_eq ?_ (congrArg (‖·‖ₑ) hZC).symm)
  exact ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le b
    (T := axisLinkOp hS hSΓ hfin r w ρ M ht hd (diagTorusBackground a (2 * a) c 1 1 1 *
      gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        (diagTorusAxisGauge a c)))
    (T' := axisLinkOp hS hSΛ hfin r w ρ M ht hd0 (axisCoordSeam 1 (coordTorus_dvd_one a c) *
      axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c)))
    (ContinuousLinearMap.norm_le_one_of_mem_unitary hU)
    (hD1.trans (congrArg (fun T ↦ U * ContinuousLinearMap.adjoint T) h0)) h0 hC1 hHS

end Coordinate

/-! ### The third inequality of [LP1] `eq:slab-partition-chain` -/

section Chain

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)

include hSec in
/-- **`Z_{D(a, 2a, c)}[1] ≤ Z_{C(a, 4a, c)}[1]` at odd `a = 2t - 1`, `t ≥ 2`**, all characters
`-1`: the fold Hölder inequality at the link plane
(`enorm_integral_photonFermionWeight_diagTorus_axis_le_of_odd`), `Z_C[1] ≥ 0`. -/
theorem integral_photonFermionWeight_diagTorus_axis_le_of_odd {t : ℤ} (ht : 2 ≤ t)
    (ha : (a : ℤ) = 2 * t - 1) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u := by
  classical
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (twoClassOfs 1) (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs 1 c) ×ₗ Fin 2))
  have h := enorm_integral_photonFermionWeight_diagTorus_axis_le_of_odd hSec hS hfin r w ρ M ht ha
    hr hw hρ b
  have hnn : 0 ≤ ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        pauli w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) *
          axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c)) u :=
    integral_nonneg fun u ↦ photonFermionWeight_nonneg _ _ _ _ _ _ u
  have key : ∀ x y : ℝ, 0 ≤ y → ‖(x : ℂ)‖ₑ ≤ ‖(y : ℂ)‖ₑ → x ≤ y := fun x y hy hxy ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), abs_of_nonneg hy] at hxy
    exact (le_abs_self x).trans hxy
  exact key _ _ hnn h

include hSec in
/-- **The third inequality of [LP1] `eq:slab-partition-chain`**: `Z_{D(a, 2a, c)}[1] ≤
Z_{C(a, 4a, c)}[1]` for every `a ≥ 4`, all characters `-1` (at `a = n/2`, `c = n`, every even
`n ≥ 8`): at site walls for even `a = 2t`
(`integral_photonFermionWeight_diagTorus_axis_le_of_eq_mul`), through the link plane for odd
`a = 2t - 1` (`integral_photonFermionWeight_diagTorus_axis_le_of_odd`). -/
theorem integral_photonFermionWeight_diagTorus_axis_le (ha : 4 ≤ a) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' a
  · exact integral_photonFermionWeight_diagTorus_axis_le_of_eq_mul hSec r w ρ M (t := k)
      (by omega) 0 (by rw [hk]; push_cast; ring) hr hw hρ
  · exact integral_photonFermionWeight_diagTorus_axis_le_of_odd hSec r w ρ M (t := k + 1)
      (by omega) (by rw [hk]; push_cast; ring) hr hw hρ

end Chain

end AbelianGauge
