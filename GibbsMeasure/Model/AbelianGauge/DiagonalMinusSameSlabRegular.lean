/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusSameSlab
public import GibbsMeasure.Model.AbelianGauge.DualSlabTwoClass
public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFoldChain
public import GibbsMeasure.Model.AbelianGauge.DiagonalDualHolder

/-!
# SAME-SLAB for the first fold: the regular and the closing slabs of `C(n)` in fold form

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299 ("the boundary spaces and `𝔖[G_j]` depend on the cross-section and the two endpoints,
not on the torus used to close a chain"), at the first fold of `prop:fold-any-side` (L4496–4503):
the one-step chain of `C(n)` along `ℓ₋` from `e₁` (all levels in the class `0` of
`twoClassOfs ε`) has `2K + 1` regular slabs of height `2b` at the base points `e₁ + k m₋` and the
exceptional closing slab. Each has the Schatten norms of the slab operator of the fold of its
replacement torus, the operator of `integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_
schattenNorm`: the slab from the class `0` to the class `1` read at `e₁` in the seam `x₃ mod n`
of `D'(a, n, n)`.

* `readLinkField_axisCoordSeam_two_eq_of_le`, `readLinkField_axisCoordSeam_two_add_diagMinus`: the
  seam `x₃ mod c` reads alike on every torus of period `c` along `e₃` and along `m₋`;
* `readLinkField_diagTorusBackground_diagMinus_window`, `dualSlabOp_diagTorus_diagMinus_window`:
  on the window of a slab at `e₁ + k m₋` below the diagonal seam (`2k + H + 2 ≤ 2a₀`), the
  background of `D'(a₀, n, n)` is the seam `x₃ mod n` of `D'(a, n, n)` read at `e₁`;
* `schattenNorm_dualSlabOp_twoClassOfs_zero_one`: in `twoClassOfs 0` the slabs to the classes `0`
  and `1` have the same Schatten norms (CLASS-SHIFT with the swap and `u = 0`);
* `schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular`: GAUGE-ODD/COV at `D'(a₀, n, n)`, the
  window, the transport `twoClassOfs ε → twoClassOfs 0` (`schattenNorm_dualSlabOp_twoClassOfs_
  zero_zero`) and the swap;
* `schattenNorm_dualSlabOp_cubicTorus_diagMinus_exceptional`, `…_closing`: the exceptional slab
  (S61 `schattenNorm_dualSlabOp_cubicTorus_classShift`) and the window; the closing parity
  (`schattenNorm_dualSlabOp_fockParity`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2; archived `QED3/OLD/` §10 (`prop:unequal-slabs`, `prop:fold-any-side`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

section Read

variable {S : AddSubgroup (Fin 3 → ℤ)}

/-- **The seam `x₃ mod c` reads alike on every torus of period `c` along `e₃`**: for a cylinder
`S` contained in two lattices `Γ₁`, `Γ₂` with `c ∣ γ₂` on both, the two seams read on the
cylinder from any base point are the same link field. -/
theorem readLinkField_axisCoordSeam_two_eq_of_le {Γ₁ Γ₂ : AddSubgroup (Fin 3 → ℤ)} {c : ℕ}
    (h₁ : S ≤ Γ₁) (h₂ : S ≤ Γ₂) (hΓ₁ : ∀ γ ∈ Γ₁, (c : ℤ) ∣ γ 2) (hΓ₂ : ∀ γ ∈ Γ₂, (c : ℤ) ∣ γ 2)
    (x₀ : PlaneCylinder S) :
    readLinkField (planeProj h₁) x₀ (axisCoordSeam 2 hΓ₁) =
      readLinkField (planeProj h₂) x₀ (axisCoordSeam 2 hΓ₂) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨z, hz⟩ : ∃ z, planeCylinderHom S z = x + x₀ := QuotientAddGroup.mk_surjective _
  rw [readLinkField_linkEquiv, readLinkField_linkEquiv, ← hz, planeProj_planeCylinderHom,
    planeProj_planeCylinderHom]
  simp only [axisCoordSeam_linkEquiv, axisCoord_mk]

/-- **The seam `x₃ mod c` is invariant along `m₋ = e₀ - e₁`** (`axisCoordSeam_linkEquiv_add`):
read from `x₀ + k m₋` and from `x₀` it is the same link field. -/
theorem readLinkField_axisCoordSeam_two_add_diagMinus {Γ : AddSubgroup (Fin 3 → ℤ)} {c : ℕ}
    (h₁ : S ≤ Γ) (hΓ : ∀ γ ∈ Γ, (c : ℤ) ∣ γ 2) (x₀ : PlaneCylinder S) (k : ℤ) :
    readLinkField (planeProj h₁) (x₀ + k • planeCylinderHom S diagMinusNormal)
        (axisCoordSeam 2 hΓ) =
      readLinkField (planeProj h₁) x₀ (axisCoordSeam 2 hΓ) := by
  rw [← map_zsmul]
  refine readLinkField_add_planeCylinderHom h₁ (fun x ν ↦ ?_) x₀
  have h2 : (k • diagMinusNormal : Fin 3 → ℤ) 2 = 0 := by simp [diagMinusNormal]
  exact axisCoordSeam_linkEquiv_add hΓ x h2 ν

variable (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

include hS in
/-- **On the window of a slab below the diagonal seam, the background of `D'(a₀, n, n)` is the
seam `x₃ mod n`** ([LP1] L4297–4299 at the first fold): for a slab at the base point
`e₁ + k m₋`, `k ≥ 0`, with lower level `o ≥ 0` and upper level `H`, `2k + H + 2 ≤ 2a₀`, the
background of `D'(a₀, n, n)` read at `e₁ + k m₋` agrees on the window with the seam `x₃ mod n` of
`D'(a, n, n)` read at `e₁`, for every `a` (`readLinkField_diagCoordSeam_diagMinus_low_add`,
`readLinkField_axisCoordSeam_two_add_diagMinus`, `readLinkField_axisCoordSeam_two_eq_of_le`). -/
theorem readLinkField_diagTorusBackground_diagMinus_window {a₀ a n : ℕ}
    (h₀ : S ≤ diagTorus (a₀ : ℤ) (n : ℤ) (n : ℤ)) (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))
    {k o H : ℤ} (hk : 0 ≤ k) (ho : 0 ≤ o) (hka : 2 * k + H + 2 ≤ 2 * a₀)
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 1) :
    readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
        k • planeCylinderHom S diagMinusNormal) (diagTorusBackground a₀ n n 1 0 1) ℓ =
      readLinkField (planeProj h₁) (planeCylinderHom S (Pi.single 0 1))
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)) ℓ := by
  have e1 := readLinkField_diagCoordSeam_diagMinus_low_add hS h₀ (dvd_sub_of_mem_diagTorus a₀ n n)
    hk ho hka hℓ
  have e2 : readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
        k • planeCylinderHom S diagMinusNormal) (diagTorusBackground a₀ n n 1 0 1) ℓ =
      readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (diagCoordSeam 0 1
            (dvd_sub_of_mem_diagTorus a₀ n n)) ℓ *
        readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (axisCoordSeam 2
            (dvd_two_of_mem_diagTorus a₀ n n)) ℓ := by
    simp only [readLinkField, diagTorusBackground, Pi.mul_apply, zpow_one, zpow_zero, mul_one]
  rw [e2, e1, one_mul, readLinkField_axisCoordSeam_two_add_diagMinus,
    readLinkField_axisCoordSeam_two_eq_of_le h₀ h₁]

end Read

section Window

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c) ×ₗ
    Fin 2))]

/-- **SAME-SLAB for the first fold, the reads at the operator level**: the slab operator of a slab
at `e₁ + k m₋` in the background of `D'(a₀, n, n)` IS the slab operator at `e₁` in the seam
`x₃ mod n` of `D'(a, n, n)`, when the window lies below the diagonal seam (`0 ≤ ofs c`,
`2k + H + 2 ≤ 2a₀`), for every slab datum (`dualSlabEntry_congr_read`,
`readLinkField_diagTorusBackground_diagMinus_window`). -/
theorem dualSlabOp_diagTorus_diagMinus_window {a₀ a n : ℕ}
    (h₀ : S ≤ diagTorus (a₀ : ℤ) (n : ℤ) (n : ℤ)) (h₁ : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))
    (c c' : O) {H : ℤ} (v : PlaneCylinder S) (hH : H = planeHeight hS v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp (ofs c) H)]
    {k : ℤ} (hk : 0 ≤ k) (ho : 0 ≤ ofs c) (hka : 2 * k + H + 2 ≤ 2 * a₀)
    (β : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp (ofs c) H ×ₗ Fin 2 →
        ℂ)) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (diagTorusBackground a₀ n n 1 0 1)) β α P θ G =
      dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v
        hH hgap (readLinkField (planeProj h₁) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n))) β α P θ G := by
  have hK : dualSlabKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M
      ofs c c' v hH hgap (readLinkField (planeProj h₀) (planeCylinderHom S (Pi.single 0 1) +
        k • planeCylinderHom S diagMinusNormal) (diagTorusBackground a₀ n n 1 0 1)) β α P θ G =
      dualSlabKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c'
        v hH hgap (readLinkField (planeProj h₁) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n))) β α P θ G := by
    unfold dualSlabKernel
    rw [dualSlabEntry_congr_read (planeCylinderHom S) hfin r γ w ρ M diagMinusNormal_dvd_two v hH
      hgap (fun b hb ↦ readLinkField_diagTorusBackground_diagMinus_window hS h₀ h₁ hk ho hka hb)]
  unfold dualSlabOp
  rw [hK]

end Window

section SameSlab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]

/-- **In `twoClassOfs 0` the slabs to the classes `0` and `1` have the same Schatten norms**
([LP1] L4297–4299: the two classes of `twoClassOfs 0` present the same levels): the slab of step
`v` from the class `0` to the class `0` with the weights `√|c|` above and the slab of the same step
to the class `1` with the weights `√|c|` of the class `1`, the matrix `1`, every split `θ` and every
Grassmann insertion `G` (`schattenNorm_dualSlabOp_classShift` with the swap of the classes and the
shift `0`, `planeRoot_modeCongr_chainModeShift`). -/
theorem schattenNorm_dualSlabOp_twoClassOfs_zero_one {H : ℤ} (v : PlaneCylinder S)
    (hH : H = planeHeight hS v + twoClassOfs 0 0) (hH' : H = planeHeight hS v + twoClassOfs 0 1)
    (hgap : twoClassOfs 0 0 < H) (τ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (β : chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 0) ×ₗ Fin 2 → ℂ)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs 0 0) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs 0 0) H ×ₗ Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) 0 0 v hH hgap τ β
        (planeRoot hS w ρ M (twoClassOfs 0) 0) 1 θ G).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) 0 1 v hH' hgap τ β
        (planeRoot hS w ρ M (twoClassOfs 0) 1) 1 θ G).schattenNorm e := by
  have hu : ∀ c : Fin 2, twoClassOfs 0 (Equiv.swap 0 1 c) =
      twoClassOfs 0 c + planeHeight hS (0 : PlaneCylinder S) := fun c ↦ by
    rw [map_zero, add_zero]
    fin_cases c <;> rfl
  have key := schattenNorm_dualSlabOp_classShift (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) (κ := Equiv.swap 0 1)
    (u := fun _ ↦ 0) hu (c := 0) (b := 0) v v (add_zero v).symm hH hH' hgap τ β
    (planeRoot hS w ρ M (twoClassOfs 0) 0) (planeRoot hS w ρ M (twoClassOfs 0) (Equiv.swap 0 1 0))
    (fun q ↦ planeRoot_modeCongr_chainModeShift hS w ρ M _ _ (hu 0) q) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ rfl) θ (fun c ↦ congrArg θ (cellTranslate_zero c)) G e
  rw [fockWeight_one, fockWeight_one] at key
  exact key

variable (n a₀ a : ℕ) (hSC : S ≤ cubicTorus (n : ℤ)) (hSD₀ : S ≤ diagTorus (a₀ : ℤ) (n : ℤ) (n : ℤ))
  (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ)) (ε : ℤ)
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hSD₀ in
/-- **SAME-SLAB for the regular slabs of the first fold** ([LP1] `prop:unequal-slabs`, proof
L4297–4299; `prop:fold-any-side` L4496–4503, a regular slab of `C(n)` and the fold slab of
`D'(a, n, n)`, `a = m/2`, at every side `n`, odd included): the slab of `C(n)` along `ℓ₋` at the
base point `e₁ + k m₋` (`0 ≤ k`, `2k + H + 2 ≤ 2a₀` for some `a₀` with the cylinder in
`D'(a₀, n, n)`), of step `b m₋` from the class `0` to the class `0` of `twoClassOfs ε`, and the slab
of the fold of `D'(a, n, n)`: step `b m₋` from the class `0` to the class `1` of `twoClassOfs 0`,
read at `e₁` in the seam `x₃ mod n` (the operator of
`integral_photonFermionWeight_diagTorus_diagMinus_fold_eq_schattenNorm` at `ε = 0`), with the
weights `-j_σ √|c|` below and `√|c|` above, the matrix `1`, the split `1/4` and the same photon
insertion `Y`, have the same Schatten norms at every exponent (GAUGE-ODD/COV at `D'(a₀, n, n)`,
`dualSlabOp_diagTorus_diagMinus_window`, `schattenNorm_dualSlabOp_twoClassOfs_zero_zero` and
`schattenNorm_dualSlabOp_twoClassOfs_zero_one`). -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular [NeZero n] [NeZero a₀] {b k H : ℤ}
    (hk : 0 ≤ k) (hka : 2 * k + H + 2 ≤ 2 * a₀)
    (hH : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
    (hH₀ : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1)
    (hgap : twoClassOfs ε 0 < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0
        (b • planeCylinderHom S diagMinusNormal) hH hgap
        (readLinkField (planeProj hSC) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (axisCoordSeam 0 (cubicTorus_dvd n 0) *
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
  rw [schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus n a₀ hSC hS hSD₀ hfin r
      (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) _ 0 0 _ hH hgap _ _ 1
      (fun d ↦ by rw [Matrix.mul_one, Matrix.one_mul]) _ Y e,
    dualSlabOp_diagTorus_diagMinus_window hS hfin r _ w ρ M (twoClassOfs ε) hSD₀ hSD 0 0 _ hH hgap
      hk le_rfl hka]
  have hu : ε = 0 + planeHeight hS (ε • planeCylinderHom S (Pi.single 0 1)) :=
    twoClassOfs_one_eq_add_planeHeight hS ε
  have h2 := schattenNorm_dualSlabOp_twoClassOfs_zero_zero (planeCylinderHom S) hfin r
    (normalGamma diagMinusNormal) w ρ M hu (b • planeCylinderHom S diagMinusNormal) hH hgap
    (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
    (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
    (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) e
  have h3 := schattenNorm_dualSlabOp_twoClassOfs_zero_one hS hfin r w ρ M
    (b • planeCylinderHom S diagMinusNormal) hH hH₀ hgap
    (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
    (planeSign hS w ρ M (twoClassOfs 0) 0) (fun _ ↦ 1 / 4)
    (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) e
  exact h2.symm.trans h3

omit [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
      Fin 2))] in
include hSD₀ in
/-- **SAME-SLAB for the exceptional slab of the first fold in fold form** ([LP1] L4297–4299;
L4496–4503): the slab of `C(n)` at the base point `e₁ + k m₋` of step `v` from the class `0` to
the class `0` of `twoClassOfs ε` and the slab of the fold of `D'(a, n, n)`, `a = k₁(h + s)`: step
`b m₋` from the class `0` to the class `1` of `twoClassOfs ε`, `planeHeight (v - b m₋) = ε`, read
at `e₁` in the seam `x₃ mod n`, have the same Schatten norms at every exponent, when the window
lies below the diagonal seam of some `D'(a₀, n, n)` containing the cylinder (`2k + H + 2 ≤ 2a₀`;
`a₀ = n` for the last slab of the chain) (`schattenNorm_dualSlabOp_cubicTorus_classShift`,
`dualSlabOp_diagTorus_diagMinus_window`). -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_exceptional [NeZero n] [NeZero a₀]
    {b k H : ℤ} (hk : 0 ≤ k) (hka : 2 * k + H + 2 ≤ 2 * a₀) (v : PlaneCylinder S)
    (hvv : planeHeight hS (v - b • planeCylinderHom S diagMinusNormal) = ε)
    (hH : H = planeHeight hS v + twoClassOfs ε 0)
    (hH' : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hgap : twoClassOfs ε 0 < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0 v hH hgap
        (readLinkField (planeProj hSC) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (axisCoordSeam 0 (cubicTorus_dvd n 0) *
            axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 0) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 1
        (b • planeCylinderHom S diagMinusNormal) hH' hgap
        (readLinkField (planeProj hSD) (planeCylinderHom S (Pi.single 0 1))
          (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n)))
        (planeSign hS w ρ M (twoClassOfs ε) 0) (planeRoot hS w ρ M (twoClassOfs ε) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e := by
  rw [schattenNorm_dualSlabOp_cubicTorus_classShift hS w ρ M n a₀ hSC hSD₀ hfin r ε _ v _ hvv hH
      hH' hgap Y e,
    dualSlabOp_diagTorus_diagMinus_window hS hfin r _ w ρ M (twoClassOfs ε) hSD₀ hSD 0 1 _ hH'
      hgap hk le_rfl hka]

omit [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
      Fin 2))] in
include hSD₀ in
/-- **SAME-SLAB for the closing slab of the first fold** ([LP1] L4297–4299; L4496–4503): the last
slab of the one-step chain of `C(n)` carries the closing parity of the trace
(`abs_integral_photonFermionWeight_pow_le_prod_schattenNorm`); with it, the exceptional slab has
the Schatten norms of the fold slab of `D'(a, n, n)` (`schattenNorm_dualSlabOp_fockParity`,
`schattenNorm_dualSlabOp_cubicTorus_diagMinus_exceptional`). -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing [NeZero n] [NeZero a₀]
    {b k H : ℤ} (hk : 0 ≤ k) (hka : 2 * k + H + 2 ≤ 2 * a₀) (v : PlaneCylinder S)
    (hvv : planeHeight hS (v - b • planeCylinderHom S diagMinusNormal) = ε)
    (hH : H = planeHeight hS v + twoClassOfs ε 0)
    (hH' : H = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
    (hgap : twoClassOfs ε 0 < H)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs ε) 0 0 v hH hgap
        (readLinkField (planeProj hSC) (planeCylinderHom S (Pi.single 0 1) +
          k • planeCylinderHom S diagMinusNormal) (axisCoordSeam 0 (cubicTorus_dvd n 0) *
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
  rw [schattenNorm_dualSlabOp_fockParity]
  exact schattenNorm_dualSlabOp_cubicTorus_diagMinus_exceptional hS hfin r w ρ M n a₀ a hSC hSD₀
    hSD ε hk hka v hvv hH hH' hgap Y e

end SameSlab

/-! ### Witnesses at the odd side `n = 7` -/

section Witness

/-- **The cross-section of `C(n)` along `ℓ₋` lies in every `D'(a, n, n)`**
(`isSection_cubicTorus_diagMinus_anySide`). -/
theorem planeSection_cubicTorus_diagMinus_le_diagTorus (a n : ℕ) :
    planeSection (cubicTorus (n : ℤ)) diagMinusNormal ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ) :=
  fun v hv ↦ ((isSection_cubicTorus_diagMinus_anySide (a : ℤ) (n : ℤ) v).1 hv).1

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- The step `2 m₋` of a regular slab of height `4` to the class `0` of `twoClassOfs 1`. -/
theorem four_eq_planeHeight_two_diagMinus_twoClassOfs_one_zero :
    (4 : ℤ) = planeHeight hS ((2 : ℤ) • planeCylinderHom S diagMinusNormal) + twoClassOfs 1 0 := by
  rw [planeHeight_zsmul_diagMinusNormal]
  rfl

/-- The step `2 m₋` of the fold slab of height `4` to the class `1` of `twoClassOfs 0`. -/
theorem four_eq_planeHeight_two_diagMinus_twoClassOfs_zero_one :
    (4 : ℤ) = planeHeight hS ((2 : ℤ) • planeCylinderHom S diagMinusNormal) + twoClassOfs 0 1 := by
  rw [planeHeight_zsmul_diagMinusNormal]
  rfl

variable (hS7 : ∀ v ∈ planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal,
    diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS7 ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal))]
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ
      Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ
      Fin 2))]

/-- **SAME-SLAB for a regular slab at the odd side `n = 7`** (the instance of
`schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular`; [LP1] L4496–4503 with the regular height
`h = 4` in the class system `twoClassOfs 1` of an exceptional slab of odd height): the slab of
`C(7)` at `e₁ + 2 m₋` of step `2 m₋` from the class `0` to the class `0` (the window `[0, 4]` from
the height `5` lies below the seam of `D'(7, 7, 7)`) and the fold slab of `D'(4, 7, 7)` (step `2 m₋`
to the class `1` of `twoClassOfs 0`, read at `e₁` in the seam `x₃ mod 7`) have the same Schatten
norms at every exponent, for every photon insertion. -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular_seven
    [MeasurableSpace (Σ c : Fin 2,
      Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
        Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2,
      Finset (chainMode (planeHeight hS7) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 0 c) ×ₗ
        Fin 2))]
    (Y : SlabCellVar (fun i ↦ planeCylinderHom _ (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs 1 0) 4 → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 1) 0 0
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal)
        (four_eq_planeHeight_two_diagMinus_twoClassOfs_one_zero hS7) (by decide)
        (readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1))
          (planeCylinderHom _ (Pi.single 0 1) + (2 : ℤ) • planeCylinderHom _ diagMinusNormal)
          (axisCoordSeam 0 (cubicTorus_dvd 7 0) * axisCoordSeam 1 (cubicTorus_dvd 7 1) *
            axisCoordSeam 2 (cubicTorus_dvd 7 2)))
        (planeSign hS7 w ρ M (twoClassOfs 1) 0) (planeRoot hS7 w ρ M (twoClassOfs 1) 0) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 0) 0 1
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal)
        (four_eq_planeHeight_two_diagMinus_twoClassOfs_zero_one hS7) (by decide)
        (readLinkField (planeProj (planeSection_cubicTorus_diagMinus_le_diagTorus 4 7))
          (planeCylinderHom _ (Pi.single 0 1)) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus 4 7 7)))
        (planeSign hS7 w ρ M (twoClassOfs 0) 0) (planeRoot hS7 w ρ M (twoClassOfs 0) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e :=
  schattenNorm_dualSlabOp_cubicTorus_diagMinus_regular hS7 hfin r w ρ M 7 7 4
    (fun _ hv ↦ (mem_planeSection.1 hv).1) (planeSection_cubicTorus_diagMinus_le_diagTorus 7 7)
    (planeSection_cubicTorus_diagMinus_le_diagTorus 4 7) 1 (by norm_num) (by norm_num) _ _ _ Y e

/-- **SAME-SLAB for the closing slab at the odd side `n = 7`** (the instance of
`schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing`; [LP1] L4496–4503 with the exceptional
slab of odd height `5` as the closing slab): the slab of `C(7)` at `e₁ + m₋` of step `2 m₋ + e₁`
from the class `0` to the class `0` with the closing parity (window `[0, 5]` from the height `3`,
below the seam of `D'(7, 7, 7)`) and the fold slab of `D'(5, 7, 7)` (step `2 m₋` to the class `1`,
offset `1`, read at `e₁` in the seam `x₃ mod 7`) have the same Schatten norms at every
exponent, for every photon insertion. -/
theorem schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing_seven
    (Y : SlabCellVar (fun i ↦ planeCylinderHom _ (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs 1 0) 5 → ℝ) (e : ℝ) :
    (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 1) 0 0
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal + planeCylinderHom _ (Pi.single 0 1))
        (planeHeight_two_diagMinus_add_single hS7) (by decide)
        (readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1))
          (planeCylinderHom _ (Pi.single 0 1) + (1 : ℤ) • planeCylinderHom _ diagMinusNormal)
          (axisCoordSeam 0 (cubicTorus_dvd 7 0) * axisCoordSeam 1 (cubicTorus_dvd 7 1) *
            axisCoordSeam 2 (cubicTorus_dvd 7 2)))
        (planeSign hS7 w ρ M (twoClassOfs 1) 0) (planeRoot hS7 w ρ M (twoClassOfs 1) 0) fockParity
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS7) diagMinusNormal (planeCylinderHom _) hfin r
        (normalGamma diagMinusNormal) w ρ M (twoClassOfs 1) 0 1
        ((2 : ℤ) • planeCylinderHom _ diagMinusNormal)
        (planeHeight_two_diagMinus_twoClassOfs_one hS7) (by decide)
        (readLinkField (planeProj (planeSection_cubicTorus_diagMinus_le_diagTorus 5 7))
          (planeCylinderHom _ (Pi.single 0 1)) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus 5 7 7)))
        (planeSign hS7 w ρ M (twoClassOfs 1) 0) (planeRoot hS7 w ρ M (twoClassOfs 1) 1) 1
        (fun _ ↦ 1 / 4) (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e :=
  schattenNorm_dualSlabOp_cubicTorus_diagMinus_closing hS7 hfin r w ρ M 7 7 5
    (fun _ hv ↦ (mem_planeSection.1 hv).1) (planeSection_cubicTorus_diagMinus_le_diagTorus 7 7)
    (planeSection_cubicTorus_diagMinus_le_diagTorus 5 7) 1 (by norm_num) (by norm_num) _
    (planeHeight_sub_two_diagMinus hS7) _ _ _ Y e

end Witness

end AbelianGauge
