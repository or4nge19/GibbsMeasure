/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkTwist

/-!
# The fold Hölder inequality between link planes along `x₁`

The straightening of a twisted torus cut along `x₁` at the link planes `x₁ = j t + 1/2`
(`t > 1`): the case of [LP1] `prop:slab-fold-holder` with link-plane walls.

* **The standard link slab is Hilbert–Schmidt**
  (`AbelianGauge.tsum_enorm_axisLinkSlabOp_apply_sq_ne_top`).
* **Every folded factor is nonnegative**
  (`AbelianGauge.integral_photonFermionWeight_axisLinkFold_nonneg`):
  `Z_{𝕋⁰}[fold Y] = ‖𝔖[Y]‖_{2k+2}^{2k+2} ≥ 0`.
* **The cycle Hölder inequality for a trace with a unitary closing**
  (`ContinuousLinearMap.norm_pow_le_prod_of_eq_tsum_inner_mul_prod_ofFn`), and its form for the
  dual slab operators of a twisted straight chain along any normal
  (`AbelianGauge.norm_pow_le_prod_of_eq_tsum_inner_dualSlabOp`).
* **The Schatten norm of the link slab is the folded partition function**
  (`AbelianGauge.tsum_enorm_inner_axisLinkSlabOp_fold_eq`).
* **The fold Hölder inequality**
  (`AbelianGauge.abs_integral_photonFermionWeight_axisLinkTwist_pow_le`):
  `|Z_𝕋[G_D]|^{2k+2} ≤ ∏_l Z_{𝕋⁰}[fold Y_l]`, from the trace formula of the twisted chain with its
  unitary closing (`integral_photonFermionWeight_axisLinkTwist_eq_tsum_inner`) and the cycle
  Hölder inequality (`ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one`).
* **Grassmann insertions of any parity** (`AbelianGauge.chamberFunctional_axisLinkFold_nonneg`,
  `AbelianGauge.norm_chamberFunctional_axisLinkTwist_pow_le`): `Z_{𝕋⁰}[fold F] ≥ 0` and
  `|Z_𝕋[Φ]|^{2k+2} ≤ ∏_l |Z_{𝕋⁰}[fold F_l]|` for the chamber functional in the frame of `e₁`.
* **The Pauli frame** (`AbelianGauge.chamberFunctional_axisLinkFold_nonneg_pauli`,
  `AbelianGauge.norm_chamberFunctional_axisLinkTwist_pow_le_pauli`): the same at the spin matrices
  `γ_μ = diag(σ_μ, -σ_μ)` with the fold by the reflection `Θ` of [LP1]
  `eq:reg-grassmann-reflection`, by the Hadamard rotation of the spinor generators block by block
  (`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`, `axisLinkReflIns_map_hadamard`).
* **The straightening `D(a, 2a, c) → C(a, 4a, c)` between link planes**
  (`AbelianGauge.abs_integral_photonFermionWeight_diagTorus_axisLink_pow_le`): the direction `x₁`
  of [LP1] `eq:slab-chessboard-coordinate` with walls at the link planes, `a = (2k + 2) t`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.3 (`prop:slab-fold-holder`, `LPM1.tex:1846–1880`; walls at the link planes, the
  half-integer offsets of `eq:slab-cells`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The cycle Hölder inequality for a trace with a unitary closing**: if
`z = tr (U T_{2N-1} ⋯ T_0)` with `U` unitary and Hilbert–Schmidt `T_l`, and
`f_l = tr ((T_l† T_l)^N) ≥ 0`, then `|z|^{2N} ≤ ∏_l f_l`
(`enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one`). -/
theorem norm_pow_le_prod_of_eq_tsum_inner_mul_prod_ofFn {ι : Type*} (b : HilbertBasis ι ℂ E)
    {N : ℕ} (hN : N ≠ 0) {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E))
    (T : Fin (2 * N) → E →L[ℂ] E)
    (hT : ∀ l, ∑' i, ‖T l (b i)‖ₑ ^ 2 ≠ ⊤) {z : ℂ}
    (hz : z = ∑' i, ⟪b i, (U * (List.ofFn fun l ↦ T l.rev).prod) (b i)⟫_ℂ)
    {f : Fin (2 * N) → ℝ}
    (hf : ∀ l, ∑' i, ‖⟪b i, ((adjoint (T l) * T l) ^ N) (b i)⟫_ℂ‖ₑ = ENNReal.ofReal (f l))
    (hf0 : ∀ l, 0 ≤ f l) :
    ‖z‖ ^ (2 * N) ≤ ∏ l, f l := by
  have hH := enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one b hN
    (norm_le_one_of_mem_unitary hU) (fun l ↦ T l.rev)
    fun l ↦ tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b (hT _)
  refine (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun l _ ↦ hf0 l)).1 ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hf0 l, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, hz]
  refine hH.trans_eq ?_
  rw [← Fintype.prod_equiv Fin.revPerm (fun j ↦ ENNReal.ofReal (f j.rev))
    (fun l ↦ ENNReal.ofReal (f l)) fun _ ↦ rfl]
  exact Finset.prod_congr rfl fun j _ ↦ hf j.rev

end ContinuousLinearMap

namespace AbelianGauge

/-! ### The fold Hölder inequality of a twisted straight chain along any normal -/

section SlabHolder

open scoped ENNReal

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [∀ o H, Fintype (chainBlockSite h m Sp o H)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) {d : X} (hd : h d = 0)

/-- **The fold Hölder inequality of a twisted straight chain** (the second line of [LP1]
`prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, along any normal `m`; reduction to the
twisted trace formula `hz` and the fold identities `hZ`): if `z = Tr (diag(-g) V_d 𝔖[F_{2k+1}] ⋯
𝔖[F_0])` (`chamberFunctional_slabTwist_eq_tsum_inner`) and `Z_l = Tr ((𝔖[F_l]⋆ 𝔖[F_l])^{k+1})`
(`chamberFunctional_slabFold_eq_tsum_inner`) in one countable Hilbert basis, for insertions `F_l`
with measurable coefficients dominated by a slab Gaussian and the gap `hg2`, then
`‖z‖^{2k+2} ≤ ∏_l ‖Z_l‖` (`ContinuousLinearMap.norm_pow_le_prod_of_eq_tsum_inner_mul_prod_ofFn`,
`dualClosingOp_mem_unitary`, `tsum_enorm_dualSlabOp_apply_sq_ne_top`). -/
theorem norm_pow_le_prod_of_eq_tsum_inner_dualSlabOp
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r) (c : O) {H : ℤ} (v : X) (hH : H = h v + ofs c)
    (hHg : ofs c < H) (hg2 : ofs c + 2 < H) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (g : X → Circle) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) {k : ℕ}
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r
        θ v (ofs c) D ≤ CF * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D)
    {ι' : Type*} (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))))
    {z : ℂ} (hz : z = ∑' i, ⟪b i, (dualClosingOp (m := m) (Sp := Sp) p hfin r ofs hd v g *
      (List.ofFn fun l : Fin (2 * k + 2) ↦ dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u
        (β c) (α c) 1 θ (F l.rev)).prod) (b i)⟫_ℂ)
    {Z : Fin (2 * k + 2) → ℂ}
    (hZ : ∀ l, Z l = ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (dualSlabOp h m p hfin r γ w ρ M
      ofs c c v hH hHg u (β c) (α c) 1 θ (F l)) * dualSlabOp h m p hfin r γ w ρ M ofs c c v hH
        hHg u (β c) (α c) 1 θ (F l)) ^ (k + 1)) (b i)⟫_ℂ) :
    ‖z‖ ^ (2 * k + 2) ≤ ∏ l, ‖Z l‖ := by
  have hHS := fun l : Fin (2 * k + 2) ↦ tsum_enorm_dualSlabOp_apply_sq_ne_top p hfin r γ w ρ M
    ofs α β hm hr v hH hHg hg2 (lt_of_lt_of_eq hg2 hH) u θ (hFm l) hκ hCF (hF l) b
  refine ContinuousLinearMap.norm_pow_le_prod_of_eq_tsum_inner_mul_prod_ofFn b (N := k + 1)
    (Nat.succ_ne_zero k) (dualClosingOp_mem_unitary p hfin r ofs hd v g)
    (fun l : Fin (2 * k + 2) ↦ dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ
      (F l)) hHS hz (fun l ↦ ?_) fun _ ↦ norm_nonneg _
  have hZl := (hZ l).trans
    (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b (hHS l) (Nat.succ_ne_zero k))
  exact (ENNReal.ofReal_toReal (ContinuousLinearMap.tsum_enorm_inner_adjoint_mul_pow_apply_ne_top
    b (hHS l) (Nat.succ_ne_zero k))).symm.trans (congrArg ENNReal.ofReal
      ((Real.norm_of_nonneg ENNReal.toReal_nonneg).symm.trans ((Complex.norm_real _).symm.trans
        (congrArg norm hZl.symm))))

end SlabHolder

/-! ### The standard link slab is Hilbert–Schmidt -/

section HilbertSchmidt

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ} (ht : 0 < t)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]

/-- **The standard link slab operator is Hilbert–Schmidt** for a Grassmann insertion `G` (any
parity) with measurable coefficients dominated by the slab Gaussian: `∑ᵢ ‖𝔖[G] bᵢ‖² < ∞` in every
Hilbert basis of the dual mirror space (the instance of `tsum_enorm_dualSlabOp_apply_sq_ne_top`). -/
theorem tsum_enorm_axisLinkSlabOp_apply_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {ι' : Type*}
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ∑' i, ‖axisLinkSlabOp hS hfin r ht w ρ M τ' 1 G (b i)‖ₑ ^ 2 ≠ ⊤ :=
  tsum_enorm_dualSlabOp_apply_sq_ne_top (planeCylinderHom S) hfin r frameGamma w ρ M (unitOfs 1)
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) axisNormal_dvd_two hr
    (axisStep t) rfl (one_lt_axisLinkHeight hS ht) (axisLinkHeight_gap hS ht1)
    (axisLinkHeight_gap hS ht1) τ' (fun _ ↦ 1 / 4) hGm hκ hCG hG b

end HilbertSchmidt

/-! ### The folded factors between link planes are nonnegative -/

section Fold

variable {Λ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Λ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Λ)] (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΛ : S ≤ Λ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle)
  (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΛ) 0 τS b)

include hτt ha ht1 in
/-- **Every folded factor between link planes is nonnegative** (the last assertion of [LP1]
`prop:slab-fold-holder` in the case of walls at the link planes `x₁ = j t + 1/2` and slabs of
height `t > 1`): under the hypotheses of `integral_photonFermionWeight_axisLinkFold_eq`,
`Z_{𝕋⁰}[fold Y] = ‖𝔖[Y]‖_{2k+2}^{2k+2} ≥ 0`. -/
theorem integral_photonFermionWeight_axisLinkFold_nonneg (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GC : (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYGC : ∀ x, GC (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x)) :
    0 ≤ ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
      (τS * axisCoordSeam 0 hΛa) c * GC (fieldStrength _ r 1 c) := by
  classical
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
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
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))
  have hHS := tsum_enorm_axisLinkSlabOp_apply_sq_ne_top hS hfin r ht0 w ρ M hr ht1
    (readLinkField (planeProj hSΛ) 0 τS) (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K)
    hκ hCY (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY D) K) b
  have hZ := integral_photonFermionWeight_axisLinkFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt
    hΛS hr hw hρ hgΛ hτθ hτc hYm hκ hCY hY hYGC b
  exact le_of_le_of_eq ENNReal.toReal_nonneg (Complex.ofReal_injective (hZ.trans
    (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b hHS (Nat.succ_ne_zero k)))).symm

include hτt ha in
/-- **The Schatten norm of the standard link slab operator is the folded partition function**:
under the hypotheses of `integral_photonFermionWeight_axisLinkFold_eq`, in every countable Hilbert
basis, `∑ᵢ |⟪bᵢ, (𝔖[Y]⋆ 𝔖[Y])^{k+1} bᵢ⟫| = Z_{𝕋⁰}[fold Y]`. -/
theorem tsum_enorm_inner_axisLinkSlabOp_fold_eq (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GC : (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYGC : ∀ x, GC (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x))
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ∑' i, ‖⟪b i, ((ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1)
      w ρ M (readLinkField (planeProj hSΛ) 0 τS) 1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) *
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M (readLinkField (planeProj hSΛ) 0 τS)
          1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) ^ (k + 1)) (b i)⟫_ℂ‖ₑ =
      ENNReal.ofReal (∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
        (τS * axisCoordSeam 0 hΛa) c * GC (fieldStrength _ r 1 c)) := by
  have hHS := tsum_enorm_axisLinkSlabOp_apply_sq_ne_top hS hfin r (zero_lt_one.trans ht1) w ρ M
    hr ht1 (readLinkField (planeProj hSΛ) 0 τS) (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K)
    hκ hCY (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY D) K) b
  have hZ := (integral_photonFermionWeight_axisLinkFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS
    hτt hΛS hr hw hρ hgΛ hτθ hτc hYm hκ hCY hY hYGC b).trans
      (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b hHS (Nat.succ_ne_zero k))
  exact (ENNReal.ofReal_toReal (ContinuousLinearMap.tsum_enorm_inner_adjoint_mul_pow_apply_ne_top b
    hHS (Nat.succ_ne_zero k))).symm.trans
      (congrArg ENNReal.ofReal (Complex.ofReal_injective hZ).symm)

open ExteriorAlgebra in
open scoped ComplexOrder in
include hτt ha ht1 in
/-- **Every folded factor of a Grassmann insertion between link planes is nonnegative** (the last
assertion of [LP1] `prop:slab-fold-holder` for a Grassmann integrand `G` of any parity, in the
case of walls at the link planes `x₁ = j t + 1/2` and slabs of height `t > 1`): under the
hypotheses of `chamberFunctional_axisLinkFold_eq`, `Z_{𝕋⁰}[fold G] = ‖𝔖[G]‖_{2k+2}^{2k+2} ≥ 0`
(`ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq`). -/
theorem chamberFunctional_axisLinkFold_nonneg (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΛ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D)
            else axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
      (-pauliFrame μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r Φ := by
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  refine (exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))).elim fun _ h ↦ h.elim fun _ hb ↦ hb.elim fun b ↦ ?_
  have hHS := tsum_enorm_axisLinkSlabOp_apply_sq_ne_top hS hfin r (zero_lt_one.trans ht1) w ρ M
    hr ht1 (readLinkField (planeProj hSΛ) 0 τS) hGm hκ hCG hG b
  have hZ := (chamberFunctional_axisLinkFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw
    hρ hgΛ hτθ hτc hGm hκ hCG hG hΦ b).trans
      (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b hHS (Nat.succ_ne_zero k))
  rw [hZ]
  exact Complex.zero_le_real.2 ENNReal.toReal_nonneg

end Fold

/-! ### The fold Hölder inequality in the Pauli frame -/

section Pauli

open ExteriorAlgebra
open scoped Kronecker

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ}

/-- **A map intertwining two reflections carries fold insertions to fold insertions**:
`f ∘ fold_Θ G = fold_{Θ'} (f ∘ G)` if `f ∘ Θ = Θ' ∘ f` (the instance of `comp_slabFoldIns`). -/
theorem comp_axisLinkFoldIns {E E' : Type*} {Θ : E → E} {Θ' : E' → E'} (f : E → E')
    (hf : ∀ x, f (Θ x) = Θ' (f x))
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E) (l : ℕ) :
    (fun D ↦ f (axisLinkFoldIns hS hfin r Θ G l D)) =
      axisLinkFoldIns hS hfin r Θ' (fun D ↦ f (G D)) l :=
  comp_slabFoldIns (axisLinkMirror hS hfin r) f hf G l

/-- **The reflection of the standard link slab in the Pauli frame**: the Hadamard rotation
`ℓ_{H ⊕ H}` of the spinor generators at every site (`chamberFunctional_pauliFrame_list_prod`)
carries the reflection `Θ` of [LP1] `eq:reg-grassmann-reflection` with the spin matrix
`γ_{e₁} = diag(σ₁, -σ₁)` of the Pauli triple to the reflection `axisLinkReflIns` with the diagonal
spin matrix `γ'_{e₁} = (H ⊕ H)⋆ γ_{e₁} (H ⊕ H)` of the frame of `e₁`:
`Θ' (ℓ_{H ⊕ H} x) = ℓ_{H ⊕ H} (Θ x)` (`slabReflectIns_map_pairMap`). -/
theorem axisLinkReflIns_map_hadamard [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) :
    axisLinkReflIns hS (t := t) (ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val)) x) =
      ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val))
        (slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS (t + 1))
          (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
          (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
          (axisLinkHeight_oH hS) (axisLinkHeight_oH hS) x) := by
  have hJ : diagonal (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i) =
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal) *
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← spinMatrix_pauliFrame_axisNormal, ← spinMatrix_conj]
    simp only [fromBlocks_pauliFrame_eq]
  unfold axisLinkReflIns
  rw [hJ]
  exact slabReflectIns_map_pairMap _ _ _ _ hadamardUnitaryDouble _ _ _ x

end Pauli

/-! ### Folded factors in the Pauli frame -/

section FoldPauli

variable {Λ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Λ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Λ)] (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΛ : S ≤ Λ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle)
  (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΛ) 0 τS b)

open ExteriorAlgebra in
open scoped Kronecker ComplexOrder in
include hτt ha ht1 in
/-- **Every folded factor of a Grassmann insertion between link planes is nonnegative in the Pauli
frame** (the last assertion of [LP1] `prop:slab-fold-holder` for a Grassmann integrand `G` of any
parity, with the spin matrices `γ_μ = diag(σ_μ, -σ_μ)` and the fold taken with the reflection `Θ` of
`eq:reg-grassmann-reflection`, in the case of walls at the link planes `x₁ = j t + 1/2` and slabs of
height `t > 1`): `0 ≤ Z_{𝕋⁰}[fold_Θ G]`. The Hadamard rotation of the spinor generators carries it
to `chamberFunctional_axisLinkFold_nonneg` for `ℓ_{H ⊕ H} G`. -/
theorem chamberFunctional_axisLinkFold_nonneg_pauli (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΛ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) G l D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) G l)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauli μ) 0 0
      (-pauli μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r Φ := by
  have hgd0 : planeCylinderHom S ![(a : ℤ), 0, 0] = (2 * k + 2) • axisStep (S := S) t + 0 := by
    rw [add_zero, nsmul_axisStep, axisStep, ha]
    congr 1
    funext i
    fin_cases i <;> simp
  -- the Hadamard rotation of the spinor generators carries the functional to the frame of `e₁`
  rw [← chamberFunctional_pauliFrame _ w ρ M (τS * axisCoordSeam 0 hΛa) r Φ]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1)) ℂ))
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1)) ℂ)))).toLinearMap).elim
    fun C hC ↦ ?_
  -- the frame statement for the rotated insertion `ℓ_{H ⊕ H} G`
  refine chamberFunctional_axisLinkFold_nonneg hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw
    hρ hgΛ hτθ hτc (G := fun D ↦ ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val)) (G D))
    (fun K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val))).toLinearMap hGm K)
    hκ (mul_nonneg hC.1 hCG) (fun D K ↦ (hC.2 (G D) (slabWeight_nonneg (r := r) _ D) (hG D)
      K).trans_eq (mul_assoc _ _ _).symm) (fun A z ↦ ?_)
  -- the rotation acts block by block, commutes with the seam gauge and carries `Θ` to
  -- `axisLinkReflIns`
  refine (congrArg _ (hΦ A z)).trans ?_
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
    map_pairMap_one_kronecker_map_extendByZero
      (injOn_chamberProj_axisTwistChain hS hSΛ hΛS ht1 k ha (map_zero _) hgd0 hgΛ hΛa 1 l)]
  refine congrArg _ ?_
  have h := comp_axisLinkFoldIns hS hfin r _
    (fun x ↦ (axisLinkReflIns_map_hadamard hS x).symm) G l
  split_ifs
  · exact (map_hadamard_map_gauge hS _ _).trans (congrArg _ (congrFun h _))
  · exact congrFun h _

end FoldPauli

/-! ### The fold Hölder inequality for the straightening between link planes -/

section Holder

variable {Γ Λ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [Fintype ((Fin 3 → ℤ) ⧸ Λ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Λ)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hSΛ : S ≤ Λ) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ)
  (ρ M : ℝ) {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  {d : PlaneCylinder S} (hd : planeHeight hS d = 0) {g : Fin 3 → ℤ}
  (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d)
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle) {G : PlaneCylinder S → Circle}
  (hG : ∀ x, G x = 1 ∨ G x = -1) (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
  (hlt : ∀ j : ℕ, ((j : ℤ) + 1) * t < a → ∀ b ∈ slabWindowCells
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (planeHeight hS (axisStep (S := S) t) + 1) 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) τ b = readLinkField (planeProj hSΛ) 0 τS b)
  (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
    (planeHeight hS (axisStep (S := S) t) + 1) 1,
      readLinkField (planeProj hSΓ) ((2 * k + 1) • axisStep t) τ b =
        (readLinkField (planeProj hSΛ) 0 τS * gaugeLinkField (planeCylinderHom S) G) b)
  (hcut : ∀ j : ℕ, j < 2 * k + 2 → ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1))
    hfin 1 1, readLinkField (planeProj hSΓ) (j • axisStep t) τ b = 1)

include ha hd hgd hlt hlast hcut hG hGlow ht1 in
/-- The fold Hölder inequality between link planes
(`abs_integral_photonFermionWeight_axisLinkTwist_pow_le`) with the auxiliary order and finite types
of the chamber chain, a σ-algebra of the modes with measurable singletons and a countable Hilbert
basis of the dual mirror space as arguments. -/
theorem abs_integral_photonFermionWeight_axisLinkTwist_pow_le_of_hilbertBasis
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1) x))
    {GC : Fin (2 * k + 2) → (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYGC : ∀ l x, GC l (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id (Y l) m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x))
    (instD : DecidableEq (PlaneCylinder S))
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (instK : ∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k))
    (instB : ∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H))
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    |∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        GD (fieldStrength _ r 1 c)| ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
        (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c) := by
  -- the fold factors: `∑ᵢ |⟪bᵢ, (𝔖_l⋆ 𝔖_l)^{k+1} bᵢ⟫| = Z_{𝕋⁰}[fold Y_l] ≥ 0`
  have hHS := fun l : Fin (2 * k + 2) ↦ tsum_enorm_axisLinkSlabOp_apply_sq_ne_top hS hfin r
    (zero_lt_one.trans ht1) w ρ M hr ht1 (readLinkField (planeProj hSΛ) 0 τS)
    (G := fun D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap (Complex.measurable_ofReal.comp (hYm l)) K)
    hκ hCY (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY l D) K) b
  have hfold := fun l : Fin (2 * k + 2) ↦ tsum_enorm_inner_axisLinkSlabOp_fold_eq hS hSΛ hfin r w
    ρ M ht1 k ha hΛa τS hτt hΛS hr hw hρ hgΛ hτθ hτc (hYm l) hκ hCY (hY l) (hYGC l) b
  have hnn := fun l : Fin (2 * k + 2) ↦ integral_photonFermionWeight_axisLinkFold_nonneg hS hSΛ hfin
    r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw hρ hgΛ hτθ hτc (hYm l) hκ hCY (hY l) (hYGC l)
  -- the chamber functional of the twisted torus is the trace of the twisted chain
  have key := integral_photonFermionWeight_axisLinkTwist_eq_tsum_inner hS hSΓ hfin r w ρ M
    ht1 k ha hd hgd τ (readLinkField (planeProj hSΛ) 0 τS) hG hGlow hlt hlast hcut hΓS hr hw hρ
    hg hΓa hYm hκ hCY hY hYG b
  -- the cycle Hölder inequality with the unitary closing
  have h := ContinuousLinearMap.norm_pow_le_prod_of_eq_tsum_inner_mul_prod_ofFn b (N := k + 1)
    (Nat.succ_ne_zero k) (axisLinkClosingOp_mem_unitary hS hfin r t hd G)
    (fun l : Fin (2 * k + 2) ↦ axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
      (readLinkField (planeProj hSΛ) 0 τS) 1 (fun D ↦ algebraMap ℂ _ (Y l D : ℂ))) hHS key hfold
      hnn
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

include ha hd hgd hlt hlast hcut hG hGlow ht1 in
/-- **The fold Hölder inequality for the straightening of a twisted torus between link planes**
(the second line of [LP1] `prop:slab-fold-holder` in the case of walls at the link planes
`x₁ = j t + 1/2` and slabs of height `t > 1`): let `𝕋 = ℤ³ / Γ` have the cross-section
`S = Γ ∩ {x₁ = 0}` and the closing vector `g`, `[g] = a e₁ + d` on the cylinder (`d` of height
`0`, `a = (2k + 2) t`), and let its straightening `𝕋⁰ = ℤ³ / Λ` have the same cross-section and the
straight closing vector `a e₁`. Let the background `τ` of `𝕋` read `τ'` (the pullback of the
background `τ_S` of `𝕋⁰`, invariant under the translations along `e₁` and under `x₁ ↦ -x₁`,
trivial on the links cut by the link plane `x₁ = 1/2`) on the slabs below the last one,
`τ' · dG` on the last one (`G = ±1`, `1` below the height `2t`), and be trivial on the links
along `e₁` cut by the link planes. For insertions `Y_l` of the standard link slab dominated by a
slab Gaussian, an observable `G_D` of `𝕋` reading `Y_l` on the slab `l`, and observables `G_l` of
`𝕋⁰` reading the fold of `Y_l`, `|Z_𝕋[G_D]|^{2k+2} ≤ ∏_l Z_{𝕋⁰}[fold Y_l]`, `𝕋⁰` with the
background `τ_S · σ₁` (the character `χ⁰(a e₁) = -1`); every factor on the right is nonnegative
(`integral_photonFermionWeight_axisLinkFold_nonneg`). -/
theorem abs_integral_photonFermionWeight_axisLinkTwist_pow_le
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1) x))
    {GC : Fin (2 * k + 2) → (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYGC : ∀ l x, GC l (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id (Y l) m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x)) :
    |∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        GD (fieldStrength _ r 1 c)| ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
        (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c) := by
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
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))
  exact abs_integral_photonFermionWeight_axisLinkTwist_pow_le_of_hilbertBasis hS hSΓ hSΛ hfin r w ρ
    M ht1 k ha hd hgd τ τS hG hGlow hlt hlast hcut hΓS hΛS hr hw hρ hg hΓa hΛa hgΛ hτt hτθ hτc hYm
    hκ hCY hY hYG hYGC inferInstance (fun _ ↦ inferInstance) (fun _ _ ↦ inferInstance) b

open ExteriorAlgebra in
include ha hd hgd hlt hlast hcut hG hGlow ht1 in
/-- **The fold Hölder inequality for Grassmann insertions** (the second line of [LP1]
`prop:slab-fold-holder` for Grassmann integrands `F_l` of any parity, in the case of walls at the
link planes `x₁ = j t + 1/2` and slabs of height `t > 1`): on the twisted torus `𝕋` and its
straightening `𝕋⁰` of `abs_integral_photonFermionWeight_axisLinkTwist_pow_le`, in the spin frame of
`e₁` (`pauliFrame`; in the Pauli frame: `norm_chamberFunctional_axisLinkTwist_pow_le_pauli`),
for insertions `F_l` of the standard link slab with measurable coefficients
dominated by a slab Gaussian, an observable `Φ` of `𝕋` placing `F_l` on the slab `l` (the closing
gauge `G` on the generators of the last one, `chamberFunctional_axisLinkTwist_eq_tsum_inner`) and
observables `Ψ_l` of `𝕋⁰` placing the fold of `F_l` (`chamberFunctional_axisLinkFold_eq`),
`|Z_𝕋[Φ]|^{2k+2} ≤ ∏_l |Z_{𝕋⁰}[Ψ_l]|`, every `Z_{𝕋⁰}[Ψ_l]` being nonnegative
(`chamberFunctional_axisLinkFold_nonneg`). -/
theorem norm_chamberFunctional_axisLinkTwist_pow_le
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))) (F l D)
            else F l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΨ : ∀ l (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Ψ l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΛ) ((m : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) (F l) m D)
            else axisLinkFoldIns hS hfin r (axisLinkReflIns hS) (F l) m)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M τ r Φ‖ ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦
        fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r
          (Ψ l)‖ := by
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  refine (exists_countable_hilbertBasis_dualMirror (planeCylinderHom S) hfin r
    (unitOfs 1) (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (unitOfs 1 ()) ×ₗ Fin 2))).elim fun _ h ↦ h.elim fun _ hb ↦ hb.elim fun b ↦ ?_
  -- the chamber functional of the twisted torus is the trace of the twisted chain
  have key := chamberFunctional_axisLinkTwist_eq_tsum_inner hS hSΓ hfin r w ρ M ht1 k ha hd hgd
    τ (readLinkField (planeProj hSΛ) 0 τS) hG hGlow hlt hlast hcut hΓS hr hw hρ hg hΓa hFm hκ
    hCF hF hΦ b
  -- the cycle Hölder inequality with the unitary closing; the fold factors are Schatten norms
  exact norm_pow_le_prod_of_eq_tsum_inner_dualSlabOp (planeCylinderHom S) hfin r frameGamma w ρ M
    (unitOfs 1) (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) hd
    axisNormal_dvd_two hr () (axisStep t) rfl (one_lt_axisLinkHeight hS (zero_lt_one.trans ht1))
    (axisLinkHeight_gap hS ht1) (readLinkField (planeProj hSΛ) 0 τS) G (fun _ ↦ 1 / 4) hFm hκ hCF
    hF b key fun l ↦ chamberFunctional_axisLinkFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS
      hr hw hρ hgΛ hτθ hτc (hFm l) hκ hCF (hF l) (hΨ l) b

open ExteriorAlgebra in
open scoped Kronecker in
include ha hd hgd hlt hlast hcut hG hGlow ht1 in
/-- **The fold Hölder inequality for Grassmann insertions in the Pauli frame** (the second line of
[LP1] `prop:slab-fold-holder` for Grassmann integrands `F_l` of any parity, with the spin matrices
`γ_μ = diag(σ_μ, -σ_μ)` of `eq:reg-clifford-reflection` and the reflection `Θ` of
`eq:reg-grassmann-reflection`, in the case of walls at the link planes `x₁ = j t + 1/2` and slabs
of height `t > 1`): with the data of `norm_chamberFunctional_axisLinkTwist_pow_le` and observables
`Ψ_l` of `𝕋⁰` placing the folds of `F_l` by `Θ` (`slabReflectIns` at `γ_{e₁}`),
`‖Z_𝕋[Φ]‖^{2k+2} ≤ ∏_l ‖Z_{𝕋⁰}[Ψ_l]‖`. The Hadamard rotation `ℓ_{H ⊕ H}` of the spinor
generators (`chamberFunctional_pauliFrame`) carries both sides to the frame of `e₁` block by block
(`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`,
`injOn_chamberProj_axisTwistChain`) and `Θ` to `axisLinkReflIns`
(`axisLinkReflIns_map_hadamard`). -/
theorem norm_chamberFunctional_axisLinkTwist_pow_le_pauli
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΛ) 0 τS b = 1)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))) (F l D)
            else F l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΨ : ∀ l (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Ψ l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΛ) ((m : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) (F l) m D)
            else axisLinkFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisLinkHeight_oH hS) (axisLinkHeight_oH hS)) (F l) m)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((m : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauli μ) 0 0
        (-pauli μ)) w ρ M τ r Φ‖ ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦
        fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r
          (Ψ l)‖ := by
  have hgd0 : planeCylinderHom S ![(a : ℤ), 0, 0] = (2 * k + 2) • axisStep (S := S) t + 0 := by
    rw [add_zero, nsmul_axisStep, axisStep, ha]
    congr 1
    funext i
    fin_cases i <;> simp
  -- the Hadamard rotation of the spinor generators carries both functionals to the frame of `e₁`
  rw [← chamberFunctional_pauliFrame _ w ρ M τ r Φ, Finset.prod_congr rfl fun l _ ↦ congrArg norm
    (chamberFunctional_pauliFrame _ w ρ M (τS * axisCoordSeam 0 hΛa) r (Ψ l)).symm]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1)) ℂ))
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1)) ℂ)))).toLinearMap).elim
    fun C hC ↦ ?_
  -- the frame theorem for the rotated insertions `ℓ_{H ⊕ H} F_l`
  refine norm_chamberFunctional_axisLinkTwist_pow_le hS hSΓ hSΛ hfin r w ρ M ht1 k ha hd hgd τ τS
    hG hGlow hlt hlast hcut hΓS hΛS hr hw hρ hg hΓa hΛa hgΛ hτt hτθ hτc
    (F := fun l D ↦ ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val)) (F l D))
    (fun l K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val))).toLinearMap (hFm l) K)
    hκ (mul_nonneg hC.1 hCF) (fun l D K ↦ (hC.2 (F l D) (slabWeight_nonneg (r := r) _ D) (hF l D)
      K).trans_eq (mul_assoc _ _ _).symm) (fun A z ↦ ?_) (fun l A z ↦ ?_)
  · -- the rotation acts block by block, and commutes with the closing gauge
    refine (congrArg _ (hΦ A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero
        (injOn_chamberProj_axisTwistChain hS hSΓ hΓS ht1 k ha hd hgd hg hΓa 1 l)]
    refine congrArg _ ?_
    split_ifs
    · exact map_hadamard_map_gauge hS G _
    · rfl
  · -- and carries the fold by `Θ` to the fold by `axisLinkReflIns`
    refine (congrArg _ (hΨ l A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun m ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero
        (injOn_chamberProj_axisTwistChain hS hSΛ hΛS ht1 k ha (map_zero _) hgd0 hgΛ hΛa 1 m)]
    refine congrArg _ ?_
    have h := comp_axisLinkFoldIns hS hfin r _
      (fun x ↦ (axisLinkReflIns_map_hadamard hS x).symm) (F l) m
    split_ifs
    · exact (map_hadamard_map_gauge hS _ _).trans (congrArg _ (congrFun h _))
    · exact congrFun h _

end Holder

/-! ### The straightening `D(a, 2a, c) → C(a, 4a, c)` between link planes -/

section Coordinate

variable {a c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) {t : ℤ} (ht1 : 1 < t) (k : ℕ)
  (ha : (a : ℤ) = (2 * k + 2) * t)

include hSec ht1 ha in
/-- **The straightening `D(a, 2a, c) → C(a, 4a, c)` between link planes in the proof of [LP1]
`eq:slab-chessboard-coordinate`** (walls at the link planes `x₁ = j t + 1/2`, `a = (2k + 2) t`,
`t > 1`): the fold Hölder inequality from `D(a, 2a, c)` (periods `a e₋, 2a e₊, c e₃`, all of
character `-1`) to `C(a, 4a, c)` (periods `a e₁, 4a e₂, c e₃`, all of character `-1`) along `x₁`.
For insertions `Y_l` of the standard link slab dominated by a slab Gaussian, an observable `G_D`
of `D(a, 2a, c)` reading `Y_l` on the link slab at `l t e₁`, and observables `G_l` of
`C(a, 4a, c)` reading the fold of `Y_l`, `|Z_D[G_D]|^{2k+2} ≤ ∏_l Z_C[fold Y_l]`
(`abs_integral_photonFermionWeight_axisLinkTwist_pow_le` for the gauged background of `D`,
`exists_readLinkField_diagTorusAxis_last`, `readLinkField_diagTorusAxis_of_lt`). Site walls are
`abs_integral_photonFermionWeight_diagTorus_axis_pow_le`; the fold through one link plane at odd
`a = 2t - 1` is `integral_photonFermionWeight_diagTorus_axis_le_of_odd` for the insertion `1` (not
needed by `eq:slab-chessboard-coordinate`, where `a = (2N₀ + 2) h` is even: every doubled offset
for `h ≥ 2` is `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`,
AxisSiteChessboard, with insertions through
`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`); cells of width `1` (`t = 1`)
are owed (Divergences LP1-SHEAR). -/
theorem abs_integral_photonFermionWeight_diagTorus_axisLink_pow_le (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3)
      (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj (le_of_isSection hSec))
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1) x))
    {GC : Fin (2 * k + 2) → (CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(a : ℤ), 4 * a, c]) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYGC : ∀ l x, GC l (torusField r (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id (Y l) m
        (readSlab (planeProj (le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((m : ℕ) • axisStep t) 1
            (planeHeight hS (axisStep (S := S) t) + 1) x)) :
    |∫ u, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u * GD (fieldStrength _ r 1 u)| ^
        (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ∫ u, photonFermionWeight (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u * GC l (fieldStrength _ r 1 u) := by
  have hSΓ := le_of_isSection hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hD := diagTorus_natCast_two_mul a c
  have : NeZero a := ⟨fun h0 ↦ by
    have hpos : (0 : ℤ) < (2 * k + 2) * t := mul_pos (by positivity) (by omega)
    rw [← ha, h0, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos⟩
  -- the gauged background of `D(a, 2a, c)` on the window of the last link slab
  obtain ⟨G, hG, hGlow, hlast⟩ := exists_readLinkField_diagTorusAxis_last hS hSΓ hSΛ
    (coordTorus_dvd_one a c) (coordTorus_dvd_two a c) (hfin := hfin) (δ := 0) (o := 1)
    (H := planeHeight hS (axisStep (S := S) t) + 1)
    (nsmul_axisStep (2 * k + 1) t) (by positivity) (by push_cast; linarith) (by norm_num)
    (by rw [planeHeight_axisStep hS]; omega)
  -- the gauged background of `D(a, 2a, c)` is trivial on the links cut by the link planes
  have hcut : ∀ j : ℕ, j < 2 * k + 2 → ∀ b ∈ cutCells
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c)) b = 1 := fun j hj b hb ↦ by
    have hw0 : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 2 1 :=
      mem_slabWindowCells_of_mem_heightWindow le_rfl (mem_cutCells.1 hb).1
    have hjt := mul_le_mul_of_nonneg_right (show (j : ℤ) ≤ 2 * k + 1 by omega) ht0.le
    have h1 := readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega) (by nlinarith) hw0
    rwa [readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb] at h1
  -- the closing vector `a e₋ = a e₁ - a e₂`, read `a e₁ + d` on the cylinder
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * k + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← hD] at hcl
  have h := abs_integral_photonFermionWeight_axisLinkTwist_pow_le hS hSΓ hSΛ hfin r w ρ M ht1 k ha
    hd hgd _ _ hG hGlow
    (fun j hj b hb ↦ readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega)
      (by
        rw [planeHeight_axisStep hS]
        have h' : ((j : ℤ) + 1) * t + 1 ≤ a := hj
        nlinarith) hb) hlast hcut
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    hr hw hρ hcl.1
    (fun γ hγ ↦ by
      have h := hcl.2 γ hγ
      rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
      simpa using h) (coordTorus_dvd_zero a c)
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1
    (readLinkField_axisCoordSeam_mul_cellTranslate hSΛ _ _)
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ _ _)
    (fun b hb ↦ readLinkField_axisCoordSeam_mul_of_mem_cutCells hS hSΛ _ _ hb) hYm hκ hCY hY hYG
    hYGC
  simpa only [photonFermionWeight_mul_gaugeLinkField] using h

end Coordinate

end AbelianGauge
