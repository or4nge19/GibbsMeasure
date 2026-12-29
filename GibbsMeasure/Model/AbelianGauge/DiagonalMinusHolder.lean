/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusFold
public import GibbsMeasure.Model.AbelianGauge.DiagonalDualHolder
public import GibbsMeasure.Model.AbelianGauge.AxisDualHolder
public import GibbsMeasure.Model.AbelianGauge.CubicIsometry
public import GibbsMeasure.Model.AbelianGauge.SlabPressure

/-!
# The fold Hölder inequality across `ℓ₋`: `Z_{C(n)} ≤ Z_{D'(n/2, n, n)}`

The cubic torus `C(n)` (`n` even) and the diagonal torus `D'(n/2, n, n)` share the cross-section
`⟨n e₊, n e₃⟩` along the normal `m = e₁ - e₂` (the mirror family `ℓ₋`, `h = x₁ - x₂`). The
closing vector of `D'` is `(n/2) m`, that of `C(n)` is `n e₁ = (n/2) m + d`, `d = (n/2) e₊` of
height `0`. With `n/2 = 2b + ε`, `ε ∈ {0, 1}`, the two-class chain `x₀, x₀ + b m,
x₀ + (2b + ε) m + d` (`diagMinusChain`) cuts each into two slabs between `ℓ₋` mirrors through
sites, at the offsets `0`, `ε` (design remark: the second class places the shared level at the
offset `ε`, which covers `n/2` odd).

* **The trace formula along the chain** (`integral_photonFermionWeight_diagMinus_eq_tsum_inner`):
  `Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` on the dual mirror spaces, for every torus `𝕋` of the cross-section
  closed by a period read as `(2b + ε) m + d` (the crossing coefficients of both levels split by
  `slabCross_diagMinus`).
* **The backgrounds on the cylinder**: the diagonal gauge of `C(n)` turns its seams of `x₁`, `x₂`
  into the seam of `x₁ - x₂ mod n` (`cubicBackground_mul_cubicDiagGauge`); this seam reads `1` on
  the window of the first slab from `[e₁]` and the jump of the seam gauge on the window of the
  second (`readLinkField_diagCoordSeam_diagMinus_low`, `_high`), for `C(n)` and `D'` alike; the
  seam of `x₃` reads alike on both tori (`readLinkField_axisCoordSeam_eq`) and is invariant under
  the `ℓ₋` reflections (`reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus`).
* **The first slabs agree** (`diagMinusOp_zero_eq`) for backgrounds with the same read on the
  window of the first slab.
* **The fold Hölder inequality** (`enorm_integral_photonFermionWeight_cubicTorus_diagMinus_le`) and
  **the first inequality of [LP1] `eq:slab-partition-chain`**
  (`integral_photonFermionWeight_cubicTorus_diagMinus_le`): `Z_{C(n)}[1] ≤ Z_{D'(n/2, n, n)}[1]`
  for every even `n ≥ 8` (`n = 2k`). On `D'` the second slab operator is `𝔖₀⋆`
  (`transferOp_dualKernel_diagMinusChain_one`), on `C(n)` it is `U 𝔖₀⋆`, `U` unitary, the reflection
  composed with the translation by `d` (`exists_transferOp_dualKernel_diagMinusChain_shear`).
* **[LP1] `eq:slab-partition-chain`** (`integral_photonFermionWeight_untwisting_chain`):
  `Z_{C(n)}[1] ≤ Z_{D'(n/2, n, n)}[1] ≤ Z_{D(n/2, n, n)}[1] ≤ Z_{C(n/2, 2n, n)}[1]` for every even
  `n ≥ 8`, with the second link `integral_photonFermionWeight_diagTorus_diagPlus_le` and the third
  `integral_photonFermionWeight_diagTorus_axis_le`.
* **[LP1] `prop:slab-pressure`** (`cubicPressure_untwisting_chain`): the pressure `f` of
  `SlabPressure` is nonincreasing in each side and tends to its finite infimum `f_∞`, the chain
  holds, `0 ≤ Δ(n) ≤ f(n/2, n/2, n/2) - f_∞ → 0`, and the logarithms of the partition functions
  of the chain differ by at most `n³ Δ(n)`. The end tori of the chain are those of
  `cubicPressureLog` (`cubicPressureLog_cubicTorus`, `cubicPressureLog_coordTorus`, through the
  quotient presentation `integral_photonFermionWeight_cubicQuotient`). The tori of the chain are
  finite (`finite_quotient_of_cubicTorus_le`, `cubicTorus_le_diagTorus`,
  `cubicTorus_le_coordTorus`), so the proposition holds at every even `n ≥ 8` and `Δ(2k) → 0`
  (`tendsto_cubicPressure_untwisting`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-three-untwistings` (the operation `C(n) → D'(n/2, n, n)` along `ℓ₋`); §4.4
  (`subsec:slab-pressure`), `eq:slab-partition-chain`, `prop:slab-pressure`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The two-class chain along `ℓ₋` -/

section Chain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The two-class chain along `ℓ₋`** on the cylinder from the base point `x₀`: the levels at
`x₀`, `x₀ + b m` and the closing level `x₀ + (2b + ε) m + d`, `m = e₁ - e₂` (`d` of height `0`,
the shear of the closing vector). -/
abbrev diagMinusChain (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    Fin (0 + 2 + 1) → PlaneCylinder S :=
  ![x₀, x₀ + b • planeCylinderHom S diagMinusNormal,
    x₀ + (2 * b + ε) • planeCylinderHom S diagMinusNormal + d]

theorem diagMinusChain_one_sub (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    diagMinusChain x₀ b ε d 1 - diagMinusChain x₀ b ε d 0 =
      b • planeCylinderHom S diagMinusNormal :=
  add_sub_cancel_left x₀ _

theorem diagMinusChain_two_sub (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    diagMinusChain x₀ b ε d 2 - diagMinusChain x₀ b ε d 1 =
      (b + ε) • planeCylinderHom S diagMinusNormal + d := by
  change x₀ + (2 * b + ε) • planeCylinderHom S diagMinusNormal + d -
    (x₀ + b • planeCylinderHom S diagMinusNormal) = _
  rw [add_sub_right_comm, add_sub_add_left_eq_sub, ← sub_smul]
  congr 2
  ring

theorem diagMinusChain_last_sub (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    diagMinusChain x₀ b ε d (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0 =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + d := by
  change x₀ + (2 * b + ε) • planeCylinderHom S diagMinusNormal + d - x₀ = _
  rw [add_assoc, add_sub_cancel_left]

theorem planeHeight_zsmul_diagMinusNormal (k : ℤ) :
    planeHeight hS (k • planeCylinderHom S diagMinusNormal) = 2 * k := by
  rw [map_zsmul, planeHeight_normal diagMinusNormal_dvd_two hS, smul_eq_mul, mul_comm]

theorem chainHeight_diagMinusChain_zero (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 0 = 2 * b := by
  change planeHeight hS (diagMinusChain x₀ b ε d 1 - diagMinusChain x₀ b ε d 0) = _
  rw [diagMinusChain_one_sub, planeHeight_zsmul_diagMinusNormal]

theorem chainHeight_diagMinusChain_one (x₀ : PlaneCylinder S) (b ε : ℤ) {d : PlaneCylinder S}
    (hd : planeHeight hS d = 0) :
    chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 1 = 2 * (b + ε) := by
  change planeHeight hS (diagMinusChain x₀ b ε d 2 - diagMinusChain x₀ b ε d 1) = _
  rw [diagMinusChain_two_sub, map_add, hd, add_zero, planeHeight_zsmul_diagMinusNormal]

variable {hS}

/-- **The levels of the two-class chain along `ℓ₋` are more than `2` apart** (`b ≥ 2`,
`ε ≥ 0`). -/
theorem diagMinusChain_gap (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε)
    {d : PlaneCylinder S} (hd : planeHeight hS d = 0) :
    ∀ l : Fin (0 + 2), planeHeight hS (diagMinusChain x₀ b ε d l.castSucc) +
      twoClassOfs ε (twoClass l.castSucc) + 2 <
        planeHeight hS (diagMinusChain x₀ b ε d l.succ) +
          twoClassOfs ε (twoClass l.succ) := by
  intro l
  fin_cases l
  · change planeHeight hS x₀ + 0 + 2 <
      planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) + ε
    rw [map_add, planeHeight_zsmul_diagMinusNormal hS]
    omega
  · change planeHeight hS (x₀ + b • planeCylinderHom S diagMinusNormal) + ε + 2 <
      planeHeight hS (x₀ + (2 * b + ε) • planeCylinderHom S diagMinusNormal + d) + 0
    rw [map_add, map_add, map_add, hd, planeHeight_zsmul_diagMinusNormal hS,
      planeHeight_zsmul_diagMinusNormal hS]
    omega

theorem diagMinusChain_oH (x₀ : PlaneCylinder S) (b ε : ℤ) {d : PlaneCylinder S}
    (hd : planeHeight hS d = 0) :
    twoClassOfs ε (twoClass 0) + (chainHeight (h := planeHeight hS)
      (diagMinusChain x₀ b ε d) 1 + twoClassOfs ε (twoClass 2)) = 2 * (b + ε) := by
  change 0 + (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 1 + 0) = 2 * (b + ε)
  rw [chainHeight_diagMinusChain_one hS x₀ b ε hd]
  ring

theorem diagMinusChain_Ho (x₀ : PlaneCylinder S) (b ε : ℤ) (d : PlaneCylinder S) :
    chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 0 +
      twoClassOfs ε (twoClass 1) + twoClassOfs ε (twoClass 1) = 2 * (b + ε) := by
  change chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 0 + ε + ε = 2 * (b + ε)
  rw [chainHeight_diagMinusChain_zero hS]
  ring

end Chain

/-! ### The crossing coefficients of an `ℓ₋` level split symmetrically -/

section Cross

variable {n : ℕ} {S : AddSubgroup (Fin (n + 1) → ℤ)} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
  (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)

/-- **The reflection in the plane `k` fixes the sites of height `k`.** -/
theorem planeSlabRefl_of_planeHeight_eq (k : ℤ) (x : PlaneCylinder S)
    (hx : planeHeight hS x = k) : (planeSlabRefl hm hS k).toFun x = x := by
  rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub, hx,
    sub_add_cancel]

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

/-- **The crossing coefficients of the `ℓ₋` levels of a two-class chain split as
`√|c| (-j_σ √|c|)`**, in every link field and at every translation (`wᵢ ≥ 0`, `|ρ| ≤ 1`; the
hypothesis `hαβ` of `integral_photonFermionWeight_eq_tsum_inner_dual`): the level `o` is a mirror
through sites fixed by the reflection in the plane `o` (`slabCross_level_eq_mul` in the
eigenframe of the normal). -/
theorem slabCross_diagMinus (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (ε : ℤ)
    (u : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) (v : PlaneCylinder S) (o : Fin 2) :
    slabCross (planeHeight hS) diagMinusNormal (planeCylinderHom S)
        (normalGamma diagMinusNormal) w ρ M u v (o' := twoClassOfs ε o) =
      planeRoot hS w ρ M (twoClassOfs ε) o * planeSign hS w ρ M (twoClassOfs ε) o :=
  slabCross_level_eq_mul diagMinusNormal_dvd_two (planeHeight_planeCylinderHom hS)
    QuotientAddGroup.mk_surjective
    (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (twoClassOfs ε o))
    ⟨twoClassOfs ε o • planeCylinderHom S (Pi.single 0 1), by
      rw [map_zsmul, planeHeight_single_diagMinus, smul_eq_mul]
      simp [diagMinusNormal]⟩
    (planeSlabRefl_of_planeHeight_eq diagMinusNormal_dvd_two hS (twoClassOfs ε o))
    (spinMatrix_normalGamma diagMinusNormal) w ρ M hw hρ
    (normalSign_eq_one_or diagMinusNormal_dvd_two) u v

end Cross

/-! ### The trace formula along the chain -/

section Trace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) {d : PlaneCylinder S}
  (hd : planeHeight hS d = 0) (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **The slab operators of the two-class chain along `ℓ₋`** on the dual mirror spaces, the
insertion `1` and the split `θ = 1/4` of the collar Gaussians: `l = 0` from the level `0` to the
level `b m` (offset `ε`), `l = 1` on to the closing level `(2b + ε) m + d` (offset `0`). -/
noncomputable abbrev diagMinusOp (l : Fin (0 + 2)) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε))).prod
      (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
        (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
          (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (boxReal r 0) Measure.count (twoClassOfs ε (twoClass l.castSucc))
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) l +
        twoClassOfs ε (twoClass l.succ)))
    (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)))
    (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
      (twoClass l.castSucc) (twoClass (finRotate (0 + 2) l).castSucc)
      (dualKernel (planeHeight hS) diagMinusNormal (planeCylinderHom S) (planeProj hSΓ) hfin r
        (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
        (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε))
        (q := twoClass) rfl (diagMinusChain_gap x₀ hb hε hd) (fun _ ↦ 1 / 4)
        (fun _ _ ↦ 1) l))

include hb hε in
/-- **The trace formula along the two-class chain `ℓ₋`** ([LP1] `eq:slab-trace` on the dual
mirror spaces of two `ℓ₋` mirrors through sites): for a torus `𝕋 = ℤ³ / Γ` of cross-section `S`
along `e₁ - e₂` closed by a period `g` of minimal height, `[g] = (2b + ε) m + d` on the cylinder
(`d` of height `0`), `Z_𝕋[1] = Tr (𝔖₁ 𝔖₀)` in every countable Hilbert basis of the dual mirror
space. -/
theorem integral_photonFermionWeight_diagMinus_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, diagMinusNormal ⬝ᵥ v = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) {g : Fin 3 → ℤ} (hg : g ∈ Γ)
    (hgΓ : ∀ γ ∈ Γ, diagMinusNormal ⬝ᵥ g ∣ diagMinusNormal ⬝ᵥ γ)
    (hgd : planeCylinderHom S g = (2 * b + ε) • planeCylinderHom S diagMinusNormal + d)
    {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ((∫ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c : ℝ) : ℂ) =
      ∑' i, ⟪B i, (List.ofFn fun l : Fin (0 + 2) ↦
        diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd τ l.rev).prod (B i)⟫_ℂ := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 hv.2⟩
  have hlast : diagMinusChain x₀ b ε d (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0 =
      planeCylinderHom S g := by
    rw [diagMinusChain_last_sub, hgd]
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (diagMinusChain x₀ b ε d
      (Fin.last (0 + 2)) - diagMinusChain x₀ b ε d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (diagMinusChain x₀ b ε d (Fin.last (0 + 2)) -
      diagMinusChain x₀ b ε d 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hY : ∀ (l : Fin (0 + 2)) (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin 0
      (diagMinusChain x₀ b ε d) twoClass l), |(1 : ℝ)| * slabWeight
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        (diagMinusChain x₀ b ε d l.succ - diagMinusChain x₀ b ε d l.castSucc)
        (twoClassOfs ε (twoClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagMinusChain x₀ b ε d l.succ - diagMinusChain x₀ b ε d l.castSucc)
        (twoClassOfs ε (twoClass (finRotate (0 + 2) l).castSucc)) D := fun l D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have key := integral_photonFermionWeight_eq_tsum_inner_dual (planeCylinderHom S)
    (planeProj hSΓ) hfin r (L := 0) (s := diagMinusChain x₀ b ε d) (twoClassOfs ε)
    (q := twoClass) (normalFrame diagMinusNormal) w ρ M τ
    (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr
    diagMinusNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le diagMinusNormal_dvd_two)
    (surjective_planeProj _) hker hπ rfl (diagMinusChain_gap x₀ hb hε hd)
    (fun l ↦ slabCross_diagMinus hS w ρ M hw hρ ε _ _ _)
    (fun μ ↦ isHermitian_conj isHermitian_pauli _ μ)
    (fun _ ↦ 1 / 4) (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one hY (G := fun _ ↦ 1)
    (fun _ ↦ Finset.prod_const_one.symm) B
  simp only [Complex.ofReal_one, map_one] at key
  refine Eq.trans ?_ key
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact (photonFermionWeight_normalFrame diagMinusNormal _ _ _ _ _ c).symm.trans (mul_one _).symm

omit [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] in
/-- **The slab operators of the two-class chain along `ℓ₋` are Hilbert–Schmidt.** -/
theorem tsum_enorm_diagMinusOp_apply_sq_ne_top (hr : 0 < r) (l : Fin (0 + 2)) {ι' : Type*}
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ∑' i, ‖diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd τ l (B i)‖ₑ ^ 2 ≠ ⊤ := by
  have hY : ∀ D : ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin 0
      (diagMinusChain x₀ b ε d) twoClass l, |(1 : ℝ)| * slabWeight
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
        (diagMinusChain x₀ b ε d l.succ - diagMinusChain x₀ b ε d l.castSucc)
        (twoClassOfs ε (twoClass (finRotate (0 + 2) l).castSucc)) D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagMinusChain x₀ b ε d l.succ - diagMinusChain x₀ b ε d l.castSucc)
        (twoClassOfs ε (twoClass (finRotate (0 + 2) l).castSucc)) D := fun D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hg := measurable_sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs ε))
    (twoClass l.castSucc) (twoClass (finRotate (0 + 2) l).castSucc)
    (measurable_dualKernel_apply (planeCylinderHom S) (planeProj hSΓ) hfin r (twoClassOfs ε)
      (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
        (planeSign hS w ρ M (twoClassOfs ε)) rfl (diagMinusChain_gap x₀ hb hε hd)
        (fun _ ↦ 1 / 4) (G := fun _ _ ↦ 1) (fun _ _ ↦ measurable_const) l)
  have h2 := (lintegral_transferAbsKernel_sigmaKernel_sq
    (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs ε)) _ _ _ _).trans_ne
      (lintegral_dualKernel_sq_ne_top (m := diagMinusNormal) (planeCylinderHom S)
        (planeProj hSΓ) hfin r (twoClassOfs ε) (normalGamma diagMinusNormal) w ρ M τ
        (planeRoot hS w ρ M (twoClassOfs ε)) (planeSign hS w ρ M (twoClassOfs ε)) hr rfl
        (diagMinusChain_gap x₀ hb hε hd) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1)
        (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one l
        (fun D S ↦ norm_repr_one_mul_le (slabWeight_nonneg (r := r) _ D) (hY D) S))
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2)
    (memLp_transferKernel hg h2) B

end Trace

/-! ### The seams read on the `ℓ₋` cylinder -/

section MinusSeams

variable {S Γ : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)

/-- **The height along `ℓ₋` is `x₀ - x₁`.** -/
theorem planeHeight_planeCylinderHom_diagMinus (y : Fin 3 → ℤ) :
    planeHeight hS (planeCylinderHom S y) = y 0 - y 1 := by
  rw [planeHeight_planeCylinderHom, diagMinusNormal_dotProduct_self, diagMinusNormal_dotProduct,
    show (2 : ℤ) / 2 = 1 from rfl, one_mul]

/-- **The reflection in the `ℓ₋` plane `t` on the lattice**: `y ↦ y + (t - y₀ + y₁) m`. -/
theorem planeSlabRefl_diagMinus_planeCylinderHom (t : ℤ) (y : Fin 3 → ℤ) :
    (planeSlabRefl diagMinusNormal_dvd_two hS t).toFun (planeCylinderHom S y) =
      planeCylinderHom S (y + (t - (y 0 - y 1)) • diagMinusNormal) := by
  rw [planeSlabRefl, LatticeReflection.translate_toFun, planeRefl_toFun_eq_sub,
    planeHeight_planeCylinderHom_diagMinus, ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add]
  congr 1
  simp only [sub_smul]
  abel

/-- **The transverse coordinate of a site reflected in an `ℓ₋` plane**, read from `y₀`. -/
theorem axisCoord_planeProj_planeSlabRefl_diagMinus {m' : ℕ} (hΓ : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ 2)
    (t : ℤ) (y y₀ : Fin 3 → ℤ) :
    axisCoord 2 hΓ (planeProj hSΓ ((planeSlabRefl diagMinusNormal_dvd_two hS t).toFun
        (planeCylinderHom S y)) + planeProj hSΓ (planeCylinderHom S y₀)) =
      axisCoord 2 hΓ ((y : (Fin 3 → ℤ) ⧸ Γ) + (y₀ : (Fin 3 → ℤ) ⧸ Γ)) := by
  rw [← map_add, ← QuotientAddGroup.mk_add, planeSlabRefl_diagMinus_planeCylinderHom, ← map_add,
    planeProj_planeCylinderHom,
    show y + (t - (y 0 - y 1)) • diagMinusNormal + y₀ =
      (y + y₀) + (t - (y 0 - y 1)) • diagMinusNormal by abel, QuotientAddGroup.mk_add,
    axisCoord_add_mk]
  simp [diagMinusNormal]

/-- **The seam of `x₂` read on the `ℓ₋` cylinder is invariant under the reflections in the `ℓ₋`
planes**, which fix `x₂` and `e₃` and exchange `e₁`, `e₂` with the sign `1`. -/
theorem reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus {m' : ℕ}
    (hΓ : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ 2) (t : ℤ) (x₀ : PlaneCylinder S) :
    reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS t)
        (readLinkField (planeProj hSΓ) x₀ (axisCoordSeam 2 hΓ)) =
      readLinkField (planeProj hSΓ) x₀ (axisCoordSeam 2 hΓ) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ : ∃ y, planeCylinderHom S y = x₀ := QuotientAddGroup.mk_surjective x₀
  have hread : ∀ (v z : PlaneCylinder S) (μ : Fin 3),
      readLinkField (planeProj hSΓ) v (axisCoordSeam 2 hΓ) (linkEquiv (z, μ)) =
        axisCoordSeam 2 hΓ (linkEquiv (planeProj hSΓ (z + v), μ)) := fun _ _ _ ↦ rfl
  have hdirs : (planeSlabRefl diagMinusNormal_dvd_two hS t).dirs = Equiv.swap 0 1 := by
    rw [planeSlabRefl, LatticeReflection.translate_dirs, planeRefl_diagMinus_dirs]
  have hsign : (planeSlabRefl diagMinusNormal_dvd_two hS t).sign = fun _ ↦ 1 := by
    rw [planeSlabRefl, LatticeReflection.translate_sign, planeRefl_diagMinus_sign]
  rw [reflectLinkField_linkEquiv, hread, hread, hdirs, hsign, axisCoordSeam_linkEquiv,
    axisCoordSeam_linkEquiv]
  fin_cases ν
  · simp
  · simp
  · simp only [Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, units_ne_neg_self, ↓reduceIte,
      sub_zero, map_add, Units.val_one, zpow_one, true_and,
      Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
        (show (2 : Fin 3) ≠ 1 by decide)]
    rw [axisCoord_planeProj_planeSlabRefl_diagMinus hS hSΓ hΓ t y y₀]
    rfl

/-- **The links in the window `[o, H]` of an `ℓ₋` slab**: a link along `e₁` rises by `1`, a link
along `e₂` falls by `1`, a link along `e₃` stays at its height. -/
theorem planeHeight_of_mem_slabWindowCells_diagMinus
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {o H : ℤ} {x : PlaneCylinder S} {ν : Fin 3}
    (hb : linkEquiv (x, ν) ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin
      0 o H 1) :
    o ≤ planeHeight hS x - (if ν = 1 then 1 else 0) ∧
      planeHeight hS x + (if ν = 0 then 1 else 0) ≤ H := by
  obtain ⟨h1, h2⟩ := (mem_windowCells hfin).1 hb
  rw [heightMin_diagMinus hS] at h1
  rw [heightMax_diagMinus hS] at h2
  simp only [linkEquiv_apply, Set.powersetCard.val_ofCard, Finset.mem_singleton] at h1 h2
  constructor
  · fin_cases ν <;> simp at h1 ⊢ <;> omega
  · fin_cases ν <;> simp at h2 ⊢ <;> omega

variable {m' : ℕ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ 0 - γ 1)

/-- **The diagonal seam read on the `ℓ₋` cylinder from `[y₁]`**, on the link `y → y + e_ν`: `-1`
on the links along `e₁` from `x₀ - x₁ ≡ -1` and along `e₂` from `x₀ - x₁ ≡ 0 (mod 2m')`. -/
theorem readLinkField_diagCoordSeam_diagMinus (y₁ y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) (planeCylinderHom S y₁) (diagCoordSeam 0 1 hd)
        (linkEquiv (planeCylinderHom S y, ν)) =
      if (ν = 0 ∧ (2 * m' : ℤ) ∣ y 0 - y 1 + (y₁ 0 - y₁ 1) + 1) ∨
          (ν = 1 ∧ (2 * m' : ℤ) ∣ y 0 - y 1 + (y₁ 0 - y₁ 1)) then -1 else 1 := by
  change diagCoordSeam 0 1 hd (linkEquiv (planeProj hSΓ (planeCylinderHom S y +
    planeCylinderHom S y₁), ν)) = _
  rw [← map_add, planeProj_planeCylinderHom, diagCoordSeam_linkEquiv, diagCoord_mk]
  have e1 : ((((y + y₁) 0 - (y + y₁) 1 - 0 : ℤ)) : ZMod (2 * m')) = -1 ↔
      (2 * m' : ℤ) ∣ y 0 - y 1 + (y₁ 0 - y₁ 1) + 1 := by
    rw [eq_neg_iff_add_eq_zero, ← Int.cast_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [Pi.add_apply, sub_zero]
    constructor <;> intro h <;> convert h using 1 <;> ring
  have e0 : ((((y + y₁) 0 - (y + y₁) 1 - 0 : ℤ)) : ZMod (2 * m')) = 0 ↔
      (2 * m' : ℤ) ∣ y 0 - y 1 + (y₁ 0 - y₁ 1) := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [Pi.add_apply, sub_zero]
    constructor <;> intro h <;> convert h using 1 <;> ring
  simp only [e1, e0]

/-- **The diagonal seam is trivial on the window of the first `ℓ₋` slab from `[e₁]`**: the links of
the window run between the heights `1` and `H + 1` of `x₀ - x₁`, below the seam `2m' - 1 → 2m'`
(`H + 2 ≤ 2m'`). -/
theorem readLinkField_diagCoordSeam_diagMinus_low {H : ℤ} (hH : H + 2 ≤ 2 * m')
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1) :
    readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1)) (diagCoordSeam 0 1 hd) ℓ =
      1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  have hw := planeHeight_of_mem_slabWindowCells_diagMinus hS hℓ
  rw [planeHeight_planeCylinderHom_diagMinus] at hw
  have e : (Pi.single 0 1 : Fin 3 → ℤ) 0 - (Pi.single 0 1 : Fin 3 → ℤ) 1 = 1 := by simp
  rw [readLinkField_diagCoordSeam_diagMinus, e, ite_eq_right_iff]
  rintro (⟨rfl, hk⟩ | ⟨rfl, hk⟩) <;> exfalso <;> simp at hw
  · have := Int.le_of_dvd (by omega) hk
    omega
  · have := Int.le_of_dvd (by omega) hk
    omega

/-- **The diagonal seam on the window `[o, H]` of the second `ℓ₋` slab is the jump of the seam
gauge from the height `H - 1` on**: from `[e₁] + b m` (`2m' = 2b + H`) the seam `2m' - 1 → 2m'` of
`x₀ - x₁` sits at the relative heights `H - 2 → H - 1`. -/
theorem readLinkField_diagCoordSeam_diagMinus_high {b o H : ℤ} (hb : 0 ≤ b) (ho : 0 ≤ o)
    (hm : (2 * m' : ℤ) = 2 * b + H) {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {ℓ : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hℓ : ℓ ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o H 1) :
    readLinkField (planeProj hSΓ) (planeCylinderHom S (Pi.single 0 1) +
        b • planeCylinderHom S diagMinusNormal) (diagCoordSeam 0 1 hd) ℓ =
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (H - 1)) ℓ := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  have hw := planeHeight_of_mem_slabWindowCells_diagMinus hS hℓ
  rw [planeHeight_planeCylinderHom_diagMinus] at hw
  have e1 : (Pi.single 0 1 + b • diagMinusNormal : Fin 3 → ℤ) 0 -
      (Pi.single 0 1 + b • diagMinusNormal : Fin 3 → ℤ) 1 = 2 * b + 1 := by
    simp [diagMinusNormal]
    ring
  rw [← map_zsmul, ← map_add, readLinkField_diagCoordSeam_diagMinus, gaugeLinkField_linkEquiv,
    e1]
  simp only [planeSeamGauge]
  rw [map_add (planeHeight hS), planeHeight_single_diagMinus,
    planeHeight_planeCylinderHom_diagMinus]
  fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue, true_and, zero_ne_one, false_and, or_false,
      ↓reduceIte] at hw ⊢
    change (if (2 * m' : ℤ) ∣ y 0 - y 1 + (2 * b + 1) + 1 then (-1 : Circle) else 1) =
      (if H - 1 ≤ y 0 - y 1 then (-1 : Circle) else 1)⁻¹ *
        if H - 1 ≤ y 0 - y 1 + 1 then -1 else 1
    by_cases hr : y 0 - y 1 = H - 2
    · rw [ite_eq_left ⟨1, by rw [hm, hr]; ring⟩, ite_eq_right (by omega),
        ite_eq_left (by omega), inv_one, one_mul]
    · have hnd : ¬(2 * m' : ℤ) ∣ y 0 - y 1 + (2 * b + 1) + 1 := fun hk ↦ by
        have h1 := Int.le_of_dvd (by omega) hk
        rcases eq_or_lt_of_le h1 with h2 | h2
        · omega
        · have h3 := Int.le_of_dvd (by omega) (dvd_sub hk (dvd_refl _))
          omega
      rw [ite_eq_right hnd]
      by_cases hr' : y 0 - y 1 = H - 1
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), inv_neg, inv_one, neg_mul, one_mul,
          neg_neg]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), inv_one, one_mul]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_and, true_and, false_or,
      ↓reduceIte, add_zero] at hw ⊢
    change (if (2 * m' : ℤ) ∣ y 0 - y 1 + (2 * b + 1) then (-1 : Circle) else 1) =
      (if H - 1 ≤ y 0 - y 1 then (-1 : Circle) else 1)⁻¹ *
        if H - 1 ≤ y 0 - y 1 + -1 then -1 else 1
    by_cases hr : y 0 - y 1 = H - 1
    · rw [ite_eq_left ⟨1, by rw [hm, hr]; ring⟩, ite_eq_left (by omega),
        ite_eq_right (by omega), inv_neg, inv_one, mul_one]
    · have hnd : ¬(2 * m' : ℤ) ∣ y 0 - y 1 + (2 * b + 1) := fun hk ↦ by
        have h1 := Int.le_of_dvd (by omega) hk
        rcases eq_or_lt_of_le h1 with h2 | h2
        · omega
        · have h3 := Int.le_of_dvd (by omega) (dvd_sub hk (dvd_refl _))
          omega
      rw [ite_eq_right hnd]
      by_cases hr' : y 0 - y 1 = H
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), inv_neg, inv_one, neg_mul, one_mul,
          neg_neg]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), inv_one, one_mul]
  · simp only [Fin.reduceFinMk, Fin.isValue, show diagMinusNormal 2 = 0 from rfl, add_zero,
      inv_mul_cancel]
    simp

end MinusSeams

/-! ### The transverse seam read on a shared cylinder -/

section SharedSeam

variable {n : ℕ} {S Γ Λ : AddSubgroup (Fin (n + 1) → ℤ)} (hSΓ : S ≤ Γ) (hSΛ : S ≤ Λ)

/-- **Two tori with a common cross-section read the seams of a coordinate of the same modulus
alike on the cylinder**: both are `(-1)^{Δ ⌊x_μ / m⌋}` on the covering lattice. -/
theorem readLinkField_axisCoordSeam_eq {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
    (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (hΛ : ∀ γ ∈ Λ, (m : ℤ) ∣ γ μ) (x₀ : PlaneCylinder S) :
    readLinkField (planeProj hSΓ) x₀ (axisCoordSeam μ hΓ) =
      readLinkField (planeProj hSΛ) x₀ (axisCoordSeam μ hΛ) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ : ∃ y, planeCylinderHom S y = x₀ := QuotientAddGroup.mk_surjective x₀
  rw [readLinkField_linkEquiv, readLinkField_linkEquiv, ← map_add, planeProj_planeCylinderHom,
    planeProj_planeCylinderHom, axisCoordSeam_mk_eq_zpow, axisCoordSeam_mk_eq_zpow]

end SharedSeam

/-! ### The cubic torus `C(n)` gauged to the diagonal seam -/

section CubicGauge

/-- The periods of the cubic torus `C(n)` have `n ∣ x_μ`. -/
theorem cubicTorus_dvd (n : ℕ) (μ : Fin 3) : ∀ γ ∈ cubicTorus (n : ℤ), ((n : ℕ) : ℤ) ∣ γ μ :=
  fun γ hγ ↦ by
    obtain ⟨h0, h1, h2⟩ := mem_cubicTorus_iff.1 hγ
    fin_cases μ
    exacts [h0, h1, h2]

/-- The periods of `C(n)`, `n = 2k`, have `2k ∣ x₁ - x₂`. -/
theorem cubicTorus_dvd_sub {n k : ℕ} (hn : n = 2 * k) :
    ∀ γ ∈ cubicTorus (n : ℤ), (2 * k : ℤ) ∣ γ 0 - γ 1 := fun γ hγ ↦ by
  obtain ⟨h0, h1, -⟩ := mem_cubicTorus_iff.1 hγ
  rw [hn] at h0 h1
  push_cast at h0 h1
  exact dvd_sub h0 h1

variable (n : ℕ)

/-- **The diagonal exponent of `C(n)`** on the covering lattice:
`⌊y₁/n⌋ + ⌊y₂/n⌋ + ⌊(y₁ - y₂)/n⌋`. -/
def cubicDiagExp (y : Fin 3 → ℤ) : ℤ :=
  y 0 / (n : ℤ) + y 1 / (n : ℤ) + (y 0 - y 1) / (n : ℤ)

/-- **The diagonal exponent changes by an even integer along the periods of `C(n)`.** -/
theorem even_cubicDiagExp_sub {γ : Fin 3 → ℤ} (hγ : γ ∈ cubicTorus (n : ℤ)) (y : Fin 3 → ℤ) :
    Even (cubicDiagExp n (y + γ) - cubicDiagExp n y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cubicDiagExp]
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, -⟩ := mem_cubicTorus_iff.1 hγ
  have hK : (0 : ℤ) < (n : ℤ) := by positivity
  simp only [cubicDiagExp, Pi.add_apply]
  rw [hi, hj, Int.add_mul_ediv_left _ _ hK.ne', Int.add_mul_ediv_left _ _ hK.ne',
    show y 0 + n * i - (y 1 + n * j) = y 0 - y 1 + n * (i - j) by ring,
    Int.add_mul_ediv_left _ _ hK.ne']
  exact ⟨i, by ring⟩

/-- **The diagonal gauge of `C(n)`**: `(-1)^{⌊x₁/n⌋ + ⌊x₂/n⌋ + ⌊(x₁ - x₂)/n⌋}`, a function on the
torus (`even_cubicDiagExp_sub`). For `n = 2k` it turns the seams of `x₁` and `x₂` into the seam of
`x₁ - x₂ mod 2k` (`cubicBackground_mul_cubicDiagGauge`). -/
noncomputable def cubicDiagGauge : (Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ) → Circle :=
  Quotient.lift (fun y ↦ (-1 : Circle) ^ cubicDiagExp n y) fun y y' h ↦ by
    have hγ : -y + y' ∈ cubicTorus (n : ℤ) := QuotientAddGroup.leftRel_apply.1 h
    have he := even_cubicDiagExp_sub n hγ y
    rw [add_neg_cancel_left] at he
    exact (neg_one_zpow_eq_of_even_sub he).symm

theorem cubicDiagGauge_mk (y : Fin 3 → ℤ) :
    cubicDiagGauge n (y : (Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) = (-1) ^ cubicDiagExp n y :=
  rfl

/-- **The antiperiodic background of `C(n)`, `n = 2k`, gauged to the diagonal seam**: the seams of
`x₁`, `x₂`, `x₃` times the coboundary of the diagonal gauge are the seam of `x₁ - x₂ mod 2k` and
the seam of `x₃` (both backgrounds have the characters `-1` on `n e₁`, `n e₂`, `n e₃`). -/
theorem cubicBackground_mul_cubicDiagGauge {k : ℕ} [NeZero k] (hn : n = 2 * k) :
    axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
        axisCoordSeam 2 (cubicTorus_dvd n 2) *
        gaugeLinkField (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (cubicDiagGauge n) =
      diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2) := by
  subst hn
  have : NeZero (2 * k) := ⟨by have := NeZero.ne k; omega⟩
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    simp only [Pi.mul_apply, gaugeLinkField_linkEquiv, QuotientAddGroup.mk'_apply,
      ← QuotientAddGroup.mk_add, cubicDiagGauge_mk, axisCoordSeam_mk_eq_zpow,
      diagCoordSeam_mk_eq_zpow (by decide : (0 : Fin 3) ≠ 1), neg_one_zpow_mul_mul_inv_mul]
    congr 1
    refine neg_one_zpow_eq_of_even_sub ⟨(y + Pi.single ν 1 : Fin 3 → ℤ) 0 /
      ((2 * k : ℕ) : ℤ) - y 0 / ((2 * k : ℕ) : ℤ) + ((y + Pi.single ν 1 : Fin 3 → ℤ) 1 /
        ((2 * k : ℕ) : ℤ) - y 1 / ((2 * k : ℕ) : ℤ)), ?_⟩
    simp only [cubicDiagExp]
    ring

end CubicGauge

/-! ### The first slabs of two chains along `ℓ₋` -/

section Compare

variable {Γ Λ S : AddSubgroup (Fin 3 → ℤ)} [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ) (hSΛ : S ≤ Λ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  (x₀ : PlaneCylinder S) {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) {d : PlaneCylinder S}
  (hd : planeHeight hS d = 0)
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **The first slab operators of two chains along `ℓ₋` agree** when their backgrounds read the
same on the window `[0, 2b + ε]` of the first slab: the first slab sees neither the closing shear
`d` nor the torus beyond its window (`dualKernel_congr_read`). -/
theorem diagMinusOp_zero_eq (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (τ₂ : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle)
    (hu : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 0 + ε) 1,
        readLinkField (planeProj hSΓ) x₀ τ c = readLinkField (planeProj hSΛ) x₀ τ₂ c) :
    diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd τ 0 =
      diagMinusOp hS hSΛ hfin r w ρ M x₀ hb hε (map_zero (planeHeight hS)) τ₂ 0 := by
  have h := dualKernel_congr_read (planeCylinderHom S) (planeProj hSΓ) hfin r (twoClassOfs ε)
    (normalGamma diagMinusNormal) w ρ M τ (planeRoot hS w ρ M (twoClassOfs ε))
    (planeSign hS w ρ M (twoClassOfs ε)) (planeProj hSΛ) τ₂ diagMinusNormal_dvd_two rfl
    (diagMinusChain_gap x₀ hb hε hd) (fun _ ↦ 1 / 4) (fun _ _ ↦ 1) 0 hu
  exact congrArg (fun K ↦ transferOp _ _ (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S)
    hfin (twoClassOfs ε)) _ _ K)) h

end Compare

/-! ### `|Z_{C(n)}| ≤ Z_{D'(n/2, n, n)}` -/

section Holder

variable {n k : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (k : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  {b ε : ℤ}
  [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
    (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2))]

include hSec in
/-- **The fold Hölder inequality across `ℓ₋` for `C(n) → D'(n/2, n, n)`**, `n = 2k`,
`k = 2b + ε`, `b ≥ 2`, `ε ≥ 0`, the insertion `1`: `|Z_{C(n)}[1]| ≤ |Z_{D'}[1]|`, `C(n)` with the
characters `-1` on `n e₁, n e₂, n e₃`, `D'` with `-1` on `k e₋`, `+1` on `n e₊`, `-1` on `n e₃`.
After the diagonal gauge of `C(n)` (`cubicBackground_mul_cubicDiagGauge`) both backgrounds read
on the common cylinder as the seam of `x₁ - x₂ mod n` times the seam of `x₃`: `τ'` on the window
of the first slab, `τ' · dg` on the window of the second, `g` the seam gauge from the height
`2b + 2ε - 1` on (`readLinkField_diagCoordSeam_diagMinus_low`, `_high`). Both partition functions
are traces along the chain `[e₁] + (0, b m, (2b + ε) m + d)`
(`integral_photonFermionWeight_diagMinus_eq_tsum_inner`) with the same first slab operator `𝔖₀`
(`diagMinusOp_zero_eq`); on `D'` (`d = 0`) the second slab operator is `𝔖₀⋆`
(`transferOp_dualKernel_diagMinusChain_one`), on `C(n)` (`d = [k e₊]`) it is `U 𝔖₀⋆`, `U` unitary
(`exists_transferOp_dualKernel_diagMinusChain_shear`), so `|Z_C| ≤ ‖U‖ tr (𝔖₀⋆ 𝔖₀) ≤ Z_{D'}`
(`ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le`). -/
theorem enorm_integral_photonFermionWeight_cubicTorus_diagMinus_le (hn : n = 2 * k)
    (hb : 2 ≤ b) (hε : 0 ≤ ε) (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) {ι' : Type*} [Countable ι']
    (B : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (twoClassOfs ε))).prod (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode
        (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε c) ×ₗ Fin 2)))))) :
    ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) u : ℝ) : ℂ)‖ₑ ≤
      ‖((∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
          (diagTorusBackground k n n 1 0 1) u : ℝ) : ℂ)‖ₑ := by
  classical
  -- the auxiliary orders and finite types of the chamber chain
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
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  have hSΓ := le_of_isSection hSec
  have hSecC : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦ by
    have h1 := isSection_diagTorus_diagMinus (k : ℤ) v
    rw [mem_planeSection, ← hnk] at h1
    exact (hSec v).trans h1.symm
  have hSΛ := le_of_isSection hSecC
  set x₀ : PlaneCylinder S := planeCylinderHom S (Pi.single 0 1) with hx₀
  set d : PlaneCylinder S := planeCylinderHom S ![(k : ℤ), k, 0] with hddef
  have hd : planeHeight hS d = 0 := by
    rw [hddef, planeHeight_planeCylinderHom_diagMinus]
    simp
  have hd0 : planeHeight hS (0 : PlaneCylinder S) = 0 := map_zero _
  have hH1 : ∀ {d' : PlaneCylinder S}, planeHeight hS d' = 0 →
      chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d') 1 + 0 = 2 * (b + ε) :=
    fun hd' ↦ by rw [chainHeight_diagMinusChain_one hS x₀ b ε hd', add_zero]
  -- the transverse seam `τ'` read from `[e₁]`, and its symmetries
  set τ' := readLinkField (planeProj hSΓ) x₀ (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n))
    with hτ'def
  have hτ'C : readLinkField (planeProj hSΛ) x₀ (axisCoordSeam 2 (cubicTorus_dvd n 2)) = τ' :=
    readLinkField_axisCoordSeam_eq hSΛ hSΓ _ _ x₀
  have hτ' : reflectLinkField (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) τ' = τ' :=
    reflectLinkField_planeSlabRefl_axisCoordSeam_diagMinus hS hSΓ _ (b + ε) x₀
  have htrD : readLinkField (planeProj hSΓ) (x₀ + b • planeCylinderHom S diagMinusNormal)
      (axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n)) = τ' := by
    rw [← map_zsmul]
    exact readLinkField_add_planeCylinderHom hSΓ
      (fun x ν ↦ axisCoordSeam_linkEquiv_add _ x (by simp [diagMinusNormal]) ν) x₀
  have htrC : readLinkField (planeProj hSΛ) (x₀ + b • planeCylinderHom S diagMinusNormal)
      (axisCoordSeam 2 (cubicTorus_dvd n 2)) = τ' := by
    rw [← map_zsmul, ← hτ'C]
    exact readLinkField_add_planeCylinderHom hSΛ
      (fun x ν ↦ axisCoordSeam_linkEquiv_add _ x (by simp [diagMinusNormal]) ν) x₀
  -- the backgrounds: `D'`, and `C(n)` after the diagonal gauge
  have hτD : diagTorusBackground k n n 1 0 1 =
      diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus k n n) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus k n n) := by
    simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  set τC := diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)
    with hτCdef
  have hm0 : 2 * b + ε + 2 ≤ 2 * (k : ℤ) := by omega
  have hm1 : (2 * k : ℤ) = 2 * b + 2 * (b + ε) := by omega
  -- the reads of `D'` on the windows of the two slabs
  have huD : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε 0) 0 + ε) 1,
      readLinkField (planeProj hSΓ) (diagMinusChain x₀ b ε 0 0)
        (diagTorusBackground k n n 1 0 1) c = τ' c := fun c hc ↦ by
    rw [chainHeight_diagMinusChain_zero hS] at hc
    rw [hτD]
    change readLinkField (planeProj hSΓ) x₀ (diagCoordSeam 0 1 _) c * τ' c = τ' c
    rw [readLinkField_diagCoordSeam_diagMinus_low hS hSΓ _ hm0 hc, one_mul]
  have huD' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε 0) 1 + 0) 1,
      readLinkField (planeProj hSΓ) (diagMinusChain x₀ b ε 0 1)
        (diagTorusBackground k n n 1 0 1) c =
      (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS
        (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε 0) 1 + 0 - 1))) c :=
    fun c hc ↦ by
      rw [hτD]
      change readLinkField (planeProj hSΓ) (x₀ + b • planeCylinderHom S diagMinusNormal)
          (diagCoordSeam 0 1 _) c *
        readLinkField (planeProj hSΓ) (x₀ + b • planeCylinderHom S diagMinusNormal)
          (axisCoordSeam 2 _) c = _
      rw [htrD, readLinkField_diagCoordSeam_diagMinus_high hS hSΓ _ (by omega) hε
        (by rw [hH1 hd0]; exact hm1) hc]
      exact mul_comm _ _
  -- the reads of `C(n)` on the windows of the two slabs
  have huC : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 0 + ε) 1,
      readLinkField (planeProj hSΛ) (diagMinusChain x₀ b ε d 0) τC c = τ' c := fun c hc ↦ by
    rw [chainHeight_diagMinusChain_zero hS] at hc
    change readLinkField (planeProj hSΛ) x₀ (diagCoordSeam 0 1 _) c *
      readLinkField (planeProj hSΛ) x₀ (axisCoordSeam 2 (cubicTorus_dvd n 2)) c = τ' c
    rw [hτ'C, readLinkField_diagCoordSeam_diagMinus_low hS hSΛ _ hm0 hc, one_mul]
  have huC' : ∀ c ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ε
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 1 + 0) 1,
      readLinkField (planeProj hSΛ) (diagMinusChain x₀ b ε d 1) τC c =
      (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS
        (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 1 + 0 - 1))) c :=
    fun c hc ↦ by
      change readLinkField (planeProj hSΛ) (x₀ + b • planeCylinderHom S diagMinusNormal)
          (diagCoordSeam 0 1 _) c *
        readLinkField (planeProj hSΛ) (x₀ + b • planeCylinderHom S diagMinusNormal)
          (axisCoordSeam 2 _) c = _
      rw [htrC, readLinkField_diagCoordSeam_diagMinus_high hS hSΛ _ (by omega) hε
        (by rw [hH1 hd]; exact hm1) hc]
      exact mul_comm _ _
  have hlow : ∀ x, planeHeight hS x ≤ ε + 1 → planeSeamGauge hS
      (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε d) 1 + 0 - 1) x = 1 :=
    fun x hx ↦ by
      rw [hH1 hd]
      unfold planeSeamGauge
      rw [ite_eq_right (by omega)]
  -- the two traces
  have hclC := closing_cubicTorus_diagMinus (k : ℤ)
  have hclD := closing_diagTorus_diagMinus (k : ℤ)
  rw [← hnk] at hclC hclD
  have hgC : planeCylinderHom S ![(n : ℤ), 0, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + d := by
    rw [hddef, ← map_zsmul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  have hgD : planeCylinderHom S ![(k : ℤ), -k, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + 0 := by
    rw [add_zero, ← map_zsmul]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  have hZC := integral_photonFermionWeight_diagMinus_eq_tsum_inner hS hSΛ hfin r w ρ M x₀ hb hε
    hd τC (fun v hv h0 ↦ (hSecC v).2 ⟨hv, h0⟩) hr hw hρ hclC.1 hclC.2 hgC B
  have hZD := integral_photonFermionWeight_diagMinus_eq_tsum_inner hS hSΓ hfin r w ρ M x₀ hb hε
    hd0 (diagTorusBackground k n n 1 0 1) (fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩) hr hw hρ hclD.1
    hclD.2 hgD B
  -- the reflection rules
  have hY0 : ∀ (d' : PlaneCylinder S) (D : ChainSlabVar (planeCylinderHom S) (twoClassOfs ε) hfin
      0 (diagMinusChain x₀ b ε d') twoClass 0), |(fun _ _ ↦ (1 : ℝ)) 0 D| *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (diagMinusChain x₀ b ε d' 1 - diagMinusChain x₀ b ε d' 0) ε D ≤
      1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (1 / 4)
        (diagMinusChain x₀ b ε d' 1 - diagMinusChain x₀ b ε d' 0) ε D := fun d' D ↦ by
    simp only [abs_one, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hD1 : diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd0 (diagTorusBackground k n n 1 0 1) 1 =
      ContinuousLinearMap.adjoint
        (diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd0 (diagTorusBackground k n n 1 0 1) 0) := by
    have h := transferOp_dualKernel_diagMinusChain_one hS hfin (planeProj hSΓ) r w ρ M _ hr hε hb
      (diagMinusChain_one_sub x₀ b ε 0) ((diagMinusChain_two_sub x₀ b ε 0).trans (add_zero _))
      (diagMinusChain_gap x₀ hb hε hd0) (diagMinusChain_oH x₀ b ε hd0)
      (diagMinusChain_Ho x₀ b ε 0) τ' hτ' huD huD' (fun _ ↦ measurable_const) (fun _ ↦ rfl)
      (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one (hY0 0)
    simpa only [Complex.ofReal_one, map_one] using h
  obtain ⟨U, hU, hC1⟩ := exists_transferOp_dualKernel_diagMinusChain_shear hS hfin
    (planeProj hSΛ) r w ρ M τC hd hr (diagMinusChain_one_sub x₀ b ε d)
    (diagMinusChain_two_sub x₀ b ε d) (diagMinusChain_gap x₀ hb hε hd)
    (diagMinusChain_oH x₀ b ε hd) (diagMinusChain_Ho x₀ b ε d) τ' hτ' huC
    (planeSeamGauge_eq_one_or hS _) hlow huC' (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun _ ↦ rfl) (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one (hY0 d)
  simp only [Complex.ofReal_one, map_one] at hC1
  have h0 : diagMinusOp hS hSΛ hfin r w ρ M x₀ hb hε hd τC 0 =
      diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd0 (diagTorusBackground k n n 1 0 1) 0 :=
    diagMinusOp_zero_eq hS hSΛ hSΓ hfin r w ρ M x₀ hb hε hd τC _
      fun c hc ↦ (huC c hc).trans (huD c hc).symm
  -- the cycle of two slabs closed by `U`
  have hHS := tsum_enorm_diagMinusOp_apply_sq_ne_top hS hSΓ hfin r w ρ M x₀ hb hε hd0
    (diagTorusBackground k n n 1 0 1) hr 0 B
  have hWC : (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
      (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli
        w ρ M (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
          axisCoordSeam 2 (cubicTorus_dvd n 2)) u) =
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single μ 1)) r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
          pauli w ρ M τC u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    rw [hτCdef, ← cubicBackground_mul_cubicDiagGauge n hn, photonFermionWeight_mul_gaugeLinkField]
  rw [hWC]
  refine (congrArg (‖·‖ₑ) hZC).trans_le (le_of_le_of_eq ?_ (congrArg (‖·‖ₑ) hZD).symm)
  exact ContinuousLinearMap.enorm_tsum_inner_prod_ofFn_two_le B
    (T := diagMinusOp hS hSΛ hfin r w ρ M x₀ hb hε hd τC)
    (T' := diagMinusOp hS hSΓ hfin r w ρ M x₀ hb hε hd0 (diagTorusBackground k n n 1 0 1))
    (ContinuousLinearMap.norm_le_one_of_mem_unitary hU)
    (hC1.trans (congrArg (fun T ↦ U * ContinuousLinearMap.adjoint T) h0)) h0 hD1 hHS

end Holder

/-! ### The first inequality of [LP1] `eq:slab-partition-chain` -/

section Chain

/-- **The first inequality of [LP1] `eq:slab-partition-chain`: `Z_{C(n)}[1] ≤ Z_{D'(n/2, n, n)}[1]`
for every even `n ≥ 8`** (`n = 2k`; the operation `C(n) → D'(n/2, n, n)` along `ℓ₋` of
`eq:slab-three-untwistings`): `C(n)` with the characters `-1` on `n e₁, n e₂, n e₃`, `D'` with the
characters `-1` on `(n/2) e₋`, `+1` on `n e₊` and `-1` on `n e₃`. The fold Hölder inequality
(`enorm_integral_photonFermionWeight_cubicTorus_diagMinus_le`, `n/2 = 2b + ε`, `ε ∈ {0, 1}`) on the
cylinder of the common cross-section `⟨n e₊, n e₃⟩`, and `Z_{D'}[1] ≥ 0`. -/
theorem integral_photonFermionWeight_cubicTorus_diagMinus_le {n k : ℕ} (hn : n = 2 * k)
    (h8 : 8 ≤ n)
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) u ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 0 1) u := by
  classical
  have hSec : ∀ v, v ∈ planeSection (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))
      diagMinusNormal ↔ v ∈ diagTorus (k : ℤ) (n : ℤ) (n : ℤ) ∧
        diagMinusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage diagMinusNormal_dvd_two hSec
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) diagMinusNormal_dvd_two hfin j
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the dual mirror space
  let _ : MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ((k % 2 : ℕ) : ℤ) c) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ((k % 2 : ℕ) : ℤ) c) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨B⟩⟩ := exists_countable_hilbertBasis_dualMirror (planeCylinderHom _) hfin r
    (twoClassOfs ((k % 2 : ℕ) : ℤ)) (Σ c : Fin 2, Finset (chainMode (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ((k % 2 : ℕ) : ℤ) c) ×ₗ Fin 2))
  have h := enorm_integral_photonFermionWeight_cubicTorus_diagMinus_le hSec hS hfin r w ρ M
    (b := ((k / 2 : ℕ) : ℤ)) (ε := ((k % 2 : ℕ) : ℤ)) hn (by omega) (by omega) (by omega) hr hw
    hρ B
  have hnn : 0 ≤ ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        pauli w ρ M (diagTorusBackground k n n 1 0 1) u :=
    integral_nonneg fun u ↦ photonFermionWeight_nonneg _ _ _ _ _ _ u
  have key : ∀ x y : ℝ, 0 ≤ y → ‖(x : ℂ)‖ₑ ≤ ‖(y : ℂ)‖ₑ → x ≤ y := fun x y hy hxy ↦ by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), abs_of_nonneg hy] at hxy
    exact (le_abs_self x).trans hxy
  exact key _ _ hnn h

/-- **[LP1] `eq:slab-partition-chain`**: for every even `n ≥ 8` (`n = 2k`, `k = n/2`),
`Z_{C(n)}[1] ≤ Z_{D'(n/2, n, n)}[1] ≤ Z_{D(n/2, n, n)}[1] ≤ Z_{C(n/2, 2n, n)}[1]`, the three
operations of `eq:slab-three-untwistings` with constant integrands: `C(n)` with all characters
`-1`; `D'` with `-1` on `(n/2) e₋`, `+1` on `n e₊`, `-1` on `n e₃`; `D` with all characters `-1`;
`C(n/2, 2n, n)` (its second side written `4k = 2n`) with all characters `-1`. The links are
`integral_photonFermionWeight_cubicTorus_diagMinus_le` (along `ℓ₋`),
`integral_photonFermionWeight_diagTorus_diagPlus_le` (along `ℓ₊`) and
`integral_photonFermionWeight_diagTorus_axis_le` (along `x₁`). -/
theorem integral_photonFermionWeight_untwisting_chain {n k : ℕ} (hn : n = 2 * k) (h8 : 8 ≤ n)
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) u) ≤
      (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 0 1) u) ∧
    (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 0 1) u) ≤
      (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 1 1) u) ∧
    (∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 1 1) u) ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(k : ℤ), 4 * k, n])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n]))
          pauli w ρ M (axisCoordSeam 1 (coordTorus_dvd_one k n) *
            axisCoordSeam 2 (coordTorus_dvd_two k n) * axisCoordSeam 0 (coordTorus_dvd_zero k n))
          u := by
  refine ⟨integral_photonFermionWeight_cubicTorus_diagMinus_le hn h8 r w ρ M hr hw hρ,
    integral_photonFermionWeight_diagTorus_diagPlus_le (by omega) ⟨k, by omega⟩ 1 1 r w ρ M hr
      hw hρ, ?_⟩
  subst hn
  exact integral_photonFermionWeight_diagTorus_axis_le (fun _ ↦ mem_planeSection) r w ρ M
    (by omega) hr hw hρ

end Chain

/-! ### [LP1] `prop:slab-pressure` -/

section Pressure

/-- **`C(n)` in the presentation `ℤ³ ⧸ cubicTorus n`**: with the seams of the three coordinates,
`log Z_{C(n)}[1]` is `cubicPressureLog` at the sides `(n, n, n)`. -/
theorem cubicPressureLog_cubicTorus (n : ℕ) [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) :
    cubicPressureLog pauli w ρ M r ![n, n, n] = Real.log (∫ u : Configuration (fun μ ↦
      (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) u) := by
  have : ∀ i, NeZero ((![n, n, n] : Fin 3 → ℕ) i) := fun i ↦ by fin_cases i <;> assumption
  have hΓ : (cubicProjHom ![n, n, n]).ker = cubicTorus (n : ℤ) := by
    rw [ker_cubicProjHom]
    congr 1
    funext i
    fin_cases i <;> rfl
  have key : ∀ (m : ℕ) (a : ℤ), (a : ZMod m) = -1 ↔ (m : ℤ) ∣ a + 1 := fun m a ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg]
  have hτ : ∀ (v : Fin 3 → ℤ) ν, (axisCoordSeam 0 (cubicTorus_dvd n 0) *
      axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2))
        (linkEquiv ((v : (Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)), ν)) =
      if (((![n, n, n] : Fin 3 → ℕ) ν : ℕ) : ℤ) ∣ v ν + 1 then -1 else 1 := by
    intro v ν
    simp only [Pi.mul_apply, axisCoordSeam_linkEquiv, axisCoord_mk, key]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, true_and, zero_ne_one,
        one_ne_zero, false_and, ↓reduceIte, mul_one, mul_ite, mul_neg, Fin.reduceEq, cons_val_zero,
        cons_val_one, Matrix.cons_val] <;>
      exact if_congr Iff.rfl rfl rfl
  rw [cubicPressureLog_eq, toReal_shiftedPartition_photonFermion_zero,
    ← integral_photonFermionWeight_cubicQuotient isHermitian_pauli pauli_mul_add_pauli_mul w ρ M
      ![n, n, n] hΓ _ hτ hr]

/-- **`C(a, 4a, c)` in the presentation `ℤ³ ⧸ frameLattice coordFrame (a, 4a, c)`**: with the
seams of the three coordinates, `log Z_{C(a, 4a, c)}[1]` is `cubicPressureLog` at the sides
`(a, 4a, c)` (the second written `2 (2a)`, the modulus of `coordTorus_dvd_one`). -/
theorem cubicPressureLog_coordTorus (a c : ℕ) [NeZero a] [NeZero c]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) :
    cubicPressureLog pauli w ρ M r ![a, 2 * (2 * a), c] = Real.log (∫ u : Configuration
      (fun μ ↦ (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
        (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (frameLattice coordFrame ![(a : ℤ), 4 * a, c]))
          pauli w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) *
            axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c))
          u) := by
  have ha := NeZero.ne a
  have : ∀ i, NeZero ((![a, 2 * (2 * a), c] : Fin 3 → ℕ) i) := fun i ↦ by
    fin_cases i
    · assumption
    · exact ⟨by simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; omega⟩
    · assumption
  have hΓ : (cubicProjHom ![a, 2 * (2 * a), c]).ker =
      frameLattice coordFrame ![(a : ℤ), 4 * a, c] := by
    rw [ker_cubicProjHom]
    congr 1
    funext i
    fin_cases i <;> simp
    ring
  have key : ∀ (m : ℕ) (b : ℤ), (b : ZMod m) = -1 ↔ (m : ℤ) ∣ b + 1 := fun m b ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_one, add_eq_zero_iff_eq_neg]
  have hτ : ∀ (v : Fin 3 → ℤ) ν, (axisCoordSeam 1 (coordTorus_dvd_one a c) *
      axisCoordSeam 2 (coordTorus_dvd_two a c) * axisCoordSeam 0 (coordTorus_dvd_zero a c))
        (linkEquiv ((v : (Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]), ν)) =
      if (((![a, 2 * (2 * a), c] : Fin 3 → ℕ) ν : ℕ) : ℤ) ∣ v ν + 1 then -1 else 1 := by
    intro v ν
    simp only [Pi.mul_apply, axisCoordSeam_linkEquiv, axisCoord_mk, key]
    fin_cases ν <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, zero_ne_one, one_ne_zero, Nat.cast_mul, Nat.cast_ofNat, false_and, ↓reduceIte,
        Fin.reduceEq, mul_one, true_and, mul_ite, mul_neg, cons_val_zero, cons_val_one,
        Matrix.cons_val] <;>
      exact if_congr Iff.rfl rfl rfl
  rw [cubicPressureLog_eq, toReal_shiftedPartition_photonFermion_zero,
    ← integral_photonFermionWeight_cubicQuotient isHermitian_pauli pauli_mul_add_pauli_mul w ρ M
      ![a, 2 * (2 * a), c] hΓ _ hτ hr]

/-- **[LP1] `prop:slab-pressure`** (LPM1.tex:2049–2068), for every even `n ≥ 8` (`n = 2k`). With
`f = cubicPressure` the pressure of the coordinate tori with all characters `-1` and
`f_∞ = cubicPressureInf` its infimum over the tori of [LP1] (sides `≥ 4`):

* `f` is nonincreasing in each side;
* `f_∞ ∈ ℝ` (the values of `f` are bounded below) and `f → f_∞` as `min_μ n_μ → ∞` (`atTop` on the
  sides);
* `eq:slab-partition-chain`: `Z_{C(n)}[1] ≤ Z_{D'(n/2, n, n)}[1] ≤ Z_{D(n/2, n, n)}[1] ≤
  Z_{C(n/2, 2n, n)}[1]` (`integral_photonFermionWeight_untwisting_chain`, the tori and characters
  stated there; `Z 3` is `C(n/2, 2n, n)` with its second side written `4k = 2n`);
* `eq:slab-pressure-error`: with `Δ(n) = f(n/2, 2n, n) - f(n, n, n)`,
  `0 ≤ Δ(n) ≤ f(n/2, n/2, n/2) - f_∞ → 0`;
* the logarithms of any two partition functions of the chain differ in absolute value by at most
  `n³ Δ(n)`.

The parameters are those of [LP1]: `r > 0`, `w_i > 0`, `M` real; `|ρ| < 1` contains [LP1]'s
`0 < ρ < 1`. -/
theorem cubicPressure_untwisting_chain {n k : ℕ} (hn : n = 2 * k) (h8 : 8 ≤ n)
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) :
    let f := cubicPressure pauli w ρ M r
    let Z : Fin 4 → ℝ := ![
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1))
        r 1, photonFermionWeight (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) pauli w ρ M
          (axisCoordSeam 0 (cubicTorus_dvd n 0) * axisCoordSeam 1 (cubicTorus_dvd n 1) *
            axisCoordSeam 2 (cubicTorus_dvd n 2)) u,
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 0 1) u,
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          pauli w ρ M (diagTorusBackground k n n 1 1 1) u,
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(k : ℤ), 4 * k, n])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n]))
          pauli w ρ M (axisCoordSeam 1 (coordTorus_dvd_one k n) *
            axisCoordSeam 2 (coordTorus_dvd_two k n) * axisCoordSeam 0 (coordTorus_dvd_zero k n))
          u]
    let Δ := f ![n / 2, 2 * n, n] - f ![n, n, n]
    (∀ m : Fin 3 → ℕ, (∀ i, 4 ≤ m i) → ∀ μ,
      AntitoneOn (fun q ↦ f (Function.update m μ q)) (Set.Ici 4)) ∧
    BddBelow (Set.range fun m : {m : Fin 3 → ℕ // ∀ i, 4 ≤ m i} ↦ f m) ∧
    Filter.Tendsto f Filter.atTop (nhds (cubicPressureInf pauli w ρ M r)) ∧
    (Z 0 ≤ Z 1 ∧ Z 1 ≤ Z 2 ∧ Z 2 ≤ Z 3) ∧
    0 ≤ Δ ∧ Δ ≤ f ![n / 2, n / 2, n / 2] - cubicPressureInf pauli w ρ M r ∧
    Filter.Tendsto (fun N : ℕ ↦ f ![N / 2, N / 2, N / 2] - cubicPressureInf pauli w ρ M r)
      Filter.atTop (nhds 0) ∧
    ∀ i j, |Real.log (Z i) - Real.log (Z j)| ≤ (n : ℝ) ^ 3 * Δ := by
  intro f Z Δ
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hw0 : 0 ≤ w 0 := (hw 0).le
  have hwl : 0 ≤ w (Fin.last 3) := (hw _).le
  have hρ2 : ρ ^ 2 ≠ 1 := fun h ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hchain : Z 0 ≤ Z 1 ∧ Z 1 ≤ Z 2 ∧ Z 2 ≤ Z 3 :=
    integral_photonFermionWeight_untwisting_chain hn h8 r w ρ M hr (fun i ↦ (hw i).le) hρ.le
  have hpos : ∀ i, 0 < Z i := fun i ↦ by
    fin_cases i <;> exact integral_photonFermionWeight_pos _ pauli w ρ M _ hr
      pauli_mul_add_pauli_mul hw' hρ2
  have : NeZero k := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (by omega)) 3
  have hf0 : f ![n, n, n] = Real.log (Z 0) / (n : ℝ) ^ 3 := by
    change cubicPressureLog pauli w ρ M r ![n, n, n] / ∏ i, ((![n, n, n] : Fin 3 → ℕ) i : ℝ) = _
    rw [cubicPressureLog_cubicTorus n r w ρ M hr]
    congr 1
    simp [Fin.prod_univ_three]
    ring
  have hm3 : (![n / 2, 2 * n, n] : Fin 3 → ℕ) = ![k, 2 * (2 * k), n] := by
    subst hn
    funext i
    fin_cases i <;> simp
  have hf3 : f ![n / 2, 2 * n, n] = Real.log (Z 3) / (n : ℝ) ^ 3 := by
    change cubicPressureLog pauli w ρ M r ![n / 2, 2 * n, n] /
      ∏ i, ((![n / 2, 2 * n, n] : Fin 3 → ℕ) i : ℝ) = _
    rw [hm3, cubicPressureLog_coordTorus k n r w ρ M hr]
    congr 1
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.prod_univ_three, Fin.isValue, cons_val_zero,
      cons_val_one, Nat.cast_mul, Nat.cast_ofNat, Matrix.cons_val]
    subst hn
    push_cast
    ring
  have hlo : ∀ i, Real.log (Z 0) ≤ Real.log (Z i) := fun i ↦ Real.log_le_log (hpos 0) (by
    fin_cases i
    exacts [le_rfl, hchain.1, hchain.1.trans hchain.2.1,
      hchain.1.trans (hchain.2.1.trans hchain.2.2)])
  have hhi : ∀ i, Real.log (Z i) ≤ Real.log (Z 3) := fun i ↦ Real.log_le_log (hpos i) (by
    fin_cases i
    exacts [hchain.1.trans (hchain.2.1.trans hchain.2.2), hchain.2.1.trans hchain.2.2,
      hchain.2.2, le_rfl])
  have hΔ : (n : ℝ) ^ 3 * Δ = Real.log (Z 3) - Real.log (Z 0) := by
    change (n : ℝ) ^ 3 * (f ![n / 2, 2 * n, n] - f ![n, n, n]) = _
    rw [hf0, hf3]
    field_simp
  refine ⟨fun m hm μ p hp q hq hpq ↦ ?_,
    bddBelow_cubicPressure (M := M) isHermitian_pauli pauli_mul_add_pauli_mul hw' hw0 hwl hρ hr,
    tendsto_cubicPressure_atTop (M := M) isHermitian_pauli pauli_mul_add_pauli_mul hw' hw0 hwl hρ
      hr, hchain, ?_,
    cubicPressureError_le (M := M) isHermitian_pauli pauli_mul_add_pauli_mul hw' hw0 hwl hρ hr
      (by omega), ?_, fun i j ↦ ?_⟩
  · refine cubicPressure_antitone (M := M) isHermitian_pauli pauli_mul_add_pauli_mul hw' hw0 hwl
      hρ hr (m := Function.update m μ p) (m' := Function.update m μ q) (fun i ↦ ?_) fun i ↦ ?_
    · rcases eq_or_ne i μ with rfl | h
      · rw [Function.update_self]
        exact le_trans (by norm_num) hp
      · rw [Function.update_of_ne h]
        exact le_trans (by norm_num) (hm i)
    · rcases eq_or_ne i μ with rfl | h
      · rw [Function.update_self, Function.update_self]
        exact hpq
      · rw [Function.update_of_ne h, Function.update_of_ne h]
  · have h : 0 ≤ (n : ℝ) ^ 3 * Δ := by
      rw [hΔ]
      exact sub_nonneg.2 (hlo 3)
    exact nonneg_of_mul_nonneg_right h hn3
  · have h := (tendsto_cubicPressure_of_tendsto (σ := pauli) (M := M) isHermitian_pauli
      pauli_mul_add_pauli_mul hw' hw0 hwl hρ hr (l := Filter.atTop)
      (m := fun N : ℕ ↦ ![N / 2, N / 2, N / 2]) fun j ↦ by
        fin_cases j <;> exact Nat.tendsto_div_const_atTop two_ne_zero).sub_const
      (cubicPressureInf pauli w ρ M r)
    rwa [sub_self] at h
  · rw [hΔ, abs_sub_le_iff]
    constructor <;> linarith [hlo i, hlo j, hhi i, hhi j]

/-- The cubic sublattice `cubicTorus (2abc)` of the periods of `D(a, b, c)`. -/
theorem cubicTorus_le_diagTorus (a b c : ℕ) :
    cubicTorus ((2 * a * b * c : ℕ) : ℤ) ≤ diagTorus (a : ℤ) (b : ℤ) (c : ℤ) := fun x hx ↦ by
  obtain ⟨h0, h1, h2⟩ := mem_cubicTorus_iff.1 hx
  refine mem_diagTorus.2 ⟨(Dvd.intro ((b : ℤ) * c) ?_).trans (dvd_sub h0 h1),
    (Dvd.intro ((a : ℤ) * c) ?_).trans (dvd_add h0 h1),
    (Dvd.intro (2 * (a : ℤ) * b) ?_).trans h2⟩ <;> push_cast <;> ring

/-- The cubic sublattice `cubicTorus (4ac)` of the periods of `C(a, 4a, c)`. -/
theorem cubicTorus_le_coordTorus (a c : ℕ) :
    cubicTorus ((4 * a * c : ℕ) : ℤ) ≤ frameLattice coordFrame ![(a : ℤ), 4 * a, c] :=
  fun x hx ↦ by
  obtain ⟨h0, h1, h2⟩ := mem_cubicTorus_iff.1 hx
  refine mem_coordTorus_iff.2 ⟨(Dvd.intro (4 * (c : ℤ)) ?_).trans h0,
    (Dvd.intro (c : ℤ) ?_).trans h1, (Dvd.intro (4 * (a : ℤ)) ?_).trans h2⟩ <;>
    push_cast <;> ring

/-- **`Δ(n) → 0` along the even sides** ([LP1] `eq:slab-pressure-error`): the squeeze
`0 ≤ Δ(2k) ≤ f(k, k, k) - f_∞ → 0` of `cubicPressure_untwisting_chain` at every `n = 2k ≥ 8`,
whose tori are finite (`finite_quotient_of_cubicTorus_le`, `cubicTorus_le_diagTorus`,
`cubicTorus_le_coordTorus`). -/
theorem tendsto_cubicPressure_untwisting (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) :
    Filter.Tendsto (fun k : ℕ ↦ cubicPressure pauli w ρ M r ![2 * k / 2, 2 * (2 * k), 2 * k] -
      cubicPressure pauli w ρ M r ![2 * k, 2 * k, 2 * k]) Filter.atTop (nhds 0) := by
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hw0 : 0 ≤ w 0 := (hw 0).le
  have hwl : 0 ≤ w (Fin.last 3) := (hw _).le
  have hX := (tendsto_cubicPressure_of_tendsto (σ := pauli) (M := M) isHermitian_pauli
    pauli_mul_add_pauli_mul hw' hw0 hwl hρ hr (l := Filter.atTop)
    (m := fun k : ℕ ↦ ![2 * k / 2, 2 * k / 2, 2 * k / 2]) fun j ↦ by
      fin_cases j <;>
        exact Filter.tendsto_id.congr fun k ↦ (Nat.mul_div_cancel_left k two_pos).symm).sub_const
    (cubicPressureInf pauli w ρ M r)
  rw [sub_self] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hX ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with k hk
    have : NeZero (2 * k) := ⟨by omega⟩
    have : NeZero (2 * k * (2 * k) * (2 * k)) := ⟨by positivity⟩
    have : NeZero (4 * k * (2 * k)) := ⟨by positivity⟩
    have := finite_quotient_of_cubicTorus_le (L := 2 * k) le_rfl
    have := finite_quotient_of_cubicTorus_le (cubicTorus_le_diagTorus k (2 * k) (2 * k))
    have := finite_quotient_of_cubicTorus_le (cubicTorus_le_coordTorus k (2 * k))
    classical
    let _ := Fintype.ofFinite ((Fin 3 → ℤ) ⧸ cubicTorus ((2 * k : ℕ) : ℤ))
    let _ := Fintype.ofFinite ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) ((2 * k : ℕ) : ℤ) ((2 * k : ℕ) : ℤ))
    let _ := Fintype.ofFinite ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(k : ℤ), 4 * k, ((2 * k : ℕ) : ℤ)])
    exact (cubicPressure_untwisting_chain (n := 2 * k) (k := k) rfl (by omega) r w ρ M hr hw
      hρ).2.2.2.2.1
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact cubicPressureError_le (M := M) isHermitian_pauli pauli_mul_add_pauli_mul hw' hw0 hwl hρ hr
      (N := 2 * k) (by omega)

end Pressure

end AbelianGauge
