/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# The block renormalization transformation of a lattice gauge field

The block average `blockAverage` takes the principal logarithm `cfc Complex.log` of the transports
around the loops of the double-contour average. The principal logarithm is continuous on the slit
plane `ℂ ∖ (-∞, 0]`, so the block average is continuous on the **domain**
`blockAverageDomain e L y μ` of fields for which every such loop has spectrum in the slit plane
(`continuousOn_blockAverage`); for a unitary loop this says that `-1` is not an eigenvalue, and it
holds whenever the loop is within `1` of the unit (`spectrum_subset_slitPlane_of_norm_sub_one_lt`).
The domain is open (`isOpen_blockAverageDomain`, by upper hemicontinuity of the spectrum) and
gauge invariant (`gaugeTransform_mem_blockAverageDomain_iff`: the loops are conjugated by the
frame at the block centre). On the torus `(ℤ/LN)^ι` the block-averaging map `torusBlockAverageMap`
is continuous on the intersection `torusBlockAverageDomain L N` of the domains of the coarse
links, hence almost everywhere measurable for every measure restricted to it
(`aemeasurable_torusBlockAverageMap`).

**The renormalization transformation** (`blockTransform ν D M ρ`, T. Bałaban, CMP 109 (1987),
(0.13), (0.17)). For a block-averaging map `M` from fine configurations with values in a group `G`
to coarse configurations with values in a group `H`, a domain `D` and a density `ρ ≥ 0` of fine
configurations with respect to the product prior `ν^L`,

  `T ρ = (ρ · 1_D · ν^L) ∘ M⁻¹`,

the image under `M` of the measure with density `ρ` on `D`: the kernel `∏_c δ(Ū(c) V(c)⁻¹)` of
(0.17) is the push-forward, never a density. For `M` almost everywhere measurable on `D`:
* `lintegral_blockTransform`: `∫ F d(Tρ) = ∫_D ρ (F ∘ M) dν^L` for measurable `F ≥ 0`
  ((0.13) with `t(V, U) = δ(M U, V)`);
* `blockTransform_apply_univ`: its total mass is `∫_D ρ dν^L`;
* `map_gaugeTransform_blockTransform`: for a bi-invariant `ν`, `D` and `ρ` gauge invariant and
  `M` moving a gauge transformation `u` of the fine torus to `π ∘ u` at the block centres, for a
  homomorphism `π : G →* H`, `Tρ` is invariant under every coarse gauge transformation `π ∘ v`;
* `blockTransform_prod_mul_of_covariant`: (0.16), the Faddeev–Popov insertion of the normalised
  gauge-fixing product `∏_x f (W x U) / z` of contour variables moved by the frame at `x` alone
  leaves `Tρ` unchanged when `ρ` is invariant under the gauge transformations equal to `1` at the
  block centres; so is `M`, which they move by the identity of the coarse torus. Apply
  `lintegral_prod_mul_eq_lintegral`.
* `blockTransform_absolutelyContinuous`: if `M` intertwines transformations of the fine fields
  preserving `ν^L` and `D` with the right translations of the coarse field, then `Tρ` is
  absolutely continuous with respect to the product Haar measure of the coarse torus. For the
  block averages (0.4) and (0.12) no such transformations exist on single coarse links; absolute
  continuity for densities carrying the small-field cutoff is proved through the face links
  (`AbsoluteContinuity.lean`, `AbsoluteContinuityBarycentric.lean`);
* `blockTransformDensity`, `blockTransformAction`: the density `d(Tρ)/dνH^{coarse}` and the
  effective action `A_{k+1} = log (d(Tρ)/dνH^{coarse})` with values in `EReal`, with
  `Tρ = νH^{coarse}.withDensity (exp A_{k+1})` when `Tρ ≪ νH^{coarse}`
  (`blockTransform_eq_withDensity_density`) and coarse gauge invariance almost everywhere
  (`blockTransformDensity_gaugeTransform_ae`).
With the double-contour average (0.4) on its domain this is `torusBlockTransform`
(`lintegral_torusBlockTransform`, `torusBlockTransform_apply_univ`,
`map_gaugeTransform_torusBlockTransform`, `torusBlockTransform_prod_mul_of_covariant`, and with the
axial contours `torusBlockTransform_prod_mul`).

**Small fields** (CMP 109 (1.2)). `smallPlaquetteSet e ε` is the set of fields whose plaquette
holonomies are within `ε` of `1` (`ε = ε₀ η²` in (1.2)); it is open and gauge invariant. The
current condition `|J| < ε₀` of (1.2) needs the operator `D_U` of CMP 99, not formalized here.
-/

@[expose] public section

open MeasureTheory Function Complex Set
open scoped ENNReal

namespace LatticeGauge

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

/-- An element within `1` of the unit has spectrum in the slit plane `ℂ ∖ (-∞, 0]`. -/
theorem spectrum_subset_slitPlane_of_norm_sub_one_lt {a : A} (ha : ‖a - 1‖ < 1) :
    spectrum ℂ a ⊆ slitPlane := by
  nontriviality A
  intro z hz
  have h₁ : z - 1 ∈ spectrum ℂ (a - algebraMap ℂ A 1) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.mem_sub.2 ⟨z, hz, 1, rfl, rfl⟩
  rw [map_one] at h₁
  have h₂ := (spectrum.norm_le_norm_of_mem h₁).trans_lt ha
  have h₃ : |z.re - 1| < 1 := by
    simpa using (abs_re_le_norm (z - 1)).trans_lt h₂
  exact mem_slitPlane_iff.2 (Or.inl (by linarith [(abs_lt.1 h₃).1]))

/-! ### The domain of the block average -/

section Domain

/-- **The domain of the block average** on the coarse link from `y` in the direction `μ`: every
loop of the double-contour average has spectrum in the slit plane `ℂ ∖ (-∞, 0]`, on which the
principal logarithm is continuous. -/
def blockAverageDomain [AddGroup X] (e : ι → X) (L : ℕ) (y : X) (μ : ι) :
    Set (LatticeLink X ι → unitary A) :=
  {U | ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
    spectrum ℂ ((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A) ⊆ slitPlane}

theorem isOpen_blockAverageDomain [AddGroup X] (e : ι → X) (L : ℕ) (y : X) (μ : ι) :
    IsOpen (blockAverageDomain (A := A) e L y μ) := by
  have hS : IsOpen (spectrum ℂ ⁻¹' Iic slitPlane : Set A) :=
    upperHemicontinuous_iff_isOpen_preimage_Iic.1 (upperHemicontinuous_spectrum ℂ A) _
      isOpen_slitPlane
  have hS' (w : List (ι × Bool)) : IsOpen {U : LatticeLink X ι → unitary A |
      spectrum ℂ ((pathHolonomy e U y w : unitary A) : A) ⊆ slitPlane} :=
    hS.preimage (continuous_subtype_val.comp (continuous_pathHolonomy y w))
  simp only [blockAverageDomain, ofPred_forall]
  exact isOpen_biInter_finset fun n _ ↦ isOpen_biInter_finset fun Γ _ ↦
    isOpen_biInter_finset fun Γ' _ ↦ hS' _

/-- **The generator of the block average is continuous on its domain.** -/
theorem continuousOn_blockAverageGenerator [AddGroup X] (e : ι → X) (L : ℕ) (y : X) (μ : ι) :
    ContinuousOn (fun U ↦ blockAverageGenerator (A := A) e L U y μ)
      (blockAverageDomain e L y μ) := by
  have hlog : ContinuousOn Complex.log slitPlane := fun z hz ↦
    (continuousAt_clog hz).continuousWithinAt
  have hloop {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)}
      (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) :
      ContinuousOn (fun U : LatticeLink X ι → unitary A ↦ cfc Complex.log
        ((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A))
        (blockAverageDomain e L y μ) :=
    ContinuousOn.cfc_of_mem_nhdsSet Complex.log
      (isOpen_slitPlane.mem_nhdsSet.2 (iUnion₂_subset fun U hU ↦ hU n hn Γ hΓ Γ' hΓ'))
      (continuous_subtype_val.comp (continuous_pathHolonomy y _)).continuousOn
      (fun U _ ↦ Unitary.coe_isStarNormal _) hlog
  exact continuousOn_finsetSum _ fun n hn ↦ (continuousOn_finsetSum _ fun Γ hΓ ↦
    (continuousOn_finsetSum _ fun Γ' hΓ' ↦
      ((hloop hn hΓ hΓ').const_smul I).neg.const_smul _).const_smul _).const_smul _

/-- **The block average is continuous on its domain.** -/
theorem continuousOn_blockAverage [AddGroup X] (e : ι → X) (L : ℕ) (y : X) (μ : ι) :
    ContinuousOn (fun U ↦ blockAverage (A := A) e L U y μ) (blockAverageDomain e L y μ) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ((NormedSpace.exp_continuous.comp_continuousOn
    ((continuousOn_blockAverageGenerator e L y μ).const_smul I)).mul
    (continuous_subtype_val.comp (continuous_pathHolonomy (e := e) y
      (List.replicate L (μ, true)))).continuousOn).congr fun U _ ↦ ?_
  simp [blockAverage, selfAdjoint.expUnitary_coe]

/-- **The domain is gauge invariant**: the loops are conjugated by the frame at the centre. -/
theorem gaugeTransform_mem_blockAverageDomain_iff [AddCommGroup X] {e : ι → X} {L : ℕ} {y : X}
    {μ : ι} (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈ blockAverageDomain e L y μ ↔
      U ∈ blockAverageDomain e L y μ := by
  have h (n : ι → ℤ) (Γ Γ' : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n)
      (hΓ' : Γ' ∈ contourFamily n) :
      spectrum ℂ ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) y
        (blockLoopWord L μ Γ Γ') : unitary A) : A) =
      spectrum ℂ ((pathHolonomy e U y (blockLoopWord L μ Γ Γ') : unitary A) : A) := by
    rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ']
    exact spectrum.units_conjugate (u := Unitary.toUnits (u y))
  simp only [blockAverageDomain, mem_ofPred_eq]
  constructor
  · intro hU n hn Γ hΓ Γ' hΓ'
    rw [← h n Γ Γ' hΓ hΓ']
    exact hU n hn Γ hΓ Γ' hΓ'
  · intro hU n hn Γ hΓ Γ' hΓ'
    rw [h n Γ Γ' hΓ hΓ']
    exact hU n hn Γ hΓ Γ' hΓ'

end Domain

/-! ### The block-averaging map of the torus -/

section Torus

variable {L N : ℕ}

/-- **The domain of the block-averaging map of the torus**: the domains of the block averages of
all coarse links. -/
def torusBlockAverageDomain (L N : ℕ) : Set (LatticeLink (ι → ZMod (L * N)) ι → unitary A) :=
  ⋂ c : LatticeLink (ι → ZMod N) ι,
    blockAverageDomain (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir

theorem isOpen_torusBlockAverageDomain [NeZero N] :
    IsOpen (torusBlockAverageDomain (ι := ι) (A := A) L N) :=
  isOpen_iInter_of_finite fun _ ↦ isOpen_blockAverageDomain _ _ _ _

/-- **The block-averaging map of the torus is continuous on its domain.** -/
theorem continuousOn_torusBlockAverageMap :
    ContinuousOn (torusBlockAverageMap (ι := ι) (A := A) L N) (torusBlockAverageDomain L N) :=
  continuousOn_pi.2 fun c ↦ (continuousOn_blockAverage _ _ _ _).mono (iInter_subset _ c)

theorem gaugeTransform_mem_torusBlockAverageDomain_iff (u : (ι → ZMod (L * N)) → unitary A)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
      torusBlockAverageDomain L N ↔ U ∈ torusBlockAverageDomain L N := by
  simp only [torusBlockAverageDomain, mem_iInter, gaugeTransform_mem_blockAverageDomain_iff]

end Torus

/-! ### The renormalization transformation -/

/-! ### The block renormalization transformation -/

section BlockTransform

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The block renormalization transformation** with a block-averaging map `M` on a domain `D`
(CMP 109 (0.13), (0.17)): the image under `M` of the measure with density `ρ` with respect to the
product prior `ν^L` restricted to `D`. Fine fields take values in a group `G`, coarse fields in a
group `H`: `G = H = U(n)` for unitary fields, and `G = SU(n)`, `H = U(n)` for special unitary
fields averaged with the principal logarithm. The kernel `∏_c δ(M(U)(c) V(c)⁻¹)` of (0.17) is this
push-forward, never a density. -/
noncomputable def blockTransform (ν : Measure G)
    (D : Set (LatticeLink (ι → ZMod (L * N)) ι → G))
    (M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H)
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → H) :=
  (((Measure.pi fun _ ↦ ν).restrict D).withDensity ρ).map M

variable (ν : Measure G) {D : Set (LatticeLink (ι → ZMod (L * N)) ι → G)}
  {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H}
  {ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞}

omit [Group G] [Group H] in
/-- **Expectations under the transformed measure** (0.13): `∫ F d(Tρ) = ∫_D ρ (F ∘ M) dν^L`. -/
theorem lintegral_blockTransform (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hρ : Measurable ρ) {F : (LatticeLink (ι → ZMod N) ι → H) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ V, F V ∂blockTransform ν D M ρ = ∫⁻ U in D, ρ U * F (M U) ∂Measure.pi fun _ ↦ ν := by
  rw [blockTransform, lintegral_map' hF.aemeasurable
    (hM.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hρ.aemeasurable (hF.comp_aemeasurable hM)

omit [Group G] [Group H] in
/-- **Total mass of the transformed measure**: `(Tρ)(everything) = ∫_D ρ dν^L`. -/
theorem blockTransform_apply_univ (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hρ : Measurable ρ) :
    blockTransform ν D M ρ univ = ∫⁻ U in D, ρ U ∂Measure.pi fun _ ↦ ν := by
  simpa using lintegral_blockTransform ν hM hρ (F := fun _ ↦ 1) measurable_const

omit [Group G] [Group H] in
/-- The transformed measure is finite when `ρ` has finite integral over `D`. -/
theorem isFiniteMeasure_blockTransform (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hρ : Measurable ρ) (hfin : ∫⁻ U in D, ρ U ∂(Measure.pi fun _ ↦ ν) ≠ ∞) :
    IsFiniteMeasure (blockTransform ν D M ρ) :=
  ⟨by rw [blockTransform_apply_univ ν hM hρ]; exact hfin.lt_top⟩

omit [Group G] in
/-- **Absolute continuity of the renormalization transformation from intertwining.** Let `ν` be a
finite measure on `G` and `νH` a Haar probability on a compact group `H`. Suppose that for every
coarse field `g` there is a transformation `Φ g` of the fine fields preserving `ν^L` and the
domain `D`, with `M (Φ g U) = M U * g` on `D`. Then the image of `ν^L` restricted to `D` under `M`
is a right-invariant finite measure on the compact group of coarse fields, hence a multiple of its
Haar measure `νH^{coarse}` (`MeasureTheory.Measure.exists_eq_smul_of_isMulRightInvariant`), and
`Tρ ≪ νH^{coarse}` for every density `ρ`. -/
theorem blockTransform_absolutelyContinuous [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [BorelSpace H] [SecondCountableTopology H] [IsFiniteMeasure ν]
    (νH : Measure H) [IsProbabilityMeasure νH] [νH.IsHaarMeasure] (hD : MeasurableSet D)
    (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (Φ : (LatticeLink (ι → ZMod N) ι → H) →
      (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod (L * N)) ι → G)
    (hΦ : ∀ g, MeasurePreserving (Φ g) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν))
    (hΦD : ∀ g, Φ g ⁻¹' D = D) (hMΦ : ∀ g, ∀ U ∈ D, M (Φ g U) = M U * g) :
    blockTransform ν D M ρ ≪ Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ νH := by
  set P := (Measure.pi fun _ ↦ ν).restrict D
  have hPΦ (g : LatticeLink (ι → ZMod N) ι → H) : MeasurePreserving (Φ g) P P := by
    have h := (hΦ g).restrict_preimage hD
    rwa [hΦD g] at h
  have hright : (P.map M).IsMulRightInvariant := ⟨fun g ↦ by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_mul_const g).aemeasurable hM]
    have hae : (· * g) ∘ M =ᵐ[P] M ∘ Φ g := by
      filter_upwards [ae_restrict_mem hD] with U hU
      simp [hMΦ g U hU]
    rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable
      (by rw [(hPΦ g).map_eq]; exact hM) (hPΦ g).measurable.aemeasurable, (hPΦ g).map_eq]⟩
  have hac : P.map M ≪ Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ νH :=
    Measure.absolutelyContinuous_of_isMulRightInvariant _ _
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  have hPB : P (M ⁻¹' B) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hM hB]
    exact hac hB0
  rw [blockTransform, Measure.map_apply_of_aemeasurable
    (hM.mono_ac (withDensity_absolutelyContinuous _ _)) hB]
  exact withDensity_absolutelyContinuous P ρ hPB

/-- **Gauge invariance of the renormalization transformation.** Let `ν` be left- and
right-invariant, `D` and the density `ρ` invariant under every gauge transformation of the fine
torus, and `M` move a gauge transformation `u` of the fine torus to the coarse gauge
transformation `π ∘ u` restricted to the block centres, for a homomorphism `π : G →* H`. Then
`Tρ` is invariant under every coarse gauge transformation `π ∘ v`: `v` is the restriction to the
centres of the fine gauge transformation `v ∘ torusBlockIndex`. -/
theorem map_gaugeTransform_blockTransform [MeasurableMul G] [MeasurableMul H] [SigmaFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (π : G →* H) (hD : MeasurableSet D)
    (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hDu : ∀ u U, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ D ↔
      U ∈ D)
    (hMu : ∀ u U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (π ∘ u ∘ torusBlockCenter L N) (M U))
    (hρ : Measurable ρ)
    (hρu : ∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      ρ U) (v : (ι → ZMod N) → G) :
    (blockTransform ν D M ρ).map
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (π ∘ v)) =
      blockTransform ν D M ρ := by
  classical
  set μ' := ((Measure.pi fun _ ↦ ν).restrict D).withDensity ρ
  set u : (ι → ZMod (L * N)) → G := v ∘ torusBlockIndex L N
  set T := gaugeTransform (G := G) LatticeLink.site
    (LatticeLink.target (Pi.single · (1 : ZMod (L * N)))) u with hT_def
  have hv : π ∘ u ∘ torusBlockCenter L N = π ∘ v := by
    ext1 z
    simp [u, torusBlockIndex_torusBlockCenter]
  have hT : Measurable T := measurable_gaugeTransform _ _ u
  -- the fine gauge transformation preserves `μ'`
  have hg : Measurable (D.indicator ρ) := hρ.indicator hD
  have hgu (U : LatticeLink (ι → ZMod (L * N)) ι → G) :
      D.indicator ρ (T U) = D.indicator ρ U := by
    rw [indicator_apply, indicator_apply, hT_def, hDu, hρu]
  have hpres := measurePreserving_gaugeTransform (L := LatticeLink (ι → ZMod (L * N)) ι)
    LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν u
  have hinv : μ'.map T = μ' := by
    simp only [μ', ← withDensity_indicator hD]
    ext s hs
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
    calc ∫⁻ U in T ⁻¹' s, D.indicator ρ U ∂(Measure.pi fun _ ↦ ν)
        = ∫⁻ U in T ⁻¹' s, D.indicator ρ (T U) ∂(Measure.pi fun _ ↦ ν) := by
          simp only [hgu]
      _ = ∫⁻ U in s, D.indicator ρ U ∂(Measure.pi fun _ ↦ ν) := by
          rw [← setLIntegral_map hs hg hT, hpres.map_eq]
  have hM' : AEMeasurable M μ' := hM.mono_ac (withDensity_absolutelyContinuous _ _)
  have hcomm : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (π ∘ v) ∘ M =
      M ∘ T := by
    ext1 U
    rw [comp_apply, comp_apply, hT_def, hMu, hv]
  rw [blockTransform, AEMeasurable.map_map_of_aemeasurable
      (measurable_gaugeTransform _ _ (π ∘ v)).aemeasurable hM', hcomm,
    ← AEMeasurable.map_map_of_aemeasurable (by rw [hinv]; exact hM') hT.aemeasurable, hinv]

/-- **Gauge fixing inside the renormalization transformation** (CMP 109 (0.15)–(0.16)). Let `ν`
be a left- and right-invariant probability, `f ≥ 0` with `z = ∫ f dν ≠ 0`, `D` and `M` as in
`map_gaugeTransform_blockTransform`, and `ρ` invariant under the gauge transformations equal to
`1` at the block centres. Let the contour variables `W x`, for the sites `x` that are not
centres, be measurable and moved by the frame at `x` alone under these gauge transformations.
Multiplying `ρ` by `∏_x f (W x U) / z` does not change `Tρ`. -/
theorem blockTransform_prod_mul_of_covariant [MeasurableMul₂ G] [MeasurableInv G]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (π : G →* H)
    (hD : MeasurableSet D) (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hDu : ∀ u U, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ D ↔
      U ∈ D)
    (hMu : ∀ u U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (π ∘ u ∘ torusBlockCenter L N) (M U))
    (W : (ι → ZMod (L * N)) → (LatticeLink (ι → ZMod (L * N)) ι → G) → G)
    (hWm : ∀ x, Measurable (W x))
    (hW : ∀ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) →
      ∀ x ∉ Finset.univ.image (torusBlockCenter L N), ∀ U,
        W x (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          W x U * (u x)⁻¹)
    {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    (hρ : Measurable ρ)
    (hρu : ∀ u : (ι → ZMod (L * N)) → G, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) :
    blockTransform ν D M (fun U ↦ ENNReal.ofReal
        (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ, f (W x U) / ∫ g, f g ∂ν) * ρ U) =
      blockTransform ν D M ρ := by
  classical
  set R := Finset.univ.image (torusBlockCenter (ι := ι) L N)
  set g : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞ := fun U ↦ ENNReal.ofReal
    (∏ x ∈ Rᶜ, f (W x U) / ∫ g, f g ∂ν)
  have hR (u : (ι → ZMod (L * N)) → G) (hu : ∀ r ∈ R, u r = 1) (z : ι → ZMod N) :
      u (torusBlockCenter L N z) = 1 :=
    hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    (Finset.measurable_prod _ fun x _ ↦ (hf.comp (hWm x)).div_const _)
  ext B hB
  have hB1 : Measurable (B.indicator (1 : (LatticeLink (ι → ZMod N) ι → H) → ℝ≥0∞)) :=
    measurable_one.indicator hB
  have key {ρ' : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞} (hρ' : Measurable ρ') :
      blockTransform ν D M ρ' B =
        ∫⁻ U, D.indicator (fun U ↦ ρ' U * B.indicator 1 (M U)) U ∂Measure.pi fun _ ↦ ν := by
    rw [← lintegral_indicator_one hB, lintegral_blockTransform ν hM hρ' hB1,
      lintegral_indicator hD]
  change blockTransform ν D M (fun U ↦ g U * ρ U) B = _
  rw [key (ρ' := fun U ↦ g U * ρ U) (hgm.mul hρ), key hρ]
  have hpt (U : LatticeLink (ι → ZMod (L * N)) ι → G) :
      D.indicator (fun U ↦ g U * ρ U * B.indicator 1 (M U)) U =
        g U * D.indicator (fun U ↦ ρ U * B.indicator 1 (M U)) U := by
    by_cases hU : U ∈ D <;> simp [indicator, hU]
  simp only [hpt]
  refine lintegral_prod_mul_eq_lintegral LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν
    R W hWm (fun u hu x hx U ↦ hW u (hR u hu) x hx U) hf hf₀ hz
    ((aemeasurable_indicator_iff hD).2 (hρ.aemeasurable.mul
      (hB1.comp_aemeasurable hM))) fun u hu U ↦ ?_
  have hu1 : π ∘ u ∘ torusBlockCenter L N = 1 := funext fun z ↦ by simp [hR u hu z]
  have hMU : M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      M U := by
    rw [hMu, hu1, gaugeTransform_one]
  simp only [indicator, hDu, hρu u (hR u hu), hMU, Pi.one_apply]

/-! #### The density and the effective action -/

/-- **The density of the renormalization transformation** with respect to the product prior
`νH^{coarse}` of the coarse torus: the Radon–Nikodym derivative `d(Tρ)/dνH^{coarse}`. It is the
density of `Tρ` when `Tρ ≪ νH^{coarse}` (`blockTransform_eq_withDensity_density`), and of its
absolutely continuous part in general. -/
noncomputable def blockTransformDensity (νH : Measure H) (ν : Measure G)
    (D : Set (LatticeLink (ι → ZMod (L * N)) ι → G))
    (M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H)
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞) :
    (LatticeLink (ι → ZMod N) ι → H) → ℝ≥0∞ :=
  (blockTransform ν D M ρ).rnDeriv (Measure.pi fun _ ↦ νH)

/-- **The effective action** `A_{k+1} = log (d(Tρ)/dνH^{coarse})` (CMP 109 (0.17), where
`exp A_{k+1}` is the integral of the fine Boltzmann factor over the fibre of `V`), with values in
`EReal`: `⊥` where the density vanishes, `⊤` where it is infinite, so that `exp A_{k+1}` is the
density (`exp_blockTransformAction`). The normalisation `N_k` of (0.17), the value at `V = 1`,
needs a version of the density defined at every point and is not included. -/
noncomputable def blockTransformAction (νH : Measure H) (ν : Measure G)
    (D : Set (LatticeLink (ι → ZMod (L * N)) ι → G))
    (M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → H)
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞) (V : LatticeLink (ι → ZMod N) ι → H) :
    EReal :=
  ENNReal.log (blockTransformDensity νH ν D M ρ V)

omit [Group G] [Group H] in
theorem exp_blockTransformAction (νH : Measure H) (V : LatticeLink (ι → ZMod N) ι → H) :
    EReal.exp (blockTransformAction νH ν D M ρ V) = blockTransformDensity νH ν D M ρ V :=
  ENNReal.exp_log _

omit [Group G] [Group H] in
/-- **The transformed measure has the density `exp A_{k+1}`** when it is absolutely continuous
with respect to `νH^{coarse}`. -/
theorem blockTransform_eq_withDensity_density (νH : Measure H) [SigmaFinite νH]
    [SigmaFinite (blockTransform ν D M ρ)]
    (hac : blockTransform ν D M ρ ≪ Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ νH) :
    blockTransform ν D M ρ = (Measure.pi fun _ ↦ νH).withDensity
      fun V ↦ EReal.exp (blockTransformAction νH ν D M ρ V) := by
  simp only [exp_blockTransformAction]
  exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm

/-- **Coarse gauge invariance of the density and of the effective action**: under the hypotheses
of `map_gaugeTransform_blockTransform`, a bi-invariant `νH` and `∫_D ρ dν^L < ∞`, the density of
`Tρ` is invariant under every coarse gauge transformation `π ∘ v`, `νH^{coarse}`-almost
everywhere; so is `A_{k+1}`. -/
theorem blockTransformDensity_gaugeTransform_ae [MeasurableMul G] [MeasurableMul₂ H]
    [MeasurableInv H] [SigmaFinite ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (νH : Measure H) [SigmaFinite νH] [νH.IsMulLeftInvariant] [νH.IsMulRightInvariant]
    (π : G →* H) (hD : MeasurableSet D)
    (hM : AEMeasurable M ((Measure.pi fun _ ↦ ν).restrict D))
    (hDu : ∀ u U, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈ D ↔
      U ∈ D)
    (hMu : ∀ u U, M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (π ∘ u ∘ torusBlockCenter L N) (M U))
    (hρ : Measurable ρ)
    (hρu : ∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      ρ U) (hfin : ∫⁻ U in D, ρ U ∂(Measure.pi fun _ ↦ ν) ≠ ∞) (v : (ι → ZMod N) → G) :
    (fun V ↦ blockTransformDensity νH ν D M ρ
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (π ∘ v) V)) =ᵐ[
      Measure.pi fun _ ↦ νH] blockTransformDensity νH ν D M ρ ∧
    (fun V ↦ blockTransformAction νH ν D M ρ
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (π ∘ v) V)) =ᵐ[
      Measure.pi fun _ ↦ νH] blockTransformAction νH ν D M ρ := by
  set w : (ι → ZMod N) → H := π ∘ v
  set F := gaugeTransform (G := H) LatticeLink.site
    (LatticeLink.target (Pi.single · (1 : ZMod N))) w with hF_def
  have hF : MeasurableEmbedding F :=
    (MeasurableEquiv.mk ⟨F,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w⁻¹,
      fun U ↦ gaugeTransform_inv_gaugeTransform _ _ w U,
      fun U ↦ by rw [hF_def, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]⟩
      (measurable_gaugeTransform _ _ w) (measurable_gaugeTransform _ _ w⁻¹)).measurableEmbedding
  have : IsFiniteMeasure (blockTransform ν D M ρ) :=
    isFiniteMeasure_blockTransform ν hM hρ hfin
  have hT : (blockTransform ν D M ρ).map F = blockTransform ν D M ρ :=
    map_gaugeTransform_blockTransform ν π hD hM hDu hMu hρ hρu v
  have hP : (Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ νH).map F =
      Measure.pi fun _ ↦ νH :=
    (measurePreserving_gaugeTransform (L := LatticeLink (ι → ZMod N) ι) LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) νH w).map_eq
  have h := hF.rnDeriv_map (blockTransform ν D M ρ) (Measure.pi fun _ ↦ νH)
  rw [hT, hP] at h
  refine ⟨h, ?_⟩
  filter_upwards [h] with V hV
  exact congrArg ENNReal.log hV

end BlockTransform

section Transform

variable [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {L N : ℕ}
  [NeZero L] [NeZero N]

theorem measurableSet_torusBlockAverageDomain :
    MeasurableSet (torusBlockAverageDomain (ι := ι) (A := A) L N) :=
  isOpen_torusBlockAverageDomain.measurableSet

/-- The block-averaging map is almost everywhere measurable for every measure restricted to its
domain. -/
theorem aemeasurable_torusBlockAverageMap
    (μ : Measure (LatticeLink (ι → ZMod (L * N)) ι → unitary A)) :
    AEMeasurable (torusBlockAverageMap L N) (μ.restrict (torusBlockAverageDomain L N)) :=
  continuousOn_torusBlockAverageMap.aemeasurable measurableSet_torusBlockAverageDomain

/-- **The block renormalization transformation** of the torus with the double-contour block
average (0.4) on its domain (`blockTransform`). -/
noncomputable def torusBlockTransform (ν : Measure (unitary A)) (L N : ℕ) [NeZero L] [NeZero N]
    (ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞) :
    Measure (LatticeLink (ι → ZMod N) ι → unitary A) :=
  blockTransform ν (torusBlockAverageDomain L N) (torusBlockAverageMap L N) ρ

variable (ν : Measure (unitary A))
  {ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞}

/-! The double-contour block average (0.4). -/

/-- **Expectations under the transformed measure** (0.13) for the double-contour average. -/
theorem lintegral_torusBlockTransform (hρ : Measurable ρ)
    {F : (LatticeLink (ι → ZMod N) ι → unitary A) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, F V ∂torusBlockTransform ν L N ρ =
      ∫⁻ U in torusBlockAverageDomain L N, ρ U * F (torusBlockAverageMap L N U)
        ∂Measure.pi fun _ ↦ ν :=
  lintegral_blockTransform ν (aemeasurable_torusBlockAverageMap _) hρ hF

/-- **Total mass of the transformed measure** for the double-contour average. -/
theorem torusBlockTransform_apply_univ (hρ : Measurable ρ) :
    torusBlockTransform ν L N ρ univ =
      ∫⁻ U in torusBlockAverageDomain L N, ρ U ∂Measure.pi fun _ ↦ ν :=
  blockTransform_apply_univ ν (aemeasurable_torusBlockAverageMap _) hρ

/-- **Gauge invariance of the renormalization transformation** with the double-contour average:
for a left- and right-invariant `ν` and a gauge-invariant `ρ`, `Tρ` is invariant under every
gauge transformation of the coarse torus. -/
theorem map_gaugeTransform_torusBlockTransform [SigmaFinite ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant]
    (hρ : Measurable ρ)
    (hρu : ∀ u U, ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      ρ U) (v : (ι → ZMod N) → unitary A) :
    (torusBlockTransform ν L N ρ).map
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v) =
      torusBlockTransform ν L N ρ :=
  map_gaugeTransform_blockTransform ν (MonoidHom.id _) measurableSet_torusBlockAverageDomain
    (aemeasurable_torusBlockAverageMap _) gaugeTransform_mem_torusBlockAverageDomain_iff
    torusBlockAverageMap_gaugeTransform hρ hρu v

/-- **Gauge fixing inside the renormalization transformation** (CMP 109 (0.15)–(0.16)) with the
double-contour average: `blockTransform_prod_mul_of_covariant`. -/
theorem torusBlockTransform_prod_mul_of_covariant [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (W : (ι → ZMod (L * N)) → (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → unitary A)
    (hWm : ∀ x, Measurable (W x))
    (hW : ∀ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) →
      ∀ x ∉ Finset.univ.image (torusBlockCenter L N), ∀ U,
        W x (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          W x U * (u x)⁻¹)
    {f : unitary A → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    (hρ : Measurable ρ)
    (hρu : ∀ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) :
    torusBlockTransform ν L N (fun U ↦ ENNReal.ofReal
        (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ, f (W x U) / ∫ g, f g ∂ν) * ρ U) =
      torusBlockTransform ν L N ρ :=
  blockTransform_prod_mul_of_covariant ν (MonoidHom.id _) measurableSet_torusBlockAverageDomain
    (aemeasurable_torusBlockAverageMap _) gaugeTransform_mem_torusBlockAverageDomain_iff
    torusBlockAverageMap_gaugeTransform W hWm hW hf hf₀ hz hρ hρu

/-- **Gauge fixing inside the renormalization transformation with the axial contours**
(CMP 109 (0.16) in the block axial gauge): `torusBlockTransform_prod_mul_of_covariant` with
`W x = U(Γ_{y,x})`, `Γ_{y,x}` the axial contour in the order `o` from the centre `y` of the block
of `x`. -/
theorem torusBlockTransform_prod_mul [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {f : unitary A → ℝ}
    (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0) (hρ : Measurable ρ)
    (hρu : ∀ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) → ∀ U,
      ρ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ρ U) :
    torusBlockTransform ν L N (fun U ↦ ENNReal.ofReal
        (∏ x ∈ (Finset.univ.image (torusBlockCenter L N))ᶜ,
          f (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
            (axialWord o (torusBlockOffset L N x))) / ∫ g, f g ∂ν) * ρ U) =
      torusBlockTransform ν L N ρ :=
  torusBlockTransform_prod_mul_of_covariant ν
    (fun x U ↦ pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord o (torusBlockOffset L N x)))
    (fun x ↦ measurable_pathHolonomy _ _)
    (fun u hu x _ U ↦ by
      rw [pathHolonomy_gaugeTransform, hu, one_mul, pathEnd_axialWord_of_nodup ho ho',
        sum_zsmul_single_one, torusBlockCenter_torusBlockIndex_add_torusBlockOffset])
    hf hf₀ hz hρ hρu

end Transform

/-! ### Small plaquette fields -/

section SmallField

/-- **The small plaquette fields** (CMP 109 (1.2), first condition): every plaquette holonomy is
within `ε` of `1` (`ε = ε₀ η²`). -/
def smallPlaquetteSet [Add X] [LT ι] (e : ι → X) (ε : ℝ) : Set (LatticeLink X ι → unitary A) :=
  {U | ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < ε}

omit [Fintype ι] [DecidableEq ι] in
theorem gaugeTransform_mem_smallPlaquetteSet_iff [AddCommGroup X] [LT ι] {e : ι → X} {ε : ℝ}
    (u : X → unitary A) (U : LatticeLink X ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target e) u U ∈ smallPlaquetteSet e ε ↔
      U ∈ smallPlaquetteSet e ε := by
  have h (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p :
        unitary A) : A) - 1‖ = ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ := by
    rw [plaquetteHolonomy_gaugeTransform, ← Unitary.star_eq_inv, Submonoid.coe_mul,
      Submonoid.coe_mul, Unitary.coe_star]
    have h₁ : (u p.site : A) * ((plaquetteHolonomy e U p : unitary A) : A) *
        star (u p.site : A) - 1 =
          (u p.site : A) * (((plaquetteHolonomy e U p : unitary A) : A) - 1) *
            star (u p.site : A) := by
      rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem (u p.site).prop]
    rw [h₁, mul_assoc, CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary]
  simp only [smallPlaquetteSet, mem_ofPred_eq, h]

omit [Fintype ι] [DecidableEq ι] in
theorem isOpen_smallPlaquetteSet [AddCommGroup X] [LT ι] [Finite (LatticePlaquette X ι)]
    (e : ι → X) (ε : ℝ) : IsOpen (smallPlaquetteSet (A := A) e ε) := by
  simp only [smallPlaquetteSet, ofPred_forall, plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
  exact isOpen_iInter_of_finite fun p ↦ isOpen_lt
    ((continuous_subtype_val.comp (continuous_pathHolonomy _ _)).sub continuous_const).norm
    continuous_const

end SmallField

end LatticeGauge
