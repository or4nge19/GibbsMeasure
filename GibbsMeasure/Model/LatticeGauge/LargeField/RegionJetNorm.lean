/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupScale

/-!
# The covariant difference on a bond set, the curl into the inner plaquettes, and the scaled
# norms of a region

`YM3/YM3_main.tex` @5d883a6 (YM3): the objects of the bound
`‖A(B)‖_{X,𝐁} + |DᵀDA(B)|_{(-3)} + sup_x |h(B)(x) - I| ≤ K_G sup |B|` of Theorem I-58-22
(L30294–30297), with the definitions of L30210–30227 and the conventions of Proposition I-45-14
(L23533–23546) and of the regional inverse (L22926–22979).

* `LatticeGauge.covariantGradOn e 𝔟 ξ U Y ν l`: **the covariant difference on a bond set** `𝔟`
  with the inner-bond rule of L22966–22979: on the zero extension of `Y` off `𝔟`,
  `ξ⁻¹ (Ad(U⟨x, ν⟩) Y(l + e_ν) - Y(l))` when the connecting bond `⟨x, x + ξ e_ν⟩` lies in `𝔟`, and
  `-ξ⁻¹ Y(l)` otherwise. It extends `covariantGrad`: on all bonds it is `covariantGrad`
  (`covariantGradOn_univ`), and at a difference of three bonds of `𝔟` it is `covariantGrad`
  (`covariantGradOn_eq_covariantGrad`).
* `LatticeGauge.LargeField.regionCovariantDiff n e Y ξ U`: `∇^U` on the `𝔰𝔩(n, ℂ)`-valued fields
  on the inner bonds of `Y` (`innerBonds`, zero extension `innerExtend`), with values on the
  pairs `(b, ν)`, a `ℂ`-linear map (`coe_regionCovariantDiff_apply_of_mem`: the printed form at
  an inner difference).
* `LatticeGauge.LargeField.regionJetData n e Ω k L U`: **the configuration norm**
  `‖A‖_{X,𝐁} = max {|A|_{(-1)}, |∇^U A|_{(-2)}}` (L30214–30221) as the power weights
  `ScaledSupData.ofScale` of the local block side `𝖫(b) = L^{j(b)} η`, `η = L^{-k}`
  (`linkLayer`, L30192–30194, def:local-regularity L3094–3101), with the inner differences
  weighted by the larger local scale of their two bonds; `norm_ofFun_regionJetData_le_iff` is
  the printed form. The tower instance of the same constructor is
  `TruncatedResponseTower.scaledData`.
* `LatticeGauge.LargeField.regionScaleData n e Ω k L m`: **the weighted supremum norm**
  `|f|_{(-m)} = sup_b 𝖫(b)^m |f(b)|` of bond fields (L23536–23537, L30217);
  `norm_ofFun_regionScaleData_le_iff`.
* `LatticeGauge.LargeField.innerPlaquettes e Y` (L30162: all corners in `Y`) and
  `LatticeGauge.LargeField.regionCurl n e Y ξ U`: **`D_U` on bond fields, the covariant curl into
  the inner plaquettes** (L23542–23543; (I-2-4), L2870–2874):
  `ξ⁻¹ [B(b₁) + Ad(U(b₁)) B(b₂) - Ad(U(b₄)) B(b₃) - B(b₄)]`, i.e. `ξ⁻¹ T_p` of the zero extension
  (`covariantExtCurl`; printed form `coe_regionCurl_apply`).
* `LatticeGauge.LargeField.regionCurlTranspose n e Y ξ U`: **its transpose** `D_Uᵀ` for the bare
  weight `ξ^d` on bonds and plaquettes (L30225–30227, `pairingTranspose`):
  `(B, D_Uᵀ F)_ξ = (D_U B, F)_ξ` (`weightedPairing_regionCurlTranspose`). `DᵀD` of I-58-22
  (L30302–30304: "the inner-plaquette curl followed by its transpose") is
  `regionCurlTranspose … ∘ₗ regionCurl …`, with `(B, DᵀD B)_ξ = (D B, D B)_ξ`
  (`weightedPairing_regionCurlTranspose_regionCurl`). Printed form of `D_Uᵀ` ((I-2-5), the
  codifferential `covariantCurlAdjoint` of the zero extension): `coe_regionCurlTranspose_apply`;
  at a full bond `DᵀD` is `ξ` times the curl-curl `curlAdjointCurl` of the zero extension
  (`coe_regionCurlTranspose_regionCurl_apply_of_full`).

YM3 reads the covariant differences at the reference `U₀ = U°(0)` (`axialReference`, L30302); at
the source data these are `regionJetData n (Pi.single · 1) Ω K L U₀` and
`regionCurl n (Pi.single · 1) (Ω 0) (levelSpacing L K) U₀` on the bare torus.

**Readings** (Divergences YM3-STEP-PROGRAMME, YM3-C r10): the inner differences of
`‖·‖_{X,𝐁}` are the pairs `(b, ν)` with `b` and `b + e_ν` inner (then the connecting bond is inner
too); the differences with a non-inner translate carry the weight `0`. YM3 L23940–23943 states that
the zero-extension differences give the same `X` norm: for a region sequence separated from the
bare level they are dominated by `‖·‖_{X,𝐁}` with the same weights
(`sq_max_mul_norm_regionCovariantDiff_le_of_notMem`, `LargeField/InnerLocality.lean`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The covariant difference on a bond set -/

section BondSet

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)
  {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]

open Classical in
/-- **The covariant difference on a bond set** `𝔟` (YM3 L22966–22979, the inner-bond rule of the
regional inverse): with all fields extended by zero off `𝔟` (also when the translated bond is
missing),
`(∇^U_ν Y_μ)(x) = ξ⁻¹ (Ad(U_ν(x)) Y_μ(x + ξ e_ν) - Y_μ(x))` if `⟨x, x + ξ e_ν⟩ ∈ 𝔟`, and
`-ξ⁻¹ Y_μ(x)` otherwise; `Ad` is the conjugation action of the background group (`covariantGrad`,
of which it is the extension: `covariantGradOn_univ`). -/
noncomputable def covariantGradOn (𝔟 : Set (LatticeLink X ι)) (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) : A :=
  if (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟 then covariantGrad e ξ U (𝔟.indicator Y) ν l
  else -(ξ⁻¹ • 𝔟.indicator Y l)

variable {e}

/-- **The bond-set difference when the connecting bond lies in `𝔟`**. -/
theorem covariantGradOn_of_mem {𝔟 : Set (LatticeLink X ι)} {ξ : ℝ} {U : LatticeLink X ι → Γ}
    {Y : LatticeLink X ι → A} {ν : ι} {l : LatticeLink X ι}
    (h : (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟) :
    covariantGradOn e 𝔟 ξ U Y ν l = ξ⁻¹ • (ConjAct.smulOneHom A (U ⟨l.site, ν⟩) •
      𝔟.indicator Y ⟨l.site + e ν, l.dir⟩ - 𝔟.indicator Y l) := by
  rw [covariantGradOn, ite_eq_left h, covariantGrad_apply_smul]

/-- **The bond-set difference when the connecting bond is missing**: `-ξ⁻¹ Y(l)`. -/
theorem covariantGradOn_of_notMem {𝔟 : Set (LatticeLink X ι)} {ξ : ℝ} {U : LatticeLink X ι → Γ}
    {Y : LatticeLink X ι → A} {ν : ι} {l : LatticeLink X ι}
    (h : (⟨l.site, ν⟩ : LatticeLink X ι) ∉ 𝔟) :
    covariantGradOn e 𝔟 ξ U Y ν l = -(ξ⁻¹ • 𝔟.indicator Y l) := by
  rw [covariantGradOn, ite_eq_right h]

variable (e) in
/-- **On all bonds the bond-set difference is the covariant difference** `covariantGrad`. -/
@[simp]
theorem covariantGradOn_univ (ξ : ℝ) (U : LatticeLink X ι → Γ) (Y : LatticeLink X ι → A) (ν : ι)
    (l : LatticeLink X ι) : covariantGradOn e Set.univ ξ U Y ν l = covariantGrad e ξ U Y ν l := by
  rw [covariantGradOn_of_mem (Set.mem_univ _), covariantGrad_apply_smul, Set.indicator_univ]

/-- **At a difference of three bonds of `𝔟`** (the bond `l`, its translate `l + e_ν` and the
connecting bond `⟨l.site, ν⟩`) the bond-set difference is the covariant difference. -/
theorem covariantGradOn_eq_covariantGrad {𝔟 : Set (LatticeLink X ι)} {ξ : ℝ}
    {U : LatticeLink X ι → Γ} {Y : LatticeLink X ι → A} {ν : ι} {l : LatticeLink X ι}
    (hl : l ∈ 𝔟) (hν : (⟨l.site + e ν, l.dir⟩ : LatticeLink X ι) ∈ 𝔟)
    (hc : (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟) :
    covariantGradOn e 𝔟 ξ U Y ν l = covariantGrad e ξ U Y ν l := by
  rw [covariantGradOn_of_mem hc, covariantGrad_apply_smul, Set.indicator_of_mem hν,
    Set.indicator_of_mem hl]

/-- The bond-set difference is additive in the field. -/
theorem covariantGradOn_add (𝔟 : Set (LatticeLink X ι)) (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (Y Y' : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGradOn e 𝔟 ξ U (Y + Y') ν l =
      covariantGradOn e 𝔟 ξ U Y ν l + covariantGradOn e 𝔟 ξ U Y' ν l := by
  by_cases h : (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟
  · rw [covariantGradOn_of_mem h, covariantGradOn_of_mem h, covariantGradOn_of_mem h, ← smul_add]
    congr 1
    simp only [Set.indicator_add', Pi.add_apply, smul_add]
    abel
  · rw [covariantGradOn_of_notMem h, covariantGradOn_of_notMem h, covariantGradOn_of_notMem h,
      Set.indicator_add', Pi.add_apply, smul_add, neg_add]

/-- The bond-set difference is `ℂ`-homogeneous in the field. -/
theorem covariantGradOn_smul (𝔟 : Set (LatticeLink X ι)) (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (c : ℂ) (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    covariantGradOn e 𝔟 ξ U (c • Y) ν l = c • covariantGradOn e 𝔟 ξ U Y ν l := by
  have hind (l' : LatticeLink X ι) : 𝔟.indicator (c • Y) l' = c • 𝔟.indicator Y l' := by
    by_cases hl : l' ∈ 𝔟
    · rw [Set.indicator_of_mem hl, Set.indicator_of_mem hl, Pi.smul_apply]
    · rw [Set.indicator_of_notMem hl, Set.indicator_of_notMem hl, smul_zero]
  by_cases h : (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟
  · rw [covariantGradOn_of_mem h, covariantGradOn_of_mem h, hind, hind, smul_comm _ c, ← smul_sub,
      smul_comm _ c]
  · rw [covariantGradOn_of_notMem h, covariantGradOn_of_notMem h, hind, smul_comm _ c, smul_neg]

end BondSet

/-! ### The transpose of the covariant curl at a background in a group -/

section Transpose

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]

/-- **The covariant curl and its codifferential are transposes for every invariant pairing**, at
a background in any group acting by left multiplication (the units `Aˣ`, the unitary group), for
a `ℂ`-bilinear `B` with `B (Ad_g v) (Ad_g w) = B v w` (the cubical theorem
`CubicalCochain.sum_covariantCoboundary_bilinear`; the unitary background with a real pairing is
`sum_bilinear_covariantExtCurl`): on a finite lattice,
`∑_p B ((T h)_p) (F_p) = ∑_l B (h_l) ((D⋆ F)_l)`. -/
theorem sum_bilinear_covariantExtCurl_smul [Fintype X] (W : LatticeLink X ι → Γ) {P : Type*}
    [AddCommGroup P] [Module ℂ P] (B : A →ₗ[ℂ] A →ₗ[ℂ] P)
    (hB : ∀ (g : Γ) (v w : A),
      B (ConjAct.smulOneHom A g • v) (ConjAct.smulOneHom A g • w) = B v w)
    (h : LatticeLink X ι → A) (F : LatticePlaquette X ι → A) :
    ∑ p, B (covariantExtCurl e W h p) (F p) = ∑ l, B (h l) (covariantCurlAdjoint e W F l) := by
  have key := CubicalCochain.sum_covariantCoboundary_bilinear (e := e)
    (A := fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) B
    (fun _ v w ↦ hB _ v w) (linkCochainEquiv ℂ A h) (plaquetteCochainEquiv ℂ A F)
  refine ((Fintype.sum_equiv LatticePlaquette.equivCubicalCell _ _ fun p ↦ ?_).trans key).trans
    (Fintype.sum_equiv LatticeLink.equivCubicalCell _ _ fun l ↦ ?_).symm
  · exact congrArg (B _) (congrArg F (Equiv.symm_apply_apply _ p)).symm
  · exact congrArg (fun v ↦ B v _) (congrArg h (Equiv.symm_apply_apply _ l)).symm

/-- **The codifferential at a link reads only the plaquettes through it**: the two squares at `x`
and `x - e_ν` spanned by `μ = l.dir` and each `ν` (`covariantCurlAdjoint_apply_smul`). -/
theorem covariantCurlAdjoint_congr_of_mem_links [DecidableEq X] (W : LatticeLink X ι → Γ)
    {F F' : LatticePlaquette X ι → A} {l : LatticeLink X ι}
    (h : ∀ p : LatticePlaquette X ι, l ∈ p.links e → F p = F' p) :
    covariantCurlAdjoint e W F l = covariantCurlAdjoint e W F' l := by
  rw [covariantCurlAdjoint_apply_smul, covariantCurlAdjoint_apply_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hx : l.site - e ν + e ν = l.site := sub_add_cancel _ _
  unfold skewPlaquette
  split_ifs with h₁ h₂
  · rw [h _ (LatticePlaquette.mem_links.2 (Or.inl rfl)),
      h _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl
        (LatticeLink.ext hx.symm rfl)))))]
  · rw [h _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))),
      h _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl (LatticeLink.ext hx.symm rfl))))]
  · rfl

end Transpose

end LatticeGauge

namespace LatticeGauge.LargeField

/-! ### Conjugation and the traceless matrices -/

section Traceless

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The conjugation action of an invertible matrix** (`ConjAct.smulOneHom` of the units):
`u • a = u a u⁻¹`. -/
theorem smulOneHom_units_smul_eq (u : (Matrix n n ℂ)ˣ) (a : Matrix n n ℂ) :
    ConjAct.smulOneHom (Matrix n n ℂ) u • a = (u : Matrix n n ℂ) * a * (↑u⁻¹ : Matrix n n ℂ) := by
  rw [ConjAct.smulOneHom_units, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

/-- **Conjugation by an invertible matrix preserves the traceless matrices.** -/
theorem smulOneHom_units_smul_mem_tracelessSubmodule (u : (Matrix n n ℂ)ˣ) {a : Matrix n n ℂ}
    (ha : a ∈ tracelessSubmodule n) :
    ConjAct.smulOneHom (Matrix n n ℂ) u • a ∈ tracelessSubmodule n := by
  rw [smulOneHom_units_smul_eq]
  simp only [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply] at ha ⊢
  rw [Matrix.trace_units_conj, ha]

/-- **The trace pairing is invariant under conjugation by an invertible matrix**:
`tr ((u • v) (u • w)) = tr (v w)`. -/
theorem trace_smulOneHom_units_smul_mul (u : (Matrix n n ℂ)ˣ) (v w : Matrix n n ℂ) :
    ((ConjAct.smulOneHom (Matrix n n ℂ) u • v) *
      (ConjAct.smulOneHom (Matrix n n ℂ) u • w)).trace = (v * w).trace := by
  rw [smulOneHom_units_smul_eq, smulOneHom_units_smul_eq]
  have h : (u : Matrix n n ℂ) * v * (↑u⁻¹ : Matrix n n ℂ) *
      ((u : Matrix n n ℂ) * w * (↑u⁻¹ : Matrix n n ℂ)) =
        (u : Matrix n n ℂ) * (v * w) * (↑u⁻¹ : Matrix n n ℂ) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [h, Matrix.trace_units_conj]

end Traceless

/-! ### The covariant difference, the norms and the curl of a region -/

section Region

open scoped Matrix.Norms.L2Operator

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

omit [DecidableEq n] in
/-- The zero extension `innerExtend` on an inner bond is the field. -/
theorem innerExtend_apply_of_mem {Y : Finset X} (B : ↥(innerBonds e Y) → tracelessSubmodule n)
    {b : LatticeLink X ι} (hb : b ∈ innerBonds e Y) : innerExtend n e Y B b = B ⟨b, hb⟩ := by
  simp [innerExtend, hb]

omit [DecidableEq n] in
/-- The zero extension `innerExtend` vanishes off the inner bonds. -/
theorem innerExtend_apply_of_notMem {Y : Finset X} (B : ↥(innerBonds e Y) → tracelessSubmodule n)
    {b : LatticeLink X ι} (hb : b ∉ innerBonds e Y) : innerExtend n e Y B b = 0 := by
  simp [innerExtend, hb]

omit [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι] in
/-- **The bond-set difference of a traceless field is traceless** at an invertible background. -/
theorem covariantGradOn_mem_tracelessSubmodule (𝔟 : Set (LatticeLink X ι)) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {Y : LatticeLink X ι → Matrix n n ℂ}
    (hY : ∀ l, Y l ∈ tracelessSubmodule n) (ν : ι) (l : LatticeLink X ι) :
    covariantGradOn e 𝔟 ξ U Y ν l ∈ tracelessSubmodule n := by
  have hI (l' : LatticeLink X ι) : 𝔟.indicator Y l' ∈ tracelessSubmodule n := by
    by_cases h : l' ∈ 𝔟
    · rw [Set.indicator_of_mem h]
      exact hY l'
    · rw [Set.indicator_of_notMem h]
      exact Submodule.zero_mem _
  by_cases h : (⟨l.site, ν⟩ : LatticeLink X ι) ∈ 𝔟
  · rw [covariantGradOn_of_mem h]
    exact Submodule.smul_of_tower_mem _ _
      (Submodule.sub_mem _ (smulOneHom_units_smul_mem_tracelessSubmodule _ (hI _)) (hI _))
  · rw [covariantGradOn_of_notMem h]
    exact Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ _ (hI _))

variable (n) in
/-- **The covariant difference `∇^U` of a region** (YM3 L22966–22979, L30214–30219; I-45-14
L23538–23540): on the `𝔰𝔩(n, ℂ)`-valued fields on the inner bonds of `Y` (`innerBonds`), the
bond-set difference `covariantGradOn` at the inner bonds `𝔟` of the zero extension
(`innerExtend`), at the pair `(b, ν)`; a `ℂ`-linear map (the printed form at an inner difference is
`coe_regionCovariantDiff_apply_of_mem`). -/
noncomputable def regionCovariantDiff (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    (↥(innerBonds e Y) → tracelessSubmodule n) →ₗ[ℂ]
      ↥(innerBonds e Y) × ι → tracelessSubmodule n where
  toFun B d := ⟨covariantGradOn e (↑(innerBonds e Y)) ξ U
      (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)) d.2 d.1.1,
    covariantGradOn_mem_tracelessSubmodule e _ ξ U (fun l ↦ (innerExtend n e Y B l).2) d.2 d.1.1⟩
  map_add' B B' := by
    funext d
    refine Subtype.ext ?_
    have h : (fun l ↦ (innerExtend n e Y (B + B') l : Matrix n n ℂ)) =
        (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)) +
          fun l ↦ (innerExtend n e Y B' l : Matrix n n ℂ) :=
      funext fun l ↦ by simp
    simp only [Pi.add_apply, Submodule.coe_add]
    rw [h, covariantGradOn_add]
  map_smul' c B := by
    funext d
    refine Subtype.ext ?_
    have h : (fun l ↦ (innerExtend n e Y (c • B) l : Matrix n n ℂ)) =
        c • fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ) :=
      funext fun l ↦ by simp
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    rw [h, covariantGradOn_smul]

variable {e} in
/-- **The covariant difference of a region at an inner difference** (`b` and `b + e_ν` inner;
then the connecting bond is inner): `ξ⁻¹ (U⟨x, ν⟩ B(b + e_ν) U⟨x, ν⟩⁻¹ - B(b))`, `x` the initial
point of `b` (YM3 L22968–22971). -/
theorem coe_regionCovariantDiff_apply_of_mem {Y : Finset X} {ξ : ℝ}
    {U : LatticeLink X ι → (Matrix n n ℂ)ˣ} (B : ↥(innerBonds e Y) → tracelessSubmodule n)
    (b : ↥(innerBonds e Y)) (ν : ι)
    (hν : (⟨b.1.site + e ν, b.1.dir⟩ : LatticeLink X ι) ∈ innerBonds e Y) :
    (regionCovariantDiff n e Y ξ U B (b, ν) : Matrix n n ℂ) =
      ξ⁻¹ • ((U ⟨b.1.site, ν⟩ : Matrix n n ℂ) * (B ⟨_, hν⟩ : Matrix n n ℂ) *
        (↑(U ⟨b.1.site, ν⟩)⁻¹ : Matrix n n ℂ) - (B b : Matrix n n ℂ)) := by
  have hb := (mem_innerBonds e).1 b.2
  have hν' := (mem_innerBonds e).1 hν
  have hc : (⟨b.1.site, ν⟩ : LatticeLink X ι) ∈ innerBonds e Y :=
    (mem_innerBonds e).2 ⟨hb.1, hν'.1⟩
  change covariantGradOn e _ ξ U _ ν b.1 = _
  rw [covariantGradOn_eq_covariantGrad (Finset.mem_coe.2 b.2) (Finset.mem_coe.2 hν)
    (Finset.mem_coe.2 hc), covariantGrad_apply_smul, smulOneHom_units_smul_eq]
  simp only [innerExtend_apply_of_mem e B hν, innerExtend_apply_of_mem e B b.2]

/-- The local block side `L^j η` of a layer `j`, `η = L^{-k}`, is positive. -/
theorem pow_mul_levelSpacing_pos {L : ℕ} [NeZero L] (j k : ℕ) :
    0 < (L : ℝ) ^ j * levelSpacing L k :=
  mul_pos (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) j)
    (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k)

variable (n) in
/-- **The configuration norm of a region** `‖A‖_{X,𝐁} = max {|A|_{(-1)}, |∇^U A|_{(-2)}}` (YM3
L30214–30221; I-45-14 L23533–23540) on the `𝔰𝔩(n, ℂ)`-valued fields on the inner bonds of
`Ω₀ = Ω 0`, at depth `k` (`η = L^{-k}`): the power weights `ScaledSupData.ofScale` of the local
block side `𝖫(b) = L^{j(b)} η` (`linkLayer`: the largest `j` with an end point of `b` in `Ω_j`,
L30192–30194) on the values, and, on the inner differences `(b, ν)` (`b` and `b + e_ν` inner), of
the larger local scale of their two bonds (L30218, L23537–23538) on `∇^U A`
(`regionCovariantDiff` at the spacing `η`); the other pairs carry the weight `0`. Printed form:
`norm_ofFun_regionJetData_le_iff`. -/
noncomputable def regionJetData (Ω : ℕ → Finset X) (k L : ℕ) [NeZero L]
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    ScaledSupData ℂ ↥(innerBonds e (Ω 0)) (↥(innerBonds e (Ω 0)) × ι) (tracelessSubmodule n) :=
  ScaledSupData.ofScale (fun b ↦ (L : ℝ) ^ linkLayer e k Ω b.1 * levelSpacing L k)
    (fun _ ↦ pow_mul_levelSpacing_pos _ _) 1
    (fun d ↦ if (⟨d.1.1.site + e d.2, d.1.1.dir⟩ : LatticeLink X ι) ∈ innerBonds e (Ω 0) then
      max ((L : ℝ) ^ linkLayer e k Ω d.1.1 * levelSpacing L k)
        ((L : ℝ) ^ linkLayer e k Ω ⟨d.1.1.site + e d.2, d.1.1.dir⟩ * levelSpacing L k)
      else 0)
    (fun _ ↦ by
      split_ifs
      · exact le_max_of_le_left (pow_mul_levelSpacing_pos _ _).le
      · exact le_rfl) 2
    (regionCovariantDiff n e (Ω 0) (levelSpacing L k) U)

variable {e} in
/-- **The configuration norm of a region, printed form** (YM3 L30214–30221): `‖A‖_{X,𝐁} ≤ C` iff
`𝖫(b) |A(b)| ≤ C` at every inner bond and
`max (𝖫(b), 𝖫(b + e_ν))² |η⁻¹ (U⟨x, ν⟩ A(b + e_ν) U⟨x, ν⟩⁻¹ - A(b))| ≤ C` at every inner
difference, `𝖫 = L^{j} η`. -/
theorem norm_ofFun_regionJetData_le_iff {Ω : ℕ → Finset X} {k L : ℕ} [NeZero L]
    {U : LatticeLink X ι → (Matrix n n ℂ)ˣ} {A : ↥(innerBonds e (Ω 0)) → tracelessSubmodule n}
    {C : ℝ} (hC : 0 ≤ C) :
    ‖ScaledSup.ofFun (regionJetData n e Ω k L U) A‖ ≤ C ↔
      (∀ b : ↥(innerBonds e (Ω 0)),
        (L : ℝ) ^ linkLayer e k Ω b.1 * levelSpacing L k * ‖(A b : Matrix n n ℂ)‖ ≤ C) ∧
      ∀ (b : ↥(innerBonds e (Ω 0))) (ν : ι)
        (hν : (⟨b.1.site + e ν, b.1.dir⟩ : LatticeLink X ι) ∈ innerBonds e (Ω 0)),
        max ((L : ℝ) ^ linkLayer e k Ω b.1 * levelSpacing L k)
            ((L : ℝ) ^ linkLayer e k Ω ⟨b.1.site + e ν, b.1.dir⟩ * levelSpacing L k) ^ 2 *
          ‖(levelSpacing L k)⁻¹ • ((U ⟨b.1.site, ν⟩ : Matrix n n ℂ) * (A ⟨_, hν⟩ : Matrix n n ℂ) *
            (↑(U ⟨b.1.site, ν⟩)⁻¹ : Matrix n n ℂ) - (A b : Matrix n n ℂ))‖ ≤ C := by
  rw [regionJetData, ScaledSup.norm_ofFun_ofScale_le_iff hC]
  refine and_congr (forall_congr' fun b ↦ by rw [pow_one]; rfl) ⟨fun h b ν hν ↦ ?_, fun h d ↦ ?_⟩
  · have hd := h (b, ν)
    simp only [hν, ↓reduceIte] at hd
    rw [← coe_regionCovariantDiff_apply_of_mem A b ν hν]
    exact hd
  · by_cases hν : (⟨d.1.1.site + e d.2, d.1.1.dir⟩ : LatticeLink X ι) ∈ innerBonds e (Ω 0)
    · simp only [hν, ↓reduceIte]
      have hd := h d.1 d.2 hν
      rw [← coe_regionCovariantDiff_apply_of_mem A d.1 d.2 hν] at hd
      exact hd
    · simp only [hν, ↓reduceIte]
      rw [zero_pow two_ne_zero, zero_mul]
      exact hC

variable (n) in
/-- **The weighted supremum norm of a region** `|f|_{(-m)} = sup_b 𝖫(b)^m |f(b)|` on the
`𝔰𝔩(n, ℂ)`-valued fields on the inner bonds of `Ω₀ = Ω 0` (YM3 L23536–23537, L30217; the force
norm `|·|_{(-3)}` of I-58-22, L30296): the power weights `ScaledSupData.ofScale` of the local block
side `𝖫(b) = L^{j(b)} η` with no derivative (`norm_ofFun_regionScaleData_le_iff`). -/
noncomputable def regionScaleData (Ω : ℕ → Finset X) (k L : ℕ) [NeZero L] (m : ℕ) :
    ScaledSupData ℂ ↥(innerBonds e (Ω 0)) Empty (tracelessSubmodule n) :=
  ScaledSupData.ofScale (fun b ↦ (L : ℝ) ^ linkLayer e k Ω b.1 * levelSpacing L k)
    (fun _ ↦ pow_mul_levelSpacing_pos _ _) m (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0

omit [LinearOrder ι] in
variable {e} in
/-- **The weighted supremum norm of a region, printed form**: `|f|_{(-m)} ≤ C` iff
`𝖫(b)^m |f(b)| ≤ C` at every inner bond. -/
theorem norm_ofFun_regionScaleData_le_iff {Ω : ℕ → Finset X} {k L : ℕ} [NeZero L] {m : ℕ}
    {f : ↥(innerBonds e (Ω 0)) → tracelessSubmodule n} {C : ℝ} (hC : 0 ≤ C) :
    ‖ScaledSup.ofFun (regionScaleData n e Ω k L m) f‖ ≤ C ↔
      ∀ b : ↥(innerBonds e (Ω 0)),
        ((L : ℝ) ^ linkLayer e k Ω b.1 * levelSpacing L k) ^ m * ‖(f b : Matrix n n ℂ)‖ ≤ C :=
  ScaledSup.norm_ofFun_ofScale_le_iff_of_isEmpty hC

open Classical in
/-- **The inner plaquettes** of a set of sites `Y` (YM3 L30162: "inner plaquettes have all
corners in `Ω₀`"; `mem_innerPlaquettes`). -/
noncomputable def innerPlaquettes (Y : Finset X) : Finset (LatticePlaquette X ι) :=
  univ.filter fun p ↦ p.corners e ⊆ ↑Y

variable {e} in
theorem mem_innerPlaquettes {Y : Finset X} {p : LatticePlaquette X ι} :
    p ∈ innerPlaquettes e Y ↔ p.corners e ⊆ ↑Y := by
  simp [innerPlaquettes]

omit [Fintype X] [DecidableEq X] [Fintype ι] in
/-- **The covariant curl of a traceless field is traceless** at an invertible background. -/
theorem covariantExtCurl_mem_tracelessSubmodule (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    {h : LatticeLink X ι → Matrix n n ℂ} (hh : ∀ l, h l ∈ tracelessSubmodule n)
    (p : LatticePlaquette X ι) : covariantExtCurl e U h p ∈ tracelessSubmodule n := by
  rw [covariantExtCurl_apply, covariantSquareCurl_apply_smul]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (hh _)
    (smulOneHom_units_smul_mem_tracelessSubmodule _ (hh _)))
      (smulOneHom_units_smul_mem_tracelessSubmodule _ (hh _))) (hh _)

variable (n) in
/-- **`D_U` on bond fields: the covariant curl into the inner plaquettes** (YM3 (I-2-4),
L2870–2874; I-45-14 L23542–23543): on the `𝔰𝔩(n, ℂ)`-valued fields on the inner bonds of `Y`,
`(D_U B)(p) = ξ⁻¹ T_p B̃` at the inner plaquettes `p` (`innerPlaquettes`), `T` the covariant curl
`covariantExtCurl` and `B̃` the zero extension (`innerExtend`); printed form
`coe_regionCurl_apply`. -/
noncomputable def regionCurl (Y : Finset X) (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    (↥(innerBonds e Y) → tracelessSubmodule n) →ₗ[ℂ]
      ↥(innerPlaquettes e Y) → tracelessSubmodule n :=
  LinearMap.pi fun p ↦ LinearMap.codRestrict (tracelessSubmodule n)
    ((((ξ⁻¹ : ℝ) : ℂ) • (LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticePlaquette X ι ↦ Matrix n n ℂ) p.1 ∘ₗ covariantExtCurl e U)) ∘ₗ
      (LinearMap.compLeft (tracelessSubmodule n).subtype (LatticeLink X ι) ∘ₗ innerExtend n e Y))
    fun B ↦ by
      change ((ξ⁻¹ : ℝ) : ℂ) • covariantExtCurl e U
        (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)) p.1 ∈ _
      exact Submodule.smul_mem _ _ (covariantExtCurl_mem_tracelessSubmodule e U
        (fun l ↦ (innerExtend n e Y B l).2) p.1)

variable {e} in
/-- **The curl into the inner plaquettes, printed form** (YM3 (I-2-4), L2870–2874): at an inner
plaquette `p = p_{μν}(x)`, `μ < ν`, with bonds `b₁ = ⟨x, x + e_μ⟩`, `b₂ = ⟨x + e_μ, x + e_μ + e_ν⟩`,
`b₃ = ⟨x + e_ν, x + e_μ + e_ν⟩`, `b₄ = ⟨x, x + e_ν⟩` (I-2-3),
`(D_U B)(p) = ξ⁻¹ [B(b₁) + Ad(U(b₁)) B(b₂) - Ad(U(b₄)) B(b₃) - B(b₄)]`, `B` extended by zero. -/
theorem coe_regionCurl_apply {Y : Finset X} {ξ : ℝ} {U : LatticeLink X ι → (Matrix n n ℂ)ˣ}
    (B : ↥(innerBonds e Y) → tracelessSubmodule n) (p : ↥(innerPlaquettes e Y)) :
    (regionCurl n e Y ξ U B p : Matrix n n ℂ) =
      ξ⁻¹ • ((innerExtend n e Y B ⟨p.1.site, p.1.dir1⟩ : Matrix n n ℂ) +
        (U ⟨p.1.site, p.1.dir1⟩ : Matrix n n ℂ) *
          (innerExtend n e Y B ⟨p.1.site + e p.1.dir1, p.1.dir2⟩ : Matrix n n ℂ) *
            (↑(U ⟨p.1.site, p.1.dir1⟩)⁻¹ : Matrix n n ℂ) -
        (U ⟨p.1.site, p.1.dir2⟩ : Matrix n n ℂ) *
          (innerExtend n e Y B ⟨p.1.site + e p.1.dir2, p.1.dir1⟩ : Matrix n n ℂ) *
            (↑(U ⟨p.1.site, p.1.dir2⟩)⁻¹ : Matrix n n ℂ) -
        (innerExtend n e Y B ⟨p.1.site, p.1.dir2⟩ : Matrix n n ℂ)) := by
  change ((ξ⁻¹ : ℝ) : ℂ) • covariantExtCurl e U
    (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)) p.1 = _
  rw [Complex.coe_smul, covariantExtCurl_apply, covariantSquareCurl_apply_smul,
    smulOneHom_units_smul_eq, smulOneHom_units_smul_eq]

variable (n) in
/-- **The transpose `D_Uᵀ` of the curl into the inner plaquettes** (YM3 L30225–30227: "Transposes
use bare weight `η³`"; (I-2-5), L2876–2882): the weighted transpose `pairingTranspose` of
`regionCurl` for the bare weight `ξ^d` on the bonds and on the plaquettes,
`(B, D_Uᵀ F)_ξ = (D_U B, F)_ξ` (`weightedPairing_regionCurlTranspose`). YM3's `DᵀD` (L30302–30304)
is `regionCurlTranspose … ∘ₗ regionCurl …`. -/
noncomputable def regionCurlTranspose (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    (↥(innerPlaquettes e Y) → tracelessSubmodule n) →ₗ[ℂ]
      ↥(innerBonds e Y) → tracelessSubmodule n :=
  pairingTranspose (fun _ ↦ ξ ^ Fintype.card ι) (fun _ ↦ ξ ^ Fintype.card ι) (regionCurl n e Y ξ U)

variable {e} in
/-- **`D_Uᵀ` is the transpose of `D_U`** for the bare pairings of weight `ξ^d` (YM3 L2877–2890:
`(D_U B, F)_ξ = (B, D_Uᵀ F)_ξ`). -/
theorem weightedPairing_regionCurlTranspose {Y : Finset X} {ξ : ℝ} (hξ : ξ ≠ 0)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (B : ↥(innerBonds e Y) → tracelessSubmodule n)
    (F : ↥(innerPlaquettes e Y) → tracelessSubmodule n) :
    weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) B (regionCurlTranspose n e Y ξ U F) =
      weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) (regionCurl n e Y ξ U B) F :=
  weightedPairing_pairingTranspose (fun _ ↦ pow_ne_zero _ hξ) _ _ _ _

variable {e} in
/-- **The quadratic form of `DᵀD`** (YM3 L30302–30304): `(B, DᵀD B)_ξ = (D B, D B)_ξ`. -/
theorem weightedPairing_regionCurlTranspose_regionCurl {Y : Finset X} {ξ : ℝ} (hξ : ξ ≠ 0)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (B : ↥(innerBonds e Y) → tracelessSubmodule n) :
    weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) B
        (regionCurlTranspose n e Y ξ U (regionCurl n e Y ξ U B)) =
      weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) (regionCurl n e Y ξ U B)
        (regionCurl n e Y ξ U B) :=
  weightedPairing_regionCurlTranspose hξ U B _

omit [Fintype X] [DecidableEq X] in
/-- **The covariant codifferential of a traceless field is traceless** at an invertible
background. -/
theorem covariantCurlAdjoint_mem_tracelessSubmodule (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    {F : LatticePlaquette X ι → Matrix n n ℂ} (hF : ∀ p, F p ∈ tracelessSubmodule n)
    (l : LatticeLink X ι) : covariantCurlAdjoint e U F l ∈ tracelessSubmodule n := by
  have hs (x : X) (μ ν : ι) : skewPlaquette F x μ ν ∈ tracelessSubmodule n := by
    unfold skewPlaquette
    split_ifs
    · exact hF _
    · exact Submodule.neg_mem _ (hF _)
    · exact Submodule.zero_mem _
  rw [covariantCurlAdjoint_apply_smul]
  refine Submodule.sum_mem _ fun ν _ ↦ Submodule.sub_mem _ (hs _ _ _) ?_
  rw [← map_inv]
  exact smulOneHom_units_smul_mem_tracelessSubmodule _ (hs _ _ _)

omit [DecidableEq X] in
/-- **The covariant curl and its codifferential are transposes for the trace pairing** at an
invertible background, on a finite lattice: `∑_p tr ((T h)_p F_p) = ∑_l tr (h_l (D⋆ F)_l)`. -/
theorem sum_trace_covariantExtCurl_mul (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (h : LatticeLink X ι → Matrix n n ℂ) (F : LatticePlaquette X ι → Matrix n n ℂ) :
    ∑ p, (covariantExtCurl e U h p * F p).trace =
      ∑ l, (h l * covariantCurlAdjoint e U F l).trace :=
  sum_bilinear_covariantExtCurl_smul e U
    ((LinearMap.mul ℂ (Matrix n n ℂ)).compr₂ (Matrix.traceLinearMap n ℂ ℂ))
    (fun g v w ↦ trace_smulOneHom_units_smul_mul g v w) h F

variable {e} in
/-- **The transpose of the curl into the inner plaquettes, printed form** (YM3 (I-2-5),
L2876–2882): at an inner bond `b = ⟨x, μ⟩`,
`(D_Uᵀ F)_μ(x) = ξ⁻¹ ∑_{ν ≠ μ} [F_{μν}(x) - Ad(U(⟨x - ξ e_ν, x⟩)⁻¹) F_{μν}(x - ξ e_ν)]`, the
codifferential `covariantCurlAdjoint` of the zero extension of `F` off the inner plaquettes
(nondegeneracy of the bare pairing, `nondegenerate_weightedPairing`, and the trace transpose
`sum_trace_covariantExtCurl_mul`). -/
theorem coe_regionCurlTranspose_apply {Y : Finset X} {ξ : ℝ} (hξ : ξ ≠ 0)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (F : ↥(innerPlaquettes e Y) → tracelessSubmodule n)
    (b : ↥(innerBonds e Y)) :
    (regionCurlTranspose n e Y ξ U F b : Matrix n n ℂ) = ξ⁻¹ • covariantCurlAdjoint e U
      (fun p ↦ if h : p ∈ innerPlaquettes e Y then (F ⟨p, h⟩ : Matrix n n ℂ) else 0) b.1 := by
  set F' : LatticePlaquette X ι → Matrix n n ℂ :=
    fun p ↦ if h : p ∈ innerPlaquettes e Y then (F ⟨p, h⟩ : Matrix n n ℂ) else 0 with hF'
  have hF'm (p : LatticePlaquette X ι) : F' p ∈ tracelessSubmodule n := by
    simp only [hF']
    split_ifs
    · exact (F _).2
    · exact Submodule.zero_mem _
  let G : ↥(innerBonds e Y) → tracelessSubmodule n := fun b ↦
    ⟨((ξ⁻¹ : ℝ) : ℂ) • covariantCurlAdjoint e U F' b.1,
      Submodule.smul_mem _ _ (covariantCurlAdjoint_mem_tracelessSubmodule e U hF'm b.1)⟩
  have hw : ∀ _ : ↥(innerBonds e Y), (ξ ^ Fintype.card ι : ℝ) ≠ 0 := fun _ ↦ pow_ne_zero _ hξ
  have key (B : ↥(innerBonds e Y) → tracelessSubmodule n) :
      weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) B (regionCurlTranspose n e Y ξ U F) =
        weightedPairing (fun _ ↦ ξ ^ Fintype.card ι) B G := by
    set B' : LatticeLink X ι → Matrix n n ℂ := fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)
      with hB'
    have hL : ∑ p : ↥(innerPlaquettes e Y),
        (covariantExtCurl e U B' p.1 * (F p : Matrix n n ℂ)).trace =
          ∑ p, (covariantExtCurl e U B' p * F' p).trace :=
      calc ∑ p : ↥(innerPlaquettes e Y),
            (covariantExtCurl e U B' p.1 * (F p : Matrix n n ℂ)).trace
          = ∑ p : ↥(innerPlaquettes e Y), (covariantExtCurl e U B' p.1 * F' p.1).trace :=
            Finset.sum_congr rfl fun p _ ↦ by simp [hF', p.2]
        _ = ∑ p ∈ innerPlaquettes e Y, (covariantExtCurl e U B' p * F' p).trace :=
            Finset.sum_coe_sort _ (fun p ↦ (covariantExtCurl e U B' p * F' p).trace)
        _ = ∑ p, (covariantExtCurl e U B' p * F' p).trace :=
            Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by simp [hF', hp]
    have hR : ∑ c : ↥(innerBonds e Y),
        ((B c : Matrix n n ℂ) * covariantCurlAdjoint e U F' c.1).trace =
          ∑ l, (B' l * covariantCurlAdjoint e U F' l).trace :=
      calc ∑ c : ↥(innerBonds e Y), ((B c : Matrix n n ℂ) * covariantCurlAdjoint e U F' c.1).trace
          = ∑ c : ↥(innerBonds e Y), (B' c.1 * covariantCurlAdjoint e U F' c.1).trace :=
            Finset.sum_congr rfl fun c _ ↦ by simp [hB', innerExtend_apply_of_mem e B c.2]
        _ = ∑ l ∈ innerBonds e Y, (B' l * covariantCurlAdjoint e U F' l).trace :=
            Finset.sum_coe_sort _ (fun l ↦ (B' l * covariantCurlAdjoint e U F' l).trace)
        _ = ∑ l, (B' l * covariantCurlAdjoint e U F' l).trace :=
            Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
              simp [hB', innerExtend_apply_of_notMem e B hl]
    rw [weightedPairing_regionCurlTranspose hξ, weightedPairing_apply, weightedPairing_apply]
    calc ∑ p : ↥(innerPlaquettes e Y), ((ξ ^ Fintype.card ι : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * ((regionCurl n e Y ξ U B p : Matrix n n ℂ) * (F p : Matrix n n ℂ)).trace)
        = ((ξ ^ Fintype.card ι : ℝ) : ℂ) * (1 / 2) * ((ξ⁻¹ : ℝ) : ℂ) *
            ∑ p : ↥(innerPlaquettes e Y),
              (covariantExtCurl e U B' p.1 * (F p : Matrix n n ℂ)).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change _ * (_ * ((((ξ⁻¹ : ℝ) : ℂ) • covariantExtCurl e U B' p.1) * _).trace) = _
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          ring
      _ = ((ξ ^ Fintype.card ι : ℝ) : ℂ) * (1 / 2) * ((ξ⁻¹ : ℝ) : ℂ) *
            ∑ c : ↥(innerBonds e Y),
              ((B c : Matrix n n ℂ) * covariantCurlAdjoint e U F' c.1).trace := by
          rw [hL, hR, sum_trace_covariantExtCurl_mul]
      _ = ∑ c : ↥(innerBonds e Y), ((ξ ^ Fintype.card ι : ℝ) : ℂ) *
            ((1 / 2 : ℂ) * ((B c : Matrix n n ℂ) * (G c : Matrix n n ℂ)).trace) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change _ = _ * (_ * (_ * (((ξ⁻¹ : ℝ) : ℂ) • covariantCurlAdjoint e U F' c.1)).trace)
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          ring
  have hG : regionCurlTranspose n e Y ξ U F = G := by
    refine sub_eq_zero.1 ((nondegenerate_weightedPairing hw).1 _ fun B ↦ ?_)
    rw [LinearMap.map_sub₂, weightedPairing_comm _ (regionCurlTranspose n e Y ξ U F),
      weightedPairing_comm _ G, key, sub_self]
  rw [hG]
  exact Complex.coe_smul _ _

variable {e} in
/-- **`DᵀD` at a full bond is the curl-curl** (YM3 L30194, L30302–30304): at an inner bond all of
whose plaquettes are inner (`fullLinks`), `(D_Uᵀ D_U B)(b) = ξ · ξ⁻³ D⋆(T B̃)(b)`, i.e.
`ξ` times `curlAdjointCurl` of the zero extension `B̃` (the codifferential reads only the
plaquettes through `b`, `covariantCurlAdjoint_congr_of_mem_links`). -/
theorem coe_regionCurlTranspose_regionCurl_apply_of_full {Y : Finset X} {ξ : ℝ} (hξ : ξ ≠ 0)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (B : ↥(innerBonds e Y) → tracelessSubmodule n)
    (b : ↥(innerBonds e Y))
    (hb : ∀ p : LatticePlaquette X ι, b.1 ∈ p.links e → p.corners e ⊆ ↑Y) :
    (regionCurlTranspose n e Y ξ U (regionCurl n e Y ξ U B) b : Matrix n n ℂ) =
      ξ • curlAdjointCurl e U ξ (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ)) b.1 := by
  rw [coe_regionCurlTranspose_apply hξ, curlAdjointCurl]
  have hF : covariantCurlAdjoint e U (fun p ↦ if h : p ∈ innerPlaquettes e Y then
        (regionCurl n e Y ξ U B ⟨p, h⟩ : Matrix n n ℂ) else 0) b.1 =
      covariantCurlAdjoint e U (((ξ⁻¹ : ℝ) : ℂ) •
        covariantExtCurl e U (fun l ↦ (innerExtend n e Y B l : Matrix n n ℂ))) b.1 := by
    refine covariantCurlAdjoint_congr_of_mem_links e U fun p hp ↦ ?_
    have hpi : p ∈ innerPlaquettes e Y := mem_innerPlaquettes.2 (hb p hp)
    rw [dite_eq_left hpi]
    rfl
  rw [hF, map_smul, Pi.smul_apply, Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  field_simp

end Region

end LatticeGauge.LargeField
