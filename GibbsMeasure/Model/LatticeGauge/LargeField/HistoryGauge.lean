/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryRegions
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient
public import GibbsMeasure.Model.LatticeGauge.GaugeFixingWeight
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepOutcomes
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation

/-!
# The group mean, the gauge factor and the action of a weight

`YM3/YM3_main.tex` (upstream `5d883a6`):

* `IsGroupMean V W` (I-3-23, L896–903): `W ∈ SU(n)` is a group mean of the family `V` of `SU(n)`
  matrices, `max_i |V_i W⁻¹ - 1| < 1` and `∑_i log(V_i W⁻¹) = 0` (the logarithmic series,
  operator norm); `HasUniqueGroupMean V`: the family has exactly one group mean (the set `𝖤_n` of
  lem:unique-group-mean, L1699–1702); `groupMean V`: that mean, `Av(𝐕)` (L1003–1008: "The
  notation `Av` denotes that unique group mean"), `1` off `𝖤_n`, where no statement reads it.
  `coe_groupMean_eq_lieExpMean_top`: **on families of diameter at most `1/40` it is the carrier's
  YM3 mean** `av = NormedSpace.lieExpMean ⊤` (I-3-28, W118's existence and uniqueness,
  `eq_lieExpMean_top_of_sum_seriesLog_eq_zero`), whenever the unique mean is within `1/10` of one
  member (the source's uniqueness "without the additional `1/10` condition" in `G` is not proved
  in the carrier; Divergences row YM3-HIST-CONSTANTS).
* `blockContours W x`, `contourVariable W x` (I-3-48, L1003–1006): the transports of a field `W`
  of the fine torus `(ℤ/LN)^ι` along the contours `𝒢(y, x)` (`contourFamily` of the offset of
  `x`) from the centre `y` of the block of `x`, and their unique group mean `V(y, x)`.
* `gaugeFactor W P″ 𝗑 ε` (I-3-68, L1795–1806): `∏_{y∈P″} ∏_{x∈B(y)∖{y}} 1{|V(y,x)-1|<ε}
  𝗓(𝗑,ε)⁻¹ e^{-𝗑(1-½ tr V(y,x))}` (the carrier's `gaugeFixing` at `α = 𝗑⁻¹`, normalised by
  `gaugeFixingNormalizer` on the Haar probability of `SU(n)`, I-3-67), and `0` when a required
  mean is undefined; `gaugeFactor_nonneg`, and `gaugeFactor_le`: at most `𝗓^{-#(B(P″) ∖ P″)}`,
  `#(B(P″) ∖ P″) = (L^d - 1) #P″` (`card_noncentralSites`).
* `groupMean_mul_right`, `blockContours_gaugeTransform`: `V^u(y, x) = V(y, x) u(x)⁻¹` when
  `u(y) = 1`; `integral_gaugeFactor_gaugeTransform`: **I-3-71**, the gauge factor integrates to `1`
  along its residual orbit (Haar invariance under inversion and translation).
* `ConstructionData.historyGaugeFactor h k U`: `𝔊_h = ∏_{t ≤ k} 𝔊_{t-1}(V_{t-1}; P_t″)` (II-5-14,
  L33831–33837; I-3-69 at `(x_{t-1}, ε_{t-1})`), `V_j = ℳ^j U` (`finestAverage` by `stepMean`),
  `P_t″` the level-`t` sites of `B(P_t″)` (`gaugeRegion`).
* `cutoffWilsonAction_eq_sum_trace` (I-2-12, L521–526): at `SU(2)` the carrier's
  `cutoffWilsonAction ζ U = ∑_p ζ(p)(1 - Re tr U_p / 2)` is the source's
  `A(c, U) = ∑_p c(p) a_p(U)`, `a_p = 1 - ½ tr U_p`, at real weights (`tr U_p` is real on
  `SU(2)`, `trace_im_eq_zero_fin_two`).
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The group mean -/

section Mean

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- **A group mean** (YM3_main.tex (I-3-23), L896–903) of a finite family `V` of `SU(n)`
matrices: `W ∈ SU(n)` with `max_i |V_i W⁻¹ - 1| < 1` and `∑_i log(V_i W⁻¹) = 0`, the logarithm the
series (L882–886), `|·|` the operator norm. -/
def IsGroupMean (V : κ → Matrix.specialUnitaryGroup n ℂ) (W : Matrix.specialUnitaryGroup n ℂ) :
    Prop :=
  (∀ i, ‖((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < 1) ∧
    ∑ i, NormedSpace.seriesLog ℂ ((V i * W⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      0

/-- **The families with exactly one group mean** (the set `𝖤_n` of lem:unique-group-mean,
L1699–1702). -/
def HasUniqueGroupMean (V : κ → Matrix.specialUnitaryGroup n ℂ) : Prop :=
  ∃! W, IsGroupMean V W

open Classical in
/-- **The unique group mean** `Av(𝐕)` (YM3_main.tex L1003–1008, "the notation `Av` denotes that
unique group mean"; I-3-28, L940–946): the group mean of a family of `𝖤_n`; `1` off `𝖤_n`, where
no statement reads it (the source's contour variables and gauge factor are undefined, resp. `0`,
there). -/
noncomputable def groupMean (V : κ → Matrix.specialUnitaryGroup n ℂ) :
    Matrix.specialUnitaryGroup n ℂ :=
  if h : HasUniqueGroupMean V then h.exists.choose else 1

theorem isGroupMean_groupMean {V : κ → Matrix.specialUnitaryGroup n ℂ}
    (h : HasUniqueGroupMean V) : IsGroupMean V (groupMean V) := by
  simp only [groupMean, h, ↓reduceDIte]
  exact h.exists.choose_spec

theorem eq_groupMean {V : κ → Matrix.specialUnitaryGroup n ℂ} (h : HasUniqueGroupMean V)
    {W : Matrix.specialUnitaryGroup n ℂ} (hW : IsGroupMean V W) : W = groupMean V :=
  h.unique hW (isGroupMean_groupMean h)

/-- **Right translation moves a group mean** (YM3_main.tex L1848–1851: "left and right
multiplication by elements of `G` preserve the unique-mean domain"): `W` is a group mean of `V`
iff `W g` is one of `(V_i g)_i`, since `V_i g (W g)⁻¹ = V_i W⁻¹`. -/
theorem isGroupMean_mul_right_iff {V : κ → Matrix.specialUnitaryGroup n ℂ}
    {W g : Matrix.specialUnitaryGroup n ℂ} :
    IsGroupMean (fun i ↦ V i * g) (W * g) ↔ IsGroupMean V W := by
  have e (i : κ) : V i * g * (W * g)⁻¹ = V i * W⁻¹ := by group
  simp only [IsGroupMean, e]

/-- **Right translation preserves the unique-mean domain `𝖤_n`** (L1848–1850). -/
theorem hasUniqueGroupMean_mul_right_iff {V : κ → Matrix.specialUnitaryGroup n ℂ}
    (g : Matrix.specialUnitaryGroup n ℂ) :
    HasUniqueGroupMean (fun i ↦ V i * g) ↔ HasUniqueGroupMean V := by
  constructor
  · rintro ⟨W, hW, hu⟩
    refine ⟨W * g⁻¹, isGroupMean_mul_right_iff.1 (by rwa [inv_mul_cancel_right]),
      fun W' hW' ↦ ?_⟩
    rw [← hu (W' * g) (isGroupMean_mul_right_iff.2 hW'), mul_inv_cancel_right]
  · rintro ⟨W, hW, hu⟩
    refine ⟨W * g, isGroupMean_mul_right_iff.2 hW, fun W' hW' ↦ ?_⟩
    have h' : IsGroupMean V (W' * g⁻¹) :=
      isGroupMean_mul_right_iff.1 (by rwa [inv_mul_cancel_right])
    rw [← hu _ h', inv_mul_cancel_right]

/-- **The unique group mean is right covariant** (L1850–1851): `Av((V_i g)_i) = Av(V) g` on
`𝖤_n`. -/
theorem groupMean_mul_right {V : κ → Matrix.specialUnitaryGroup n ℂ} (h : HasUniqueGroupMean V)
    (g : Matrix.specialUnitaryGroup n ℂ) : groupMean (fun i ↦ V i * g) = groupMean V * g :=
  (eq_groupMean ((hasUniqueGroupMean_mul_right_iff g).2 h)
    (isGroupMean_mul_right_iff.2 (isGroupMean_groupMean h))).symm

/-- **Witness**: the constant family of `W` has the group mean `W` (`log 1 = 0`). -/
theorem isGroupMean_const (W : Matrix.specialUnitaryGroup n ℂ) :
    IsGroupMean (fun _ : κ ↦ W) W := by
  refine ⟨fun _ ↦ by simp, by simp⟩

/-- **On small families the unique group mean is the carrier's YM3 mean** `av = lieExpMean ⊤`
(I-3-28, L907–956: W118's uniqueness of the solution of the mean equation within `1/10` of one
member, `NormedSpace.eq_lieExpMean_top_of_sum_seriesLog_eq_zero`), for families of relative
diameter at most `1/40` (I-3-26). -/
theorem coe_groupMean_eq_lieExpMean_top [Nonempty n] {V : κ → Matrix.specialUnitaryGroup n ℂ}
    (h : HasUniqueGroupMean V)
    (hd : ∀ i j, ‖((V i * (V j)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1 / 40)
    (i₁ : κ)
    (h₁ : ‖((V i₁ * (groupMean V)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      1 / 10) :
    (groupMean V : Matrix n n ℂ) =
      NormedSpace.lieExpMean (⊤ : Submodule ℂ (Matrix n n ℂ)) fun i ↦ (V i : Matrix n n ℂ) := by
  let toU : Matrix.specialUnitaryGroup n ℂ → (Matrix n n ℂ)ˣ := fun g ↦
    ⟨g, (g⁻¹ : Matrix.specialUnitaryGroup n ℂ), by
      rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one],
      by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]⟩
  have hmul (g g' : Matrix.specialUnitaryGroup n ℂ) :
      (toU g : Matrix n n ℂ) * (((toU g')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        ((g * g'⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    rw [Submonoid.coe_mul]
    rfl
  exact NormedSpace.eq_lieExpMean_top_of_sum_seriesLog_eq_zero (fun i ↦ toU (V i))
    (fun i j ↦ by rw [hmul]; exact hd i j) (toU (groupMean V)) i₁ (by rw [hmul]; exact h₁)
    (by simp_rw [hmul]; exact (isGroupMean_groupMean h).2)

end Mean

/-! ### The contour variables and the gauge factor -/

section Gauge

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {L N : ℕ}

variable (L N) in
/-- **The contour transports of a site** (YM3_main.tex I-3-48, L1003–1006): for a field `W` of the
fine torus `(ℤ/LN)^ι` and a site `x`, the transports of `W` along the contours `𝒢(y, x)` from the
centre `y` of the block of `x` (`contourFamily` of the offset of `x`). -/
def blockContours (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) :
    contourFamily (torusBlockOffset L N x) → Matrix.specialUnitaryGroup n ℂ :=
  fun Γ ↦ pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x)) Γ

variable (L N) in
/-- **The averaged contour variable** `V(y, x)` (YM3_main.tex I-3-48, L1003–1006; CMP 109 (0.11)):
the unique group mean of the contour transports (`blockContours`), defined where the family has a
unique group mean (`HasUniqueGroupMean`). -/
noncomputable def contourVariable
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) : Matrix.specialUnitaryGroup n ℂ :=
  groupMean (blockContours L N W x)

variable [NeZero L] [NeZero N]

variable (L N) in
/-- **The noncentral sites of the blocks of `P″`**, `⋃_{y∈P″} B(y) ∖ {y}`. -/
noncomputable def noncentralSites (P : Finset (ι → ZMod N)) : Finset (ι → ZMod (L * N)) := by
  classical
  exact univ.filter fun x ↦ torusBlockIndex L N x ∈ P ∧
    x ≠ torusBlockCenter L N (torusBlockIndex L N x)

variable (L) in
/-- **`#(B(P″) ∖ P″) = (L^d - 1) #P″`** (YM3_main.tex L33980–33981: "each block has `L³ - 1`
noncentral sites", at `d = #ι`): a block of side `L` of `(ℤ/LN)^ι` has `L^d` sites
(`AbelianGauge.card_filter_torusBlockIndex_eq`), one of which is its centre. -/
theorem card_noncentralSites (P : Finset (ι → ZMod N)) :
    (noncentralSites L N P).card = (L ^ Fintype.card ι - 1) * P.card := by
  classical
  have hfib : ∀ y ∈ P, ((noncentralSites L N P).filter fun x ↦ torusBlockIndex L N x = y).card =
      L ^ Fintype.card ι - 1 := by
    intro y hy
    have he : (noncentralSites L N P).filter (fun x ↦ torusBlockIndex L N x = y) =
        (univ.filter fun x ↦ torusBlockIndex L N x = y).erase (torusBlockCenter L N y) := by
      ext x
      simp only [noncentralSites, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨⟨-, hx⟩, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨⟨hy, hx⟩, rfl⟩
    have hc : torusBlockCenter L N y ∈ univ.filter fun x ↦ torusBlockIndex L N x = y :=
      mem_filter.2 ⟨mem_univ _, torusBlockIndex_torusBlockCenter y⟩
    rw [he, card_erase_of_mem hc, AbelianGauge.card_filter_torusBlockIndex_eq]
  rw [card_eq_sum_card_fiberwise (f := torusBlockIndex L N) (t := P)
    fun x hx ↦ (mem_filter.1 hx).2.1, sum_congr rfl hfib, sum_const, smul_eq_mul, Nat.mul_comm]

variable (L N) in
open Classical in
/-- **The gauge factor** `𝔊(V; P″; 𝗑, ε)` (YM3_main.tex I-3-68, L1795–1806; CMP 109
(0.14)–(0.16)): `∏_{y∈P″} ∏_{x∈B(y)∖{y}} 1{|V(y,x)-1|<ε} 𝗓(𝗑,ε)⁻¹ e^{-𝗑(1-½ tr V(y,x))}`, the
carrier's `gaugeFixing` at `α = 𝗑⁻¹` divided by its normaliser `𝗓(𝗑, ε)`
(`gaugeFixingNormalizer` on the Haar probability of `SU(n)`, I-3-67), and `0` when a required
mean is undefined (L1803). -/
noncomputable def gaugeFactor
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) (xc ε : ℝ) : ℝ :=
  if ∀ x ∈ noncentralSites L N P, HasUniqueGroupMean (blockContours L N W x) then
    ∏ x ∈ noncentralSites L N P,
      gaugeFixing xc⁻¹ ε (contourVariable L N W x : Matrix n n ℂ) /
        gaugeFixingNormalizer xc⁻¹ ε (specialUnitaryHaar n)
  else 0

/-- **The gauge factor is nonnegative** (L1806: "each of its factors lies between zero and
`𝗓⁻¹`"), for `𝗓 ≥ 0`. -/
theorem gaugeFactor_nonneg
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) (xc ε : ℝ)
    (hz : 0 ≤ gaugeFixingNormalizer xc⁻¹ ε (specialUnitaryHaar n)) :
    0 ≤ gaugeFactor L N W P xc ε := by
  unfold gaugeFactor
  split_ifs
  · exact prod_nonneg fun _ _ ↦ div_nonneg (gaugeFixing_nonneg _ _ _) hz
  · exact le_rfl

/-- **The gauge factor of the empty set of blocks is `1`.** -/
theorem gaugeFactor_empty
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (xc ε : ℝ) : gaugeFactor L N W ∅ xc ε = 1 := by
  have h : noncentralSites L N (∅ : Finset (ι → ZMod N)) = ∅ := by
    ext x; simp [noncentralSites]
  simp [gaugeFactor, h]

/-- **The normaliser `𝗓` is nonnegative** (I-3-67: the integral of a nonnegative function). -/
theorem gaugeFixingNormalizer_specialUnitaryHaar_nonneg (α ε : ℝ) :
    0 ≤ gaugeFixingNormalizer α ε (specialUnitaryHaar n) :=
  integral_nonneg fun _ ↦ gaugeFixing_nonneg _ _ _

/-- **Each factor of the gauge factor is at most `𝗓⁻¹`** (L1806: "each of its factors lies between
zero and `𝗓⁻¹`"; Prop II-5-46): at `α = 𝗑⁻¹ > 0` the gauge-fixing function is at most `1` on the
unitary matrices (`gaugeFixingWeight_le_one`), so `𝔊(W; P″; 𝗑, ε) ≤ 𝗓(𝗑, ε)^{-#(B(P″) ∖ P″)}`, one
factor per noncentral site. -/
theorem gaugeFactor_le
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) {xc : ℝ} (hx : 0 < xc) (ε : ℝ) :
    gaugeFactor L N W P xc ε ≤
      (gaugeFixingNormalizer xc⁻¹ ε (specialUnitaryHaar n))⁻¹ ^ (noncentralSites L N P).card := by
  have hz := gaugeFixingNormalizer_specialUnitaryHaar_nonneg (n := n) xc⁻¹ ε
  unfold gaugeFactor
  split_ifs
  · rw [← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (gaugeFixing_nonneg _ _ _) hz)
      fun y _ ↦ ?_
    refine (div_le_div_of_nonneg_right ?_ hz).trans_eq (one_div _)
    exact Set.indicator_apply_le' (fun _ ↦ gaugeFixingWeight_le_one (inv_pos.2 hx)
      ⟨_, Matrix.specialUnitaryGroup_le_unitaryGroup (contourVariable L N W y).2⟩)
      fun _ ↦ zero_le_one
  · exact pow_nonneg (inv_nonneg.2 hz) _

/-- **The contour transports of a gauge-transformed field** (YM3_main.tex L1850–1851:
`V^u(y, x) = V(y, x) u(x)⁻¹`, "since `u(y) = 1`"): a gauge transformation equal to `1` at the
centre `y` of the block of `x` moves every contour transport `y → x` by `u(x)⁻¹` on the right
(`pathHolonomy_gaugeTransform`; the contours end at `x`). -/
theorem blockContours_gaugeTransform
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) (x : ι → ZMod (L * N))
    (hu : u (torusBlockCenter L N (torusBlockIndex L N x)) = 1) :
    blockContours L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) x =
      fun Γ ↦ blockContours L N W x Γ * (u x)⁻¹ := by
  funext Γ
  simp only [blockContours]
  rw [pathHolonomy_gaugeTransform, hu, one_mul, pathEnd_of_mem_contourFamily Γ.2,
    sum_zsmul_single_one, torusBlockCenter_torusBlockIndex_add_torusBlockOffset]

/-- **The centre of a block is not a noncentral site.** -/
theorem torusBlockCenter_notMem_noncentralSites (P : Finset (ι → ZMod N))
    (x : ι → ZMod (L * N)) :
    torusBlockCenter L N (torusBlockIndex L N x) ∉ noncentralSites L N P := by
  intro h
  simp only [noncentralSites, mem_filter, mem_univ, true_and] at h
  exact h.2 (by rw [torusBlockIndex_torusBlockCenter])

variable (L N) in
/-- **The gauge factor integrates to one along its residual gauge orbit** (YM3_main.tex I-3-71,
L1838–1857): if all the means `V(y, x)` of `𝔊(V; P″; 𝗑, ε)` exist (I-3-68) and `u` equals `1`
outside `B(P″) ∖ P″`, then `∫ 𝔊(V^u; P″; 𝗑, ε) ∏_{x ∈ B(P″)∖P″} du(x) = 1`, for `𝗑, ε > 0`
(I-3-67). Here `u` is the extension by `1` of `v : B(P″) ∖ P″ → SU(n)`, integrated against the
product of Haar probabilities. Proof as printed: `V^u(y, x) = V(y, x) u(x)⁻¹`
(`blockContours_gaugeTransform`, `groupMean_mul_right`), each variable occurs in one factor, and
invariance of the Haar measure under inversion and translation makes each factor `𝗓/𝗓 = 1`. -/
theorem integral_gaugeFactor_gaugeTransform
    (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (P : Finset (ι → ZMod N)) {xc ε : ℝ} (hxc : 0 < xc) (hε : 0 < ε)
    (hW : ∀ x ∈ noncentralSites L N P, HasUniqueGroupMean (blockContours L N W x)) :
    ∫ v, gaugeFactor L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun z ↦ if hz : z ∈ noncentralSites L N P then v ⟨z, hz⟩ else 1) W) P xc ε
      ∂(Measure.pi fun _ : noncentralSites L N P ↦ specialUnitaryHaar n) = 1 := by
  classical
  set z := gaugeFixingNormalizer xc⁻¹ ε (specialUnitaryHaar n) with hzdef
  have hz : 0 < z :=
    gaugeFixingNormalizer_pos Matrix.specialUnitaryGroup_le_unitaryGroup _ (inv_pos.2 hxc) hε
  let F : noncentralSites L N P → Matrix.specialUnitaryGroup n ℂ → ℝ := fun x w ↦
    gaugeFixing xc⁻¹ ε ((contourVariable L N W x * w⁻¹ : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) / z
  have hcov (v : noncentralSites L N P → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * N)) (hx : x ∈ noncentralSites L N P) :
      blockContours L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun z ↦ if hz : z ∈ noncentralSites L N P then v ⟨z, hz⟩ else 1) W) x =
        fun Γ ↦ blockContours L N W x Γ * (v ⟨x, hx⟩)⁻¹ := by
    rw [blockContours_gaugeTransform W _ x
      (dite_eq_right (torusBlockCenter_notMem_noncentralSites P x)), dite_eq_left hx]
  have hfac (v : noncentralSites L N P → Matrix.specialUnitaryGroup n ℂ) :
      gaugeFactor L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun z ↦ if hz : z ∈ noncentralSites L N P then v ⟨z, hz⟩ else 1) W) P xc ε =
        ∏ x, F x (v x) := by
    unfold gaugeFactor
    rw [ite_eq_left fun x hx ↦ by
      rw [hcov v x hx]; exact (hasUniqueGroupMean_mul_right_iff _).2 (hW x hx),
      ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have e : contourVariable L N (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (fun z ↦ if hz : z ∈ noncentralSites L N P then v ⟨z, hz⟩ else 1) W) x =
        contourVariable L N W x * (v x)⁻¹ := by
      unfold contourVariable
      rw [hcov v x x.2]
      exact groupMean_mul_right (hW x x.2) _
    rw [e]
  have hF (x : noncentralSites L N P) : ∫ w, F x w ∂(specialUnitaryHaar n) = 1 := by
    have h1 : ∫ w, gaugeFixing xc⁻¹ ε ((contourVariable L N W x * w⁻¹ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) ∂(specialUnitaryHaar n) =
        ∫ w, gaugeFixing xc⁻¹ ε ((contourVariable L N W x * w : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) ∂(specialUnitaryHaar n) :=
      integral_inv_eq_self (fun w ↦ gaugeFixing xc⁻¹ ε
        ((contourVariable L N W x * w : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) _
    have h2 : ∫ w, gaugeFixing xc⁻¹ ε ((contourVariable L N W x * w :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) ∂(specialUnitaryHaar n) = z :=
      integral_mul_left_eq_self (fun w : Matrix.specialUnitaryGroup n ℂ ↦
        gaugeFixing xc⁻¹ ε (w : Matrix n n ℂ)) _
    simp only [F]
    rw [integral_div, h1, h2, div_self hz.ne']
  calc _ = ∫ v, ∏ x, F x (v x)
        ∂(Measure.pi fun _ : noncentralSites L N P ↦ specialUnitaryHaar n) :=
        congrArg (fun f ↦ ∫ v, f v ∂(Measure.pi fun _ ↦ _)) (funext hfac)
    _ = ∏ x, ∫ w, F x w ∂(specialUnitaryHaar n) := integral_fintype_prod_eq_prod F
    _ = 1 := Finset.prod_eq_one fun x _ ↦ hF x

end Gauge

/-! ### The gauge factor of a history -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The block fields** `V_j = ℳ^j U` (YM3_main.tex L33831: "Evaluate the tests at
`V_j = ℳ^j U`"), the level-`j` averages of a bare field by the one-step maps `stepMean`
(`finestAverage`, carrier level `K - j`). -/
noncomputable def blockField (j : ℕ) (U : LevelField ι n D.L N K) :
    LevelField ι n D.L N (K - j) :=
  fun b ↦ finestAverage D.L N (K - j) U b (stepMean D N)

/-- **The gauge-fixed sites of step `t = k + 1`** `P_t″`: the level-`t` sites of `B(P_t″)`
(L33664, `gaugeRegion`). -/
noncomputable def gaugeSites (h : D.HistoryRecord x N K) (k : ℕ) :
    Finset (ι → ZMod (towerSize D.L N (K - (k + 1)))) := by
  classical
  exact univ.filter fun y ↦ D.topCell x N K k y ∈ D.gaugeRegion x N K h k

/-- **The gauge factor of a step** `𝔊_k(V; P″) = 𝔊(V; P″; x_k, ε_k)` (YM3_main.tex I-3-69,
L1809–1812), `ε_k = A₀ g_k y_k^{𝔭₀}` (`smallFieldThreshold`, II-1-11), `g_k = x_k^{-1/2}`, on the
level-`k` field read on the fine torus of the step (`stepField`). -/
noncomputable def stepGaugeFactor (k : ℕ) (V : LevelField ι n D.L N (K - k))
    (P : Finset (ι → ZMod (towerSize D.L N (K - (k + 1))))) : ℝ :=
  gaugeFactor D.L (towerSize D.L N (K - (k + 1))) (stepField D.L N K k V) P (x k)
    (smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x k))⁻¹)

/-- **The gauge factor of a history** `𝔊_h = ∏_{t ≤ k} 𝔊_{t-1}(V_{t-1}; P_t″)` (YM3_main.tex
II-5-14, L33831–33837), `V_j = ℳ^j U`. -/
noncomputable def historyGaugeFactor (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) : ℝ :=
  ∏ j ∈ range k, D.stepGaugeFactor x N K j (D.blockField N K j U) (D.gaugeSites x N K h j)

end ConstructionData

/-! ### The action of a weight -/

section Action

/-- **The trace of an `SU(2)` matrix is real**: `U⋆ = U⁻¹ = adj U` (`det U = 1`), so
`U₁₁ = conj U₀₀`. -/
theorem trace_im_eq_zero_fin_two (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 := by
  have hstar : star (U : Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    have hdet : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := U.2.2
    have hu : star (U : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := U.2.1.1
    have h1 : (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate * U = 1 := by
      rw [Matrix.adjugate_mul, hdet, one_smul]
    calc star (U : Matrix (Fin 2) (Fin 2) ℂ)
        = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U * (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by rw [← mul_assoc, hu, one_mul]
  have h11 := congrFun (congrFun hstar 1) 1
  rw [Matrix.adjugate_fin_two] at h11
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h11
  rw [Matrix.trace_fin_two, ← h11]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **The weighted action at `SU(2)`** (YM3_main.tex I-2-12, L521–526; I-0-4, L478–495): the
carrier's `cutoffWilsonAction ζ U = ∑_p ζ(p)(1 - Re tr U_p / 2)` is the source's
`A(ζ, U) = ∑_p ζ(p) a_p(U)`, `a_p = 1 - ½ tr U_p`, for real weights `ζ`. -/
theorem cutoffWilsonAction_eq_sum_trace (ζ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ)
    (U : LevelField ι (Fin 2) L N K) :
    (cutoffWilsonAction L N K ζ U : ℂ) = ∑ p, (ζ p : ℂ) * (1 - (1 / 2 : ℂ) *
      ((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).trace) := by
  rw [cutoffWilsonAction, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  set g := plaquetteHolonomy (Pi.single · 1) U p
  have htr : ((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix _ _ ℂ) := by
    have e : toUnitaryLevelField U = Matrix.specialUnitaryGroup.toUnitary ∘ U := rfl
    rw [e, ← map_plaquetteHolonomy, Matrix.specialUnitaryGroup.coe_toUnitary]
  have him := trace_im_eq_zero_fin_two g
  rw [Complex.ofReal_mul, normalizedWilsonEnergy, htr]
  congr 1
  apply Complex.ext <;> simp [him]

end Action

end LatticeGauge.LargeField
