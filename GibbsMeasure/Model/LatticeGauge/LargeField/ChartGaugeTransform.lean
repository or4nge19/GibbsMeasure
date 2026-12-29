/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartCoarseData
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.LandauChart

/-!
# The gauge transformation of the averaged relative variables

T. Bałaban, CMP 98 (1985), 17, §C, (101)–(108): the gauge transformation `u` that takes the axial
representative to the configuration `U₁` of the averages `Ū̄₁^j`, written through those averages,

  `u(x) = ∏_{j=k-1}^{0} R(U₀(Γ^{(j+1)}_{x_{j+1},x}))⁻¹ [(R̄^j_{0,x_{j+1}} Ū̄₁^j)‾⁻¹
    (R̄^j_{0,x_{j+1}} Ū̄₁^j)(Γ_{x_{j+1},x_j})]`   (106),

`x_j` the sites of the levels containing `x`, `(R̄ Ū̄₁)‾` the exponential of the logarithmic average
(105) (`relativeLogAverage`), `R(g) h = g h g⁻¹`. This is the gauge `u_k⁰` of CMP 99a (1.29) in the
single-contour axial gauge. On the tower of tori (carrier level `i = k - j`), for two families of
unitary fields on the levels, the backgrounds `W₀ i` (Bałaban's `Ū₀^j`) and the fields `W i`
(`Ū̄₁^j Ū₀^j`), and an order `o` of the directions (the contours `Γ_{y,x}` of CMP 98 (52) are the
axial words in the order `o`):

* `blockTransport L o V x`: the transport by `V` from the centre of the block of `x` to `x`;
* `chartGaugeFactor L o V₀ V x`: the bracket of (106) at `x`,
  `g(x_{j+1})⁻¹ V(Γ_{x_{j+1},x}) V₀(Γ_{x_{j+1},x})⁻¹`, `g = exp` of the (105) average;
* `chartGaugeLevel A L N o W₀ W i`: on level `0` it is `1`, and
  `P_{i+1}(x) = T(x)⁻¹ P_i(x_i) c(x) T(x)`, `T = blockTransport`, `c = chartGaugeFactor`. The gauge
  `u = u_k⁰` is `chartGaugeLevel A L N o W₀ W K` on the finest level.

**Results.**
* (108) (`relTransport_chartGaugeLevel`): the relative transport of `P_{i+1}` along the contour of
  an offset of a block, at the background, is the relative contour variable of `W`.
* (107) (`finestGaugeTransformAverage_chartGaugeLevel`): `P_i` is the average on level `i` of `u`
  (CMP 98 (78)–(80), `finestGaugeTransformAverage`, single contours), so `(R₀u)‾^k = 1` on the
  coarsest level, the condition (81) (`finestGaugeTransformAverage_chartGaugeLevel_zero`).
* (106) (`chartGaugeLevel_eq_prod`): at the backgrounds of a finest field `U₀`
  (`levelFieldN`), `u(x)` is the ordered product over the levels of the brackets conjugated by
  the contour transports of depth `j + 1` (`averageFrame`).
* Witness: `W = W₀` gives `u = 1` on every level (`chartGaugeLevel_self`).

**The `SU(n)` chart of CMP 99a.** The backgrounds of the constraints (1.29) are the unitary
averages of an `SU(n)` field (`LargeField.finestBackground_eq`), so on the whole torus `u`
satisfies (1.29) (`isAveragedGaugeConstraint_chartGaugeLevel`). The colour fields of `Multiscale`
(`IsLandauGauge`, `IsChartRegular`) take the level field through `toUnitaryLevelField` on the torus
`n := towerSize L N K`; the gradient of a 1-form at that background is Bałaban's covariant
derivative with the `SU(n)` matrices (`oneFormGradientAt_toUnitaryLevelField`).

## Reading

(106)–(108) hold for the single contours `Γ_{y,x}` of CMP 98 (52). With the logarithmic averages
over the contour family as written (frames the exponentials of the mean of the logarithms over
`contourFamily`), the axial condition fixes a barycenter, and `u` has no closed form of this kind.
Over a block transport `W` with `W(V)(y, y) = 1` the closed form and its uniqueness hold
(`ChartGaugeTransformOf`: `chartGaugeLevelOf`, `existsUnique_chartGaugeLevelOf`; the axial word is
the instance `chartGaugeLevelOf_blockTransport`, the averaged contour variable (0.11) meets the
hypothesis), and at the flat background the averages of gauge transformations do not depend on the
contour choice (`FlatGaugeAverageContour`). So `(R₀u)‾` here is the average with one axial word per
offset (`isContourChoice_axialWord`).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### One block -/

section Block

variable (L : ℕ) (o : List ι) {M : ℕ}

/-- **The transport from the centre of the block** of `x` to `x`, by `V`, along the axial word of
the offset of `x` in the order `o` (CMP 98 (52): `V(Γ_{x₁, x})`, `x₁` the centre). -/
noncomputable def blockTransport (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) : unitary A :=
  pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x))
    (axialWord o (torusBlockOffset L M x))

/-- **The bracket of CMP 98 (106)** at `x`: `g(x₁)⁻¹ V(Γ_{x₁,x}) V₀(Γ_{x₁,x})⁻¹`, `x₁` the centre of
the block of `x`, `g = exp` of the logarithmic average (105) of the relative contour variables over
the block, with one axial word per offset. -/
noncomputable def chartGaugeFactor (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) : Aˣ :=
  (expUnit (relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
      (torusBlockCenter L M (torusBlockIndex L M x))))⁻¹ *
    Unitary.toUnits (blockTransport L o V x * (blockTransport L o V₀ x)⁻¹)

/-- **Witness**: the bracket is `1` when the field is the background. -/
@[simp]
theorem chartGaugeFactor_self (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) : chartGaugeFactor L o V V x = 1 := by
  simp [chartGaugeFactor]

variable [NeZero L] [NeZero M]

omit [Fintype ι] in
/-- **The transport from a centre is trivial.** -/
@[simp]
theorem blockTransport_torusBlockCenter (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (z : ι → ZMod M) : blockTransport L o V (torusBlockCenter L M z) = 1 := by
  simp [blockTransport, torusBlockOffset_torusBlockCenter]

/-- **The bracket at a centre** is the inverse of the exponential of the average. -/
theorem chartGaugeFactor_torusBlockCenter (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (z : ι → ZMod M) :
    chartGaugeFactor L o V₀ V (torusBlockCenter L M z) =
      (expUnit (relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M z)))⁻¹ := by
  simp [chartGaugeFactor, torusBlockIndex_torusBlockCenter]

/-- **The transport to an offset of a block** is the transport along its axial word. -/
theorem blockTransport_torusBlockCenter_add (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (z : ι → ZMod M) {q : ι → ℤ} (hq : q ∈ blockOffsets (ι := ι) L) :
    blockTransport L o V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) =
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) (axialWord o q) := by
  obtain ⟨hix, hox⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
    (mem_blockOffsets.1 hq)
  rw [blockTransport, hix, hox]

/-- **The one-step relative transport** (the mechanism of CMP 98 (108)): if `v` on the fine sites
is `T(x)⁻¹ p(x₁) c(x) T(x)`, `T` the transport by the background `V₀` from the centre `x₁` of the
block, then along the axial word of an offset `q` from the centre of the block `z` the relative
transport of `v` at `V₀` is `c(z)⁻¹ c(z + q)`. -/
theorem relTransport_of_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (p : (ι → ZMod M) → Aˣ)
    (c v : (ι → ZMod (L * M)) → Aˣ)
    (hv : ∀ x, v x = (Unitary.toUnits (blockTransport L o V₀ x))⁻¹ *
      (p (torusBlockIndex L M x) * c x) * Unitary.toUnits (blockTransport L o V₀ x))
    (z : ι → ZMod M) {q : ι → ℤ} (hq : q ∈ blockOffsets (ι := ι) L) :
    relTransport (Pi.single · 1) (Unitary.toUnits ∘ V₀) v (torusBlockCenter L M z)
        (axialWord o q) =
      (c (torusBlockCenter L M z))⁻¹ *
        c (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) := by
  have hend : pathEnd (Pi.single · (1 : ZMod (L * M))) (torusBlockCenter L M z) (axialWord o q) =
      torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)) := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  obtain ⟨hix, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
    (mem_blockOffsets.1 hq)
  have hT : pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ V₀) (torusBlockCenter L M z)
      (axialWord o q) = Unitary.toUnits (blockTransport L o V₀
        (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))) := by
    rw [blockTransport_torusBlockCenter_add L o V₀ z hq, map_pathHolonomy]
  rw [relTransport, hend, hT, hv, hv, hix, torusBlockIndex_torusBlockCenter,
    blockTransport_torusBlockCenter, map_one]
  group

end Block

/-! ### The levels of the tower -/

section Tower

variable {L N : ℕ} (o : List ι)

variable (A L N) in
/-- **The averages on the levels of the gauge transformation** of CMP 98 (106) (CMP 98 (107)):
`1` on level `0`; on level `i + 1`, `P_{i+1}(x) = T(x)⁻¹ P_i(x₁) c(x) T(x)`, `x₁` the block of `x`,
`T` the transport by the background `W₀ (i + 1)` from the centre of the block (`blockTransport`)
and `c` the bracket of (106) (`chartGaugeFactor`). The gauge `u_k⁰` is the finest level. -/
noncomputable def chartGaugeLevel
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) :
    (i : ℕ) → (ι → ZMod (towerSize L N i)) → Aˣ
  | 0 => fun _ ↦ 1
  | i + 1 => fun x ↦
      (Unitary.toUnits (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x))⁻¹ *
        (chartGaugeLevel W₀ W i (torusBlockIndex L (towerSize L N i) x) *
          chartGaugeFactor L o (M := towerSize L N i) (W₀ (i + 1)) (W (i + 1)) x) *
        Unitary.toUnits (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x)

variable {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

@[simp]
theorem chartGaugeLevel_zero (x : ι → ZMod (towerSize L N 0)) :
    chartGaugeLevel A L N o W₀ W 0 x = 1 :=
  rfl

theorem chartGaugeLevel_succ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))) :
    chartGaugeLevel A L N o W₀ W (i + 1) x =
      (Unitary.toUnits (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x))⁻¹ *
        (chartGaugeLevel A L N o W₀ W i (torusBlockIndex L (towerSize L N i) x) *
          chartGaugeFactor L o (M := towerSize L N i) (W₀ (i + 1)) (W (i + 1)) x) *
        Unitary.toUnits (blockTransport L o (M := towerSize L N i) (W₀ (i + 1)) x) :=
  rfl

/-- **Witness**: when the fields are the backgrounds the gauge transformation is `1` on every
level. -/
@[simp]
theorem chartGaugeLevel_self (i : ℕ) : chartGaugeLevel A L N o W W i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [chartGaugeLevel_succ, ih]
    erw [chartGaugeFactor_self]
    simp

/-- The averages at equal levels, along the sites of a fine site. -/
theorem chartGaugeLevel_towerIndex_congr {K a b : ℕ} (h : a = b)
    (x : ι → ZMod (towerSize L N K)) :
    chartGaugeLevel A L N o W₀ W a (towerIndex L N K a x) =
      chartGaugeLevel A L N o W₀ W b (towerIndex L N K b x) := by
  subst h
  rfl

variable [NeZero L] [NeZero N]

/-- **CMP 98 (108)**: along the axial word of an offset `q` of the block `z` of level `i`, the
relative transport of `P_{i+1}` at the background `W₀ (i + 1)` is the relative contour variable
`W(Γ) W₀(Γ)⁻¹` of the fields of level `i + 1`. -/
theorem relTransport_chartGaugeLevel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (i : ℕ)
    (z : ι → ZMod (towerSize L N i)) {q : ι → ℤ} (hq : q ∈ blockOffsets (ι := ι) L) :
    relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
        (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
      Unitary.toUnits
        (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
          (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹) := by
  refine (relTransport_of_eq L o ho ho' (M := towerSize L N i) (W₀ (i + 1))
    (chartGaugeLevel A L N o W₀ W i) (chartGaugeFactor L o (W₀ (i + 1)) (W (i + 1))) _
    (fun x ↦ rfl) z hq).trans ?_
  obtain ⟨hix, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
    (N := towerSize L N i) z (mem_blockOffsets.1 hq)
  erw [chartGaugeFactor_torusBlockCenter, chartGaugeFactor, hix,
    blockTransport_torusBlockCenter_add L o _ z hq, blockTransport_torusBlockCenter_add L o _ z hq]
  rw [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **One step of the averages** (CMP 98 (78), (107)): the one-step average, with one axial word
per offset, of `P_{i+1}` at the background `W₀ (i + 1)` is `P_i`. -/
theorem gaugeTransformAverage_chartGaugeLevel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (i : ℕ)
    (z : ι → ZMod (towerSize L N i)) :
    gaugeTransformAverage (fun q ↦ {axialWord o q}) L (towerSize L N i)
        (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1)) z =
      chartGaugeLevel A L N o W₀ W i z := by
  have hlog : gaugeTransformAverageLog (fun q ↦ {axialWord o q}) L (towerSize L N i)
      (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1)) z =
      relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) (W₀ (i + 1)) (W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) := by
    unfold gaugeTransformAverageLog relativeLogAverage contourAverage
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
    rw [Finset.mem_singleton.1 hΓ]
    exact congrArg (fun t : Aˣ ↦
      ((Finset.card ({axialWord o q} : Finset (List (ι × Bool))) : ℝ))⁻¹ •
        NormedSpace.localLog ℂ A (t : A)) (relTransport_chartGaugeLevel o ho ho' i z hq)
  have hc : chartGaugeLevel A L N o W₀ W (i + 1) (torusBlockCenter L (towerSize L N i) z) =
      chartGaugeLevel A L N o W₀ W i z *
        (expUnit (relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) (W₀ (i + 1))
          (W (i + 1)) (torusBlockCenter L (towerSize L N i) z)))⁻¹ := by
    erw [chartGaugeLevel_succ, blockTransport_torusBlockCenter, torusBlockIndex_torusBlockCenter,
      chartGaugeFactor_torusBlockCenter]
    simp
    rfl
  change chartGaugeLevel A L N o W₀ W (i + 1) (torusBlockCenter L (towerSize L N i) z) *
      expUnit (gaugeTransformAverageLog (fun q ↦ {axialWord o q}) L (towerSize L N i)
        (Unitary.toUnits ∘ W₀ (i + 1)) (chartGaugeLevel A L N o W₀ W (i + 1)) z) = _
  rw [hc, hlog, inv_mul_cancel_right]

/-- **CMP 98 (107)**: `P_i` is the average on level `i ≤ K` of the gauge transformation
`u = P_K` of the finest level (CMP 98 (78)–(80), `finestGaugeTransformAverage`, one axial word
per offset, at the backgrounds `W₀`). -/
theorem finestGaugeTransformAverage_chartGaugeLevel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {K i : ℕ}
    (hi : i ≤ K) :
    finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K (fun j ↦ Unitary.toUnits ∘ W₀ j) i
        (chartGaugeLevel A L N o W₀ W K) = chartGaugeLevel A L N o W₀ W i := by
  suffices h : ∀ n i, i + n = K → finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel A L N o W₀ W K) =
        chartGaugeLevel A L N o W₀ W i from h (K - i) i (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain rfl : K = i := by omega
    exact finestGaugeTransformAverage_self _ _
  | succ n ih =>
    intro i hi
    rw [finestGaugeTransformAverage_succ _ (by omega), ih (i + 1) (by omega)]
    funext z
    exact gaugeTransformAverage_chartGaugeLevel o ho ho' i z

/-- **The condition (81)**: the average of `u` on the coarsest level is `1`. -/
theorem finestGaugeTransformAverage_chartGaugeLevel_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (K : ℕ) :
    finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K (fun j ↦ Unitary.toUnits ∘ W₀ j) 0
        (chartGaugeLevel A L N o W₀ W K) = 1 :=
  finestGaugeTransformAverage_chartGaugeLevel o ho ho' (Nat.zero_le K)

/-! ### The product formula (106) at the averaged backgrounds -/

variable {K : ℕ}

/-- **The step of the contour variable is the transport from the centre of the block** of the
site of level `i + 1`. -/
theorem averageStep_eq_blockTransport (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) :
    averageStep A L N K o U i x = blockTransport L o (M := towerSize L N i)
      (levelFieldN A L N K U (i + 1)) (towerIndex L N K (i + 1) x) := by
  have h := torusBlockIndex_towerIndex_succ (L := L) (N := N) hi x
  calc averageStep A L N K o U i x = pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
        (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) := rfl
    _ = pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i)
          (torusBlockIndex L (towerSize L N i) (towerIndex L N K (i + 1) x)))
        (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) := by
      rw [h]
    _ = _ := rfl

/-- **CMP 98 (106), partial products**: for `m ≤ K`,
`u(x) = Φ_m⁻¹ P_{K-m}(x_{K-m}) Φ_m ∏_{l=K-m}^{K-1} Φ_{K-l}⁻¹ c_l(x_{l+1}) Φ_{K-l}`,
`Φ_m` the contour variable of depth `m` of the background (`averageFrame`). -/
theorem chartGaugeLevel_eq_mul_prod (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (x : ι → ZMod (towerSize L N K)) {m : ℕ} (hm : m ≤ K) :
    chartGaugeLevel A L N o (levelFieldN A L N K U₀) W K x =
      (Unitary.toUnits (averageFrame A L N K o U₀ m x))⁻¹ *
        chartGaugeLevel A L N o (levelFieldN A L N K U₀) W (K - m) (towerIndex L N K (K - m) x) *
        Unitary.toUnits (averageFrame A L N K o U₀ m x) *
        ((List.range' (K - m) m).map fun l ↦
          (Unitary.toUnits (averageFrame A L N K o U₀ (K - l) x))⁻¹ *
            chartGaugeFactor L o (M := towerSize L N l) (levelFieldN A L N K U₀ (l + 1)) (W (l + 1))
              (towerIndex L N K (l + 1) x) *
            Unitary.toUnits (averageFrame A L N K o U₀ (K - l) x)).prod := by
  induction m with
  | zero =>
    simp only [averageFrame_zero, map_one, inv_one, one_mul, mul_one, List.range'_zero,
      List.map_nil, List.prod_nil]
    rw [chartGaugeLevel_towerIndex_congr o (Nat.sub_zero K) x, towerIndex_self]
  | succ m ih =>
    set l := K - (m + 1) with hl
    have hlK : l + 1 ≤ K := by omega
    have hrange : List.range' l (m + 1) = l :: List.range' (K - m) m := by
      rw [List.range'_succ, show l + 1 = K - m by omega]
    rw [ih (by omega), chartGaugeLevel_towerIndex_congr o (show K - m = l + 1 by omega) x,
      chartGaugeLevel_succ, torusBlockIndex_towerIndex_succ hlK x,
      ← averageStep_eq_blockTransport o U₀ hlK x, hrange]
    simp only [List.map_cons, List.prod_cons]
    rw [show K - l = m + 1 by omega, averageFrame_succ, ← hl, map_mul]
    group

/-- **CMP 98 (106)**: at the backgrounds of a finest field `U₀` (`levelFieldN`), the gauge
transformation `u = P_K` is the ordered product over the levels `l = 0, …, K - 1` (Bałaban's
`j = k - 1, …, 0`) of the brackets `c_l(x_{l+1})` of (106) conjugated by the contour variables
`U₀(Γ^{(K-l)})` of depth `K - l` from the centre of the block of `x` of level `l` to `x`
(`averageFrame`). -/
theorem chartGaugeLevel_eq_prod (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (x : ι → ZMod (towerSize L N K)) :
    chartGaugeLevel A L N o (levelFieldN A L N K U₀) W K x =
      ((List.range K).map fun l ↦
        (Unitary.toUnits (averageFrame A L N K o U₀ (K - l) x))⁻¹ *
          chartGaugeFactor L o (M := towerSize L N l) (levelFieldN A L N K U₀ (l + 1)) (W (l + 1))
            (towerIndex L N K (l + 1) x) *
          Unitary.toUnits (averageFrame A L N K o U₀ (K - l) x)).prod := by
  rw [chartGaugeLevel_eq_mul_prod o U₀ x le_rfl,
    chartGaugeLevel_towerIndex_congr o (Nat.sub_self K) x, chartGaugeLevel_zero, mul_one,
    inv_mul_cancel, one_mul, Nat.sub_self, List.range_eq_range']

end Tower

/-! ### The `SU(n)` chart: the constraints (1.29) and the adjoint background -/

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ} (o : List ι)

/-- **The backgrounds of the constraints (1.29) are the unitary averages** of the `SU(n)` field. -/
theorem LargeField.finestBackground_eq (U₀ : LevelField ι n L N K) :
    LargeField.finestBackground L N U₀ =
      fun j ↦ Unitary.toUnits ∘ toUnitaryLevelField (LargeField.finestAverage L N j U₀) :=
  rfl

/-- **The gauge of CMP 98 (106) satisfies the constraints (1.29) on the whole torus** (CMP 98
(81)): at the averaged backgrounds of an `SU(n)` field `U₀`, for the domains equal to the torus
(`Λ_k` the coarsest level, `Λ_j = ∅` for `j < k`), `u = P_K` has `(R₀u)‾^k = 1`. -/
theorem isAveragedGaugeConstraint_chartGaugeLevel [NeZero L] [NeZero N] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (U₀ : LevelField ι n L N K)
    (W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary (Matrix n n ℂ)) :
    LargeField.IsAveragedGaugeConstraint (fun q ↦ {axialWord o q}) (fun _ ↦ Finset.univ) U₀
      (chartGaugeLevel (Matrix n n ℂ) L N o
        (fun j ↦ toUnitaryLevelField (LargeField.finestAverage L N j U₀)) W K) := by
  intro i hi y hy
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hy
  have hl := (Finset.mem_filter.1 hx).2
  rw [show Multiscale.layer K (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = K
    from Nat.findGreatest_eq (Finset.mem_univ x)] at hl
  obtain rfl : i = 0 := by omega
  exact congrFun (finestGaugeTransformAverage_chartGaugeLevel_zero o ho ho' K) y

/-- **The adjoint background of a level field**: the gradient (CMP 99a (1.1)) of a matrix-valued
1-form at `toUnitaryLevelField U₀`, on the finest torus `n := towerSize L N K`, is
`U₀(x, μ) A(x + e_μ, ν) U₀(x, μ)ᴴ - A(x, ν)` with the `SU(n)` matrices. -/
theorem oneFormGradientAt_toUnitaryLevelField [NeZero L] [NeZero N] (U₀ : LevelField ι n L N K)
    (A : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
    (x : ι → ZMod (towerSize L N K)) (μ ν : ι) :
    Multiscale.oneFormGradientAt (toUnitaryLevelField U₀) A x μ ν =
      (U₀ ⟨x, μ⟩ : Matrix n n ℂ) * A ⟨x + Pi.single μ 1, ν⟩ * star (U₀ ⟨x, μ⟩ : Matrix n n ℂ) -
        A ⟨x, ν⟩ :=
  Multiscale.oneFormGradientAt_eq _ A x μ ν

end SpecialUnitary

end LatticeGauge
