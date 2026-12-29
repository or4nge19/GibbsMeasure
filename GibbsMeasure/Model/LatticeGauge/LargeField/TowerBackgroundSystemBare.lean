/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerBackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemLaplacian
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundGaugeClause
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeDeriv
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartOfChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDerivative

/-!
# The bare level of the background system of the new-average chart

T. Bałaban, CMP 99 (1985), 389 (CMP 99b), at the background system `towerBackgroundSystem` of the
new-average chart on the reduced rows: the scaled rows `(L^jη)⁻¹ Q_j(U, ηA)` (3.13)–(3.14)
(PDF pp. 392–393), the average `Q′` of gauge functions (3.18)–(3.19) (PDF p. 393), and the
Dirichlet operators ("All operators we will consider will be defined by using Dirichlet boundary
conditions on Ω₀", PDF p. 394).

* `regionLaplacianOp_eq_pairingTranspose_comp_add`: on any finite group, region and invertible
  link variables, `Δ° = Dᵀ D + ξ⁻² (2 d - n(x))`, `n(x)` the number of inner neighbours, the
  transpose for a common nonzero weight of the sites and the bonds (the boundary term
  `regionLaplacian_sub_regionDivergence_regionGradient`);
* `pairingTranspose_regionLaplacianOp`: `Δ°` is its own transpose;
* `backgroundSystemIn_weights_ne_zero`, `backgroundSystemIn_pairingTranspose_laplacian`,
  `towerBackgroundSystem_weights_ne_zero`, `towerBackgroundSystem_pairingTranspose_laplacian`:
  the nonvanishing weights and the symmetry of `Δ°` asked by the gauge clause of CMP 102b (45)
  (`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`), for every
  constrained background system and for the system of the new-average chart;
* `scaledStructureNewCoordC_smul_last_apply_of_norm_lt`,
  `scaledStructureNewCoordC_smul_last_eventuallyEq`: at a general C*-algebra and every background,
  near `0` the scaled row `(L⁰η)⁻¹ Q_0(U, ηW)` of (3.14) at a row `b` of the finest level is
  `W(b)`;
* `mem_innerBonds_of_mem_reducedRows_last`, `towerReducedRowConstraint_last_eventuallyEq`: a bare
  reduced row is an inner bond of `Ω₀`, and near `0` the constraint at it is the evaluation
  `A ↦ A(b)`, at every background;
* `apply_eq_zero_of_towerScalarMean_eq_zero`: `Q′ χ = 0` forces `χ = 0` at the sites of layer
  `0` (the bare tops, where the average of gauge functions is the identity);
* `towerBackgroundSystem_gradientTranspose_gradient_eq_laplacian`: `Dᵀ D χ = Δ° χ` on the kernel
  of `Q′` for a domain sequence of separation `ϱ ≥ 1` (the hypothesis `hlap` of the gauge clause).
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section BareRow

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The bare row of the scaled chart is the field there, in the ball of the logarithm** (CMP 99b
(3.14), PDF p. 393, at `j = 0`: the scale `(L⁰η)⁻¹` against the field `ηW`): if
`log (exp x) = x` for `‖x‖ < ρ₁`, `η ≠ 0` and `‖η W(b)‖ < ρ₁` at a row `b` of the finest level,
then `(L⁰η)⁻¹ Q_0(U, ηW)(b) = W(b)`, at every unitary background
(`towerNewCoordC_self_apply_of_norm_lt`, the composition of no step). -/
theorem scaledStructureNewCoordC_smul_last_apply_of_norm_lt {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) {η ρ₁ : ℝ}
    (hη : η ≠ 0) (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → NormedSpace.localLog ℂ A (NormedSpace.exp x) = x)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι} (hb : b ∈ R (Fin.last K))
    (hW : ‖((η : ℝ) : ℂ) • W b‖ < ρ₁) :
    scaledStructureNewCoordC F U R η (fun l ↦ ((η : ℝ) : ℂ) • W l) (Fin.last K) ⟨b, hb⟩ =
      W b := by
  have h1 : towerNewCoordC F U K (fun l ↦ ((η : ℝ) : ℂ) • W l) b = ((η : ℝ) : ℂ) • W b :=
    towerNewCoordC_self_apply_of_norm_lt F U hρ₁ _ b hW
  change ((((L : ℝ) ^ (K - K) * η)⁻¹ : ℝ) : ℂ) •
    towerNewCoordC F U K (fun l ↦ ((η : ℝ) : ℂ) • W l) b = W b
  rw [h1, smul_smul, Nat.sub_self, pow_zero, one_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hη,
    Complex.ofReal_one, one_smul]

/-- **Near `0` the bare row of the scaled chart is the evaluation** (CMP 99b (3.14), PDF p. 393,
at `j = 0`): for `η ≠ 0`, at every unitary background and every row `b` of the finest level,
`W ↦ (L⁰η)⁻¹ Q_0(U, ηW)(b)` is `W ↦ W(b)` on a neighbourhood of `0`
(`scaledStructureNewCoordC_smul_last_apply_of_norm_lt` in the ball of the logarithm). -/
theorem scaledStructureNewCoordC_smul_last_eventuallyEq {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) {η : ℝ}
    (hη : η ≠ 0) {b : LatticeLink (ι → ZMod (towerSize L N K)) ι} (hb : b ∈ R (Fin.last K)) :
    (fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ scaledStructureNewCoordC F U R η
      (fun l ↦ ((η : ℝ) : ℂ) • W l) (Fin.last K) ⟨b, hb⟩) =ᶠ[𝓝 0] fun W ↦ W b := by
  obtain ⟨ρ₁, hρ₁, hlog⟩ := exists_localLog_exp_eq_of_norm_lt (A := A)
  have hc : Continuous fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
      ‖((η : ℝ) : ℂ) • W b‖ := by
    fun_prop
  have h0 : ‖((η : ℝ) : ℂ) • (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) b‖ < ρ₁ := by
    simpa using hρ₁
  filter_upwards [(hc.continuousAt (x := 0)).eventually (gt_mem_nhds h0)] with W hW
  exact scaledStructureNewCoordC_smul_last_apply_of_norm_lt F U R hη hlog W hb hW

end BareRow

end LatticeGauge

namespace LatticeGauge.LargeField

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

/-- **The zero extension of the gradient on the inner bonds is the region gradient** of the zero
extension of the field (`coe_regionGradientOp_apply` on the inner bonds; both vanish off them). -/
theorem coe_innerExtend_regionGradientOp (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : ↥Y → tracelessSubmodule n)
    (l : LatticeLink X ι) :
    (innerExtend n e Y (regionGradientOp e Y ξ U f) l : Matrix n n ℂ) =
      regionGradient e (↑Y : Set X) ξ U
        (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) l := by
  by_cases hl : l ∈ innerBonds e Y
  · have h1 : innerExtend n e Y (regionGradientOp e Y ξ U f) l =
        regionGradientOp e Y ξ U f ⟨l, hl⟩ := by
      simp [innerExtend, hl]
    rw [h1]
    exact coe_regionGradientOp_apply e Y ξ U f ⟨l, hl⟩
  · have hl' : ¬ IsInnerLink e (↑Y : Set X) l := fun h ↦ hl ((mem_innerBonds e).2 h)
    rw [regionGradient, ite_eq_right hl']
    simp [innerExtend, hl]

omit [DecidableEq ι] in
/-- **The Dirichlet Laplacian is `Dᵀ D` plus its boundary term** (YM3 L27830–27834): for a common
nonzero weight `w` of the sites and the bonds, `Δ° = Dᵀ D + ξ⁻² (2 d - n(x))`, `n(x)` the number
of inner neighbours of `x` (`regionLaplacian_sub_regionDivergence_regionGradient`); no condition
on the link variables. -/
theorem regionLaplacianOp_eq_pairingTranspose_comp_add (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {w : ℝ} (hw : w ≠ 0) :
    regionLaplacianOp e Y ξ U =
      pairingTranspose (fun _ ↦ w) (fun _ ↦ w) (regionGradientOp e Y ξ U) ∘ₗ
          regionGradientOp e Y ξ U +
        weightMul n (fun x : ↥Y ↦ (((ξ ^ 2)⁻¹ : ℝ) : ℂ) *
          (((2 * Fintype.card ι : ℕ) : ℂ) - (innerNeighbourCount e (↑Y : Set X) x.1 : ℂ))) := by
  classical
  refine LinearMap.ext fun f ↦ funext fun x ↦ Subtype.ext ?_
  have hext : (fun l ↦ (innerExtend n e Y (regionGradientOp e Y ξ U f) l : Matrix n n ℂ)) =
      regionGradient e (↑Y : Set X) ξ U
        (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) :=
    funext (coe_innerExtend_regionGradientOp e Y ξ U f)
  have key := regionLaplacian_sub_regionDivergence_regionGradient e (↑Y : Set X) ξ U
    (fun z ↦ if h : z ∈ Y then (f ⟨z, h⟩ : Matrix n n ℂ) else 0) x.1
  rw [ite_eq_left (Finset.mem_coe.2 x.2)] at key
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, Submodule.coe_add,
    weightMul_apply, Submodule.coe_smul]
  rw [coe_pairingTranspose_regionGradientOp_apply e Y ξ U hw, coe_regionLaplacianOp_apply, hext,
    ← sub_eq_iff_eq_add', key, dite_eq_left x.2]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, Subtype.coe_eta]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.real_smul]
  ring

omit [Fintype X] [DecidableEq ι] in
/-- **The Dirichlet Laplacian is its own transpose** for a common nonzero weight of the sites and
the bonds: `Δ° = Dᵀ D + ξ⁻² (2 d - n)` (`regionLaplacianOp_eq_pairingTranspose_comp_add`), with
`(Dᵀ D)ᵀ = Dᵀ D` and a diagonal multiplication; no condition on the link variables (the pairing
`½ tr` is bilinear). -/
theorem pairingTranspose_regionLaplacianOp [Finite X] (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {w : ℝ} (hw : w ≠ 0) :
    pairingTranspose (fun _ ↦ w) (fun _ ↦ w) (regionLaplacianOp e Y ξ U) =
      regionLaplacianOp e Y ξ U := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hσ : ∀ _ : ↥Y, w ≠ 0 := fun _ ↦ hw
  have hβ : ∀ _ : ↥(innerBonds e Y), w ≠ 0 := fun _ ↦ hw
  rw [regionLaplacianOp_eq_pairingTranspose_comp_add e Y ξ U hw, pairingTranspose_add hσ,
    pairingTranspose_comp hσ hβ, pairingTranspose_pairingTranspose hσ hβ,
    pairingTranspose_weightMul hσ]

end Region

section System

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **No weight of a constrained background system vanishes** (`ξ^d`, `ξ_y^d`, `ξ_c^d` with
`ξ_j = L^{-j} > 0`): the hypotheses `hσ`, `hβ`, `hτ`, `hρ` of the gauge clause of CMP 102b (45)
(`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`). -/
theorem backgroundSystemIn_weights_ne_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K)) :
    (∀ x, (backgroundSystemIn L N K Ω amb P).siteWeight x ≠ 0) ∧
      (∀ b, (backgroundSystemIn L N K Ω amb P).bondWeight b ≠ 0) ∧
      (∀ y, (backgroundSystemIn L N K Ω amb P).topWeight y ≠ 0) ∧
      ∀ c, (backgroundSystemIn L N K Ω amb P).rowWeight c ≠ 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  exact ⟨fun _ ↦ show levelSpacing L K ^ Fintype.card ι ≠ 0 from
      pow_ne_zero _ (levelSpacing_pos hL K).ne',
    fun _ ↦ show levelSpacing L K ^ Fintype.card ι ≠ 0 from
      pow_ne_zero _ (levelSpacing_pos hL K).ne',
    fun y ↦ show levelSpacing L y.1 ^ Fintype.card ι ≠ 0 from
      pow_ne_zero _ (levelSpacing_pos hL _).ne',
    fun c ↦ show levelSpacing L c.1 ^ Fintype.card ι ≠ 0 from
      pow_ne_zero _ (levelSpacing_pos hL _).ne'⟩

/-- **No weight of the system of the new-average chart vanishes** (its weights are those of
`backgroundSystemIn`). -/
theorem towerBackgroundSystem_weights_ne_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) :
    (∀ x, (towerBackgroundSystem L N K Ω U₀ J).siteWeight x ≠ 0) ∧
      (∀ b, (towerBackgroundSystem L N K Ω U₀ J).bondWeight b ≠ 0) ∧
      (∀ y, (towerBackgroundSystem L N K Ω U₀ J).topWeight y ≠ 0) ∧
      ∀ c, (towerBackgroundSystem L N K Ω U₀ J).rowWeight c ≠ 0 :=
  backgroundSystemIn_weights_ne_zero Ω (Ω 0) (Unitary.toUnits ∘ U₀, J)

/-- **The Dirichlet Laplacian of a constrained background system is its own transpose** for the
site pairing (`pairingTranspose_regionLaplacianOp` at the weight `ξ^d`), at every pair `P` and
every ambient region: the hypothesis `hsym` of the gauge clause of CMP 102b (45). -/
theorem backgroundSystemIn_pairingTranspose_laplacian (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K)) :
    pairingTranspose (backgroundSystemIn L N K Ω amb P).siteWeight
        (backgroundSystemIn L N K Ω amb P).siteWeight (backgroundSystemIn L N K Ω amb P).laplacian =
      (backgroundSystemIn L N K Ω amb P).laplacian :=
  pairingTranspose_regionLaplacianOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1
    (pow_ne_zero _ (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne')

/-- **The Dirichlet Laplacian of the system of the new-average chart is its own transpose** (its
Laplacian and site weight are those of `backgroundSystemIn`): the hypothesis `hsym` of the gauge
clause of CMP 102b (45) for this system. -/
theorem towerBackgroundSystem_pairingTranspose_laplacian (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) :
    pairingTranspose (towerBackgroundSystem L N K Ω U₀ J).siteWeight
        (towerBackgroundSystem L N K Ω U₀ J).siteWeight
        (towerBackgroundSystem L N K Ω U₀ J).laplacian =
      (towerBackgroundSystem L N K Ω U₀ J).laplacian :=
  backgroundSystemIn_pairingTranspose_laplacian Ω (Ω 0) (Unitary.toUnits ∘ U₀, J)

/-- **A bare reduced row is an inner bond of `Ω₀`**: both end points of a reduced row of the
finest level lie in the image of `Ω₀` under `towerIndex L N K K`, the identity
(`towerIndex_self`). -/
theorem mem_innerBonds_of_mem_reducedRows_last {Ω : ℕ → Finset (BareSite ι L N K)}
    {b : LatticeLink (BareSite ι L N K) ι} (hb : b ∈ reducedRows L N K Ω (Fin.last K)) :
    b ∈ innerBonds (Pi.single · 1) (Ω 0) := by
  obtain ⟨-, h1, h2⟩ := mem_reducedRows.1 hb
  obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 h1
  obtain ⟨z, hz, hzb⟩ := Finset.mem_image.1 h2
  have e1 : y = b.site := (towerIndex_self y).symm.trans hyb
  have e2 : z = b.site + Pi.single b.dir 1 := (towerIndex_self z).symm.trans hzb
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e1 ▸ hy, e2 ▸ hz⟩

/-- **Near `0` the constraint at a bare reduced row is the evaluation at its bond** (CMP 99b
(3.14), PDF p. 393, at `j = 0`: the scale `(L⁰ξ)⁻¹` against the field `ξA`): at every unitary
background `U₀` and every bare reduced row `b`, `A ↦ (L⁰ξ)⁻¹ Q_0(U₀, ξA)(b)` is `A ↦ A(b)` on a
neighbourhood of `0` (`scaledStructureNewCoordC_smul_last_eventuallyEq` along the zero extension
from the inner bonds of `Ω₀`). -/
theorem towerReducedRowConstraint_last_eventuallyEq (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    {b : LatticeLink (BareSite ι L N K) ι} (hb : b ∈ reducedRows L N K Ω (Fin.last K)) :
    (fun A ↦ towerReducedRowConstraint L N K Ω U₀ A ⟨Fin.last K, ⟨b, hb⟩⟩) =ᶠ[𝓝 0]
      fun A ↦ A ⟨b, mem_innerBonds_of_mem_reducedRows_last hb⟩ := by
  have hc : Continuous fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n ↦
      fun l ↦ (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ) :=
    continuous_pi fun l ↦ continuous_subtype_val.comp ((continuous_apply l).comp
      (innerExtend n (Pi.single · 1) (Ω 0)).continuous_of_finiteDimensional)
  have hT : Tendsto (fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n ↦
      fun l ↦ (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) (𝓝 0) (𝓝 0) :=
    hc.tendsto' 0 0 (funext fun l ↦ by simp)
  filter_upwards [(scaledStructureNewCoordC_smul_last_eventuallyEq contourFamily U₀
    (reducedRows L N K Ω) (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
    hb).comp_tendsto hT] with A hA
  have hA' : scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K)
      (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
        (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) (Fin.last K) ⟨b, hb⟩ =
      (innerExtend n (Pi.single · 1) (Ω 0) A b : Matrix n n ℂ) := hA
  change toTraceless n (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω)
    (levelSpacing L K) (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
      (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) (Fin.last K) ⟨b, hb⟩) = _
  rw [hA', innerExtend_apply_of_mem _ A (mem_innerBonds_of_mem_reducedRows_last hb),
    toTraceless_coe]

/-- **A scalar field of the kernel of `Q′` vanishes at the sites of layer `0`** (CMP 99b
(3.18)–(3.19), PDF p. 393): such a site `x` is the bare top `(K, x)`, where the average of gauge
functions is the identity (`finestGaugeAverageLinear_self`), so `(Q′ χ)(K, x) = χ(x)`. -/
theorem apply_eq_zero_of_towerScalarMean_eq_zero {Ω : ℕ → Finset (BareSite ι L N K)}
    {U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ)}
    {χ : ↥(Ω 0) → tracelessSubmodule n} (h : towerScalarMean L N K Ω U₀ χ = 0) (x : ↥(Ω 0))
    (hx : Multiscale.layer K Ω x.1 = 0) : χ x = 0 := by
  have hmem : towerIndex L N K K x.1 ∈ levelSites L N K Ω ((Fin.last K : Fin (K + 1)) : ℕ) :=
    Finset.mem_image.2 ⟨x.1, Finset.mem_filter.2 ⟨x.2, by simp [hx]⟩, rfl⟩
  have hid : finestGaugeAverageLinear contourFamily L N K
      (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j)
      ((Fin.last K : Fin (K + 1)) : ℕ) = ContinuousLinearMap.id ℂ _ :=
    finestGaugeAverageLinear_self _
  have e1 := congrFun h ⟨Fin.last K, ⟨_, hmem⟩⟩
  change toTraceless n ((finestGaugeAverageLinear contourFamily L N K
      (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j)
      ((Fin.last K : Fin (K + 1)) : ℕ))
      (fun z ↦ (if h : z ∈ Ω 0 then (tracelessSubmodule n).subtype ∘ₗ
        LinearMap.proj (φ := fun _ : ↥(Ω 0) ↦ tracelessSubmodule n) ⟨z, h⟩ else 0) χ)
      (towerIndex L N K K x.1)) = 0 at e1
  rw [hid, ContinuousLinearMap.id_apply, towerIndex_self] at e1
  simp only [dite_eq_left x.2, LinearMap.comp_apply, LinearMap.proj_apply,
    Submodule.subtype_apply, Subtype.coe_eta, toTraceless_coe] at e1
  exact e1

/-- Said first: the separation of the domain sequence is asked to be at least `1`.

**`Dᵀ D = Δ°` on the kernel of the scalar mean of the new-average system** (CMP 99b (3.18)–(3.19),
PDF p. 393; YM3 L27830–27834): for the system `towerBackgroundSystem L N K Ω U₀ J` of a domain
sequence with separation `ϱ ≥ 1`, every scalar field `χ` with `Q′ χ = 0` has `Dᵀ D χ = Δ° χ`:
`(Δ° - Dᵀ D) χ(x) = ξ⁻² (2 d - n(x)) χ(x)`, `n(x) = 2 d` at a site of positive layer and
`χ(x) = 0` at a site of layer `0`. It is the hypothesis `hlap` of the gauge clause of
CMP 102b (45) at this system. -/
theorem towerBackgroundSystem_gradientTranspose_gradient_eq_laplacian {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) {χ : ↥(Ω 0) → tracelessSubmodule n}
    (hχ : (towerBackgroundSystem L N K Ω U₀ J).scalarMean χ = 0) :
    (towerBackgroundSystem L N K Ω U₀ J).gradientTranspose
        ((towerBackgroundSystem L N K Ω U₀ J).gradient χ) =
      (towerBackgroundSystem L N K Ω U₀ J).laplacian χ := by
  have hw : levelSpacing L K ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
  have hdec := LinearMap.congr_fun (regionLaplacianOp_eq_pairingTranspose_comp_add
    (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) hw) χ
  change pairingTranspose (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
      (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀))
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) =
    regionLaplacianOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ
  rw [hdec, LinearMap.add_apply, LinearMap.comp_apply]
  funext x
  simp only [Pi.add_apply, weightMul_apply]
  by_cases hl : Multiscale.layer K Ω x.1 = 0
  · rw [apply_eq_zero_of_towerScalarMean_eq_zero hχ x hl, smul_zero, add_zero]
  · rw [innerNeighbourCount_eq_of_layer_ne_zero hΩ hϱ x.2 hl, sub_self, mul_zero, zero_smul,
      add_zero]

end System

end LatticeGauge.LargeField
