/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.CovariantCurlNorm
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant

/-!
# The covariant curl, its codifferential, and the curl-curl at a background

At a background `W` on a lattice `X` with unit steps `e`, in a group `Γ` acting on a C⋆-algebra
`A` by left multiplication (the unitary group, the units `Aˣ`; `Ad` is Mathlib's conjugation action
`ConjAct.smulOneHom`), for fields `h` on the links with values in `A` (the complexified Lie
algebra, no inner product assumed):

* `covariantSquareCurl e W h x μ ν = h(x, μ) + Ad_{W(x, μ)} h(x + e μ, ν)
  - Ad_{W(x, ν)} h(x + e ν, μ) - h(x, ν)`, the covariant curl `T_p h` of the square at `x`
  spanned by `μ` then `ν`
  ([CA] I:10334–10348, (J9) of rs19 §15.5): `ξ (∇_μ h_ν - ∇_ν h_μ)(x)` in the covariant
  differences (`smul_covariantGrad_sub_eq_covariantSquareCurl`), antisymmetric in `μ, ν`;
  `covariantExtCurl` is the `ℂ`-linear map on the plaquettes. It is not the linearised holonomy
  `covariantCurlC` (`h_{γ₁} - Ad_P h_{γ₂}` along the two sides `γ₁, γ₂` of the square, with
  `P` the plaquette transport): the two agree at flat plaquettes.
* `covariantCurlAdjoint e W F`: **the codifferential** of a plaquette field, with the four
  transpose coefficients `1, Ad_{u₁}⁻¹, -Ad_{u₄}⁻¹, -1` of (J9) on the four edges of a plaquette,
  `D⋆F(x, μ) = ∑_ν (F̃(x; μ, ν) - Ad_{W(x - e ν, ν)}⁻¹ F̃(x - e ν; μ, ν))`, `F̃` the oriented
  extension (`skewPlaquette`). Bałaban's `D⋆_U ∂U` of CMP 99 (1985), 75, (1.1)–(1.2) is this
  codifferential of the plaquette transports (`plaquetteDivergence_eq_covariantCurlAdjoint`).
  For a real plaquette weight `χ` (`symmPlaquette` its symmetric extension), `D⋆(χ F)` is a sum of
  paired differences `F̃ - Ad⁻¹ F̃₋` and boundary terms (rs70 (2.1)–(2.4):
  `covariantCurlAdjoint_smul_eq_paired_add_boundary`, `norm_covariantCurlAdjoint_smul_le`); `T`
  and `D⋆` are transposes for a transport-invariant pairing on a finite lattice
  (`sum_bilinear_covariantExtCurl`, rs70 (2.2)); the boundary terms of the one-corner
  plaquettes of `Ω` vanish on the links meeting `Ω`
  (`covariantCurlAdjoint_indicator_meets_eq`, rs70 (2.5)).
* `curlAdjointCurl e ξ W h = ξ⁻³ D⋆(T h)`: [CA]'s `D⋆_U D_U A`, `D_U = ξ⁻¹ T`, in the
  normalisation of the current `current` (`ξ⁻³`) for `h = ξ A`.

**(J10)** (rs19 §15.5). Around the staple of `⟨x, μ⟩` along `+ν` the linearised transport is
`h_w(h) = T h + (Ad_S - 1) D` (`covPathSum_stapleWord_true_sub`), along `-ν` it is
`-Ad_{V⁻¹} T h(x - e ν) + (Ad_{S′} - 1) D′` (`covPathSum_stapleWord_false_add`), `S, S′` the staple
transports, `‖D‖ ≤ 2 r`, `‖D′‖ ≤ 3 r`. Hence the linearisation `ξ⁻³ ∑ h_w(h)` of the current
(`covariantCurlCurl`) is the curl-curl up to `|ξ|⁻³ (d - 1) 10 ε r`
(`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le`, complex `h`;
`norm_covariantCurlCurl_sub_curlAdjointCurl_le`), and with a projection `π` onto `𝔤^c`
(`proj_curlAdjointCurl`) up to `|ξ|⁻³ ‖π‖ (d - 1) 10 ε r = 5 n_d ε r |ξ|⁻³`, `n_d = 2 (d - 1) ‖π‖`
(`norm_proj_covariantCurlCurl_sub_curlAdjointCurl_le`): half the constant of rs19 (J10), whose
`L_U` is the derivative of the current rather than the right-trivialised staple sum.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The covariant curl of (J9) and its codifferential -/

section Curl

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

/-- **The covariant curl of a square** (J9): `h(x, μ) + Ad_{W(x, μ)} h(x + e μ, ν)
- Ad_{W(x, ν)} h(x + e ν, μ) - h(x, ν)`, the covariant exterior derivative `T_p`, for a background
in a group `Γ` acting on `A` by left multiplication (the unitary group, the units `Aˣ`), `Ad`
Mathlib's conjugation action (`ConjAct.smulOneHom`). It is not the linearised holonomy `C_p`
(`covariantCurlC`, `CovariantCurlNorm.lean`), which transports the last two terms by the
plaquette transport `P` as well: `C_p - T_p = (Ad_P - 1)(…)`
(`covariantCurlC_sub_covariantExtCurl`), the two agree at flat plaquettes
(`covariantCurlC_eq_covariantExtCurl_of_plaquetteHolonomy_eq_one`), and the bridge between the
staple linearisation built from `C_p` and `D⋆ T` is (J10)
(`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le`). -/
noncomputable def covariantSquareCurl (h : LatticeLink X ι → A) (x : X) (μ ν : ι) : A :=
  CubicalCochain.covariantFwdDiff (e μ) (fun x ↦ ConjAct.smulOneHom A (W ⟨x, μ⟩))
    (fun x ↦ h ⟨x, ν⟩) x -
    CubicalCochain.covariantFwdDiff (e ν) (fun x ↦ ConjAct.smulOneHom A (W ⟨x, ν⟩))
      (fun x ↦ h ⟨x, μ⟩) x

theorem covariantSquareCurl_apply_smul (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covariantSquareCurl e W h x μ ν =
      h ⟨x, μ⟩ + ConjAct.smulOneHom A (W ⟨x, μ⟩) • h ⟨x + e μ, ν⟩ -
        ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩ - h ⟨x, ν⟩ := by
  change (ConjAct.smulOneHom A (W ⟨x, μ⟩) • h ⟨x + e μ, ν⟩ - h ⟨x, ν⟩) -
    (ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩ - h ⟨x, μ⟩) = _
  abel

theorem covariantSquareCurl_apply (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A)
    (x : X) (μ ν : ι) :
    covariantSquareCurl e W h x μ ν =
      h ⟨x, μ⟩ + unitaryConj (W ⟨x, μ⟩) (h ⟨x + e μ, ν⟩) -
        unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩) - h ⟨x, ν⟩ := by
  rw [covariantSquareCurl_apply_smul, smulOneHom_smul_eq_unitaryConj,
    smulOneHom_smul_eq_unitaryConj]

theorem covariantSquareCurl_swap (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covariantSquareCurl e W h x ν μ = -covariantSquareCurl e W h x μ ν := by
  simp only [covariantSquareCurl_apply_smul]
  abel

@[simp]
theorem covariantSquareCurl_self (h : LatticeLink X ι → A) (x : X) (μ : ι) :
    covariantSquareCurl e W h x μ μ = 0 := by
  simp [covariantSquareCurl_apply_smul]

/-- **The covariant curl is the antisymmetrised covariant difference**:
`T h = ξ ∇_μ h_ν - ξ ∇_ν h_μ`, `∇` the covariant differences `covariantGrad`. -/
theorem smul_covariantGrad_sub_eq_covariantSquareCurl {ξ : ℝ} (hξ : ξ ≠ 0)
    (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    ξ • covariantGrad e ξ W h μ ⟨x, ν⟩ - ξ • covariantGrad e ξ W h ν ⟨x, μ⟩ =
      covariantSquareCurl e W h x μ ν := by
  rw [covariantGrad_apply_smul, covariantGrad_apply_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hξ, one_smul, one_smul, covariantSquareCurl_apply_smul]
  abel

theorem covariantSquareCurl_add (h h' : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covariantSquareCurl e W (h + h') x μ ν =
      covariantSquareCurl e W h x μ ν + covariantSquareCurl e W h' x μ ν := by
  simp only [covariantSquareCurl_apply_smul, Pi.add_apply, smul_add]
  abel

theorem covariantSquareCurl_smul (c : ℂ) (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covariantSquareCurl e W (c • h) x μ ν = c • covariantSquareCurl e W h x μ ν := by
  simp only [covariantSquareCurl_apply_smul, Pi.smul_apply, smul_comm _ c, smul_sub, smul_add]

variable [LinearOrder ι]

/-- **The covariant curl** (J9) as a `ℂ`-linear map from the links to the plaquettes:
`T h (p) = covariantSquareCurl e W h p.site p.dir1 p.dir2`; the linearised holonomy
`covariantCurlLinear` (`C_p`) is a different map, related to `T` pointwise by
`covariantCurlC_sub_covariantExtCurl` and through the staples by (J10). -/
noncomputable def covariantExtCurl :
    (LatticeLink X ι → A) →ₗ[ℂ] (LatticePlaquette X ι → A) :=
  (plaquetteCochainEquiv ℂ A).symm.toLinearMap ∘ₗ
    CubicalCochain.covariantCoboundaryₗ ℂ e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1 ∘ₗ
      (linkCochainEquiv ℂ A).toLinearMap

@[simp]
theorem covariantExtCurl_apply (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    covariantExtCurl e W h p = covariantSquareCurl e W h p.site p.dir1 p.dir2 := by
  change CubicalCochain.covariantCoboundary e
    (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
    (linkCochainEquiv ℂ A h) p.equivCubicalCell = _
  rw [LatticePlaquette.equivCubicalCell_apply,
    CubicalCochain.covariantCoboundary_one_apply _ _ p.dir1_lt_dir2,
    covariantSquareCurl_apply_smul]
  simp only [linkCochainEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]

omit [AddCommGroup X] in
/-- **The oriented extension of a plaquette field**: `F̃(x; μ, ν) = F(x, μ, ν)` for `μ < ν`,
`-F(x, ν, μ)` for `ν < μ`, `0` for `μ = ν`. -/
def skewPlaquette (F : LatticePlaquette X ι → A) (x : X) (μ ν : ι) : A :=
  if h : μ < ν then F ⟨x, μ, ν, h⟩ else if h' : ν < μ then -F ⟨x, ν, μ, h'⟩ else 0

omit [AddCommGroup X] in
theorem skewPlaquette_add (F F' : LatticePlaquette X ι → A) (x : X) (μ ν : ι) :
    skewPlaquette (F + F') x μ ν = skewPlaquette F x μ ν + skewPlaquette F' x μ ν := by
  unfold skewPlaquette
  split_ifs <;> simp only [Pi.add_apply, neg_add_rev, add_zero]; abel

omit [AddCommGroup X] in
theorem skewPlaquette_smul (c : ℂ) (F : LatticePlaquette X ι → A) (x : X) (μ ν : ι) :
    skewPlaquette (c • F) x μ ν = c • skewPlaquette F x μ ν := by
  unfold skewPlaquette
  split_ifs <;> simp

/-- **The oriented extension of the covariant curl is the curl of the square**. -/
theorem skewPlaquette_covariantExtCurl (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    skewPlaquette (covariantExtCurl e W h) x μ ν = covariantSquareCurl e W h x μ ν := by
  unfold skewPlaquette
  split_ifs with h₁ h₂
  · exact covariantExtCurl_apply e W h _
  · simp [covariantSquareCurl_swap e W h x μ ν]
  · rw [le_antisymm (not_lt.1 h₂) (not_lt.1 h₁), covariantSquareCurl_self]

omit [AddCommGroup X] in
/-- **The symmetric extension of a plaquette weight**: `χ̂(x; μ, ν) = χ(x, μ, ν)` for `μ < ν`,
`χ(x, ν, μ)` for `ν < μ`, `0` for `μ = ν`, the weight of the square at `x` spanned by `μ, ν` in
either orientation (`skewPlaquette` is the oriented extension of a field). -/
def symmPlaquette {R : Type*} [Zero R] (χ : LatticePlaquette X ι → R) (x : X) (μ ν : ι) : R :=
  if h : μ < ν then χ ⟨x, μ, ν, h⟩ else if h' : ν < μ then χ ⟨x, ν, μ, h'⟩ else 0

omit [AddCommGroup X] in
/-- The oriented extension of a weighted field is the symmetric extension of the weight times the
oriented extension of the field. -/
theorem skewPlaquette_smul_weight (χ : LatticePlaquette X ι → ℝ) (F : LatticePlaquette X ι → A)
    (x : X) (μ ν : ι) :
    skewPlaquette (fun p ↦ χ p • F p) x μ ν = symmPlaquette χ x μ ν • skewPlaquette F x μ ν := by
  unfold skewPlaquette symmPlaquette
  split_ifs <;> simp

variable [Fintype ι]

/-- **The codifferential of (J9)**: with the transpose coefficients `1, Ad_{u₁}⁻¹, -Ad_{u₄}⁻¹, -1`
of the four edges of a plaquette, `D⋆F(x, μ) = ∑_ν (F̃(x; μ, ν) - Ad_{W(x - e ν, ν)}⁻¹ F̃(x - e ν;
μ, ν))`, `F̃ = skewPlaquette F`: the plaquettes at `x` and `x - e ν` spanned by `μ, ν` contain
`⟨x, μ⟩` as their first (`μ < ν`) or fourth (`ν < μ`) edge, resp. third or second edge. -/
noncomputable def covariantCurlAdjoint :
    (LatticePlaquette X ι → A) →ₗ[ℂ] (LatticeLink X ι → A) :=
  (linkCochainEquiv ℂ A).symm.toLinearMap ∘ₗ
    CubicalCochain.covariantCodiffₗ ℂ e
      (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1 ∘ₗ
      (plaquetteCochainEquiv ℂ A).toLinearMap

theorem covariantCurlAdjoint_apply_smul (F : LatticePlaquette X ι → A) (l : LatticeLink X ι) :
    covariantCurlAdjoint e W F l = ∑ ν, (skewPlaquette F l.site l.dir ν -
      (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ • skewPlaquette F (l.site - e ν) l.dir ν) := by
  change CubicalCochain.covariantCodiff e
    (fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) 1
    (plaquetteCochainEquiv ℂ A F) l.equivCubicalCell = _
  rw [LatticeLink.equivCubicalCell_apply, CubicalCochain.covariantCodiff_one_apply]
  simp only [plaquetteCochainEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, LatticePlaquette.equivCubicalCell_symm_plaquetteEquiv,
    LatticeLink.equivCubicalCell_symm_linkEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j l.dir with h | rfl | h
  · simp [skewPlaquette, h, h.not_gt, sub_eq_add_neg, add_comm]
  · simp [skewPlaquette]
  · simp [skewPlaquette, h, h.not_gt, sub_eq_add_neg]

theorem covariantCurlAdjoint_apply (W : LatticeLink X ι → unitary A)
    (F : LatticePlaquette X ι → A) (l : LatticeLink X ι) :
    covariantCurlAdjoint e W F l = ∑ ν, (skewPlaquette F l.site l.dir ν -
      unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ (skewPlaquette F (l.site - e ν) l.dir ν)) := by
  simp only [covariantCurlAdjoint_apply_smul, ← map_inv, smulOneHom_smul_eq_unitaryConj]

/-- **The codifferential of a weighted plaquette field: paired differences plus boundary terms**
(research note rs70 (2.1)–(2.4)): for real weights `χ` on the plaquettes, `q_ν = χ̂(x; μ, ν)`,
`q₋_ν = χ̂(x - e ν; μ, ν)` (`symmPlaquette`) and `m_ν = min q_ν q₋_ν`,
`D⋆(χ F)(x, μ) = ∑_ν (m_ν (F̃ - Ad⁻¹ F̃₋) + (q_ν - m_ν) F̃ - (q₋_ν - m_ν) Ad⁻¹ F̃₋)`, with
`F̃ = F̃(x; μ, ν)`, `F̃₋ = F̃(x - e ν; μ, ν)` (`skewPlaquette`), `Ad = Ad_{W(x - e ν, ν)}`. The
paired differences read only the two squares through the link; for an indicator weight `χ = 1_P`
the boundary terms are the squares of `P` whose partner across the link is not in `P`. -/
theorem covariantCurlAdjoint_smul_eq_paired_add_boundary (W : LatticeLink X ι → unitary A)
    (χ : LatticePlaquette X ι → ℝ) (F : LatticePlaquette X ι → A) (l : LatticeLink X ι) :
    covariantCurlAdjoint e W (fun p ↦ χ p • F p) l = ∑ ν,
      (min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν) •
          (skewPlaquette F l.site l.dir ν -
            unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ (skewPlaquette F (l.site - e ν) l.dir ν)) +
        (symmPlaquette χ l.site l.dir ν -
          min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν)) •
          skewPlaquette F l.site l.dir ν -
        (symmPlaquette χ (l.site - e ν) l.dir ν -
          min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν)) •
          unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ (skewPlaquette F (l.site - e ν) l.dir ν)) := by
  rw [covariantCurlAdjoint_apply e W]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [skewPlaquette_smul_weight, skewPlaquette_smul_weight, map_smul]
  simp only [smul_sub, sub_smul]
  abel

/-- **The codifferential of a weighted field at a link, paired and boundary parts** (rs70 (2.3)
and the boundary count `β_P(b)` of (4.5)): `‖D⋆(χ F)(x, μ)‖ ≤ ∑_ν (|m_ν| ‖F̃ - Ad⁻¹ F̃₋‖ +
(q_ν - m_ν) ‖F̃‖ + (q₋_ν - m_ν) ‖F̃₋‖)`, in the notation of
`covariantCurlAdjoint_smul_eq_paired_add_boundary`; `(q_ν - m_ν) + (q₋_ν - m_ν) = |q_ν - q₋_ν|`
and a boundary term reads only the square of larger weight. -/
theorem norm_covariantCurlAdjoint_smul_le (W : LatticeLink X ι → unitary A)
    (χ : LatticePlaquette X ι → ℝ) (F : LatticePlaquette X ι → A) (l : LatticeLink X ι) :
    ‖covariantCurlAdjoint e W (fun p ↦ χ p • F p) l‖ ≤ ∑ ν,
      (|min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν)| *
          ‖skewPlaquette F l.site l.dir ν -
            unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ (skewPlaquette F (l.site - e ν) l.dir ν)‖ +
        (symmPlaquette χ l.site l.dir ν -
          min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν)) *
          ‖skewPlaquette F l.site l.dir ν‖ +
        (symmPlaquette χ (l.site - e ν) l.dir ν -
          min (symmPlaquette χ l.site l.dir ν) (symmPlaquette χ (l.site - e ν) l.dir ν)) *
          ‖skewPlaquette F (l.site - e ν) l.dir ν‖) := by
  rw [covariantCurlAdjoint_smul_eq_paired_add_boundary]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
  generalize symmPlaquette χ l.site l.dir ν = q
  generalize symmPlaquette χ (l.site - e ν) l.dir ν = r
  have hq : 0 ≤ q - min q r := sub_nonneg.2 (min_le_left q r)
  have hr : 0 ≤ r - min q r := sub_nonneg.2 (min_le_right q r)
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans_eq ?_
  rw [norm_smul, norm_smul, norm_smul, norm_unitaryConj_apply, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq, abs_of_nonneg hr]

/-- **The covariant curl and its codifferential are transposes** for a pairing invariant under
the transports (research note rs70 (2.2), the degree-one instance of the cubical theorem
`CubicalCochain.sum_covariantCoboundary_bilinear`): on a finite lattice, at a background of any
flux, for a real bilinear `B` with `B (Ad_u v) (Ad_u w) = B v w`,
`∑_p B ((T h)_p) (F_p) = ∑_l B (h_l) ((D⋆ F)_l)`. -/
theorem sum_bilinear_covariantExtCurl [Fintype X] (W : LatticeLink X ι → unitary A)
    (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ)
    (hB : ∀ (u : unitary A) (v w : A), B (unitaryConj u v) (unitaryConj u w) = B v w)
    (h : LatticeLink X ι → A) (F : LatticePlaquette X ι → A) :
    ∑ p, B (covariantExtCurl e W h p) (F p) = ∑ l, B (h l) (covariantCurlAdjoint e W F l) := by
  have key := CubicalCochain.sum_covariantCoboundary_bilinear (e := e)
    (A := fun c ↦ ConjAct.smulOneHom A (W (LatticeLink.equivCubicalCell.symm c))) B
    (fun _ v w ↦ by simpa only [smulOneHom_smul_eq_unitaryConj] using hB _ v w)
    (linkCochainEquiv ℂ A h) (plaquetteCochainEquiv ℂ A F)
  refine ((Fintype.sum_equiv LatticePlaquette.equivCubicalCell _ _ fun p ↦ ?_).trans key).trans
    (Fintype.sum_equiv LatticeLink.equivCubicalCell _ _ fun l ↦ ?_).symm
  · exact congrArg (B _) (congrArg F (Equiv.symm_apply_apply _ p)).symm
  · exact congrArg (fun v ↦ B v _) (congrArg h (Equiv.symm_apply_apply _ l)).symm

/-- **The indicator boundary terms of the one-corner plaquettes vanish on the links meeting a set**
(research note rs70 (2.5)): each of the two squares through a link meeting `Ω` in a transverse
direction has a corner at an endpoint of the link, so meets `Ω` (`LatticePlaquette.Meets`). Hence
at a link meeting `Ω` the codifferential of the restriction of `F` to the plaquettes meeting `Ω`
is that of `F`. The one-corner plaquettes are the selection of the regularity conditions of
T. Bałaban, CMP 102 (1985), 277, (2) (`balaban1985-3/sections/Introduction.md`:13–20, p. 278);
the action (5) (`…/Introduction.md`:32) sums the contained plaquettes `p ⊂ Ω₀` (rs77 §1.2), whose
indicator keeps the boundary terms of `norm_covariantCurlAdjoint_smul_le`. -/
theorem covariantCurlAdjoint_indicator_meets_eq (W : LatticeLink X ι → unitary A) (Ω : Set X)
    (F : LatticePlaquette X ι → A) {l : LatticeLink X ι} (hl : l.Meets e Ω) :
    covariantCurlAdjoint e W ({p | p.Meets e Ω}.indicator F) l = covariantCurlAdjoint e W F l := by
  obtain ⟨x, μ⟩ := l
  rw [covariantCurlAdjoint_apply e W, covariantCurlAdjoint_apply e W]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hx : x - e ν + e ν = x := sub_add_cancel x (e ν)
  have hx' : x - e ν + e ν + e μ = x + e μ := by rw [hx]
  have hx'' : x - e ν + e μ + e ν = x + e μ := by abel
  unfold skewPlaquette
  split_ifs with h h'
  · rw [Set.indicator_of_mem, Set.indicator_of_mem]
    · exact hl.elim (fun h ↦ Or.inr (Or.inr (Or.inl (hx.symm ▸ h)))) fun h ↦
        Or.inr (Or.inr (Or.inr (hx''.symm ▸ h)))
    · exact hl.elim Or.inl fun h ↦ Or.inr (Or.inl h)
  · rw [Set.indicator_of_mem, Set.indicator_of_mem]
    · exact hl.elim (fun h ↦ Or.inr (Or.inl (hx.symm ▸ h))) fun h ↦
        Or.inr (Or.inr (Or.inr (hx'.symm ▸ h)))
    · exact hl.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inl h))
  · rfl

/-- **The curl-curl at the background** `W`, [CA]'s `D⋆_W D_W A` with `D_W = ξ⁻¹ T` (J9), in the
normalisation `ξ⁻³` of the current (`current`) for the field `h = ξ A`:
`ξ⁻³ D⋆(T h)`. -/
noncomputable def curlAdjointCurl (ξ : ℝ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) : A :=
  (ξ ^ 3)⁻¹ • covariantCurlAdjoint e W (covariantExtCurl e W h) l

/-- The curl-curl through the curls of the squares. -/
theorem curlAdjointCurl_eq_smul (ξ : ℝ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ h l = (ξ ^ 3)⁻¹ • ∑ ν, (covariantSquareCurl e W h l.site l.dir ν -
      (ConjAct.smulOneHom A (W ⟨l.site - e ν, ν⟩))⁻¹ •
        covariantSquareCurl e W h (l.site - e ν) l.dir ν) := by
  simp only [curlAdjointCurl, covariantCurlAdjoint_apply_smul, skewPlaquette_covariantExtCurl]

/-- The curl-curl through the curls of the squares, at a unitary background. -/
theorem curlAdjointCurl_eq (W : LatticeLink X ι → unitary A) (ξ : ℝ) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ h l = (ξ ^ 3)⁻¹ • ∑ ν, (covariantSquareCurl e W h l.site l.dir ν -
      unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ (covariantSquareCurl e W h (l.site - e ν) l.dir ν)) := by
  simp only [curlAdjointCurl, covariantCurlAdjoint_apply, skewPlaquette_covariantExtCurl]

theorem curlAdjointCurl_add (ξ : ℝ) (h h' : LatticeLink X ι → A) (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ (h + h') l = curlAdjointCurl e W ξ h l + curlAdjointCurl e W ξ h' l := by
  simp only [curlAdjointCurl, map_add, Pi.add_apply, smul_add]

theorem curlAdjointCurl_smul (ξ : ℝ) (c : ℂ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) :
    curlAdjointCurl e W ξ (c • h) l = c • curlAdjointCurl e W ξ h l := by
  simp only [curlAdjointCurl, map_smul, Pi.smul_apply, smul_comm (ξ ^ 3)⁻¹ c]

/-- **Bałaban's `D⋆_U ∂U` is the codifferential of the plaquette transports**
(`plaquetteDivergence`, T. Bałaban, CMP 99 (1985), 75, (1.1)–(1.2)). -/
theorem plaquetteDivergence_eq_covariantCurlAdjoint (η : ℝ) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) :
    plaquetteDivergence e η U l = η⁻¹ • covariantCurlAdjoint e U
      (fun p ↦ ((plaquetteHolonomy e U p : unitary A) : A)) l := by
  rw [plaquetteDivergence_apply, covariantCurlAdjoint_apply e U]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hc (a : A) : unitaryConj (U ⟨l.site - e ν, ν⟩)⁻¹ a =
      ((U ⟨l.site - e ν, ν⟩)⁻¹ : unitary A) * a * (U ⟨l.site - e ν, ν⟩ : A) := by
    rw [unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  rcases lt_trichotomy ν l.dir with h | h | h
  · simp only [skewPlaquette, ite_eq_left h, dite_eq_right (not_lt.2 h.le), dite_eq_left h,
      plaquetteHolonomy, hc, mul_neg, neg_mul, Submonoid.coe_mul]
    abel
  · rw [h]
    simp [skewPlaquette]
  · simp only [skewPlaquette, ite_eq_right (not_lt.2 h.le), ite_eq_left h, dite_eq_left h,
      plaquetteHolonomy, hc, Submonoid.coe_mul, neg_sub]

end Curl

/-! ### The staples of a link at a background group: the linearised holonomy against the curl -/

section StapleGroup

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

/-- **The staple along `+ν` against the curl** (rs19 (J10)), at a background in `Γ`:
`h_w(h) - T h = Ad_S D - D`, `D = -(h(x, ν) + Ad_{W(x, ν)} h(x + e ν, μ))`, `S` the transport
around the staple. -/
theorem covPathSum_stapleWord_true_sub_smul (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν true) - covariantSquareCurl e W h x μ ν =
      ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν true)) •
        (-(h ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩)) -
        -(h ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • h ⟨x + e ν, μ⟩) := by
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  simp only [stapleWord, covPathSum_cons_smul, covPathSum_nil, covStepGen, stepTransport,
    stepTarget, pathHolonomy, ↓reduceIte, Bool.false_eq_true, Bool.not_true, s₁, s₂, smul_zero,
    add_zero, smul_neg, smul_add, smul_smul, ← map_mul, mul_one, covariantSquareCurl_apply_smul,
    mul_assoc, inv_mul_cancel]
  abel

/-- **The staple along `-ν` against the curl** (rs19 (J10)), at a background in `Γ`:
`h_w(h) + Ad_{V⁻¹} T h(x - e ν) = Ad_{S′} D - D`, `V = W(x - e ν, ν)`,
`D = Ad_{V⁻¹} (h(x - e ν, ν) - h(x - e ν, μ) - Ad_{W(x - e ν, μ)} h(x + e μ - e ν, ν))`, `S′` the
transport around the staple. -/
theorem covPathSum_stapleWord_false_add_smul (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν false) +
      ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • covariantSquareCurl e W h (x - e ν) μ ν =
      ConjAct.smulOneHom A (pathHolonomy e W x (stapleWord μ ν false)) •
        (ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
          ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • h ⟨x + e μ - e ν, ν⟩)) -
        ConjAct.smulOneHom A (W ⟨x - e ν, ν⟩)⁻¹ • (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
          ConjAct.smulOneHom A (W ⟨x - e ν, μ⟩) • h ⟨x + e μ - e ν, ν⟩) := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  simp only [stapleWord, covPathSum_cons_smul, covPathSum_nil, covStepGen, stepTransport,
    stepTarget, pathHolonomy, ↓reduceIte, Bool.false_eq_true, Bool.not_false, s₁, s₂, s₃,
    smul_zero, add_zero, smul_neg, smul_add, smul_sub, smul_smul, ← map_mul, mul_one,
    covariantSquareCurl_apply_smul, mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_inv_cancel_left,
    map_one, one_smul]
  abel

/-- A projection commuting with the adjoint action of `Γ` fixes the curl of a square whose four
links it fixes. -/
theorem proj_covariantSquareCurl_smul (proj : A →L[ℂ] A)
    (hproj : ∀ (g : Γ) (a : A), proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    {h : LatticeLink X ι → A} {x : X} {μ ν : ι} (h₁ : proj (h ⟨x, μ⟩) = h ⟨x, μ⟩)
    (h₂ : proj (h ⟨x + e μ, ν⟩) = h ⟨x + e μ, ν⟩) (h₃ : proj (h ⟨x + e ν, μ⟩) = h ⟨x + e ν, μ⟩)
    (h₄ : proj (h ⟨x, ν⟩) = h ⟨x, ν⟩) :
    proj (covariantSquareCurl e W h x μ ν) = covariantSquareCurl e W h x μ ν := by
  simp only [covariantSquareCurl_apply_smul, map_sub, map_add, hproj, h₁, h₂, h₃, h₄]

variable [Fintype ι] [LinearOrder ι] in
/-- **The curl-curl takes values in `𝔤^c`**, at a background in `Γ`: a projection commuting with
the adjoint action of `Γ` and fixing the field on the links with site in `Ξ` fixes the curl-curl at
`l`. -/
theorem proj_curlAdjointCurl_smul (proj : A →L[ℂ] A)
    (hproj : ∀ (g : Γ) (a : A), proj (ConjAct.smulOneHom A g • a) = ConjAct.smulOneHom A g • proj a)
    (ξ : ℝ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (h l') = h l') :
    proj (curlAdjointCurl e W ξ h l) = curlAdjointCurl e W ξ h l := by
  rw [curlAdjointCurl_eq_smul, ContinuousLinearMap.map_smul_of_tower, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hΞ ν
  have s₂ : l.site - e ν + e l.dir = l.site + e l.dir - e ν := by abel
  have s₃ : l.site - e ν + e ν = l.site := by abel
  rw [map_sub, ← map_inv, hproj, proj_covariantSquareCurl_smul e W proj hproj (hπ _ hx)
    (hπ _ hxμ) (hπ _ hxν) (hπ _ hx), proj_covariantSquareCurl_smul e W proj hproj (hπ _ hxν')
    (hπ _ (show l.site - e ν + e l.dir ∈ Ξ by rw [s₂]; exact hxμν))
    (hπ _ (show l.site - e ν + e ν ∈ Ξ by rw [s₃]; exact hx)) (hπ _ hxν')]

end StapleGroup

/-! ### The staples of a link: the linearised holonomy against the curl -/

section Staple

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- The linearised transport around the staple of `⟨x, μ⟩` along `+ν`, explicitly. -/
theorem covPathSum_stapleWord_true_eq (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν true) = h ⟨x, μ⟩ + unitaryConj (W ⟨x, μ⟩) (h ⟨x + e μ, ν⟩) -
      unitaryConj (W ⟨x, μ⟩ * W ⟨x + e μ, ν⟩ * (W ⟨x + e ν, μ⟩)⁻¹) (h ⟨x + e ν, μ⟩) -
      unitaryConj (squareHolonomy e W x μ ν) (h ⟨x, ν⟩) := by
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  simp only [stapleWord, covPathSum_cons, covPathSum_nil, covStepGen_unitary, stepTransport,
    stepTarget, ↓reduceIte, Bool.false_eq_true, Bool.not_true, s₁, s₂, map_zero, add_zero, map_neg,
    map_add, squareHolonomy, ← unitaryConj_mul_apply, mul_assoc]
  abel

/-- The linearised transport around the staple of `⟨x, μ⟩` along `-ν`, explicitly. -/
theorem covPathSum_stapleWord_false_eq (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν false) = h ⟨x, μ⟩ -
      unitaryConj (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹) (h ⟨x + e μ - e ν, ν⟩) -
      unitaryConj (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ * (W ⟨x - e ν, μ⟩)⁻¹) (h ⟨x - e ν, μ⟩) +
      unitaryConj (W ⟨x, μ⟩ * (W ⟨x + e μ - e ν, ν⟩)⁻¹ * (W ⟨x - e ν, μ⟩)⁻¹) (h ⟨x - e ν, ν⟩) := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  simp only [stapleWord, covPathSum_cons, covPathSum_nil, covStepGen_unitary, stepTransport,
    stepTarget, ↓reduceIte, Bool.false_eq_true, Bool.not_false, s₁, map_zero, add_zero, map_neg,
    map_add, ← unitaryConj_mul_apply, mul_assoc]
  abel

/-- **The staple along `+ν` against the curl** (rs19 (J10), the step `C_p` against `T_p`):
`h_w(h) - T h = Ad_S D - D`, `D = -(h(x, ν) + Ad_{W(x, ν)} h(x + e ν, μ))`, `S` the transport
of `W` around the staple. -/
theorem covPathSum_stapleWord_true_sub (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν true) - covariantSquareCurl e W h x μ ν =
      unitaryConj (pathHolonomy e W x (stapleWord μ ν true))
        (-(h ⟨x, ν⟩ + unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩))) -
        -(h ⟨x, ν⟩ + unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩)) := by
  rw [covPathSum_stapleWord_true_sub_smul]
  simp only [smulOneHom_smul_eq_unitaryConj]

/-- **`C_p` and `T_p` differ by the plaquette transport**: for `p = (x; μ, ν)` with holonomy `P`,
`C_p - T_p = (Ad_P - 1)(-(h(x, ν) + Ad_{W(x, ν)} h(x + e ν, μ)))`, the plaquette word being the
staple word `stapleWord μ ν true` (`covPathSum_stapleWord_true_sub`). -/
theorem covariantCurlC_sub_covariantExtCurl [LinearOrder ι] (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    covariantCurlC e W h p - covariantExtCurl e W h p =
      unitaryConj (plaquetteHolonomy e W p) (-(h ⟨p.site, p.dir2⟩ +
          unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩))) -
        -(h ⟨p.site, p.dir2⟩ +
          unitaryConj (W ⟨p.site, p.dir2⟩) (h ⟨p.site + e p.dir2, p.dir1⟩)) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, covariantExtCurl_apply]
  exact covPathSum_stapleWord_true_sub e W h p.site p.dir1 p.dir2

/-- **At a flat plaquette `C_p = T_p`**: if the holonomy of `p` is `1`, the linearised holonomy
`covariantCurlC` and the covariant curl `covariantExtCurl` agree on `p`. -/
theorem covariantCurlC_eq_covariantExtCurl_of_plaquetteHolonomy_eq_one [LinearOrder ι]
    (h : LatticeLink X ι → A) {p : LatticePlaquette X ι} (hP : plaquetteHolonomy e W p = 1) :
    covariantCurlC e W h p = covariantExtCurl e W h p := by
  rw [← sub_eq_zero, covariantCurlC_sub_covariantExtCurl, hP]
  simp [unitaryConj_apply]

theorem pathHolonomy_stapleWord_false_eq {G : Type*} [Group G] (U : LatticeLink X ι → G) (x : X)
    (μ ν : ι) : pathHolonomy e U x (stapleWord μ ν false) =
      U ⟨x, μ⟩ * (U ⟨x + e μ - e ν, ν⟩)⁻¹ * (U ⟨x - e ν, μ⟩)⁻¹ * U ⟨x - e ν, ν⟩ := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  simp only [pathHolonomy, stapleWord, stepTransport, stepTarget, ↓reduceIte, Bool.false_eq_true,
    Bool.not_false, s₁, mul_one, mul_assoc]

/-- **The staple along `-ν` against the curl**: `h_w(h) + Ad_{V⁻¹} T h(x - e ν) = Ad_{S′} D - D`,
`V = W(x - e ν, ν)`, `D = Ad_{V⁻¹} (h(x - e ν, ν) - h(x - e ν, μ) - Ad_{W(x - e ν, μ)}
h(x + e μ - e ν, ν))`, `S′` the transport of `W` around the staple. -/
theorem covPathSum_stapleWord_false_add (h : LatticeLink X ι → A) (x : X) (μ ν : ι) :
    covPathSum e W h x (stapleWord μ ν false) +
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W h (x - e ν) μ ν) =
      unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
        (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
          unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩))) -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
          unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩)) := by
  rw [← smulOneHom_smul_eq_unitaryConj, covPathSum_stapleWord_false_add_smul]
  simp only [smulOneHom_smul_eq_unitaryConj]

/-- **The two staples of a link along `±ν` against the codifferential of the curl**:
`‖∑_± h_w(h) - (T h(x; μ, ν) - Ad_{V⁻¹} T h(x - e ν; μ, ν))‖ ≤ 4 r ‖S - 1‖ + 6 r ‖S′ - 1‖` for a
field at most `r` on the links of the staples. -/
theorem norm_sum_covPathSum_stapleWord_sub_le (h : LatticeLink X ι → A) (x : X) (μ ν : ι)
    {r : ℝ} (h₁ : ‖h ⟨x, ν⟩‖ ≤ r) (h₂ : ‖h ⟨x + e ν, μ⟩‖ ≤ r) (h₃ : ‖h ⟨x - e ν, ν⟩‖ ≤ r)
    (h₄ : ‖h ⟨x - e ν, μ⟩‖ ≤ r) (h₅ : ‖h ⟨x + e μ - e ν, ν⟩‖ ≤ r) :
    ‖∑ b : Bool, covPathSum e W h x (stapleWord μ ν b) - (covariantSquareCurl e W h x μ ν -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W h (x - e ν) μ ν))‖ ≤
      4 * r * ‖((pathHolonomy e W x (stapleWord μ ν true) : unitary A) : A) - 1‖ +
        6 * r * ‖((pathHolonomy e W x (stapleWord μ ν false) : unitary A) : A) - 1‖ := by
  set Dt := -(h ⟨x, ν⟩ + unitaryConj (W ⟨x, ν⟩) (h ⟨x + e ν, μ⟩))
  set Df := unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (h ⟨x - e ν, ν⟩ - h ⟨x - e ν, μ⟩ -
    unitaryConj (W ⟨x - e ν, μ⟩) (h ⟨x + e μ - e ν, ν⟩))
  have ht := covPathSum_stapleWord_true_sub e W h x μ ν
  have hf := covPathSum_stapleWord_false_add e W h x μ ν
  have e₁ : ∑ b : Bool, covPathSum e W h x (stapleWord μ ν b) - (covariantSquareCurl e W h x μ ν -
      unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W h (x - e ν) μ ν)) =
      (unitaryConj (pathHolonomy e W x (stapleWord μ ν true)) Dt - Dt) +
        (unitaryConj (pathHolonomy e W x (stapleWord μ ν false)) Df - Df) := by
    rw [Fintype.sum_bool, ← ht, ← hf]
    abel
  have hDt : ‖Dt‖ ≤ 2 * r := by
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_unitaryConj_apply]
    linarith
  have hDf : ‖Df‖ ≤ 3 * r := by
    rw [norm_unitaryConj_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_unitaryConj_apply]
    linarith [norm_sub_le (h ⟨x - e ν, ν⟩) (h ⟨x - e ν, μ⟩)]
  rw [e₁]
  refine (norm_add_le _ _).trans ?_
  have k₁ := norm_unitaryConj_sub_le (pathHolonomy e W x (stapleWord μ ν true)) Dt
  have k₂ := norm_unitaryConj_sub_le (pathHolonomy e W x (stapleWord μ ν false)) Df
  have m₁ := mul_le_mul_of_nonneg_left hDt
    (mul_nonneg zero_le_two (norm_nonneg
      (((pathHolonomy e W x (stapleWord μ ν true) : unitary A) : A) - 1)))
  have m₂ := mul_le_mul_of_nonneg_left hDf
    (mul_nonneg zero_le_two (norm_nonneg
      (((pathHolonomy e W x (stapleWord μ ν false) : unitary A) : A) - 1)))
  nlinarith

variable [Fintype ι] [LinearOrder ι]

/-- **(J10) in the normalisation of the current** (rs19 §15.5, [CA] I:10334–10360): the
linearised staple transports `ξ⁻³ ∑_{ν, ±} h_w(h)` (`covariantCurlCurl` for a Lie-algebra field)
against the curl-curl `ξ⁻³ D⋆(T h)`: for `h` at most `r` on the links with site in `Ξ` (the
sites of the staples of `l`) and staple transports of `W` within `ε` of `1`, the difference is at
most `|ξ|⁻³ (d - 1) 10 ε r`, `d = #ι`; the staples along `l` itself contribute `0`. -/
theorem norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le (ξ : ℝ) (h : LatticeLink X ι → A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r ε : ℝ} (hh : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖h l'‖ ≤ r)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖(ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, covPathSum e W h l.site (stapleWord l.dir ν b) -
        curlAdjointCurl e W ξ h l‖ ≤ |ξ ^ 3|⁻¹ * ((Fintype.card ι - 1) * (10 * ε * r)) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hh l (hΞ l.dir).1)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true)
  have hν (ν : ι) : ‖∑ b : Bool, covPathSum e W h l.site (stapleWord l.dir ν b) -
      (covariantSquareCurl e W h l.site l.dir ν - unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹
        (covariantSquareCurl e W h (l.site - e ν) l.dir ν))‖ ≤
      if ν = l.dir then 0 else 10 * ε * r := by
    obtain ⟨hx, -, hxν, hxν', hxμν⟩ := hΞ ν
    have hb := norm_sum_covPathSum_stapleWord_sub_le e W h l.site l.dir ν (hh _ hx) (hh _ hxν)
      (hh _ hxν') (hh _ hxν') (hh _ hxμν)
    split_ifs with hνμ
    · subst hνμ
      simpa [pathHolonomy_stapleWord_self] using hb
    · have k₁ := mul_le_mul_of_nonneg_left (hS ν true) (by positivity : (0 : ℝ) ≤ 4 * r)
      have k₂ := mul_le_mul_of_nonneg_left (hS ν false) (by positivity : (0 : ℝ) ≤ 6 * r)
      linarith
  rw [curlAdjointCurl_eq, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
    Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hν ν).trans (le_of_eq ?_))
  have hK (ν : ι) : (if ν = l.dir then (0 : ℝ) else 10 * ε * r) =
      10 * ε * r - if ν = l.dir then 10 * ε * r else 0 := by split_ifs <;> ring
  simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **(J10) for a Lie-algebra field**: `‖ξ⁻³ ∑ h(Y) - ξ⁻³ D⋆(T Y)‖ ≤ |ξ|⁻³ (d - 1) 10 ε r`, the
linearisation `covariantCurlCurl` of the basic estimate `norm_current_twistField_sub_sub_le`
against the curl-curl. -/
theorem norm_covariantCurlCurl_sub_curlAdjointCurl_le (ξ : ℝ)
    (Y : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖covariantCurlCurl e ξ W Y l - curlAdjointCurl e W ξ (fun l ↦ (Y l : A)) l‖ ≤
      |ξ ^ 3|⁻¹ * ((Fintype.card ι - 1) * (10 * ε * r)) := by
  have h := norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le e W ξ (fun l ↦ (Y l : A)) l hΞ
    hY hS
  simpa only [covPathSum_coe, covariantCurlCurl] using h

omit [Fintype ι] [LinearOrder ι] in
/-- A projection commuting with the adjoint action fixes the curl of a square whose four links
it fixes. -/
theorem proj_covariantSquareCurl (proj : A →L[ℂ] A)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    {h : LatticeLink X ι → A} {x : X} {μ ν : ι} (h₁ : proj (h ⟨x, μ⟩) = h ⟨x, μ⟩)
    (h₂ : proj (h ⟨x + e μ, ν⟩) = h ⟨x + e μ, ν⟩) (h₃ : proj (h ⟨x + e ν, μ⟩) = h ⟨x + e ν, μ⟩)
    (h₄ : proj (h ⟨x, ν⟩) = h ⟨x, ν⟩) :
    proj (covariantSquareCurl e W h x μ ν) = covariantSquareCurl e W h x μ ν :=
  proj_covariantSquareCurl_smul e W proj (fun v a ↦ by
    rw [ConjAct.smulOneHom_unitary_smul, ConjAct.smulOneHom_unitary_smul, hproj]) h₁ h₂ h₃ h₄

/-- **The curl-curl takes values in `𝔤^c`**: a projection commuting with the adjoint action and
fixing the field on the links with site in `Ξ` fixes the curl-curl at `l`. -/
theorem proj_curlAdjointCurl (proj : A →L[ℂ] A)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    (ξ : ℝ) (h : LatticeLink X ι → A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (h l') = h l') :
    proj (curlAdjointCurl e W ξ h l) = curlAdjointCurl e W ξ h l :=
  proj_curlAdjointCurl_smul e W proj (fun v a ↦ by
    rw [ConjAct.smulOneHom_unitary_smul, ConjAct.smulOneHom_unitary_smul, hproj]) ξ h l hΞ hπ

/-- **(J10)** (rs19 §15.5): for a projection `π` onto `𝔤^c` (commuting with the adjoint action,
fixing `Y` on the staples), `‖π ξ⁻³ ∑ h(Y) - ξ⁻³ D⋆(T Y)‖ ≤ |ξ|⁻³ ‖π‖ (d - 1) 10 ε r`; with
`n_d = 2 (d - 1) ‖π‖` this is `5 n_d ε r |ξ|⁻³`, half the constant `10 n_d` of rs19 (J10). -/
theorem norm_proj_covariantCurlCurl_sub_curlAdjointCurl_le (proj : A →L[ℂ] A)
    (hproj : ∀ (v : unitary A) (a : A), proj ((v : A) * a * star (v : A)) =
      v * proj a * star (v : A))
    (ξ : ℝ) (Y : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    (hπ : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → proj (Y l' : A) = Y l')
    {r ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖proj (covariantCurlCurl e ξ W Y l) - curlAdjointCurl e W ξ (fun l ↦ (Y l : A)) l‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * ((Fintype.card ι - 1) * (10 * ε * r))) := by
  rw [← proj_curlAdjointCurl e W proj hproj ξ _ l hΞ hπ, ← map_sub]
  refine (proj.le_opNorm _).trans ?_
  have h := norm_covariantCurlCurl_sub_curlAdjointCurl_le e W ξ Y l hΞ hY hS
  calc ‖proj‖ * ‖covariantCurlCurl e ξ W Y l - curlAdjointCurl e W ξ (fun l ↦ (Y l : A)) l‖
      ≤ ‖proj‖ * (|ξ ^ 3|⁻¹ * ((Fintype.card ι - 1) * (10 * ε * r))) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

end Staple

end LatticeGauge
