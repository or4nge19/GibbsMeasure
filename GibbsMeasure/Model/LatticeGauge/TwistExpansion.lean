/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurrentRemainder
public import GibbsMeasure.Model.LatticeGauge.PlaquetteResponse

/-!
# The local expansions of a twisted configuration

YM3_main.tex (upstream `5d883a6`), Lemma I-10-120 (L39804–39877): the plaquette holonomy and the
current of `e^{iηf} W` against those of `W`, with constants that do not depend on the lattice
scale. All norms are the C⋆-norm of `A` (the operator norm for `A = M_N(ℂ)`, YM3 L824).

* `norm_plaquetteHolonomy_expField_mul_mul_inv_sub_le` (**(I-10-121)**, at its printed constants
  `11`, `6`): on a plaquette `p` with edges `W₁, …, W₄` (directions `μ, ν, μ, ν`, initial points
  `x, x + e_μ, x + e_ν, x`; `plaquetteHolonomy`, the product `W₁ W₂ W₃⁻¹ W₄⁻¹`), a complex
  configuration `W` with `|T| |T⁻¹| ≤ κ` for `T = W₁, W₄, ∂W, ∂W W₄`, `|f| ≤ φ` on the four edges,
  `|∂W - I| ≤ 1/4` and `4κηφ ≤ 1/4`: `∂(e^{iηf} W) = R ∂W` with
  `|R - I - iη² D_W f| ≤ 11 κ² η² φ² + 6 κ η φ |∂W - I|`, `η² D_W f = η T_p f` (`covariantExtCurl`,
  the bracket of (I-2-4) without its factor `η⁻¹`). The source's standing `η ≤ 1/13` is not used
  in this part (it enters the current, (I-10-122)).
* `norm_current_expField_smul_mul_sub_sub_le_of_card_eq_three` (**(I-10-122)**, at its printed
  constant `134`): in three dimensions, at a bond `l`, a complex configuration `U₀` real on the
  four plaquettes incident to `l` and a complex one-form `f`, `0 < η ≤ 1/13`: `|f| ≤ h` on their
  links, `|∇_{U₀} f| ≤ h` on the differences between their links ("only differences between
  bonds of these plaquettes enter `h`": `l'`, `l' + e_α` and the transport bond `⟨l', α⟩` all
  links of these plaquettes), `|∂U₀ - I| ≤ f₀ η²` on them, `h ≤ 1/2`, `f₀ ≤ 1`:
  `|J(e^{iηf} U₀) - J(U₀) - D_{U₀}ᵀ D_{U₀} f| ≤ 134 (h² + f₀ h)`, `J` the current (I-2-7) at
  spacing `η` (`current` with no projection), `D_{U₀}ᵀ D_{U₀} f = η⁻² D⋆ T f`
  (`curlAdjointCurl_smul_self`). In `d` dimensions, at a unitary `U₀`:
  `(d - 1) (30 h² + 20 f₀ h)` (`norm_current_expField_smul_mul_sub_sub_le`); the three-dimensional
  statement passes to it through the locality of the current and of `D⋆ T`
  (`current_congr_of_transverse_staples`, `covariantCurlAdjoint_covariantExtCurl_congr`).

## The proof of (I-10-122)

The carrier's basic estimate for the two staples of a link at a unitary background
(`norm_stapleImRemainder_add_le`, the commutator cancellation of the source's `[Y₁, Y₂]` and the
cubic tail) and (J10) (`norm_sum_covPathSum_stapleWord_sub_le`, the transported real plaquette)
read on the seven links of the two plaquettes of the bond in one plane and on five differences
between them (`norm_staplePair_expField_mul_sub_curl_le_of_links`); at `r = ηh`, `γ = η²h`,
`ε = f₀η²` the plane costs at most `η³ (30 h² + 20 f₀ h)` (`twistCurrent_constant_le`). This
is the source's bound with a smaller constant; the carrier's `norm_currentRemainder_le` states
the same estimate with its hypotheses on every link at the five sites of the staples.

## The proof of (I-10-121) (as printed, L39829–39846)

`R` is the ordered product of the exponentials of the covariant generators of the plaquette word
(`coe_pathHolonomy_expField_mul_smul`): `iη f₁, iη Ad(W₁) f₂, -iη Ad(∂W W₄) f₃, -iη Ad(∂W) f₄`,
whose sum is `iη (T_p f + (Ad(∂W) - 1) D)`, `D = -(f₄ + Ad(W₄) f₃)`
(`covPathSum_stapleWord_true_sub_smul`). The terms of degree at least two of the product are at
most `e^s - 1 - s ≤ s² e^s / 2`, `s ≤ 4κηφ ≤ 1/4` (`norm_prod_exp_sub_one_sub_sum_le`,
`Real.exp_sub_one_sub_le_sq_mul_exp`); the
second term is at most `(8/3) |∂W - I| |D| ≤ 6 κ φ |∂W - I|` per unit `η`, through
`|∂W⁻¹| ≤ 4/3`.
-/

@[expose] public section

open NormedSpace ComplexStarModule
open Complex (I)

/-- On the units, `g ↦ g • 1` is the identity. -/
theorem MonoidHom.toHomUnits_smulOneHom_units {M : Type*} [Monoid M] :
    (MonoidHom.smulOneHom : Mˣ →* M).toHomUnits = MonoidHom.id Mˣ :=
  MonoidHom.ext fun u ↦ Units.ext (by
    rw [MonoidHom.coe_toHomUnits, MonoidHom.smulOneHom_apply, Units.smul_def, smul_eq_mul,
      mul_one, MonoidHom.id_apply])

namespace LatticeGauge

/-! ### Scalar and Neumann bounds -/

section Scalar

/-- `e^s - 1 - s ≤ (11/16) s²` for `0 ≤ s ≤ 1/4`. -/
theorem exp_sub_one_sub_le_of_le_quarter {s : ℝ} (hs : 0 ≤ s) (hs4 : s ≤ 1 / 4) :
    Real.exp s - 1 - s ≤ 11 / 16 * s ^ 2 := by
  have h := Real.exp_sub_one_sub_le_sq_mul_exp hs
  have he : Real.exp s ≤ 11 / 8 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by norm_num [abs_of_pos])
    have h2 := (abs_le.1 h1).2
    have h3 : Real.exp s ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hs4
    nlinarith
  nlinarith [sq_nonneg s]

/-- **A unit within `1/4` of `1`**: `‖u⁻¹‖ ≤ 4/3` and `‖u⁻¹ - 1‖ ≤ (4/3) ‖u - 1‖`, in a normed
ring with `‖1‖ ≤ 1`. -/
theorem norm_units_inv_le_of_norm_sub_one_le {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1)
    (u : Rˣ) (hu : ‖(u : R) - 1‖ ≤ 1 / 4) :
    ‖((u⁻¹ : Rˣ) : R)‖ ≤ 4 / 3 ∧ ‖((u⁻¹ : Rˣ) : R) - 1‖ ≤ 4 / 3 * ‖(u : R) - 1‖ := by
  have e : ((u⁻¹ : Rˣ) : R) - 1 = -(((u⁻¹ : Rˣ) : R) * ((u : R) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one]
    abel
  have hm := norm_mul_le ((u⁻¹ : Rˣ) : R) ((u : R) - 1)
  have hb : ‖((u⁻¹ : Rˣ) : R)‖ ≤ 4 / 3 := by
    have h2 : ‖((u⁻¹ : Rˣ) : R)‖ ≤ ‖((u⁻¹ : Rˣ) : R) - 1‖ + ‖(1 : R)‖ := by
      simpa using norm_add_le (((u⁻¹ : Rˣ) : R) - 1) 1
    rw [e, norm_neg] at h2
    nlinarith [mul_nonneg (norm_nonneg ((u⁻¹ : Rˣ) : R)) (sub_nonneg.2 hu)]
  refine ⟨hb, ?_⟩
  rw [e, norm_neg]
  exact hm.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end Scalar

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### (I-10-121): the plaquette of a twisted complex configuration -/

section Plaquette

variable [AddCommGroup X] (e : ι → X)

/-- `‖Ad(g) z‖ ≤ ‖g‖ ‖g⁻¹‖ ‖z‖` on the units. -/
theorem norm_smulOneHom_units_smul_le (g : Aˣ) (z : A) :
    ‖ConjAct.smulOneHom A g • z‖ ≤ ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ * ‖z‖ := by
  refine (ConjAct.norm_smulOneHom_smul_le g z).trans (le_of_eq ?_)
  rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  ring

variable [LinearOrder ι]

/-- **YM3 (I-10-121)** (Lemma I-10-120, L39804–39817, at its printed constants): on a plaquette
`p` based at `x`, with edges `W₁ = W(x, μ)`, `W₂ = W(x + e_μ, ν)`, `W₃ = W(x + e_ν, μ)`,
`W₄ = W(x, ν)` (`∂W = W₁ W₂ W₃⁻¹ W₄⁻¹`, `plaquetteHolonomy`), a complex configuration `W`, a
complex one-form `f` with `|f| ≤ φ` on the four edges and `η ≥ 0`: if `|T| |T⁻¹| ≤ κ` for
`T = W₁, W₄, ∂W, ∂W W₄`, `|∂W - I| ≤ 1/4` and `4κηφ ≤ 1/4`, then `R = ∂(e^{iηf} W) ∂W⁻¹`
satisfies `|R - I - iη² D_W f| ≤ 11 κ² η² φ² + 6 κ η φ |∂W - I|`, where
`η² D_W f = η T_p f` (`covariantExtCurl`, (I-2-4) at spacing `η`). The source's `η ≤ 1/13` is not
needed here. -/
theorem norm_plaquetteHolonomy_expField_mul_mul_inv_sub_le (W : LatticeLink X ι → Aˣ)
    (f : LatticeLink X ι → A) (p : LatticePlaquette X ι) {η φ κ : ℝ} (hη : 0 ≤ η)
    (hf : ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖f l‖ ≤ φ)
    (hκ₁ : ‖((W ⟨p.site, p.dir1⟩ : Aˣ) : A)‖ * ‖(((W ⟨p.site, p.dir1⟩)⁻¹ : Aˣ) : A)‖ ≤ κ)
    (hκ₄ : ‖((W ⟨p.site, p.dir2⟩ : Aˣ) : A)‖ * ‖(((W ⟨p.site, p.dir2⟩)⁻¹ : Aˣ) : A)‖ ≤ κ)
    (hκP : ‖((plaquetteHolonomy e W p : Aˣ) : A)‖ *
      ‖(((plaquetteHolonomy e W p)⁻¹ : Aˣ) : A)‖ ≤ κ)
    (hκP₄ : ‖((plaquetteHolonomy e W p * W ⟨p.site, p.dir2⟩ : Aˣ) : A)‖ *
      ‖(((plaquetteHolonomy e W p * W ⟨p.site, p.dir2⟩)⁻¹ : Aˣ) : A)‖ ≤ κ)
    (hP : ‖((plaquetteHolonomy e W p : Aˣ) : A) - 1‖ ≤ 1 / 4) (hs : 4 * κ * η * φ ≤ 1 / 4) :
    ‖((plaquetteHolonomy e (expField (η • f) * W) p : Aˣ) : A) *
        (((plaquetteHolonomy e W p)⁻¹ : Aˣ) : A) - 1 - I • (η • covariantExtCurl e W f p)‖ ≤
      11 * κ ^ 2 * η ^ 2 * φ ^ 2 +
        6 * κ * η * φ * ‖((plaquetteHolonomy e W p : Aˣ) : A) - 1‖ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : ∀ a : A, ‖a‖ = 0 := fun a ↦ by rw [Subsingleton.elim a 0, norm_zero]
    rw [h0, h0, mul_zero, add_zero]
    positivity
  set x := p.site
  set μ := p.dir1
  set ν := p.dir2
  set P := plaquetteHolonomy e W p with hPdef
  set Z : LatticeLink X ι → A := η • f with hZ
  have hw : plaquetteWord p = stapleWord μ ν true := rfl
  have hPw : P = pathHolonomy e W x (stapleWord μ ν true) := by
    rw [hPdef, plaquetteHolonomy_eq_pathHolonomy, hw]
  -- the edges
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  have hlinks : pathLinks e x (plaquetteWord p) =
      [⟨x, μ⟩, ⟨x + e μ, ν⟩, ⟨x + e ν, μ⟩, ⟨x, ν⟩] := by
    simp [hw, stapleWord, stepLink, stepTarget, s₁, s₂]
  have hZl (l : LatticeLink X ι) (hl : l ∈ pathLinks e x (plaquetteWord p)) :
      ‖Z l‖ ≤ η * φ := by
    rw [hZ, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hf l hl) hη
  have hZ₁ := hZl ⟨x, μ⟩ (by rw [hlinks]; simp)
  have hZ₂ := hZl ⟨x + e μ, ν⟩ (by rw [hlinks]; simp)
  have hZ₃ := hZl ⟨x + e ν, μ⟩ (by rw [hlinks]; simp)
  have hZ₄ := hZl ⟨x, ν⟩ (by rw [hlinks]; simp)
  have hφη : 0 ≤ η * φ := (norm_nonneg _).trans hZ₁
  have hκ1 : 1 ≤ κ := by
    have h := norm_mul_le ((W ⟨x, μ⟩ : Aˣ) : A) (((W ⟨x, μ⟩)⁻¹ : Aˣ) : A)
    rw [Units.mul_inv, norm_one] at h
    exact h.trans hκ₁
  -- the product of exponentials
  have hW' : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ W = W := by
    rw [MonoidHom.toHomUnits_smulOneHom_units]
    rfl
  have hU := coe_pathHolonomy_expField_mul_smul e W Z x (stapleWord μ ν true)
  rw [hW', ← hPw, Units.smul_def, smul_eq_mul, mul_one] at hU
  set G := covPathGens e W Z x (stapleWord μ ν true) with hGdef
  have hR : ((plaquetteHolonomy e (expField Z * W) p : Aˣ) : A) * ((P⁻¹ : Aˣ) : A) =
      ((G.map (I • ·)).map exp).prod := by
    rw [plaquetteHolonomy_eq_pathHolonomy, hw, hU, mul_assoc, Units.mul_inv, mul_one]
  have hG : G = [Z ⟨x, μ⟩, ConjAct.smulOneHom A (W ⟨x, μ⟩) • Z ⟨x + e μ, ν⟩,
      -(ConjAct.smulOneHom A (P * W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩),
      -(ConjAct.smulOneHom A P • Z ⟨x, ν⟩)] := by
    rw [hGdef, covPathGens_stapleWord_true_smul, ← hPw, map_mul, mul_smul]
  -- the generators
  have hAd (g : Aˣ) (hg : ‖(g : A)‖ * ‖((g⁻¹ : Aˣ) : A)‖ ≤ κ) (z : A) (hz : ‖z‖ ≤ η * φ) :
      ‖ConjAct.smulOneHom A g • z‖ ≤ κ * (η * φ) :=
    (norm_smulOneHom_units_smul_le g z).trans (mul_le_mul hg hz (norm_nonneg _)
      ((zero_le_one.trans hκ1)))
  have hσ : ((G.map (I • ·)).map (‖·‖)).sum ≤ 4 * κ * η * φ := by
    have hI (z : A) : ‖I • z‖ = ‖z‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    simp only [hG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hI, norm_neg,
      add_zero]
    have := hAd _ hκ₁ _ hZ₂
    have := hAd _ hκP₄ _ hZ₃
    have := hAd _ hκP _ hZ₄
    nlinarith
  have hσ0 : 0 ≤ ((G.map (I • ·)).map (‖·‖)).sum :=
    List.sum_nonneg fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact norm_nonneg _
  have hprod := norm_prod_exp_sub_one_sub_sum_le (G.map (I • ·))
  have hquad : Real.exp ((G.map (I • ·)).map (‖·‖)).sum - 1 - ((G.map (I • ·)).map (‖·‖)).sum ≤
      11 * κ ^ 2 * η ^ 2 * φ ^ 2 := by
    refine (Real.exp_sub_one_sub_le_of_le hσ0 hσ).trans ?_
    have h4 : 0 ≤ 4 * κ * η * φ := by
      have := mul_nonneg (zero_le_one.trans hκ1) hφη
      nlinarith
    refine (exp_sub_one_sub_le_of_le_quarter h4 hs).trans (le_of_eq ?_)
    ring
  -- the sum of the generators against the curl
  have hsum : (G.map (I • ·)).sum = I • (covariantSquareCurl e W Z x μ ν +
      (ConjAct.smulOneHom A P • (-(Z ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩)) -
        -(Z ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩))) := by
    have key := covPathSum_stapleWord_true_sub_smul e W Z x μ ν
    rw [← hPw] at key
    rw [← List.smul_sum, hGdef, sum_covPathGens, ← key, add_sub_cancel]
  have hcurl : covariantSquareCurl e W Z x μ ν = η • covariantExtCurl e W f p := by
    have hηf : Z = ((η : ℂ) • f) := funext fun l ↦ (Complex.coe_smul η (f l)).symm
    rw [hηf, covariantSquareCurl_smul, covariantExtCurl_apply, Complex.coe_smul]
  -- the plaquette transport
  set D := -(Z ⟨x, ν⟩ + ConjAct.smulOneHom A (W ⟨x, ν⟩) • Z ⟨x + e ν, μ⟩) with hD
  have hDn : ‖D‖ ≤ 2 * κ * (η * φ) := by
    rw [hD, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have := hAd _ hκ₄ _ hZ₃
    nlinarith
  obtain ⟨hPi, hPi1⟩ := norm_units_inv_le_of_norm_sub_one_le (le_of_eq norm_one) P hP
  have hAdP : ‖ConjAct.smulOneHom A P • D - D‖ ≤ 6 * κ * η * φ * ‖(P : A) - 1‖ := by
    have h := ConjAct.norm_smulOneHom_smul_sub_le P D
    rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
    refine h.trans ?_
    have hq := norm_nonneg ((P : A) - 1)
    have hD0 := norm_nonneg D
    have k₁ := mul_le_mul_of_nonneg_left hPi (mul_nonneg hq hD0)
    have k₂ := mul_le_mul_of_nonneg_left hPi1 hD0
    have k₃ := mul_le_mul_of_nonneg_left hDn hq
    nlinarith
  rw [hR, ← hcurl]
  have e₁ : ((G.map (I • ·)).map exp).prod - 1 - I • covariantSquareCurl e W Z x μ ν =
      (((G.map (I • ·)).map exp).prod - 1 - (G.map (I • ·)).sum) +
        I • (ConjAct.smulOneHom A P • D - D) := by
    rw [hsum, smul_add]
    abel
  rw [e₁]
  refine (norm_add_le _ _).trans (add_le_add (hprod.trans hquad) ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  exact hAdP

end Plaquette

/-! ### (I-10-122): the current of a twisted real configuration -/

section Current

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The basic estimate for the two staples of a link, read on their links**: the estimate of
`norm_staplePair_expField_mul_sub_le` with `Z` bounded on the seven links of the two plaquettes
of `⟨x, μ⟩` in the plane `μν` and its covariant differences bounded on the five differences
between those links that the proof reads. -/
theorem norm_staplePair_expField_mul_sub_le_of_links {ξ : ℝ} (hξ : ξ ≠ 0)
    (Z : LatticeLink X ι → A) (x : X) (μ ν : ι) {r γ ε : ℝ}
    (h₁ : ‖Z ⟨x, μ⟩‖ ≤ r) (h₂ : ‖Z ⟨x, ν⟩‖ ≤ r) (h₃ : ‖Z ⟨x + e μ, ν⟩‖ ≤ r)
    (h₄ : ‖Z ⟨x + e ν, μ⟩‖ ≤ r) (h₅ : ‖Z ⟨x - e ν, μ⟩‖ ≤ r) (h₆ : ‖Z ⟨x - e ν, ν⟩‖ ≤ r)
    (h₇ : ‖Z ⟨x + e μ - e ν, ν⟩‖ ≤ r)
    (g₁ : |ξ| * ‖covariantGrad e ξ W Z μ ⟨x, ν⟩‖ ≤ γ)
    (g₂ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x, μ⟩‖ ≤ γ)
    (g₃ : |ξ| * ‖covariantGrad e ξ W Z μ ⟨x - e ν, ν⟩‖ ≤ γ)
    (g₄ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x - e ν, μ⟩‖ ≤ γ)
    (g₅ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x - e ν, ν⟩‖ ≤ γ)
    (hS : ∀ b, ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ ν b)) - (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A) -
        covPathSum e W Z x (stapleWord μ ν b))‖ ≤
      64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
        2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2 := by
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  set V := W ⟨x - e ν, ν⟩
  have hgr {α : ι} {l' : LatticeLink X ι} (h : |ξ| * ‖covariantGrad e ξ W Z α l'‖ ≤ γ) :
      ‖ξ • covariantGrad e ξ W Z α l'‖ ≤ γ := by
    rwa [norm_smul, Real.norm_eq_abs]
  rw [Fintype.sum_bool, unitsImPart_pathHolonomy_expField_mul_sub,
    unitsImPart_pathHolonomy_expField_mul_sub]
  refine norm_stapleImRemainder_add_le _ _ h₁ h₂
    (by rw [norm_unitaryConj_apply]; exact h₆) ?_ ?_ ?_ ?_
    (hgr g₁) (hgr g₂) (by rw [norm_unitaryConj_apply]; exact hgr g₃)
    (by rw [norm_unitaryConj_apply]; exact hgr g₄) ?_ (hS true) (hS false)
    (covPathGens_stapleWord_true e W hξ Z x μ ν) (covPathGens_stapleWord_false e W hξ Z x μ ν)
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact h₃
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact h₄
  · rw [← map_add, norm_unitaryConj_apply, smul_covariantGrad e hξ, add_sub_cancel,
      norm_unitaryConj_apply]
    simpa [s₂] using h₇
  · have e₄ : Z ⟨x, μ⟩ - unitaryConj V⁻¹ (ξ • covariantGrad e ξ W Z ν ⟨x - e ν, μ⟩) =
        unitaryConj V⁻¹ (Z ⟨x - e ν, μ⟩) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
      abel
    rw [e₄, norm_unitaryConj_apply]
    exact h₅
  · have e₅ : Z ⟨x, ν⟩ - unitaryConj V⁻¹ (Z ⟨x - e ν, ν⟩) =
        unitaryConj V⁻¹ (ξ • covariantGrad e ξ W Z ν ⟨x - e ν, ν⟩) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
    rw [e₅, norm_unitaryConj_apply]
    exact hgr g₅

/-- **One plane of the current expansion**: with the hypotheses of
`norm_staplePair_expField_mul_sub_le_of_links`, the holomorphic imaginary parts of the two staple
transports of `exp (i Z) W` minus those of `W` differ from the plane's term
`T Z(x) - Ad_{V⁻¹} T Z(x - e_ν)` of `D⋆ T Z` by at most the staple bound plus `10 ε r` ((J10),
`norm_sum_covPathSum_stapleWord_sub_le`). -/
theorem norm_staplePair_expField_mul_sub_curl_le_of_links {ξ : ℝ} (hξ : ξ ≠ 0)
    (Z : LatticeLink X ι → A) (x : X) (μ ν : ι) {r γ ε : ℝ}
    (h₁ : ‖Z ⟨x, μ⟩‖ ≤ r) (h₂ : ‖Z ⟨x, ν⟩‖ ≤ r) (h₃ : ‖Z ⟨x + e μ, ν⟩‖ ≤ r)
    (h₄ : ‖Z ⟨x + e ν, μ⟩‖ ≤ r) (h₅ : ‖Z ⟨x - e ν, μ⟩‖ ≤ r) (h₆ : ‖Z ⟨x - e ν, ν⟩‖ ≤ r)
    (h₇ : ‖Z ⟨x + e μ - e ν, ν⟩‖ ≤ r)
    (g₁ : |ξ| * ‖covariantGrad e ξ W Z μ ⟨x, ν⟩‖ ≤ γ)
    (g₂ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x, μ⟩‖ ≤ γ)
    (g₃ : |ξ| * ‖covariantGrad e ξ W Z μ ⟨x - e ν, ν⟩‖ ≤ γ)
    (g₄ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x - e ν, μ⟩‖ ≤ γ)
    (g₅ : |ξ| * ‖covariantGrad e ξ W Z ν ⟨x - e ν, ν⟩‖ ≤ γ)
    (hS : ∀ b, ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ ν b)) - (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A)) -
        (covariantSquareCurl e W Z x μ ν -
          unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W Z (x - e ν) μ ν))‖ ≤
      64 / 3 * r ^ 3 * Real.exp (4 * r) + (8 * r + 16 * r ^ 2 * Real.exp (4 * r)) * ε +
        2 * r * γ + 14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2 + 10 * ε * r := by
  have H₁ := norm_staplePair_expField_mul_sub_le_of_links e W hξ Z x μ ν h₁ h₂ h₃ h₄ h₅ h₆ h₇
    g₁ g₂ g₃ g₄ g₅ hS
  have H₂ := norm_sum_covPathSum_stapleWord_sub_le e W Z x μ ν h₂ h₄ h₆ h₅ h₇
  have e₁ : ∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ ν b)) - (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A)) -
        (covariantSquareCurl e W Z x μ ν -
          unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W Z (x - e ν) μ ν)) =
      ∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ ν b)) - (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A) -
        covPathSum e W Z x (stapleWord μ ν b)) +
      (∑ b : Bool, covPathSum e W Z x (stapleWord μ ν b) - (covariantSquareCurl e W Z x μ ν -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W Z (x - e ν) μ ν))) := by
    simp only [Fintype.sum_bool]
    abel
  rw [e₁]
  refine (norm_add_le _ _).trans (add_le_add H₁ (H₂.trans ?_))
  have hr : 0 ≤ r := (norm_nonneg _).trans h₁
  have k₁ := mul_le_mul_of_nonneg_left (hS true) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr)
  have k₂ := mul_le_mul_of_nonneg_left (hS false) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hr)
  linarith


/-- **The constant of (I-10-122)**: at `r = η h`, `γ = η² h`, `ε = f₀ η²` with `η ≤ 1/13`,
`h ≤ 1/2`, `f₀ ≤ 1`, the per-plane bound of `norm_staplePair_expField_mul_sub_curl_le_of_links`
is at most `η³ (30 h² + 20 f₀ h)`. -/
theorem twistCurrent_constant_le {η h f₀ : ℝ} (hη : 0 < η) (hη13 : η ≤ 1 / 13) (h0 : 0 ≤ h)
    (hh : h ≤ 1 / 2) (hf0 : 0 ≤ f₀) (hf1 : f₀ ≤ 1) :
    64 / 3 * (η * h) ^ 3 * Real.exp (4 * (η * h)) +
        (8 * (η * h) + 16 * (η * h) ^ 2 * Real.exp (4 * (η * h))) * (f₀ * η ^ 2) +
        2 * (η * h) * (η ^ 2 * h) + 14 * (η * h) * (η ^ 2 * h + 2 * (f₀ * η ^ 2) * (η * h)) +
        6 * (η ^ 2 * h + 2 * (f₀ * η ^ 2) * (η * h)) ^ 2 + 10 * (f₀ * η ^ 2) * (η * h) ≤
      η ^ 3 * (30 * h ^ 2 + 20 * f₀ * h) := by
  set E := Real.exp (4 * (η * h)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hx : 4 * (η * h) ≤ 2 / 13 := by nlinarith [mul_le_mul hη13 hh h0 (by norm_num)]
  have hx0 : 0 ≤ 4 * (η * h) := by positivity
  have hE : E ≤ 6 / 5 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 4 * (η * h))
      (by rw [abs_of_nonneg hx0]; linarith)
    have h2 := (abs_le.1 h1).2
    nlinarith
  have key : 64 / 3 * (η * h) ^ 3 * E + (8 * (η * h) + 16 * (η * h) ^ 2 * E) * (f₀ * η ^ 2) +
        2 * (η * h) * (η ^ 2 * h) + 14 * (η * h) * (η ^ 2 * h + 2 * (f₀ * η ^ 2) * (η * h)) +
        6 * (η ^ 2 * h + 2 * (f₀ * η ^ 2) * (η * h)) ^ 2 + 10 * (f₀ * η ^ 2) * (η * h) =
      η ^ 3 * (64 / 3 * (h ^ 2 * (h * E)) + 18 * (f₀ * h) + 16 * (f₀ * h * (η * h * E)) +
        16 * h ^ 2 + 28 * (f₀ * h * (η * h)) + 6 * (h ^ 2 * (η * (1 + 2 * f₀ * η) ^ 2))) := by
    ring
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t1 : h ^ 2 * (h * E) ≤ h ^ 2 * (3 / 5) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul hh hE hE0.le (by norm_num)])
      (sq_nonneg h)
  have hηh : η * h ≤ 1 / 26 := by nlinarith [mul_le_mul hη13 hh h0 (by norm_num)]
  have t2 : f₀ * h * (η * h * E) ≤ f₀ * h * (3 / 65) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul hηh hE hE0.le (by norm_num)])
      (mul_nonneg hf0 h0)
  have t3 : f₀ * h * (η * h) ≤ f₀ * h * (1 / 26) := mul_le_mul_of_nonneg_left hηh
    (mul_nonneg hf0 h0)
  have hq : (1 + 2 * f₀ * η) ^ 2 ≤ (15 / 13) ^ 2 := by
    have : 2 * f₀ * η ≤ 2 / 13 := by nlinarith [mul_le_mul hf1 hη13 hη.le (by norm_num)]
    have : 0 ≤ 2 * f₀ * η := by positivity
    nlinarith
  have t4 : h ^ 2 * (η * (1 + 2 * f₀ * η) ^ 2) ≤ h ^ 2 * (1 / 13 * (15 / 13) ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hη13 hq (sq_nonneg _) (by norm_num)) (sq_nonneg h)
  nlinarith [sq_nonneg h, mul_nonneg hf0 h0]

/-- **The plaquette of a plane through a site**: for `μ ≠ ν` there is a plaquette based at `y`
whose links are `⟨y, μ⟩, ⟨y + e_μ, ν⟩, ⟨y + e_ν, μ⟩, ⟨y, ν⟩` and whose holonomy is at the
distance of `squareHolonomy y μ ν` from `1` for every unitary configuration. -/
theorem exists_plaquette_mem_pathLinks_iff [LinearOrder ι] (y : X) {μ ν : ι} (hμν : μ ≠ ν) :
    ∃ p : LatticePlaquette X ι, p.site = y ∧
      (∀ l', l' ∈ pathLinks e p.site (plaquetteWord p) ↔
        l' = ⟨y, μ⟩ ∨ l' = ⟨y + e μ, ν⟩ ∨ l' = ⟨y + e ν, μ⟩ ∨ l' = ⟨y, ν⟩) ∧
      ∀ W : LatticeLink X ι → unitary A,
        ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ =
          ‖((squareHolonomy e W y μ ν : unitary A) : A) - 1‖ := by
  have hl (p : LatticePlaquette X ι) : pathLinks e p.site (plaquetteWord p) =
      [⟨p.site, p.dir1⟩, ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩,
        ⟨p.site, p.dir2⟩] := by
    have s₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
    have s₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
    simp [plaquetteWord, stepLink, stepTarget, s₁, s₂]
  rcases lt_or_gt_of_ne hμν with h | h
  · refine ⟨⟨y, μ, ν, h⟩, rfl, fun l' ↦ ?_, fun W ↦ rfl⟩
    rw [hl]
    simp
  · refine ⟨⟨y, ν, μ, h⟩, rfl, fun l' ↦ ?_, fun W ↦ ?_⟩
    · rw [hl]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · change ‖((squareHolonomy e W y ν μ : unitary A) : A) - 1‖ = _
      rw [squareHolonomy_swap e W y ν μ, CStarRing.norm_coe_unitary_inv_sub_one]

/-- The plane of the link itself contributes nothing. -/
theorem sum_unitsImPart_stapleWord_self_sub_curl (Z : LatticeLink X ι → A) (x : X) (μ : ι) :
    ∑ b : Bool, (unitsImPart (pathHolonomy e (expField Z * (Unitary.toUnits ∘ W)) x
        (stapleWord μ μ b)) - (ℑ ((pathHolonomy e W x (stapleWord μ μ b) : unitary A) : A) : A)) -
      (covariantSquareCurl e W Z x μ μ -
        unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (covariantSquareCurl e W Z (x - e μ) μ μ)) = 0 := by
  have h := sum_unitsImPart_stapleWord_self_sub e W Z x μ
  simp only [covPathSum_stapleWord_self, sub_zero] at h
  rw [h, covariantSquareCurl_self, covariantSquareCurl_self, map_zero, sub_zero, sub_zero]

variable [Fintype ι] [LinearOrder ι]

/-- **The current of `exp (i Z) W` against its expansion, plane by plane**: `J(exp (i Z) W) -
J(W) - ξ⁻³ D⋆ T Z` is `ξ⁻³` times the sum over the planes `ν` of the imaginary parts of the two
staples minus the plane's term of `D⋆ T Z` (the current `J = D_Uᵀ F_U` with no projection). -/
theorem current_expField_mul_sub_sub_curlAdjointCurl (ξ : ℝ) (Z : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    current e (ContinuousLinearMap.id ℂ A) ξ (expField Z * (Unitary.toUnits ∘ W)) l -
        current e (ContinuousLinearMap.id ℂ A) ξ W l - curlAdjointCurl e W ξ Z l =
      (ξ ^ 3)⁻¹ • ∑ ν, (∑ b : Bool, (unitsImPart (pathHolonomy e
          (expField Z * (Unitary.toUnits ∘ W)) l.site (stapleWord l.dir ν b)) -
          (ℑ ((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) : A)) -
        (covariantSquareCurl e W Z l.site l.dir ν -
          unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹
            (covariantSquareCurl e W Z (l.site - e ν) l.dir ν))) := by
  rw [current, current_unitary, curlAdjointCurl_eq]
  simp only [ContinuousLinearMap.id_apply, ← smul_sub, Finset.sum_sub_distrib]

/-- `D⋆ T` at the spacing `η` on `η f`: `η⁻³ D⋆ T (η f) = η⁻² D⋆ T f = D_Wᵀ D_W f`, `D_W = η⁻¹ T`,
`D_Wᵀ = η⁻¹ D⋆` ((I-2-4), (I-2-5)). -/
theorem curlAdjointCurl_smul_self {η : ℝ} (hη : η ≠ 0) (f : LatticeLink X ι → A)
    (l : LatticeLink X ι) :
    curlAdjointCurl e W η (η • f) l =
      (η ^ 2)⁻¹ • covariantCurlAdjoint e W (covariantExtCurl e W f) l := by
  have hηf : (η • f) = ((η : ℂ) • f) := funext fun l ↦ (Complex.coe_smul η (f l)).symm
  rw [hηf, curlAdjointCurl_smul, curlAdjointCurl, Complex.coe_smul, smul_smul]
  congr 1
  field_simp


/-- **YM3 (I-10-122) in `d` dimensions** (Lemma I-10-120, L39818–39826, constant per plane): at a
link `l = ⟨x, μ⟩`, a real configuration `U₀ = W` (unitary) and a complex one-form `f`, with
`0 < η ≤ 1/13`, on the plaquettes incident to `l` (those whose boundary contains `l`):
`|f| ≤ h` on their links, `|∇_{U₀} f| ≤ h` on the differences between their links (a link `l'`
and `l' + e_α`, both links of plaquettes incident to `l`), `|∂U₀ - I| ≤ f₀ η²`, `h ≤ 1/2`,
`f₀ ≤ 1`:
`|J(e^{iηf} U₀) - J(U₀) - D_{U₀}ᵀ D_{U₀} f| ≤ (d - 1) (30 h² + 20 f₀ h)`, `J` the current
(I-2-7) at spacing `η` with no projection, `D_{U₀}ᵀ D_{U₀} f = η⁻² D⋆ T f`. At `d = 3` this is
below the printed `134 (h² + f₀ h)` (`norm_current_expField_smul_mul_sub_sub_le_of_card_eq_three`).
The proof is the source's term by term through the carrier's staple estimates read on these
links (`norm_staplePair_expField_mul_sub_curl_le_of_links`). -/
theorem norm_current_expField_smul_mul_sub_sub_le (f : LatticeLink X ι → A)
    (l : LatticeLink X ι) {η h f₀ : ℝ} (hη : 0 < η) (hη13 : η ≤ 1 / 13) (hh : h ≤ 1 / 2)
    (hf₀ : f₀ ≤ 1)
    (hP : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ f₀ * η ^ 2)
    (hf : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ∀ l' ∈ pathLinks e p.site (plaquetteWord p), ‖f l'‖ ≤ h)
    (hg : ∀ p p' p'' : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      l ∈ pathLinks e p'.site (plaquetteWord p') →
      l ∈ pathLinks e p''.site (plaquetteWord p'') → ∀ (α : ι) (l' : LatticeLink X ι),
      l' ∈ pathLinks e p.site (plaquetteWord p) →
      (⟨l'.site + e α, l'.dir⟩ : LatticeLink X ι) ∈ pathLinks e p'.site (plaquetteWord p') →
      (⟨l'.site, α⟩ : LatticeLink X ι) ∈ pathLinks e p''.site (plaquetteWord p'') →
      ‖covariantGrad e η W f α l'‖ ≤ h) :
    ‖current e (ContinuousLinearMap.id ℂ A) η (expField (η • f) * (Unitary.toUnits ∘ W)) l -
        current e (ContinuousLinearMap.id ℂ A) η W l -
        (η ^ 2)⁻¹ • covariantCurlAdjoint e W (covariantExtCurl e W f) l‖ ≤
      (Fintype.card ι - 1) * (30 * h ^ 2 + 20 * f₀ * h) := by
  set x := l.site
  set μ := l.dir
  set B := 30 * h ^ 2 + 20 * f₀ * h
  have hl : l = ⟨x, μ⟩ := rfl
  rw [← curlAdjointCurl_smul_self e W hη.ne', current_expField_mul_sub_sub_curlAdjointCurl]
  have hν (ν : ι) : ‖∑ b : Bool, (unitsImPart (pathHolonomy e
        (expField (η • f) * (Unitary.toUnits ∘ W)) x (stapleWord μ ν b)) -
        (ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) : A)) -
      (covariantSquareCurl e W (η • f) x μ ν -
        unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (covariantSquareCurl e W (η • f) (x - e ν) μ ν))‖ ≤
      if ν = μ then 0 else η ^ 3 * B := by
    split_ifs with hνμ
    · rw [hνμ, sum_unitsImPart_stapleWord_self_sub_curl, norm_zero]
    have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
    have s₃ : x - e ν + e ν = x := by abel
    obtain ⟨pa, -, hpa, hPa⟩ := exists_plaquette_mem_pathLinks_iff e (A := A) x (Ne.symm hνμ)
    obtain ⟨pb, -, hpb, hPb⟩ := exists_plaquette_mem_pathLinks_iff e (A := A) (x - e ν)
      (Ne.symm hνμ)
    have hla : l ∈ pathLinks e pa.site (plaquetteWord pa) := (hpa l).2 (Or.inl rfl)
    have hlb : l ∈ pathLinks e pb.site (plaquetteWord pb) :=
      (hpb l).2 (Or.inr (Or.inr (Or.inl (by rw [s₃]))))
    have hf0 : 0 ≤ f₀ := by
      have h1 := (norm_nonneg _).trans (hP pa hla)
      exact nonneg_of_mul_nonneg_left h1 (by positivity)
    have h0 : 0 ≤ h := (norm_nonneg _).trans (hf pa hla l hla)
    -- the links and differences
    have hZ (p : LatticePlaquette X ι) (hp : l ∈ pathLinks e p.site (plaquetteWord p))
        (l' : LatticeLink X ι) (hl' : l' ∈ pathLinks e p.site (plaquetteWord p)) :
        ‖(η • f) l'‖ ≤ η * h := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hη.le]
      exact mul_le_mul_of_nonneg_left (hf p hp l' hl') hη.le
    have hG (p p' p'' : LatticePlaquette X ι) (hp : l ∈ pathLinks e p.site (plaquetteWord p))
        (hp' : l ∈ pathLinks e p'.site (plaquetteWord p'))
        (hp'' : l ∈ pathLinks e p''.site (plaquetteWord p'')) (α : ι) (l' : LatticeLink X ι)
        (h₁ : l' ∈ pathLinks e p.site (plaquetteWord p))
        (h₂ : (⟨l'.site + e α, l'.dir⟩ : LatticeLink X ι) ∈
          pathLinks e p'.site (plaquetteWord p'))
        (h₃ : (⟨l'.site, α⟩ : LatticeLink X ι) ∈ pathLinks e p''.site (plaquetteWord p'')) :
        |η| * ‖covariantGrad e η W (η • f) α l'‖ ≤ η ^ 2 * h := by
      rw [covariantGrad_smul_field, norm_smul, Real.norm_of_nonneg hη.le, abs_of_pos hη,
        ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (hg p p' p'' hp hp' hp'' α l' h₁ h₂ h₃) (sq_nonneg η)
    -- the staples
    have hS (b : Bool) :
        ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ f₀ * η ^ 2 := by
      obtain ⟨ht, hfa⟩ := pathHolonomy_stapleWord e W x μ ν
      cases b
      · rw [hfa, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
          CStarRing.norm_coe_unitary_inv_sub_one, ← hPb W]
        exact hP pb hlb
      · rw [ht, ← hPa W]
        exact hP pa hla
    refine (norm_staplePair_expField_mul_sub_curl_le_of_links e W hη.ne' (η • f) x μ ν
      (hZ pa hla _ ((hpa _).2 (Or.inl rfl)))
      (hZ pa hla _ ((hpa _).2 (Or.inr (Or.inr (Or.inr rfl)))))
      (hZ pa hla _ ((hpa _).2 (Or.inr (Or.inl rfl))))
      (hZ pa hla _ ((hpa _).2 (Or.inr (Or.inr (Or.inl rfl)))))
      (hZ pb hlb _ ((hpb _).2 (Or.inl rfl)))
      (hZ pb hlb _ ((hpb _).2 (Or.inr (Or.inr (Or.inr rfl)))))
      (hZ pb hlb _ ((hpb _).2 (Or.inr (Or.inl (by rw [s₂])))))
      (hG pa pa pa hla hla hla μ _ ((hpa _).2 (Or.inr (Or.inr (Or.inr rfl))))
        ((hpa _).2 (Or.inr (Or.inl rfl))) ((hpa _).2 (Or.inl rfl)))
      (hG pa pa pa hla hla hla ν _ ((hpa _).2 (Or.inl rfl))
        ((hpa _).2 (Or.inr (Or.inr (Or.inl rfl)))) ((hpa _).2 (Or.inr (Or.inr (Or.inr rfl)))))
      (hG pb pb pb hlb hlb hlb μ _ ((hpb _).2 (Or.inr (Or.inr (Or.inr rfl))))
        ((hpb _).2 (Or.inr (Or.inl rfl))) ((hpb _).2 (Or.inl rfl)))
      (hG pb pb pb hlb hlb hlb ν _ ((hpb _).2 (Or.inl rfl))
        ((hpb _).2 (Or.inr (Or.inr (Or.inl rfl)))) ((hpb _).2 (Or.inr (Or.inr (Or.inr rfl)))))
      (hG pb pa pb hlb hla hlb ν _ ((hpb _).2 (Or.inr (Or.inr (Or.inr rfl))))
        ((hpa _).2 (Or.inr (Or.inr (Or.inr (by rw [s₃])))))
        ((hpb _).2 (Or.inr (Or.inr (Or.inr rfl)))))
      hS).trans ?_
    exact twistCurrent_constant_le hη hη13 h0 hh hf0 hf₀
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  have hB : (η ^ 3)⁻¹ * ∑ ν, (if ν = μ then (0 : ℝ) else η ^ 3 * B) =
      (Fintype.card ι - 1) * B := by
    have hK (ν : ι) : (if ν = μ then (0 : ℝ) else η ^ 3 * B) =
        η ^ 3 * B - if ν = μ then η ^ 3 * B else 0 := by
      split_ifs <;> ring
    simp only [hK, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  rw [← hB]
  gcongr
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ hν ν)

/-- `Ad` of a unitary read in the units is `Ad` of the unitary. -/
theorem smulOneHom_toUnits (v : unitary A) :
    ConjAct.smulOneHom A (Unitary.toUnits v) = ConjAct.smulOneHom A v := by
  refine ConjAct.ofConjAct.injective (Units.ext ?_)
  rw [ConjAct.ofConjAct_smulOneHom, ConjAct.ofConjAct_smulOneHom, Units.smul_def,
    Submonoid.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Unitary.val_toUnits_apply]

omit [LinearOrder ι] in
/-- **The current at a link reads the staples of its four-plaquette star**: configurations
agreeing on the links of the staples of `l` along the other directions have the same current at
`l` (the staples along `l` itself are trivial loops). -/
theorem current_congr_of_transverse_staples {Γ : Type*} [Group Γ] [MulAction Γ A] (proj : A →L[ℂ] A)
    (ξ : ℝ) {U U' : LatticeLink X ι → Γ} (l : LatticeLink X ι)
    (h : ∀ ν, ν ≠ l.dir → ∀ b, ∀ l' ∈ pathLinks e l.site (stapleWord l.dir ν b), U l' = U' l') :
    current e proj ξ U l = current e proj ξ U' l := by
  unfold current
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hν : ν = l.dir
  · rw [hν, pathHolonomy_stapleWord_self, pathHolonomy_stapleWord_self]
  · rw [pathHolonomy_congr (h ν hν b)]

/-- **`D_Uᵀ D_U f` at a link reads `U` on the four links `⟨x, μ⟩, ⟨x, ν⟩, ⟨x - e_ν, μ⟩,
⟨x - e_ν, ν⟩` of each other direction `ν`**, through their adjoint actions. -/
theorem covariantCurlAdjoint_covariantExtCurl_congr {Γ Γ' : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] [Group Γ'] [MulAction Γ' A] [IsScalarTower Γ' A A]
    {U : LatticeLink X ι → Γ} {U' : LatticeLink X ι → Γ'} (f : LatticeLink X ι → A)
    (l : LatticeLink X ι)
    (h : ∀ ν, ν ≠ l.dir → ∀ l' ∈ ({⟨l.site, l.dir⟩, ⟨l.site, ν⟩, ⟨l.site - e ν, l.dir⟩,
      ⟨l.site - e ν, ν⟩} : Set (LatticeLink X ι)),
      ConjAct.smulOneHom A (U l') = ConjAct.smulOneHom A (U' l')) :
    covariantCurlAdjoint e U (covariantExtCurl e U f) l =
      covariantCurlAdjoint e U' (covariantExtCurl e U' f) l := by
  rw [covariantCurlAdjoint_apply_smul, covariantCurlAdjoint_apply_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [skewPlaquette_covariantExtCurl]
  by_cases hν : ν = l.dir
  · rw [hν, covariantSquareCurl_self, covariantSquareCurl_self, covariantSquareCurl_self,
      covariantSquareCurl_self, smul_zero, smul_zero]
  · simp only [covariantSquareCurl_apply_smul]
    rw [h ν hν ⟨l.site, l.dir⟩ (by simp), h ν hν ⟨l.site, ν⟩ (by simp),
      h ν hν ⟨l.site - e ν, l.dir⟩ (by simp), h ν hν ⟨l.site - e ν, ν⟩ (by simp)]

/-- **YM3 (I-10-122)** (Lemma I-10-120, L39818–39826, at its printed constant `134`): in three
dimensions, at a bond `l`, a complex configuration `U₀` real on the four plaquettes incident to
`l` (those whose boundary contains `l`) and a complex one-form `f`, with `0 < η ≤ 1/13`: if
`|f| ≤ h` on the links of these plaquettes, `|∇_{U₀} f| ≤ h` on the differences between their
links (`l'`, `l' + e_α` and the transport bond `⟨l', α⟩` all links of these plaquettes),
`|∂U₀ - I| ≤ f₀ η²` on them, `h ≤ 1/2` and `f₀ ≤ 1`, then
`|J(e^{iηf} U₀) - J(U₀) - D_{U₀}ᵀ D_{U₀} f| ≤ 134 (h² + f₀ h)`, `J` the current (I-2-7) at
spacing `η` (`current`, no projection), `D_{U₀}ᵀ D_{U₀} f = η⁻² D⋆ T f`. Through
`norm_current_expField_smul_mul_sub_sub_le` at the unitary configuration equal to `U₀` on these
plaquettes and `1` elsewhere (`current_congr_of_transverse_staples`,
`covariantCurlAdjoint_covariantExtCurl_congr`). -/
theorem norm_current_expField_smul_mul_sub_sub_le_of_card_eq_three (hd : Fintype.card ι = 3)
    (U₀ : LatticeLink X ι → Aˣ) (f : LatticeLink X ι → A) (l : LatticeLink X ι) {η h f₀ : ℝ}
    (hη : 0 < η) (hη13 : η ≤ 1 / 13) (hh : h ≤ 1 / 2) (hf₀ : f₀ ≤ 1)
    (hU₀ : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ∀ l' ∈ pathLinks e p.site (plaquetteWord p), ∃ v : unitary A, U₀ l' = Unitary.toUnits v)
    (hP : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ‖((plaquetteHolonomy e U₀ p : Aˣ) : A) - 1‖ ≤ f₀ * η ^ 2)
    (hf : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ∀ l' ∈ pathLinks e p.site (plaquetteWord p), ‖f l'‖ ≤ h)
    (hg : ∀ p p' p'' : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      l ∈ pathLinks e p'.site (plaquetteWord p') →
      l ∈ pathLinks e p''.site (plaquetteWord p'') → ∀ (α : ι) (l' : LatticeLink X ι),
      l' ∈ pathLinks e p.site (plaquetteWord p) →
      (⟨l'.site + e α, l'.dir⟩ : LatticeLink X ι) ∈ pathLinks e p'.site (plaquetteWord p') →
      (⟨l'.site, α⟩ : LatticeLink X ι) ∈ pathLinks e p''.site (plaquetteWord p'') →
      ‖covariantGrad e η U₀ f α l'‖ ≤ h) :
    ‖current e (ContinuousLinearMap.id ℂ A) η (expField (η • f) * U₀) l -
        current e (ContinuousLinearMap.id ℂ A) η U₀ l -
        (η ^ 2)⁻¹ • covariantCurlAdjoint e U₀ (covariantExtCurl e U₀ f) l‖ ≤
      134 * (h ^ 2 + f₀ * h) := by
  classical
  set x := l.site
  set μ := l.dir
  set S : LatticeLink X ι → Prop := fun l' ↦
    ∃ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) ∧
      l' ∈ pathLinks e p.site (plaquetteWord p) with hSdef
  have hS' : ∀ l', S l' → ∃ v : unitary A, U₀ l' = Unitary.toUnits v :=
    fun l' ⟨p, hp, hl'⟩ ↦ hU₀ p hp l' hl'
  set W : LatticeLink X ι → unitary A := fun l' ↦
    if hl' : S l' then Classical.choose (hS' l' hl') else 1 with hWdef
  have hW : ∀ l', S l' → U₀ l' = Unitary.toUnits (W l') := fun l' hl' ↦ by
    simp only [hWdef, hl', ↓reduceDIte]
    exact Classical.choose_spec (hS' l' hl')
  have hWad : ∀ l', S l' → ConjAct.smulOneHom A (U₀ l') = ConjAct.smulOneHom A (W l') :=
    fun l' hl' ↦ by rw [hW l' hl', smulOneHom_toUnits]
  -- the star of `l`
  have hstar (ν : ι) (hν : ν ≠ μ) :
      (∀ b, ∀ l' ∈ pathLinks e x (stapleWord μ ν b), S l') ∧
      ∀ l' ∈ ({⟨x, μ⟩, ⟨x, ν⟩, ⟨x - e ν, μ⟩, ⟨x - e ν, ν⟩} : Set (LatticeLink X ι)), S l' := by
    obtain ⟨pa, -, hpa, -⟩ := exists_plaquette_mem_pathLinks_iff e (A := A) x (Ne.symm hν)
    obtain ⟨pb, -, hpb, -⟩ := exists_plaquette_mem_pathLinks_iff e (A := A) (x - e ν)
      (Ne.symm hν)
    have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
    have s₂ : x + e ν - e ν = x := by abel
    have s₃ : x - e ν + e ν = x := by abel
    have s₄ : x - e ν + e μ = x + e μ - e ν := by abel
    have t₁ : x + e μ - e ν - e μ = x - e ν := by abel
    have hla : l ∈ pathLinks e pa.site (plaquetteWord pa) := (hpa l).2 (Or.inl rfl)
    have hlb : l ∈ pathLinks e pb.site (plaquetteWord pb) :=
      (hpb l).2 (Or.inr (Or.inr (Or.inl (by rw [s₃]))))
    have ht : pathLinks e x (stapleWord μ ν true) =
        [⟨x, μ⟩, ⟨x + e μ, ν⟩, ⟨x + e ν, μ⟩, ⟨x, ν⟩] := by
      simp [stapleWord, stepLink, stepTarget, s₁, s₂]
    have hf' : pathLinks e x (stapleWord μ ν false) =
        [⟨x, μ⟩, ⟨x + e μ - e ν, ν⟩, ⟨x - e ν, μ⟩, ⟨x - e ν, ν⟩] := by
      simp [stapleWord, stepLink, stepTarget, t₁]
    refine ⟨fun b l' hl' ↦ ?_, fun l' hl' ↦ ?_⟩
    · cases b
      · rw [hf'] at hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl
        · exact ⟨pb, hlb, hlb⟩
        · exact ⟨pb, hlb, (hpb _).2 (Or.inr (Or.inl (by rw [s₄])))⟩
        · exact ⟨pb, hlb, (hpb _).2 (Or.inl rfl)⟩
        · exact ⟨pb, hlb, (hpb _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
      · rw [ht] at hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl | rfl | rfl
        · exact ⟨pa, hla, hla⟩
        · exact ⟨pa, hla, (hpa _).2 (Or.inr (Or.inl rfl))⟩
        · exact ⟨pa, hla, (hpa _).2 (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨pa, hla, (hpa _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl'
      rcases hl' with rfl | rfl | rfl | rfl
      · exact ⟨pa, hla, hla⟩
      · exact ⟨pa, hla, (hpa _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
      · exact ⟨pb, hlb, (hpb _).2 (Or.inl rfl)⟩
      · exact ⟨pb, hlb, (hpb _).2 (Or.inr (Or.inr (Or.inr rfl)))⟩
  -- the three terms at `W`
  have e₁ : current e (ContinuousLinearMap.id ℂ A) η (expField (η • f) * U₀) l =
      current e (ContinuousLinearMap.id ℂ A) η (expField (η • f) * (Unitary.toUnits ∘ W)) l :=
    current_congr_of_transverse_staples e _ η l fun ν hν b l' hl' ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, hW l' ((hstar ν hν).1 b l' hl')]
  have e₂ : current e (ContinuousLinearMap.id ℂ A) η U₀ l =
      current e (ContinuousLinearMap.id ℂ A) η W l :=
    (current_congr_of_transverse_staples e _ η (U' := Unitary.toUnits ∘ W) l fun ν hν b l' hl' ↦
      hW l' ((hstar ν hν).1 b l' hl')).trans (congrFun (current_toUnits _ η W) l)
  have e₃ : covariantCurlAdjoint e U₀ (covariantExtCurl e U₀ f) l =
      covariantCurlAdjoint e W (covariantExtCurl e W f) l :=
    covariantCurlAdjoint_covariantExtCurl_congr e f l fun ν hν l' hl' ↦
      hWad l' ((hstar ν hν).2 l' hl')
  rw [e₁, e₂, e₃]
  -- the hypotheses at `W`
  have hPW : ∀ p : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ f₀ * η ^ 2 := by
    intro p hp
    have hpq : plaquetteHolonomy e U₀ p = Unitary.toUnits (plaquetteHolonomy e W p) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
        map_pathHolonomy]
      exact pathHolonomy_congr fun l' hl' ↦ hW l' ⟨p, hp, hl'⟩
    have := hP p hp
    rwa [hpq, Unitary.val_toUnits_apply] at this
  have hgW : ∀ p p' p'' : LatticePlaquette X ι, l ∈ pathLinks e p.site (plaquetteWord p) →
      l ∈ pathLinks e p'.site (plaquetteWord p') →
      l ∈ pathLinks e p''.site (plaquetteWord p'') → ∀ (α : ι) (l' : LatticeLink X ι),
      l' ∈ pathLinks e p.site (plaquetteWord p) →
      (⟨l'.site + e α, l'.dir⟩ : LatticeLink X ι) ∈ pathLinks e p'.site (plaquetteWord p') →
      (⟨l'.site, α⟩ : LatticeLink X ι) ∈ pathLinks e p''.site (plaquetteWord p'') →
      ‖covariantGrad e η W f α l'‖ ≤ h := by
    intro p p' p'' hp hp' hp'' α l' h₁ h₂ h₃
    have := hg p p' p'' hp hp' hp'' α l' h₁ h₂ h₃
    rwa [covariantGrad_apply_smul, hWad _ ⟨p'', hp'', h₃⟩, ← covariantGrad_apply_smul] at this
  have H := norm_current_expField_smul_mul_sub_sub_le e W f l hη hη13 hh hf₀ hPW hf hgW
  rw [hd] at H
  refine H.trans ?_
  -- `h ≥ 0`, `f₀ ≥ 0` at a plaquette incident to `l`
  obtain ⟨ν, hν⟩ : ∃ ν, ν ≠ μ := by
    by_contra hc
    simp only [ne_eq, not_exists, not_not] at hc
    have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.2 fun a b ↦ (hc a).trans (hc b).symm
    omega
  obtain ⟨p, -, hp, -⟩ := exists_plaquette_mem_pathLinks_iff e (A := A) x (Ne.symm hν)
  have hlp : l ∈ pathLinks e p.site (plaquetteWord p) := (hp l).2 (Or.inl rfl)
  have h0 : 0 ≤ h := (norm_nonneg _).trans (hf p hlp l hlp)
  have hf0 : 0 ≤ f₀ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hP p hlp)) (by positivity)
  norm_num
  nlinarith [sq_nonneg h, mul_nonneg hf0 h0]

end Current

end LatticeGauge
