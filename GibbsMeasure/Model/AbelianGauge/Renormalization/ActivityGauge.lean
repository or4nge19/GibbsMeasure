/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.KernelComparison
public import GibbsMeasure.Mathlib.Analysis.Analytic.RealBoxIdentityDifferentiable
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ChargeBalance

/-!
# Local real gauge covariance of activities and the kernel comparison

The local gauge requirement of [RN1, §2.2] on an activity family `𝓔(X; 𝒜, 𝒞)`: for real
functions `λ, λ'` on the photon sites and two connection pairs in the domain with
`𝒜¹ = 𝒜 - ∇λ`, `𝒞¹ = 𝒞 - ∇λ'` on the bonds read near `X`,
`G_{λ+λ'} 𝓔(X; 𝒜¹, 𝒞¹) = 𝓔(X; 𝒜, 𝒞)`, where the automorphism `G_Λ` multiplies a generator by
`e^{± i q Λ(c)}` at the photon site `c` of its (first) point, `+` unbarred and `-` barred. This
file owns:

* `gaugeSubst`, `repr_map_gaugeSubst` ([RN1, eq:rg-kernel-gauge-phase]): `G_Λ` is the diagonal
  substitution of the leg phases, and multiplies the coefficient of a basis monomial `e_S` by
  `∏_{g ∈ S} e^{i sgn(g) q Λ(site g)}`;
* `IsGaugeCovariant` (the requirement, independent real gauges of the two connection slots) and
  the submodule `gaugeCovariant` of covariant families; `IsGaugeCovariant.prod_mul_repr_eq`
  (the kernel form) and `IsGaugeCovariant.norm_repr_eq` (unimodular phases);
* the requirement along the step of [RN1, §3]: the normalized remainder keeps it
  (`IsGaugeCovariant.remainderFamily`: the subtracted constant and diagonal bilinear do not
  depend on the connection, and `∫_X ψ̄ᵀ A ψ` is fixed by every local gauge,
  `map_gaugeSubst_diagBilin`), and so does the shortest-chain adjustment when the chain images
  change like their generators (`IsGaugeCovariant.adjustFamily`);
* `mul_prod_legPhase_eq_of_gauge`, `norm_le_exp_mul_norm_of_gauge_of_differentiableOn`: the
  analytic step of `norm_le_exp_mul_norm_of_gauge` for kernels complex differentiable on `Ω`
  (`DifferentiableOn.eq_of_forall_real`), which is what `IsAnalyticOn` provides;
* the instance of [RN1, prop:rg-small-polymer-kernel-comparison] on the torus `(ℤ/m)^ι`: the
  constant-shift lines `A(z) = 𝒜^b + z₁ K₁ᴿ + z₂ K₁ᴵ`, `C(z) = 𝒞^b + z₃ K₂ᴿ + z₄ K₂ᴵ`
  (`shiftLine`), the real linear gauges `Λ_x = -(x · K)·(· - c_*)` (`linearPotential` in the
  offsets `torusOffset c_*`), and the leg readings `K_j · (c(a) - c_*)` (`legReading`). For an
  analytic, local, gauge-covariant family, `IsGaugeCovariant.repr_shiftLine_mul_prod_legPhase`
  is the continued gauge identity `H(z) = H(0)` on `Ω`;
  `IsGaugeCovariant.norm_repr_add_le` is Proposition 5.2 for the constant fields,
  `|E_S(X; 𝒜^b + 𝒦₁, 𝒞^b + 𝒦₂)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`, and
  `IsGaugeCovariant.norm_repr_le_of_gauge`, `IsGaugeCovariant.repr_empty_eq_of_gauge` add the
  unimodular real gauge `λ_*` to `(𝒜_L, 𝒞_L)` (the bound, and the equality of vacuum kernels).
  The representatives `𝒜^b, 𝒞^b`, the constants `𝒦₁, 𝒦₂` and the gauge `λ_*`, with the identity
  `𝒜_L - ∇λ_* = 𝒜^b + 𝒦₁`, `𝒞_L = 𝒞^b + 𝒦₂` on the bonds read near `X` and their domain bounds,
  are premises of these statements: they are the outputs of RNM1 Proposition 5.1
  (`prop:rg-small-polymer-representatives`), proved as `exists_smallPolymerRepresentative_premises`
  (SmallPolymerRepresentative). The requirement is preserved by the contraction step
  (`isGaugeCovariant_chamberContraction`, NormalizedMembership) and is reduced, for the
  fluctuation activities, to the covariance of the field integral and of the local terms
  (`isGaugeCovariant_fluctuationActivity`); its witness at the step outputs `E^#` and `δE^det`
  is owed (Divergences row "carrier symmetry predicates").

The leg bounds `|q K_jᴵ · (c(a) - c_*)| ≤ 1` are needed only on the legs admissible for `X`
(locality, `IsLocal.repr_eq_zero`), and follow from an `ℓ¹` radius of the leg sites around `c_*`
and a bound on the constants (`abs_mul_legReading_le`). The geometric input of the instance is
that the bonds read by the gauge condition lie in a box around `c_*` which does not reach the
seam of the torus, `|torusOffset c_* l.site| ≤ r` with `2 (r + 1) ≤ m`; the domain input is that
the lines lie in the analyticity domain on `Ω` and their real points in the gauge domain.

On the connection domain `R̃_k × 𝔛_k` (`connectionDomain`, strict bounds) the domain input is
discharged from the bounds of the global representatives (`shiftLine_bounds`, and
`shiftLine_mem_connectionDomain` under strict room for the constants): `R̃_k` is invariant
under real constant additions (`LatticeGauge.Abelian.IsLocallyGaugeRegular.add_real_const`, the
constant being the gradient of a linear potential on each enlarged cube), and constants change
only the supremum bounds (`LatticeGauge.Abelian.isLocallyRegular_const`,
`IsDifferenceBounded.add_const`). `norm_repr_le_of_mem_activitySpace` is Proposition 5.2 for a
member of the activity space over `R̃_k × 𝔛_k` which is gauge covariant on it. A constant real
gauge shows that a gauge-covariant family is charge balanced
(`IsGaugeCovariant.repr_eq_zero_of_sum_ne_zero`, [RN1, §2.2]: every monomial has as many barred as
unbarred legs).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 (the local gauge requirement), §3 (the remainder and the adjustment keep it),
  Proposition 5.2 (`prop:rg-small-polymer-kernel-comparison`) and its proof
  (eq:rg-kernel-gauge-phase).
-/

@[expose] public section

noncomputable section

open Set Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {M : ℕ}

/-! ### Constant fields in the gauge domain -/

section Constant

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ} {S : Set (ι → ZMod m)}
  {θ t₁ t₂ t₃ : ℝ} {B B' : LatticeLink (ι → ZMod m) ι → ℂ}

/-- **Local regularity on `S` reads the field only on the links with both ends in `S`.** -/
theorem IsLocallyRegular.congr (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (hB : ∀ y ∈ S, ∀ μ, y + Pi.single μ 1 ∈ S → B ⟨y, μ⟩ = B' ⟨y, μ⟩) :
    IsLocallyRegular n S θ t₁ t₂ t₃ B' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · rw [← hB y hy μ hyμ]
    exact h1 y hy μ hyμ
  · rw [← hB y hy μ hyμ, ← hB _ hyα μ hyαμ]
    exact h2 y hy α hyα μ hyμ hyαμ
  · rw [← hB y hy μ hyμ, ← hB _ hyα μ hyαμ, ← hB _ hyr μ hyrμ, ← hB _ hyrα μ hyrαμ]
    exact h3 y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ

/-- **A constant field is locally regular**, with its supremum bound and vanishing differences. -/
theorem isLocallyRegular_const (k : ι → ℂ) (hk : ∀ μ, (n : ℝ) * ‖k μ‖ ≤ t₁) :
    IsLocallyRegular n S θ t₁ 0 0 fun l ↦ k l.dir :=
  ⟨fun y _ μ _ ↦ hk μ, fun y _ α _ μ _ _ ↦ by simp, fun y r α μ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Without directions there are no links, and every field is locally regular. -/
theorem isLocallyRegular_of_isEmpty [IsEmpty ι] : IsLocallyRegular n S θ t₁ t₂ t₃ B :=
  ⟨fun _ _ μ ↦ isEmptyElim μ, fun _ _ α ↦ isEmptyElim α, fun _ _ α ↦ isEmptyElim α⟩

/-- Without directions every field lies in the gauge domain. -/
theorem isLocallyGaugeRegular_of_isEmpty [IsEmpty ι] {N : ℕ} {R : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B :=
  ⟨0, B, (zero_add B).symm, fun l ↦ isEmptyElim l.dir, isLocallyRegular_of_isEmpty,
    fun _ ↦ ⟨0, isLocallyRegular_of_isEmpty⟩⟩

/-- **The gauge domain is invariant under real constant additions** ([RN1, proof of
prop:rg-small-polymer-kernel-comparison]): on the enlarged cube of `z₀` (the ball of blocks of
radius `⌊M / 2⌋ + R` about the centre block of its `M`-cube), a real constant field `f ∘ dir` is
the gradient of the linear potential `f·(· - y₀)` about the centre `y₀` of that block, which does
not reach the seam for odd `n` and `2 (⌊M / 2⌋ + R + 1) ≤ N`. -/
theorem IsLocallyGaugeRegular.add_real_const {N : ℕ} [NeZero n] [NeZero N] (hn : Odd n)
    {R : ℝ} (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B) (f : ι → ℝ) :
    IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ fun l ↦ B l + (f l.dir : ℂ) := by
  obtain ⟨B₀, B₁, hB, hre, h₁, h₀⟩ := h
  refine ⟨fun l ↦ B₀ l + (f l.dir : ℂ), B₁, ?_, fun l ↦ by simp [hre l], h₁, fun z₀ ↦ ?_⟩
  · funext l
    rw [hB, Pi.add_apply, Pi.add_apply]
    ring
  · obtain ⟨ν, hν⟩ := h₀ z₀
    refine ⟨ν + linearPotential f (torusBlockCenter n N (cubeCentre M z₀)),
      hν.congr fun y hy μ _ ↦ ?_⟩
    simp only [map_add, Pi.add_apply]
    rw [gradient_linearPotential f _ y μ
      (two_mul_valMinAbs_sub_torusBlockCenter_add_one_le hn hR hy μ)]
    push_cast
    ring

end Constant

end LatticeGauge.Abelian

namespace AbelianGauge

variable {M : ℕ}

/-! ### The analytic step for complex differentiable kernels -/

theorem isOpen_kernelComparisonDomain (j : Fin 4) : IsOpen (kernelComparisonDomain j) := by
  have hstrip : IsOpen {z : ℂ | |z.im| < 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  fin_cases j
  · exact hstrip
  · exact hstrip
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball

theorem one_I_mem_kernelComparisonDomain :
    ![1, Complex.I, 1, Complex.I] ∈ univ.pi kernelComparisonDomain := by
  intro j _
  fin_cases j <;> simp [kernelComparisonDomain]

/-- **The continued gauge identity** ([RN1, proof of prop:rg-small-polymer-kernel-comparison]): if
`F` is complex differentiable on `Ω` and `F` times the leg phases equals `F 0` on the real box
`(-2, 2)⁴`, the identity holds on `Ω`. -/
theorem mul_prod_legPhase_eq_of_gauge {κ : Type*} {S : Finset κ} {e : ℝ} (σ : κ → ℝ)
    (v : κ → Fin 4 → ℝ) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi kernelComparisonDomain))
    (hgauge : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) →
      F (fun j ↦ (x j : ℂ)) * ∏ a ∈ S, legPhase e (σ a) (v a) (fun j ↦ (x j : ℂ)) = F 0)
    {z : Fin 4 → ℂ} (hz : z ∈ univ.pi kernelComparisonDomain) :
    F z * ∏ a ∈ S, legPhase e (σ a) (v a) z = F 0 :=
  DifferentiableOn.mul_prod_eq_of_forall_real isOpen_kernelComparisonDomain
    isPreconnected_kernelComparisonDomain (a := fun _ ↦ 2) (fun _ ↦ two_pos)
    (fun j t ht ↦ ofReal_mem_kernelComparisonDomain j t ht) hF
    (fun a _ z _ ↦ (analyticAt_legPhase e (σ a) (v a) z).differentiableWithinAt) hgauge z hz

/-- **The inverse leg phase at `(1, i, 1, i)`** is at most `e²` when `|σ| ≤ 1` and the leg reads
the imaginary constants with `|e v₁|, |e v₃| ≤ 1`. -/
theorem norm_inv_legPhase_le {e σ : ℝ} (hσ : |σ| ≤ 1) {v : Fin 4 → ℝ} (hv1 : |e * v 1| ≤ 1)
    (hv3 : |e * v 3| ≤ 1) :
    ‖(legPhase e σ v ![1, Complex.I, 1, Complex.I])⁻¹‖ ≤ Real.exp 2 := by
  have hsum : ∑ j, ![1, Complex.I, 1, Complex.I] j * (v j : ℂ) =
      ((v 0 + v 2 : ℝ) : ℂ) + ((v 1 + v 3 : ℝ) : ℂ) * Complex.I := by
    simp [Fin.sum_univ_four]
    ring
  have hre : (-(Complex.I * (σ : ℂ) * (e : ℂ) * -(((v 0 + v 2 : ℝ) : ℂ) +
      ((v 1 + v 3 : ℝ) : ℂ) * Complex.I))).re = -(σ * (e * v 1 + e * v 3)) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [legPhase, hsum, ← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, hre]
  have hb : |σ * (e * v 1 + e * v 3)| ≤ 2 := by
    rw [abs_mul]
    calc |σ| * |e * v 1 + e * v 3| ≤ 1 * (|e * v 1| + |e * v 3|) :=
          mul_le_mul hσ (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ ≤ 2 := by linarith
  linarith [(abs_le.1 hb).1]

/-- **The analytic step of RNM1 Proposition 5.2, for a complex differentiable function on `Ω`**
(`DifferentiableOn.norm_le_prod_mul_norm_of_forall_real` at `Ω`): let `F` be complex
differentiable on `Ω = {|Im z₁|, |Im z₂| < 2, |z₃|, |z₄| < 2}`, and let the product of `F`
with the leg phases of the legs `S` equal `F 0` on the real box `(-2, 2)⁴`. If every leg has
`|σ| ≤ 1` and reads the imaginary constants with `|e v₁|, |e v₃| ≤ 1`, then
`|F(1, i, 1, i)| ≤ e^{2 #S} |F 0|`. -/
theorem norm_le_exp_mul_norm_of_gauge_of_differentiableOn {κ : Type*} {S : Finset κ} {e : ℝ}
    (σ : κ → ℝ) (hσ : ∀ a ∈ S, |σ a| ≤ 1) (v : κ → Fin 4 → ℝ)
    (hv1 : ∀ a ∈ S, |e * v a 1| ≤ 1) (hv3 : ∀ a ∈ S, |e * v a 3| ≤ 1) {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (univ.pi kernelComparisonDomain))
    (hgauge : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) →
      F (fun j ↦ (x j : ℂ)) * ∏ a ∈ S, legPhase e (σ a) (v a) (fun j ↦ (x j : ℂ)) = F 0) :
    ‖F ![1, Complex.I, 1, Complex.I]‖ ≤ Real.exp (2 * S.card) * ‖F 0‖ := by
  have h := norm_le_prod_mul_norm_of_mul_prod_eq
    (mul_prod_legPhase_eq_of_gauge σ v hF hgauge one_I_mem_kernelComparisonDomain)
    (fun a _ ↦ Complex.exp_ne_zero _) (B := fun _ ↦ Real.exp 2)
    (fun a ha ↦ norm_inv_legPhase_le (hσ a ha) (hv1 a ha) (hv3 a ha))
  rwa [Finset.prod_const, ← Real.exp_nat_mul, mul_comm (S.card : ℝ)] at h

namespace Extraction

variable {M : ℕ}

/-! ### The local gauge automorphism and the covariance requirement -/

section Gauge

variable {C G T ι : Type*} [Finite G] [LinearOrder G]

/-- The phase `e^{i sgn(g) q Λ(site g)}` of the generator `g` under the real gauge `Λ`: `site g`
the photon site of its (first) point, `sgn g` its bar sign (`1` unbarred, `-1` barred). -/
def gaugePhase (q : ℝ) (sgn : G → ℤˣ) (site : G → T) (Λ : T → ℝ) (g : G) : ℂ :=
  Complex.exp (Complex.I * ((sgn g : ℤ) : ℂ) * q * Λ (site g))

/-- **The local gauge automorphism** `G_Λ` of [RN1, §2.2] on the generators: each generator is
multiplied by its phase `e^{i sgn(g) q Λ(site g)}`. -/
def gaugeSubst (q : ℝ) (sgn : G → ℤˣ) (site : G → T) (Λ : T → ℝ) : (G → ℂ) →ₗ[ℂ] G → ℂ :=
  monomialSubst (Equiv.refl G) (gaugePhase q sgn site Λ)

omit [Finite G] [LinearOrder G] in
/-- A real gauge has unimodular phases. -/
theorem norm_gaugePhase (q : ℝ) (sgn : G → ℤˣ) (site : G → T) (Λ : T → ℝ) (g : G) :
    ‖gaugePhase q sgn site Λ g‖ = 1 := by
  have h : Complex.I * ((sgn g : ℤ) : ℂ) * q * Λ (site g) =
      (((sgn g : ℤ) * q * Λ (site g) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [gaugePhase, h, Complex.norm_exp_ofReal_mul_I]

/-- **The gauge automorphism on kernels** ([RN1, eq:rg-kernel-gauge-phase]): `G_Λ` multiplies the
coefficient of the basis monomial `e_S` by the product of the phases of its legs. -/
theorem repr_map_gaugeSubst (q : ℝ) (sgn : G → ℤˣ) (site : G → T) (Λ : T → ℝ)
    (x : ExteriorAlgebra ℂ (G → ℂ)) (S : Finset G) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (map (gaugeSubst q sgn site Λ) x) S =
      (∏ g ∈ S, gaugePhase q sgn site Λ g) * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x S :=
  repr_map_monomialSubst_refl _ x S

variable [AddCommGroup T]

/-- **The local real gauge covariance** of an activity family ([RN1, §2.2], the local gauge
requirement): for real functions `λ, λ'` on the sites and two connection pairs `p, p₁` in `dom`
with `p₁ = (p.1 - ∇λ, p.2 - ∇λ')` on the bonds `near X` read by the requirement,
`G_{λ+λ'} E(X; p₁) = E(X; p)`. The gauges of the two connection slots are independent; `e` gives
the unit steps of the lattice, `site` and `sgn` the photon site and bar sign of each generator. -/
def IsGaugeCovariant (e : ι → T) (q : ℝ) (sgn : G → ℤˣ) (site : G → T)
    (near : Finset C → Set (LatticeLink T ι))
    (dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)))
    (E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)) :
    Prop :=
  ∀ (X : Finset C) (lam lam' : T → ℝ), ∀ p ∈ dom, ∀ p₁ ∈ dom,
    (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ)) →
    (∀ l ∈ near X, p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) →
    map (gaugeSubst q sgn site (lam + lam')) (E X p₁) = E X p

/-- **The gauge-covariant families**, a submodule: the requirement is linear in the family. -/
def gaugeCovariant (e : ι → T) (q : ℝ) (sgn : G → ℤˣ) (site : G → T)
    (near : Finset C → Set (LatticeLink T ι))
    (dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))) :
    Submodule ℂ
      (Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)) where
  carrier := {E | IsGaugeCovariant e q sgn site near dom E}
  add_mem' {E E'} hE hE' X lam lam' p hp p₁ hp₁ h₁ h₂ := by
    simp only [Pi.add_apply, map_add, hE X lam lam' p hp p₁ hp₁ h₁ h₂,
      hE' X lam lam' p hp p₁ hp₁ h₁ h₂]
  zero_mem' X lam lam' p _ p₁ _ _ _ := by simp
  smul_mem' c {E} hE X lam lam' p hp p₁ hp₁ h₁ h₂ := by
    simp only [Pi.smul_apply, map_smul, hE X lam lam' p hp p₁ hp₁ h₁ h₂]

variable {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
  {near : Finset C → Set (LatticeLink T ι)}
  {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
  {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}

omit [Finite G] [LinearOrder G] in
theorem mem_gaugeCovariant :
    E ∈ gaugeCovariant e q sgn site near dom ↔ IsGaugeCovariant e q sgn site near dom E :=
  Iff.rfl

omit [Finite G] [LinearOrder G] in
/-- **The requirement weakens as the region grows**: covariance for the gauges fixed on the bonds
`near X` gives covariance for those fixed on any larger set of bonds `near' X ⊇ near X` (the
premise asks agreement on more bonds). -/
theorem IsGaugeCovariant.mono {near' : Finset C → Set (LatticeLink T ι)}
    (hE : IsGaugeCovariant e q sgn site near dom E) (h : ∀ X, near X ⊆ near' X) :
    IsGaugeCovariant e q sgn site near' dom E :=
  fun X lam lam' p hp p₁ hp₁ h₁ h₂ ↦
    hE X lam lam' p hp p₁ hp₁ (fun l hl ↦ h₁ l (h X hl)) fun l hl ↦ h₂ l (h X hl)

/-- **The kernel form of the gauge covariance** ([RN1, eq:rg-kernel-gauge-phase] applied to the
requirement): the coefficient of `e_S` at `p₁`, times the phases of the legs of `S`, is the
coefficient at `p`. -/
theorem IsGaugeCovariant.prod_mul_repr_eq (hE : IsGaugeCovariant e q sgn site near dom E)
    {X : Finset C} {lam lam' : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) (S : Finset G) :
    (∏ g ∈ S, gaugePhase q sgn site (lam + lam') g) *
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) S =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S := by
  rw [← repr_map_gaugeSubst, hE X lam lam' p hp p₁ hp₁ h₁ h₂]

/-- **A real gauge preserves the moduli of the kernels.** -/
theorem IsGaugeCovariant.norm_repr_eq (hE : IsGaugeCovariant e q sgn site near dom E)
    {X : Finset C} {lam lam' : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) S‖ =
      ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S‖ := by
  rw [← hE.prod_mul_repr_eq hp hp₁ h₁ h₂ S, norm_mul, norm_prod,
    Finset.prod_eq_one fun g _ ↦ norm_gaugePhase q sgn site _ g, one_mul]

/-- **A real gauge fixes the vacuum kernel.** -/
theorem IsGaugeCovariant.repr_empty_eq (hE : IsGaugeCovariant e q sgn site near dom E)
    {X : Finset C} {lam lam' : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) ∅ := by
  rw [← hE.prod_mul_repr_eq hp hp₁ h₁ h₂ ∅, Finset.prod_empty, one_mul]

/-- **Gauge-covariant families are charge balanced** ([RN1, §2.2]: every monomial has as many
barred as unbarred legs): a constant real gauge leaves the connections unchanged, so for `q ≠ 0`
the coefficient of a monomial of nonzero total bar sign vanishes at every pair of the domain. -/
theorem IsGaugeCovariant.repr_eq_zero_of_sum_ne_zero
    (hE : IsGaugeCovariant e q sgn site near dom E) (hq : q ≠ 0) (X : Finset C)
    {p : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)} (hp : p ∈ dom) {S : Finset G}
    (hS : ∑ g ∈ S, (sgn g : ℤ) ≠ 0) : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S = 0 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine repr_eq_zero_of_forall_map_exp_eq (fun g ↦ (sgn g : ℤ)) (E X p) (fun θ ↦ ?_) S hS
  have h := hE X (fun _ ↦ θ / q) 0 p hp p hp (fun l _ ↦ by simp [gradient_apply])
    (fun l _ ↦ by simp)
  have hfun : (fun g ↦ Complex.exp (Complex.I * θ * ((sgn g : ℤ) : ℂ))) =
      gaugePhase q sgn site ((fun _ ↦ θ / q) + 0) := by
    funext g
    simp only [gaugePhase, Pi.add_apply, Pi.zero_apply, add_zero]
    congr 1
    push_cast
    field_simp
  rw [hfun]
  exact h

end Gauge

/-! ### The gauge requirement along the extraction and the adjustment -/

/-- A gauge substitution multiplies a generator by its phase. -/
theorem map_gaugeSubst_gen {G T : Type*} [Finite G] [LinearOrder G] (q : ℝ) (sgn : G → ℤˣ)
    (site : G → T) (Λ : T → ℝ) (g : G) :
    map (gaugeSubst q sgn site Λ) (gen g) = gaugePhase q sgn site Λ g • gen g := by
  rw [gen, map_apply_ι, ← Pi.basisFun_apply, gaugeSubst, monomialSubst_basisFun, map_smul]
  rfl

/-- **A diagonal bilinear is gauge invariant** ([RN1, §3.1], after
eq:rg-remainder-properties): when the unbarred and barred generators over a chamber site `x` are
unbarred and barred legs at the same photon site `pos x`, every real gauge fixes
`∫_X ψ̄ᵀ A ψ`, the two phases of each term cancelling. -/
theorem map_gaugeSubst_diagBilin {C G T V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] {q : ℝ} {sgn : G → ℤˣ} {site : G → T} {cube : V → C}
    {ψ ψb : V × s → G} (pos : V → T) (hψ : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψb : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1) (Λ : T → ℝ) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset C) :
    map (gaugeSubst q sgn site Λ) (diagBilin cube ψ ψb ν A X) = diagBilin cube ψ ψb ν A X := by
  have h1 (x : V) (β β' : s) : gaugePhase q sgn site Λ (ψb (x, β)) *
      gaugePhase q sgn site Λ (ψ (x, β')) = 1 := by
    rw [gaugePhase, gaugePhase, ← Complex.exp_add, (hψb _).1, (hψ _).1, (hψb _).2, (hψ _).2]
    simp
  unfold diagBilin
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun β _ ↦ sum_congr rfl fun β' _ ↦ ?_
  rw [map_mul, map_gaugeSubst_gen, map_gaugeSubst_gen, smul_mul_smul_comm, h1, one_smul]

section Preservation

variable {C G T ι V s : Type*} [Fintype G] [LinearOrder G] [AddCommGroup T] [DecidableEq C]
  [Fintype V] [Fintype s] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
  {near : Finset C → Set (LatticeLink T ι)}
  {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
  {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}

/-- **The normalized remainder keeps the gauge requirement** ([RN1, §3.1], after
eq:rg-remainder-properties): `R 𝓔` subtracts from `𝓔(X; ·)` a constant and a diagonal bilinear
which do not depend on the connection and are fixed by every local gauge
(`map_gaugeSubst_diagBilin`). -/
theorem IsGaugeCovariant.remainderFamily (hE : IsGaugeCovariant e q sgn site near dom E)
    {cube : V → C} {ψ ψb : V × s → G} (pos : V → T)
    (hψ : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψb : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (ζ₀ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)) :
    IsGaugeCovariant e q sgn site near dom (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) := by
  intro X lam lam' p hp p₁ hp₁ h₁ h₂
  have h := hE X lam lam' p hp p₁ hp₁ h₁ h₂
  unfold Extraction.remainderFamily remainder
  split_ifs
  · rw [map_sub, map_sub, h, map_smul, map_one, map_gaugeSubst_diagBilin pos hψ hψb]
  · exact h

/-- **The shortest-chain adjustment keeps the gauge requirement** ([RN1, §3.2], the activity
symmetries for the adjustment): if on every small polymer the chain image of each generator
changes under a real gauge like the generator itself,
`G_{λ+λ'} (img X p₁ g) = e^{i sgn(g) q (λ+λ')(site g)} img X p g` whenever `p₁` is the gauge
transform of `p` near `X` (the transports of a chain pick up the phases of its endpoints), then
the adjusted family `𝓔^{nat}` is gauge covariant with `𝓔` (`map_adjust_monomialSubst`). -/
theorem IsGaugeCovariant.adjustFamily (hE : IsGaugeCovariant e q sgn site near dom E)
    (P : Finset G → Prop) [DecidablePred P] {𝒮 : Finset (Finset C)}
    {img : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ lam lam' : T → ℝ, ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l - (gradient e lam' l : ℂ)) → ∀ g,
      gaugeSubst q sgn site (lam + lam') (img X p₁ g) =
        gaugePhase q sgn site (lam + lam') g • img X p g) :
    IsGaugeCovariant e q sgn site near dom (adjustFamily P 𝒮 img E) := by
  intro X lam lam' p hp p₁ hp₁ h₁ h₂
  have h := hE X lam lam' p hp p₁ hp₁ h₁ h₂
  unfold Extraction.adjustFamily
  split_ifs with hX
  · have hc : ∀ g, monomialSubst (Equiv.refl G) (gaugePhase q sgn site (lam + lam'))
        (img X p₁ g) = (Pi.basisFun ℂ G).constr ℂ (img X p)
          (monomialSubst (Equiv.refl G) (gaugePhase q sgn site (lam + lam')) (Pi.single g 1)) := by
      intro g
      have hg := himg X hX lam lam' p hp p₁ hp₁ h₁ h₂ g
      rw [gaugeSubst] at hg
      rw [hg, ← Pi.basisFun_apply, monomialSubst_basisFun, map_smul, Module.Basis.constr_basis]
      rfl
    rw [gaugeSubst, map_adjust_monomialSubst (Equiv.refl G) _ hc P P (fun S ↦ by simp),
      ← gaugeSubst, h]
  · exact h

end Preservation

/-! ### Locality of the kernels -/

/-- **Locality on kernels**: the coefficient of a monomial with a leg not admissible for `X`
vanishes. -/
theorem IsLocal.repr_eq_zero {C G D : Type*} [Finite G] [LinearOrder G]
    {legs : Finset C → Set G} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hloc : IsLocal legs E) (X : Finset C) (ζ : D) {S : Finset G}
    (hS : ¬ (S : Set G) ⊆ legs X) : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S = 0 := by
  have hset : (fun i ↦ ι ℂ (Pi.basisFun ℂ G i)) '' legs X = gen '' legs X := by
    simp only [Pi.basisFun_apply]
  have hx := hloc X ζ
  rw [← hset, mem_adjoin_iff_forall_repr] at hx
  by_contra h
  exact hS (hx S h)

/-! ### The kernel comparison on the torus -/

section Comparison

variable {C G ι : Type*} [Finite G] [LinearOrder G] [Fintype ι] [LinearOrder ι] {m : ℕ}
  [NeZero m]

/-- **The constant-shift lines** of [RN1, proof of prop:rg-small-polymer-kernel-comparison]:
`A(z) = 𝒜^b + z₁ K₁ᴿ + z₂ K₁ᴵ`, `C(z) = 𝒞^b + z₃ K₂ᴿ + z₄ K₂ᴵ`, with the real constant fields
`K = (K₁ᴿ, K₁ᴵ, K₂ᴿ, K₂ᴵ)` read on a link through its direction. -/
def shiftLine (Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ) (K : Fin 4 → ι → ℝ) (z : Fin 4 → ℂ) :
    (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ) :=
  (fun l ↦ Ab l + z 0 * K 0 l.dir + z 1 * K 1 l.dir,
    fun l ↦ Cb l + z 2 * K 2 l.dir + z 3 * K 3 l.dir)

/-- **The constants read by a leg** at the photon site `y`: `K_j · (y - c_*)`, in the offsets
`torusOffset c_* y` of `y` around the centre `c_*`. -/
def legReading (K : Fin 4 → ι → ℝ) (c y : ι → ZMod m) : Fin 4 → ℝ :=
  fun j ↦ ∑ σ, K j σ * (torusOffset c y σ : ℝ)

omit [Fintype ι] [LinearOrder ι] [NeZero m] in
theorem shiftLine_zero (Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ) (K : Fin 4 → ι → ℝ) :
    shiftLine Ab Cb K 0 = (Ab, Cb) := by
  ext l <;> simp [shiftLine]

omit [Fintype ι] [LinearOrder ι] [NeZero m] in
theorem shiftLine_one_I (Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ) (K : Fin 4 → ι → ℝ) :
    shiftLine Ab Cb K ![1, Complex.I, 1, Complex.I] =
      (fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir),
        fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) := by
  ext l <;> simp [shiftLine] <;> ring

omit [Fintype ι] in
theorem differentiable_shiftLine [Finite ι] (Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ)
    (K : Fin 4 → ι → ℝ) : Differentiable ℂ (shiftLine Ab Cb K) := by
  have := Fintype.ofFinite ι
  unfold shiftLine
  fun_prop

omit [LinearOrder ι] [NeZero m] in
/-- The two real linear gauges `-(x₁ K₁ᴿ + x₂ K₁ᴵ)·(· - c_*)` and `-(x₃ K₂ᴿ + x₄ K₂ᴵ)·(· - c_*)`
sum to `Λ_x = -∑ⱼ xⱼ K_j · (· - c_*)`. -/
theorem linearPotential_add_linearPotential (K : Fin 4 → ι → ℝ) (x : Fin 4 → ℝ)
    (c y : ι → ZMod m) :
    linearPotential (fun σ ↦ -(x 0 * K 0 σ + x 1 * K 1 σ)) c y +
        linearPotential (fun σ ↦ -(x 2 * K 2 σ + x 3 * K 3 σ)) c y =
      -∑ j, x j * legReading K c y j := by
  simp only [linearPotential, legReading, Fin.sum_univ_four, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- **The linear gauge has the constant gradient on a bond of the box**: if the site of `l` is
within sup offset `r` of `c_*` and `2 (r + 1) ≤ m`, the bond does not cross the seam and
`∇(f·(· - c_*))(l) = f(dir l)`. -/
theorem gradient_linearPotential_of_abs_torusOffset_le (f : ι → ℝ) {c : ι → ZMod m} {r : ℕ}
    (hr : 2 * (r + 1) ≤ m) {l : LatticeLink (ι → ZMod m) ι}
    (hl : ∀ σ, |torusOffset c l.site σ| ≤ r) :
    gradient (Pi.single · 1) (linearPotential f c) l = f l.dir := by
  have h := abs_le.1 (hl l.dir)
  unfold torusOffset at h
  exact gradient_linearPotential f c l.site l.dir (by omega)

variable {q : ℝ} {sgn : G → ℤˣ} {site : G → ι → ZMod m}
  {near : Finset C → Set (LatticeLink (ι → ZMod m) ι)}
  {U dom : Set ((LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ))}
  {E : Finset C → (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ) →
    ExteriorAlgebra ℂ (G → ℂ)}
  {X : Finset C} {c : ι → ZMod m} {r : ℕ} {Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ}
  {K : Fin 4 → ι → ℝ}

/-- **The real gauge identity on the box** ([RN1, proof of
prop:rg-small-polymer-kernel-comparison]): for real `x ∈ (-2, 2)⁴`, the linear gauges
`-(x₁ K₁ᴿ + x₂ K₁ᴵ)·(· - c_*)` and `-(x₃ K₂ᴿ + x₄ K₂ᴵ)·(· - c_*)` carry the base pair `A(0), C(0)`
to `A(x), C(x)` on the bonds read near `X`, so the kernel at `x` times the leg phases is the kernel
at `0`. -/
theorem IsGaugeCovariant.repr_shiftLine_ofReal_mul_prod_legPhase
    (hG : IsGaugeCovariant (Pi.single · 1) q sgn site near dom E) (hr : 2 * (r + 1) ≤ m)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    (S : Finset G) (x : Fin 4 → ℝ) (hx : ∀ j, |x j| < 2) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (shiftLine Ab Cb K fun j ↦ (x j : ℂ))) S *
        ∏ g ∈ S, legPhase q ((sgn g : ℤ) : ℝ) (legReading K c (site g)) (fun j ↦ (x j : ℂ)) =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (shiftLine Ab Cb K 0)) S := by
  have h0 : shiftLine Ab Cb K 0 ∈ dom := by
    have := hdom 0 fun j ↦ by simp
    simp only [Pi.zero_apply, Complex.ofReal_zero] at this
    exact this
  have key := hG.prod_mul_repr_eq (X := X)
    (lam := linearPotential (fun σ ↦ -(x 0 * K 0 σ + x 1 * K 1 σ)) c)
    (lam' := linearPotential (fun σ ↦ -(x 2 * K 2 σ + x 3 * K 3 σ)) c) h0 (hdom x hx)
    (fun l hl ↦ ?_) (fun l hl ↦ ?_) S
  · rw [mul_comm, ← key]
    congr 1
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [gaugePhase, legPhase, Pi.add_apply, linearPotential_add_linearPotential]
    congr 1
    push_cast
    ring
  · rw [gradient_linearPotential_of_abs_torusOffset_le _ hr (hnear l hl)]
    simp only [shiftLine, Pi.zero_apply]
    push_cast
    ring
  · rw [gradient_linearPotential_of_abs_torusOffset_le _ hr (hnear l hl)]
    simp only [shiftLine, Pi.zero_apply]
    push_cast
    ring

/-- **The continued gauge identity** ([RN1, proof of prop:rg-small-polymer-kernel-comparison]):
for an analytic gauge-covariant family whose lines `A(z), C(z)` lie in the analyticity domain on
`Ω` and in the gauge domain at the real points of `(-2, 2)⁴`, the kernel
`H(z) = E_S(X; A(z), C(z)) ∏_{g ∈ S} e^{i sgn(g) q Λ_z(site g)}` equals `H(0)` on `Ω`. -/
theorem IsGaugeCovariant.repr_shiftLine_mul_prod_legPhase (hE : IsAnalyticOn U E)
    (hG : IsGaugeCovariant (Pi.single · 1) q sgn site near dom E) (hr : 2 * (r + 1) ≤ m)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    (S : Finset G) {z : Fin 4 → ℂ} (hz : z ∈ univ.pi kernelComparisonDomain) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (shiftLine Ab Cb K z)) S *
        ∏ g ∈ S, legPhase q ((sgn g : ℤ) : ℝ) (legReading K c (site g)) z =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S := by
  have hF : DifferentiableOn ℂ
      (fun z ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (shiftLine Ab Cb K z)) S)
      (univ.pi kernelComparisonDomain) :=
    (hE X S).comp (differentiable_shiftLine Ab Cb K).differentiableOn hU
  have h := mul_prod_legPhase_eq_of_gauge (S := S) (fun g ↦ ((sgn g : ℤ) : ℝ))
    (fun g ↦ legReading K c (site g)) hF
    (hG.repr_shiftLine_ofReal_mul_prod_legPhase hr hnear hdom S) hz
  rw [h, shiftLine_zero]

/-- **RNM1 Proposition 5.2 for the constant fields**: for an analytic, local, gauge-covariant
family, with the bonds read near `X` in a box `|· - c_*| ≤ r` not reaching the seam
(`2 (r + 1) ≤ m`), the lines in the analyticity domain on `Ω` and their real points in the gauge
domain, and the legs admissible for `X` reading the imaginary constants with
`|q K₁ᴵ · (c(a) - c_*)|, |q K₂ᴵ · (c(a) - c_*)| ≤ 1`:
`|E_S(X; 𝒜^b + 𝒦₁, 𝒞^b + 𝒦₂)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`, `𝒦_j = K_jᴿ + i K_jᴵ`. -/
theorem IsGaugeCovariant.norm_repr_add_le {legs : Finset C → Set G} (hE : IsAnalyticOn U E)
    (hloc : IsLocal legs E) (hG : IsGaugeCovariant (Pi.single · 1) q sgn site near dom E)
    (hr : 2 * (r + 1) ≤ m) (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (fun l ↦ Ab l + (K 0 l.dir +
        Complex.I * K 1 l.dir), fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir))) S‖ ≤
      Real.exp (2 * S.card) * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S‖ := by
  by_cases hS : (S : Set G) ⊆ legs X
  · have hF : DifferentiableOn ℂ
        (fun z ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (shiftLine Ab Cb K z)) S)
        (univ.pi kernelComparisonDomain) :=
      (hE X S).comp (differentiable_shiftLine Ab Cb K).differentiableOn hU
    have h := norm_le_exp_mul_norm_of_gauge_of_differentiableOn (S := S)
      (fun g ↦ ((sgn g : ℤ) : ℝ)) (fun g _ ↦ by rcases Int.units_eq_one_or (sgn g) with h | h <;>
        simp [h]) (fun g ↦ legReading K c (site g)) (fun g hg ↦ hleg₁ g (hS hg))
      (fun g hg ↦ hleg₃ g (hS hg)) hF
      (hG.repr_shiftLine_ofReal_mul_prod_legPhase hr hnear hdom S)
    rwa [shiftLine_one_I, shiftLine_zero] at h
  · rw [hloc.repr_eq_zero X _ hS, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- **RNM1 Proposition 5.2** ([RN1, prop:rg-small-polymer-kernel-comparison]): if moreover the
real gauges `λ, λ'` carry `(𝒜_L, 𝒞_L)` to `(𝒜^b + 𝒦₁, 𝒞^b + 𝒦₂)` on the bonds read near `X`,
both pairs in the gauge domain, then `|E_S(X; 𝒜_L, 𝒞_L)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`. -/
theorem IsGaugeCovariant.norm_repr_le_of_gauge {legs : Finset C → Set G} (hE : IsAnalyticOn U E)
    (hloc : IsLocal legs E) (hG : IsGaugeCovariant (Pi.single · 1) q sgn site near dom E)
    (hr : 2 * (r + 1) ≤ m) (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1)
    {AL CL : LatticeLink (ι → ZMod m) ι → ℂ} {lam lam' : (ι → ZMod m) → ℝ} (hL : (AL, CL) ∈ dom)
    (hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈ dom)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) =
      CL l - (gradient (Pi.single · 1) lam' l : ℂ)) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) S‖ ≤
      Real.exp (2 * S.card) * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S‖ := by
  rw [← hG.norm_repr_eq hL hK h₁ h₂ S]
  exact hG.norm_repr_add_le hE hloc hr hnear hU hdom hleg₁ hleg₃ S

/-- **The vacuum kernels are equal** ([RN1, prop:rg-small-polymer-kernel-comparison], last
sentence): under the hypotheses of `IsGaugeCovariant.norm_repr_le_of_gauge` without the leg
bounds, `E_∅(X; 𝒜_L, 𝒞_L) = E_∅(X; 𝒜^b, 𝒞^b)`. -/
theorem IsGaugeCovariant.repr_empty_eq_of_gauge (hE : IsAnalyticOn U E)
    (hG : IsGaugeCovariant (Pi.single · 1) q sgn site near dom E)
    (hr : 2 * (r + 1) ≤ m) (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    {AL CL : LatticeLink (ι → ZMod m) ι → ℂ} {lam lam' : (ι → ZMod m) → ℝ} (hL : (AL, CL) ∈ dom)
    (hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈ dom)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) =
      CL l - (gradient (Pi.single · 1) lam' l : ℂ)) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) ∅ := by
  have h := hG.repr_shiftLine_mul_prod_legPhase hE hr hnear hU hdom ∅
    one_I_mem_kernelComparisonDomain
  rw [Finset.prod_empty, mul_one, shiftLine_one_I] at h
  rw [← h, hG.repr_empty_eq hL hK h₁ h₂]

omit [LinearOrder ι] [NeZero m] in
/-- **The leg bounds from the geometry**: a leg site within `ℓ¹` offset `R` of `c_*` reads a
constant `K_j` bounded by `B` with `|q K_j · (y - c_*)| ≤ 1` when `|q| B R ≤ 1`. -/
theorem abs_mul_legReading_le {B R : ℝ} {j : Fin 4} (hK : ∀ σ, |K j σ| ≤ B)
    (hqBR : |q| * B * R ≤ 1) {y : ι → ZMod m} (hy : ∑ σ, |(torusOffset c y σ : ℝ)| ≤ R) :
    |q * legReading K c y j| ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨σ₀⟩⟩
  · simp [legReading]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hK σ₀)
  have hsum : |legReading K c y j| ≤ B * R :=
    calc |legReading K c y j| ≤ ∑ σ, |K j σ * (torusOffset c y σ : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, B * |(torusOffset c y σ : ℝ)| := Finset.sum_le_sum fun σ _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hK σ) (abs_nonneg _)
      _ = B * ∑ σ, |(torusOffset c y σ : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ B * R := mul_le_mul_of_nonneg_left hy hB
  rw [abs_mul]
  calc |q| * |legReading K c y j| ≤ |q| * (B * R) := mul_le_mul_of_nonneg_left hsum (abs_nonneg q)
    _ = |q| * B * R := by ring
    _ ≤ 1 := hqBR

end Comparison

/-! ### The constant-shift lines in the connection domain -/

section ConnectionDomain

variable {C G ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **`𝔛_k` under constant additions**: adding `k ∘ dir` with `n ‖k‖ ≤ t₁ - s₁` to a field with
supremum bound `s₁` gives supremum bound `t₁` and keeps the differences. -/
theorem IsDifferenceBounded.add_const {m n : ℕ} {s₁ t₁ t₂ : ℝ}
    {C : LatticeLink (ι → ZMod m) ι → ℂ} (h : IsDifferenceBounded n s₁ t₂ C) (k : ι → ℂ)
    (hk : ∀ μ, (n : ℝ) * ‖k μ‖ ≤ t₁ - s₁) : IsDifferenceBounded n t₁ t₂ fun l ↦ C l + k l.dir := by
  refine ⟨fun y μ ↦ ?_, fun y α μ ↦ ?_⟩
  · dsimp only
    calc (n : ℝ) * ‖C ⟨y, μ⟩ + k μ‖ ≤ n * ‖C ⟨y, μ⟩‖ + n * ‖k μ‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
      _ ≤ s₁ + (t₁ - s₁) := add_le_add (h.1 y μ) (hk μ)
      _ = t₁ := by ring
  · dsimp only
    rw [add_sub_add_right_eq_sub]
    exact h.2 y α μ

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- **The constant-shift lines have the domain bounds on `Ω`** ([RN1, proof of
prop:rg-small-polymer-kernel-comparison], closed bounds): if `𝒜^b` has the `R̃_k` bounds with
supremum bound `s₁`, `𝒞^b` the `𝔛_k` bounds with supremum bound `s₂`, and the constants have
`2 n (|K₁ᴿ| + |K₁ᴵ|) ≤ θ₁ - s₁`, `2 n (|K₂ᴿ| + |K₂ᴵ|) ≤ t₁ - s₂`, then `(A(z), C(z))` has the
`R̃_k × 𝔛_k` bounds for `z ∈ Ω`: the real part of the constant in `A(z)` is absorbed by the
real-constant invariance of `R̃_k` (`IsLocallyGaugeRegular.add_real_const`), its imaginary part
(`|Im z₁|, |Im z₂| < 2`) and the constant in `C(z)` (`|z₃|, |z₄| < 2`) change only the supremum
bounds. -/
theorem shiftLine_bounds (hn : Odd n) {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ : ℝ}
    (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ θ₂ θ₃ Ab) (hC : IsDifferenceBounded n s₂ t₂ Cb)
    {K : Fin 4 → ι → ℝ} (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) ≤ θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) ≤ t₁ - s₂) {z : Fin 4 → ℂ}
    (hz : z ∈ univ.pi kernelComparisonDomain) :
    IsLocallyGaugeRegular n N M R θ θ₁ θ₂ θ₃ (shiftLine Ab Cb K z).1 ∧
      IsDifferenceBounded n t₁ t₂ (shiftLine Ab Cb K z).2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨σ₀⟩⟩
  · exact ⟨isLocallyGaugeRegular_of_isEmpty, fun _ μ ↦ isEmptyElim μ, fun _ α ↦ isEmptyElim α⟩
  have hz0 : |(z 0).im| < 2 := by simpa [kernelComparisonDomain] using hz 0 (mem_univ _)
  have hz1 : |(z 1).im| < 2 := by simpa [kernelComparisonDomain] using hz 1 (mem_univ _)
  have hz2 : ‖z 2‖ < 2 := by simpa [kernelComparisonDomain] using hz 2 (mem_univ _)
  have hz3 : ‖z 3‖ < 2 := by simpa [kernelComparisonDomain] using hz 3 (mem_univ _)
  have hs₁ : 0 ≤ θ₁ - s₁ := le_trans (by positivity) (hK₁ σ₀)
  set f : ι → ℝ := fun μ ↦ (z 0).re * K 0 μ + (z 1).re * K 1 μ
  set k : ι → ℂ := fun μ ↦ Complex.I * (((z 0).im * K 0 μ + (z 1).im * K 1 μ : ℝ) : ℂ)
  have hk : ∀ μ, (n : ℝ) * ‖k μ‖ ≤ θ₁ - s₁ := fun μ ↦ by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) (hK₁ μ)
    simp only [k, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |(z 0).im * K 0 μ + (z 1).im * K 1 μ|
        ≤ |(z 0).im| * |K 0 μ| + |(z 1).im| * |K 1 μ| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 2 * |K 0 μ| + 2 * |K 1 μ| :=
          add_le_add (mul_le_mul_of_nonneg_right hz0.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hz1.le (abs_nonneg _))
      _ = 2 * (|K 0 μ| + |K 1 μ|) := by ring
  have hA' := (hA.add_real_const hn hR f).add_isLocallyRegular
    (isLocallyRegular_const (S := Set.univ) (θ := θ) k hk) hs₁ le_rfl le_rfl
  rw [add_sub_cancel, add_zero, add_zero] at hA'
  have e₁ : (shiftLine Ab Cb K z).1 = (fun l ↦ Ab l + (f l.dir : ℂ)) + fun l ↦ k l.dir := by
    funext l
    simp only [shiftLine, Pi.add_apply, f, k]
    push_cast
    conv_lhs => rw [← Complex.re_add_im (z 0), ← Complex.re_add_im (z 1)]
    ring
  have e₂ : (shiftLine Ab Cb K z).2 =
      fun l ↦ Cb l + (z 2 * K 2 l.dir + z 3 * K 3 l.dir) := by
    funext l
    simp only [shiftLine]
    ring
  refine ⟨e₁ ▸ hA', e₂ ▸ hC.add_const (t₁ := t₁) (fun μ ↦ z 2 * K 2 μ + z 3 * K 3 μ)
    fun μ ↦ ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) (hK₂ μ)
  calc ‖z 2 * (K 2 μ : ℂ) + z 3 * K 3 μ‖ ≤ ‖z 2‖ * |K 2 μ| + ‖z 3‖ * |K 3 μ| := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
    _ ≤ 2 * |K 2 μ| + 2 * |K 3 μ| :=
        add_le_add (mul_le_mul_of_nonneg_right hz2.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hz3.le (abs_nonneg _))
    _ = 2 * (|K 2 μ| + |K 3 μ|) := by ring

/-- **The constant-shift lines lie in the connection domain on `Ω`** ([RN1, proof of
prop:rg-small-polymer-kernel-comparison]): if `𝒜^b` has the `R̃_k` bounds `s₁, a₂, a₃` and `𝒞^b`
the `𝔛_k` bounds `s₂, c₂` with `a₂ < θ₂`, `a₃ < θ₃`, `c₂ < t₂`, and the constants leave strict
room, `2 n (|K₁ᴿ| + |K₁ᴵ|) < θ₁ - s₁`, `2 n (|K₂ᴿ| + |K₂ᴵ|) < t₁ - s₂`, then
`(A(z), C(z)) ∈ R̃_k × 𝔛_k` (the open domains) for `z ∈ Ω` (`shiftLine_bounds` at the largest
room, `ι` being finite). -/
theorem shiftLine_mem_connectionDomain (hn : Odd n) {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ a₂ a₃ c₂ : ℝ}
    (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ a₂ a₃ Ab) (hC : IsDifferenceBounded n s₂ c₂ Cb)
    (ha₂ : a₂ < θ₂) (ha₃ : a₃ < θ₃) (hc₂ : c₂ < t₂)
    {K : Fin 4 → ι → ℝ} (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) < θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) < t₁ - s₂) {z : Fin 4 → ℂ}
    (hz : z ∈ univ.pi kernelComparisonDomain) :
    shiftLine Ab Cb K z ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact mem_connectionDomain_of_lt isLocallyGaugeRegular_of_isEmpty
      ⟨fun _ μ ↦ isEmptyElim μ, fun _ α ↦ isEmptyElim α⟩ (sub_one_lt θ₁) (sub_one_lt θ₂)
      (sub_one_lt θ₃) (sub_one_lt t₁) (sub_one_lt t₂)
  obtain ⟨μ₁, hμ₁⟩ := Finite.exists_max fun μ ↦ (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|))
  obtain ⟨μ₂, hμ₂⟩ := Finite.exists_max fun μ ↦ (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|))
  set r₁ := (n : ℝ) * (2 * (|K 0 μ₁| + |K 1 μ₁|))
  set r₂ := (n : ℝ) * (2 * (|K 2 μ₂| + |K 3 μ₂|))
  obtain ⟨h₁, h₂⟩ := shiftLine_bounds (θ₁ := s₁ + r₁) (t₁ := s₂ + r₂) hn hR hA hC
    (fun μ ↦ by rw [add_sub_cancel_left]; exact hμ₁ μ)
    (fun μ ↦ by rw [add_sub_cancel_left]; exact hμ₂ μ) hz
  exact mem_connectionDomain_of_lt h₁ h₂ (by linarith [hK₁ μ₁]) ha₂ ha₃ (by linarith [hK₂ μ₂]) hc₂

variable [Fintype G] [LinearOrder G]

/-- **RNM1 Proposition 5.2 on the connection domain** ([RN1,
prop:rg-small-polymer-kernel-comparison]): let `E` lie in the activity space over the connection
domain `R̃_k × 𝔛_k`, analytic on a set `U` containing it, and be gauge covariant on it. Let the
global representatives have the `R̃_k`, `𝔛_k` bounds `s₁, a₂, a₃` and `s₂, c₂` with `a₂ < θ₂`,
`a₃ < θ₃`, `c₂ < t₂` and supremum bounds leaving strict room for the constants (`hK₁`, `hK₂`),
let the bonds read near `X` lie in a box about `c_*` not reaching the seam, let the legs
admissible for `X` read the imaginary constants with
`|q K_jᴵ · (c(a) - c_*)| ≤ 1`, and let the real gauges `λ, λ'` carry `(𝒜_L, 𝒞_L) ∈ R̃_k × 𝔛_k` to
`(𝒜^b + 𝒦₁, 𝒞^b + 𝒦₂)` near `X`. Then `|E_S(X; 𝒜_L, 𝒞_L)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`. -/
theorem norm_repr_le_of_mem_activitySpace (hn : Odd n)
    {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ a₂ a₃ c₂ κ : ℝ}
    (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {w : G → NNReal} {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {q : ℝ} {sgn : G → ℤˣ} {site : G → ι → ZMod (n * N)}
    {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {E : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (hE : E ∈ activitySpace w κ d U (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) legs rd)
    (hDU : connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ ⊆ U)
    (hG : E ∈ gaugeCovariant (Pi.single · 1) q sgn site near
      (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂))
    {X : Finset C} {c : ι → ZMod (n * N)} {r : ℕ} (hr : 2 * (r + 1) ≤ n * N)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ a₂ a₃ Ab) (hC : IsDifferenceBounded n s₂ c₂ Cb)
    (ha₂ : a₂ < θ₂) (ha₃ : a₃ < θ₃) (hc₂ : c₂ < t₂)
    {K : Fin 4 → ι → ℝ} (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) < θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) < t₁ - s₂)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1)
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {lam lam' : (ι → ZMod (n * N)) → ℝ}
    (hL : (AL, CL) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) =
      CL l - (gradient (Pi.single · 1) lam' l : ℂ)) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) S‖ ≤
      Real.exp (2 * S.card) * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S‖ := by
  have hline : ∀ z ∈ univ.pi kernelComparisonDomain,
      shiftLine Ab Cb K z ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := fun z hz ↦
    shiftLine_mem_connectionDomain hn hR hA hC ha₂ ha₃ hc₂ hK₁ hK₂ hz
  have hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈
        connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
    rw [← shiftLine_one_I]
    exact hline _ one_I_mem_kernelComparisonDomain
  exact IsGaugeCovariant.norm_repr_le_of_gauge (mem_activitySpace.1 hE).1.1
    (mem_activitySpace.1 hE).1.2 hG hr hnear (fun z hz ↦ hDU (hline z hz))
    (fun x hx ↦ hline _ fun j _ ↦ ofReal_mem_kernelComparisonDomain j (x j) (hx j)) hleg₁ hleg₃
    hL hK h₁ h₂ S

end ConnectionDomain

end Extraction

end AbelianGauge
