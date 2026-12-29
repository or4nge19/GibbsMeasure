/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityGauge

/-!
# The gauge requirement with the second gauge zero

The local gauge requirement of the activity spaces ([RN1, §2.2], QED3.tex 31a47c5 l.8656–8664)
moves both connections, `G_{λ+λ'} 𝓔(X; 𝒜 - ∇λ, 𝒞 - ∇λ') = 𝓔(X; 𝒜, 𝒞)`. The one-connection spaces
`K_k^ℂ, K_k` have "the same definitions on `R̃_k`" with "the second connection and its gauge
function set to zero" (l.8673–8678). On pairs, the requirement at `λ' = 0` is
`IsGaugeCovariantFst`; the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` of a one-connection family has
it (OWED: the lift lemma; compiled as
`IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst`, ChamberContractionFst, with the
witness `exists_chamberContraction_extendFamily_fst_premises`, not yet reviewed), while it in
general fails the full requirement (the gauge `λ'` of the second slot acts on its legs).

The proof of prop:rg-activity-contraction (l.10040–10140) uses the gauge requirement only at
`λ' = 0` when the scaled second connection is zero: the balance at a point (a constant gauge), the
normalized remainder and the adjustment, and the kernel comparison of
prop:rg-small-polymer-kernel-comparison, whose second gauge is the linear potential of the constant
`𝒦₂` of the representative `𝒞^b`, both zero at `𝒞_L = 0`
(`exists_smallPolymerRepresentative_premises`). This file gives those steps under
`IsGaugeCovariantFst`:

* `IsGaugeCovariantFst` (data-free predicate) and `IsGaugeCovariant.isGaugeCovariantFst`;
* `IsGaugeCovariantFst.repr_eq_zero_of_sum_ne_zero`: the balance;
* `IsGaugeCovariantFst.remainderFamily`, `IsGaugeCovariantFst.adjustFamily`: preservation;
* `IsGaugeCovariantFst.norm_repr_le_of_gauge`, `IsGaugeCovariantFst.repr_empty_eq_of_gauge`: the
  kernel comparison ([RN1, prop:rg-small-polymer-kernel-comparison]) for `K₂ᴿ = K₂ᴵ = 0` and a
  second connection fixed by the gauge.

## References

* RN1 (*The renormalization step*), now §RG of `QED3.tex` (31a47c5), §2.2 and
  prop:rg-small-polymer-kernel-comparison, prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Set Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

section Gauge

variable {C G T ι : Type*} [Finite G] [LinearOrder G] [AddCommGroup T]

/-- **The local real gauge requirement at zero second gauge** ([RN1, §2.2], QED3.tex 31a47c5
l.8656–8664 at `λ' = 0`, the reading of l.8673–8678 on pairs): for a real function `λ` on the sites
and two connection pairs `p, p₁` of `dom` with `p₁.1 = p.1 - ∇λ` and `p₁.2 = p.2` on the bonds
`near X`, `G_λ E(X; p₁) = E(X; p)`. The full requirement `IsGaugeCovariant` implies it
(`IsGaugeCovariant.isGaugeCovariantFst`).

Label RV118-c. "AUXILIARY PREDICATE ON PAIR FAMILIES, NOT A SPACE OF THE PRINT. QED3.tex 31a47c5
l.8656–8664 at λ′ = 0: for real λ and two pairs of the domain with 𝒜¹ = 𝒜 − dλ and 𝒞¹ = 𝒞 on the
bonds near X, G_λ𝓔(X; 𝒜¹, 𝒞¹) = 𝓔(X; 𝒜, 𝒞). The print defines no pair space by this clause; its
one-connection spaces K_k^ℂ, K_k (l.8673–8678) are families of one connection
(IsGaugeCovariantSingle). Implied by the pair clause (compiled). Role: the hypothesis of the
one-connection twin of prop:rg-activity-contraction (READING / OPEN, ruling 36 item 3). That the
first-connection lift of a member of K_k satisfies it is OWED."

Status after the label (not reviewed): the lift lemma compiles as
`IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst` (ChamberContractionFst), with a
nonzero member of `K_k` in `exists_chamberContraction_extendFamily_fst_premises`. -/
def IsGaugeCovariantFst (e : ι → T) (q : ℝ) (sgn : G → ℤˣ) (site : G → T)
    (near : Finset C → Set (LatticeLink T ι))
    (dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)))
    (E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)) :
    Prop :=
  ∀ (X : Finset C) (lam : T → ℝ), ∀ p ∈ dom, ∀ p₁ ∈ dom,
    (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ)) → (∀ l ∈ near X, p₁.2 l = p.2 l) →
    map (gaugeSubst q sgn site lam) (E X p₁) = E X p

variable {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
  {near : Finset C → Set (LatticeLink T ι)}
  {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
  {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}

omit [Finite G] [LinearOrder G] in
/-- **The full requirement gives the one at zero second gauge** (`λ' = 0`, `∇0 = 0`). -/
theorem IsGaugeCovariant.isGaugeCovariantFst (hE : IsGaugeCovariant e q sgn site near dom E) :
    IsGaugeCovariantFst e q sgn site near dom E := by
  intro X lam p hp p₁ hp₁ h₁ h₂
  have h := hE X lam 0 p hp p₁ hp₁ h₁ fun l hl ↦ by
    rw [h₂ l hl]
    simp
  rwa [add_zero] at h

/-- **The kernel form** (`repr_map_gaugeSubst`): the coefficient of `e_S` at `p₁`, times the phases
of the legs of `S`, is the coefficient at `p`. -/
theorem IsGaugeCovariantFst.prod_mul_repr_eq (hE : IsGaugeCovariantFst e q sgn site near dom E)
    {X : Finset C} {lam : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l) (S : Finset G) :
    (∏ g ∈ S, gaugePhase q sgn site lam g) * (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) S =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S := by
  rw [← repr_map_gaugeSubst, hE X lam p hp p₁ hp₁ h₁ h₂]

/-- **A real gauge preserves the moduli of the kernels.** -/
theorem IsGaugeCovariantFst.norm_repr_eq (hE : IsGaugeCovariantFst e q sgn site near dom E)
    {X : Finset C} {lam : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) S‖ =
      ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S‖ := by
  rw [← hE.prod_mul_repr_eq hp hp₁ h₁ h₂ S, norm_mul, norm_prod,
    Finset.prod_eq_one fun g _ ↦ norm_gaugePhase q sgn site _ g, one_mul]

/-- **A real gauge fixes the vacuum kernel.** -/
theorem IsGaugeCovariantFst.repr_empty_eq (hE : IsGaugeCovariantFst e q sgn site near dom E)
    {X : Finset C} {lam : T → ℝ} {p p₁ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hp : p ∈ dom) (hp₁ : p₁ ∈ dom) (h₁ : ∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ))
    (h₂ : ∀ l ∈ near X, p₁.2 l = p.2 l) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p₁) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) ∅ := by
  rw [← hE.prod_mul_repr_eq hp hp₁ h₁ h₂ ∅, Finset.prod_empty, one_mul]

/-- **Balance** ([RN1, §2.2]; the constant real gauges): for `q ≠ 0` the coefficient of a monomial
of nonzero total bar sign vanishes at every pair of the domain. -/
theorem IsGaugeCovariantFst.repr_eq_zero_of_sum_ne_zero
    (hE : IsGaugeCovariantFst e q sgn site near dom E) (hq : q ≠ 0) (X : Finset C)
    {p : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)} (hp : p ∈ dom) {S : Finset G}
    (hS : ∑ g ∈ S, (sgn g : ℤ) ≠ 0) : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X p) S = 0 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine repr_eq_zero_of_forall_map_exp_eq (fun g ↦ (sgn g : ℤ)) (E X p) (fun θ ↦ ?_) S hS
  have h := hE X (fun _ ↦ θ / q) p hp p hp (fun l _ ↦ by simp [gradient_apply])
    (fun l _ ↦ rfl)
  have hfun : (fun g ↦ Complex.exp (Complex.I * θ * ((sgn g : ℤ) : ℂ))) =
      gaugePhase q sgn site (fun _ ↦ θ / q) := by
    funext g
    simp only [gaugePhase]
    congr 1
    push_cast
    field_simp
  rw [hfun]
  exact h

end Gauge

section Preservation

variable {C G T ι V s : Type*} [Fintype G] [LinearOrder G] [AddCommGroup T] [DecidableEq C]
  [Fintype V] [Fintype s] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
  {near : Finset C → Set (LatticeLink T ι)}
  {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
  {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}

/-- **The normalized remainder keeps the requirement at zero second gauge**
(`IsGaugeCovariant.remainderFamily` at `λ' = 0`): the subtracted constant and diagonal bilinear do
not depend on the connection and are fixed by every local gauge (`map_gaugeSubst_diagBilin`). -/
theorem IsGaugeCovariantFst.remainderFamily (hE : IsGaugeCovariantFst e q sgn site near dom E)
    {cube : V → C} {ψ ψb : V × s → G} (pos : V → T)
    (hψ : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψb : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (ζ₀ : (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)) :
    IsGaugeCovariantFst e q sgn site near dom (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) := by
  intro X lam p hp p₁ hp₁ h₁ h₂
  have h := hE X lam p hp p₁ hp₁ h₁ h₂
  unfold Extraction.remainderFamily remainder
  split_ifs
  · rw [map_sub, map_sub, h, map_smul, map_one, map_gaugeSubst_diagBilin pos hψ hψb]
  · exact h

/-- **The shortest-chain adjustment keeps the requirement at zero second gauge**
(`IsGaugeCovariant.adjustFamily` at `λ' = 0`): if on every small polymer the chain image of each
generator changes under a real gauge of the first connection like the generator itself, the
adjusted family is covariant with `E` (`map_adjust_monomialSubst`). -/
theorem IsGaugeCovariantFst.adjustFamily (hE : IsGaugeCovariantFst e q sgn site near dom E)
    (P : Finset G → Prop) [DecidablePred P] {𝒮 : Finset (Finset C)}
    {img : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ lam : T → ℝ, ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient e lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l) → ∀ g,
      gaugeSubst q sgn site lam (img X p₁ g) = gaugePhase q sgn site lam g • img X p g) :
    IsGaugeCovariantFst e q sgn site near dom (adjustFamily P 𝒮 img E) := by
  intro X lam p hp p₁ hp₁ h₁ h₂
  have h := hE X lam p hp p₁ hp₁ h₁ h₂
  unfold Extraction.adjustFamily
  split_ifs with hX
  · have hc : ∀ g, monomialSubst (Equiv.refl G) (gaugePhase q sgn site lam)
        (img X p₁ g) = (Pi.basisFun ℂ G).constr ℂ (img X p)
          (monomialSubst (Equiv.refl G) (gaugePhase q sgn site lam) (Pi.single g 1)) := by
      intro g
      have hg := himg X hX lam p hp p₁ hp₁ h₁ h₂ g
      rw [gaugeSubst] at hg
      rw [hg, ← Pi.basisFun_apply, monomialSubst_basisFun, map_smul, Module.Basis.constr_basis]
      rfl
    rw [gaugeSubst, map_adjust_monomialSubst (Equiv.refl G) _ hc P P (fun S ↦ by simp),
      ← gaugeSubst, h]
  · exact h

end Preservation

section Comparison

variable {C G ι : Type*} [Finite G] [LinearOrder G] [Fintype ι] [LinearOrder ι] {m : ℕ}
  [NeZero m] {q : ℝ} {sgn : G → ℤˣ} {site : G → ι → ZMod m}
  {near : Finset C → Set (LatticeLink (ι → ZMod m) ι)}
  {U dom : Set ((LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ))}
  {E : Finset C → (LatticeLink (ι → ZMod m) ι → ℂ) × (LatticeLink (ι → ZMod m) ι → ℂ) →
    ExteriorAlgebra ℂ (G → ℂ)}
  {X : Finset C} {c : ι → ZMod m} {r : ℕ} {Ab Cb : LatticeLink (ι → ZMod m) ι → ℂ}
  {K : Fin 4 → ι → ℝ}

omit [Finite G] [LinearOrder G] [LinearOrder ι] [NeZero m] in
/-- With `K₂ᴿ = K₂ᴵ = 0` the first linear gauge alone is `Λ_x = -∑ⱼ xⱼ K_j · (· - c_*)`. -/
theorem linearPotential_eq_neg_sum_legReading (hK₂ : K 2 = 0) (hK₃ : K 3 = 0) (x : Fin 4 → ℝ)
    (y : ι → ZMod m) :
    linearPotential (fun σ ↦ -(x 0 * K 0 σ + x 1 * K 1 σ)) c y =
      -∑ j, x j * legReading K c y j := by
  have h := linearPotential_add_linearPotential K x c y
  have h0 : linearPotential (fun σ ↦ -(x 2 * K 2 σ + x 3 * K 3 σ)) c y = 0 := by
    simp [linearPotential, hK₂, hK₃]
  rw [h0, add_zero] at h
  exact h

omit [Fintype ι] [LinearOrder ι] [NeZero m] in
/-- With `K₂ᴿ = K₂ᴵ = 0` the second connection of every constant-shift line is `𝒞^b`. -/
theorem shiftLine_snd_of_eq_zero (hK₂ : K 2 = 0) (hK₃ : K 3 = 0) (z : Fin 4 → ℂ) :
    (shiftLine Ab Cb K z).2 = Cb := by
  funext l
  simp [shiftLine, hK₂, hK₃]

/-- **The real gauge identity on the box at zero second gauge**
(`IsGaugeCovariant.repr_shiftLine_ofReal_mul_prod_legPhase` for `K₂ᴿ = K₂ᴵ = 0`): for real
`x ∈ (-2, 2)⁴` the linear gauge `-(x₁ K₁ᴿ + x₂ K₁ᴵ)·(· - c_*)` carries `A(0)` to `A(x)` on the bonds
read near `X`, the second connection being `𝒞^b` throughout; so the kernel at `x` times the leg
phases is the kernel at `0`. -/
theorem IsGaugeCovariantFst.repr_shiftLine_ofReal_mul_prod_legPhase
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near dom E) (hK₂ : K 2 = 0)
    (hK₃ : K 3 = 0) (hr : 2 * (r + 1) ≤ m)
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
    (lam := linearPotential (fun σ ↦ -(x 0 * K 0 σ + x 1 * K 1 σ)) c) h0 (hdom x hx)
    (fun l hl ↦ ?_) (fun l _ ↦ by
      rw [shiftLine_snd_of_eq_zero hK₂ hK₃, shiftLine_snd_of_eq_zero hK₂ hK₃]) S
  · rw [mul_comm, ← key]
    congr 1
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [gaugePhase, legPhase, linearPotential_eq_neg_sum_legReading hK₂ hK₃]
    congr 1
    push_cast
    ring
  · rw [gradient_linearPotential_of_abs_torusOffset_le _ hr (hnear l hl)]
    simp only [shiftLine, Pi.zero_apply]
    push_cast
    ring

/-- **The continued gauge identity at zero second gauge**
(`IsGaugeCovariant.repr_shiftLine_mul_prod_legPhase` for `K₂ᴿ = K₂ᴵ = 0`): the kernel
`E_S(X; A(z), 𝒞^b) ∏_{g ∈ S} e^{i sgn(g) q Λ_z(site g)}` equals `E_S(X; 𝒜^b, 𝒞^b)` on `Ω`. -/
theorem IsGaugeCovariantFst.repr_shiftLine_mul_prod_legPhase (hE : IsAnalyticOn U E)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near dom E) (hK₂ : K 2 = 0)
    (hK₃ : K 3 = 0) (hr : 2 * (r + 1) ≤ m)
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
    (hG.repr_shiftLine_ofReal_mul_prod_legPhase hK₂ hK₃ hr hnear hdom S) hz
  rw [h, shiftLine_zero]

/-- **RNM1 Proposition 5.2 for the constant fields at zero second gauge**
(`IsGaugeCovariant.norm_repr_add_le` for `K₂ᴿ = K₂ᴵ = 0`):
`|E_S(X; 𝒜^b + 𝒦₁, 𝒞^b)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`. -/
theorem IsGaugeCovariantFst.norm_repr_add_le {legs : Finset C → Set G} (hE : IsAnalyticOn U E)
    (hloc : IsLocal legs E) (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near dom E)
    (hK₂ : K 2 = 0) (hK₃ : K 3 = 0) (hr : 2 * (r + 1) ≤ m)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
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
      (hG.repr_shiftLine_ofReal_mul_prod_legPhase hK₂ hK₃ hr hnear hdom S)
    rwa [shiftLine_one_I, shiftLine_zero] at h
  · rw [hloc.repr_eq_zero X _ hS, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- **RNM1 Proposition 5.2 at zero second gauge** (`IsGaugeCovariant.norm_repr_le_of_gauge` with
`K₂ᴿ = K₂ᴵ = 0` and `λ' = 0`): if the real gauge `λ` carries `𝒜_L` to `𝒜^b + 𝒦₁` on the bonds read
near `X` and the second connection `𝒞_L` is `𝒞^b` there, both pairs in the domain, then
`|E_S(X; 𝒜_L, 𝒞_L)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`. -/
theorem IsGaugeCovariantFst.norm_repr_le_of_gauge {legs : Finset C → Set G}
    (hE : IsAnalyticOn U E) (hloc : IsLocal legs E)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near dom E) (hK₂ : K 2 = 0)
    (hK₃ : K 3 = 0) (hr : 2 * (r + 1) ≤ m)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1)
    {AL CL : LatticeLink (ι → ZMod m) ι → ℂ} {lam : (ι → ZMod m) → ℝ} (hL : (AL, CL) ∈ dom)
    (hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈ dom)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) S‖ ≤
      Real.exp (2 * S.card) * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S‖ := by
  rw [← hG.norm_repr_eq hL hK h₁ h₂ S]
  exact hG.norm_repr_add_le hE hloc hK₂ hK₃ hr hnear hU hdom hleg₁ hleg₃ S

/-- **The vacuum kernels are equal at zero second gauge**
(`IsGaugeCovariant.repr_empty_eq_of_gauge` with `K₂ᴿ = K₂ᴵ = 0` and `λ' = 0`):
`E_∅(X; 𝒜_L, 𝒞_L) = E_∅(X; 𝒜^b, 𝒞^b)`. -/
theorem IsGaugeCovariantFst.repr_empty_eq_of_gauge (hE : IsAnalyticOn U E)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near dom E) (hK₂ : K 2 = 0)
    (hK₃ : K 3 = 0) (hr : 2 * (r + 1) ≤ m)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    (hU : ∀ z ∈ univ.pi kernelComparisonDomain, shiftLine Ab Cb K z ∈ U)
    (hdom : ∀ x : Fin 4 → ℝ, (∀ j, |x j| < 2) → shiftLine Ab Cb K (fun j ↦ (x j : ℂ)) ∈ dom)
    {AL CL : LatticeLink (ι → ZMod m) ι → ℂ} {lam : (ι → ZMod m) → ℝ} (hL : (AL, CL) ∈ dom)
    (hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈ dom)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) ∅ := by
  have h := hG.repr_shiftLine_mul_prod_legPhase hE hK₂ hK₃ hr hnear hU hdom ∅
    one_I_mem_kernelComparisonDomain
  rw [Finset.prod_empty, mul_one, shiftLine_one_I] at h
  rw [← h, hG.repr_empty_eq hL hK h₁ h₂]

end Comparison

end AbelianGauge.Extraction
