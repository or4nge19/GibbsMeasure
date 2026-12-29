/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Covariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.HolomorphicActivity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffBound
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# The charge, balance and reality clauses of the normalized contraction

[RN1, prop:rg-activity-contraction] at the carrier objects of `NormalizedMembership`: the
map `𝓔 ↦ 𝓛 (R𝓔)^{nat}` (`chamberContraction`) keeps the charge-conjugation requirement
`Cg 𝓔(X; -𝒜, -𝒞) = 𝓔(X; 𝒜, 𝒞)` of [RN1, §2.2] (eq:rg-activity-symmetries, second line), the
balance of the monomials and the reality requirement `𝐊 𝓔(X; -𝒜̄, -𝒞̄) = 𝓔(X; 𝒜, 𝒞)` of the real
subspace `K_k^x`.

* `legSpinSubst` (**the spin–bar substitution**, one object for the spin action, charge
  conjugation and the reality map): `1_Λ ⊗ M ω` on `(Λ × s) ×ₗ Fin 2` with a bar permutation `τ`,
  read through a spin chart `L ≃ Λ × s` — `activityLegChart` (the chamber legs, the same rule on
  the ordinary and the Hölder legs) and `firstLegChart` (the first-localization legs, also on the
  unit legs); `legSpinEquiv e π`, `legSpinPerm e τ π` its index maps at every chart (`legSpin`,
  `legRespin` at the chamber legs). `legSpinSubst_comp`, `legSpinSubst_one_one`;
  `legSpinSubst_swap_involutive` (`Cg² = 1` from `𝖢² = -1`: a linear equivalence);
  `legSpinSubst_comp_lexMap`,
  `legSpinSubst_firstLegChart_comp_lexMap_inr` (restriction to the activity legs),
  `legSpinSubst_comp_extendByZero`, `legSpinSubst_firstLegChart_comp_extendByZero_inr`
  (extension by zero from them).
  `legSpinSubst_eq_monomialSubst` (at every chart),
  `legSpinSubst_activityLegChart_eq_monomialSubst`, `legSpinSubst_swap_eq_monomialSubst`: for
  matrices supported on the graph of one spin permutation it is a monomial substitution.
* `chamberChargeConj` (`Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`), `chamberReality` (the linear part of
  `𝐊 = conj ∘ map (chamberReality ϰ)`, `𝐊 ψ = ϰ ψ`, `𝐊 ψ̄ = ϰ ψ̄`), their monomial forms;
  witnesses `fromBlocks_smul_pauli_one_eq_zero` (RN1's `𝖢 = iγ₂`, also the carrier's
  `chamberChargeConj_spec` from batch 39, and `σ₂ ⊕ σ₂`)
  and `fromBlocks_zero_smul_pauli_one_eq_zero` (RN1's `ϰ = σ₂ ⊗ σ₂`).
* Charge conjugation and reality of the extraction ([RN1, eq:rg-extraction-matrix-symmetries],
  second and third lines): `map_monomialSubst_diagBilin`, `massCoeff_map_monomialSubst`,
  `mapRingHom_map_monomialSubst_diagBilin`, `massCoeff_mapRingHom_map_monomialSubst`,
  `vacuumCoeff_mapRingHom_map_monomialSubst` (with `map_monomialSubst_gen`, `pairCoeff_swap`,
  `mapRingHom_gen`), hence `IsChargeConjugate.remainderFamily`, `IsRealFamily.remainderFamily`;
  `IsChargeConjugate.map_of_comp` (transport along an intertwining map); `IsRealFamily` (the
  reality requirement) has its home in `ActivityCharge`.
* The real analytic local space (`realActivitySpace`; RN1's `K_k^x` adds the requirements of
  `chamberActivitySpace`): the members of the Banach space `holomorphicActivitySpace` fixed by
  `𝐊`, a closed `ℝ`-subspace (`isClosed_realActivitySpace`, with `tendsto_repr_mapRingHom_map`),
  hence a real Banach space.
* The adjustment ([RN1, §3.2]: `u_B ↦ u_B⁻¹`, `conj u_{-B̄} = u_B`):
  `monomialSubst_image_chainOf_relabel`, `monomialSubst_meanImage_relabel`, `meanImage_congr_tr`,
  `monomialSubst_chainImg_charge`, `star_image_chainOf`, `star_meanImage`,
  `star_monomialSubst_chainImg` (home: `ShortestChainImage`); `mapRingHom_map_of_comp`,
  `mapRingHom_chainHom`, `mapRingHom_coeffRestrict`, `mapRingHom_adjust`;
  `IsChargeConjugate.adjustFamily`, `IsRealFamily.adjustFamily`; at the chamber generators
  `pairTransport_neg_eq_inv`, `star_pairTransport_neg_star`, `monomialSubst_chamberChainImg_neg`,
  `star_monomialSubst_chamberChainImg`.
* The reblocking: `chamberLegScaling_comp_legSpinSubst` (`S_L a = a' S_L` for every spin–bar
  substitution, with `scaleLeg_legRespin`, `legSpin_scaleLeg`),
  `chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart` (the same after the restriction from
  the first-localization legs, with `funLeft_lexMap_comp_legSpinSubst`), `star_chamberLegScaling`,
  `connectionScale_neg_star`, `IsRealFamily.reblockFamily`.
* `isChargeConjugate_chamberContraction`, `repr_chamberContraction_eq_zero_of_card_ne` (with
  `sum_barSign_eq_card_sub_card`; the constant-gauge case of `isGaugeCovariant_chamberContraction`
  for `e ≠ 0`) and `isRealFamily_chamberContraction`: the charge, balance and real-subspace
  clauses of the proposition, for spin matrices supported on the graph of a spin permutation,
  real extraction signs and `0` in the domain.

The lattice-covariance clause of `K_{k+1}^{x,ℂ}` is
`isLatticeCovariant_chamberContraction_polymerLiftSign_connected` (`ChamberLatticeSign`, with the
site action and the antiperiodic signs in `ChamberLattice`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`𝖢 = iγ₂`, `ϰ = σ₂ ⊗ σ₂`), §2.2 (eq:rg-activity-symmetries), §3.1–3.2 and
  prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer

namespace AbelianGauge.Extraction

/-! ### The spin–bar substitution of the chamber generators -/

section SpinBar

variable {N sc : ℕ} {s : Type*}

/-- **The spin index of a chamber leg**: of the site of an ordinary leg, of a Hölder leg. -/
def legSpin : ActivityLeg N sc s → s :=
  Sum.elim Prod.snd Prod.snd

/-- **The chamber leg with spin `γ`**: the same chamber site or Hölder pair. -/
def legRespin (ξ : ActivityLeg N sc s) (γ : s) : ActivityLeg N sc s :=
  Sum.map (fun a ↦ (a.1, γ)) (fun a ↦ (a.1, γ)) ξ

@[simp] theorem legSpin_legRespin (ξ : ActivityLeg N sc s) (γ : s) :
    legSpin (legRespin ξ γ) = γ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp] theorem legRespin_legSpin (ξ : ActivityLeg N sc s) : legRespin ξ (legSpin ξ) = ξ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp] theorem legRespin_legRespin (ξ : ActivityLeg N sc s) (γ γ' : s) :
    legRespin (legRespin ξ γ) γ' = legRespin ξ γ' := by
  rcases ξ with ξ | ξ <;> rfl

@[simp] theorem isRight_legRespin (ξ : ActivityLeg N sc s) (γ : s) :
    (legRespin ξ γ).isRight = ξ.isRight := by
  rcases ξ with ξ | ξ <;> rfl

/-- **The spin chart of the chamber legs**: `ActivityLeg = (ChamberSite × s) ⊕ (HolderPair × s)
≃ (ChamberSite ⊕ HolderPair) × s`; its spin coordinate is `legSpin`, and changing it gives
`legRespin`. -/
def activityLegChart : ActivityLeg N sc s ≃ (ChamberSite N ⊕ HolderPair N sc) × s :=
  (Equiv.sumProdDistrib _ _ _).symm

@[simp] theorem activityLegChart_apply_snd (ξ : ActivityLeg N sc s) :
    (activityLegChart ξ).2 = legSpin ξ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp] theorem activityLegChart_symm_apply_mk (ξ : ActivityLeg N sc s) (γ : s) :
    activityLegChart.symm ((activityLegChart ξ).1, γ) = legRespin ξ γ := by
  rcases ξ with ξ | ξ <;> rfl

/-- **The spin chart of the first-localization legs**: `FirstLeg = (B₁ × s) ⊕ ActivityLeg
≃ (B₁ ⊕ (ChamberSite ⊕ HolderPair)) × s`, the unit legs (the auxiliary coarse generators `Ψ`)
carrying their spin index like the ordinary and the Hölder legs. -/
def firstLegChart {B₁ : Type*} :
    FirstLeg N sc s B₁ ≃ (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) × s :=
  (Equiv.sumCongr (Equiv.refl _) activityLegChart).trans (Equiv.sumProdDistrib _ _ _).symm

theorem firstLegChart_inr {B₁ : Type*} (ξ : ActivityLeg N sc s) :
    firstLegChart (B₁ := B₁) (Sum.inr ξ) =
      (Sum.inr (activityLegChart ξ).1, (activityLegChart ξ).2) := rfl

variable {L Λ : Type*}

/-- **The spin relabelling of the legs** read through a spin chart `e : L ≃ Λ × s`: the spin by a
permutation `π`, the site kept, `e.symm (a, β) ↦ e.symm (a, π β)`. -/
def legSpinEquiv (e : L ≃ Λ × s) (π : s ≃ s) : L ≃ L :=
  (e.trans (Equiv.prodCongr (Equiv.refl _) π)).trans e.symm

theorem legSpinEquiv_apply (e : L ≃ Λ × s) (π : s ≃ s) (ξ : L) :
    legSpinEquiv e π ξ = e.symm ((e ξ).1, π (e ξ).2) := rfl

theorem legSpinEquiv_symm_apply (e : L ≃ Λ × s) (π : s ≃ s) (ξ : L) :
    (legSpinEquiv e π).symm ξ = e.symm ((e ξ).1, π.symm (e ξ).2) := rfl

/-- The spin relabelling of the chamber legs, in `legSpin` and `legRespin`. -/
theorem legSpinEquiv_activityLegChart_apply (π : s ≃ s) (ξ : ActivityLeg N sc s) :
    legSpinEquiv activityLegChart π ξ = legRespin ξ (π (legSpin ξ)) := by
  rcases ξ with ξ | ξ <;> rfl

theorem legSpinEquiv_activityLegChart_symm_apply (π : s ≃ s) (ξ : ActivityLeg N sc s) :
    (legSpinEquiv activityLegChart π).symm ξ = legRespin ξ (π.symm (legSpin ξ)) := by
  rcases ξ with ξ | ξ <;> rfl

/-- The spin relabelling preserves the kind of a chamber leg. -/
@[simp] theorem isRight_legSpinEquiv (π : s ≃ s) (ξ : ActivityLeg N sc s) :
    (legSpinEquiv activityLegChart π ξ).isRight = ξ.isRight := by
  rcases ξ with ξ | ξ <;> rfl

/-- **The spin–bar relabelling of the generators** `L ×ₗ Fin 2` through a spin chart: the spin by
`π`, the bar by `τ`. -/
def legSpinPerm (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (π : s ≃ s) :
    L ×ₗ Fin 2 ≃ L ×ₗ Fin 2 :=
  ofLex.trans ((Equiv.prodCongr (legSpinEquiv e π) τ).trans toLex)

theorem legSpinPerm_apply (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (π : s ≃ s)
    (g : L ×ₗ Fin 2) :
    legSpinPerm e τ π g = toLex (legSpinEquiv e π (ofLex g).1, τ (ofLex g).2) := rfl

theorem legSpinPerm_symm_apply (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (π : s ≃ s)
    (g : L ×ₗ Fin 2) :
    (legSpinPerm e τ π).symm g = toLex ((legSpinEquiv e π).symm (ofLex g).1, τ.symm (ofLex g).2) :=
  rfl

variable [Fintype s]

/-- **The spin–bar substitution** ([RN1, §2.2]): on the generators `(Λ × s) ×ₗ Fin 2` (sites `Λ`,
spins `s`, bars `Fin 2`), for a spin matrix `M ω` on each bar `ω` and a bar map `τ`, the
substitution `1_Λ ⊗ M ω` with the bar moved by `τ`,
`e_{(ξ, ω)} ↦ ∑_γ (M ω)_{spin ξ, γ} e_{(ξ[γ], τ ω)}` (`legSpinSubst_one_single`), read on a leg
type `L` through a spin chart `e : L ≃ Λ × s` (`e = Equiv.refl _` on `Λ × s` itself). At the
chamber legs (`activityLegChart`) it is the same rule on the ordinary and the Hölder legs: the
spin part of the lattice action (`τ = 1`, `M = (S, (S⁻¹)ᵀ)`), charge conjugation
(`chamberChargeConj`: `τ` the bar swap, `M = (𝖢, -𝖢)`) and, followed by conjugation of the
coefficients, the reality map (`τ = 1`, `M = (ϰ, ϰ)`); at the first-localization legs
(`firstLegChart`) the same rule also on the unit legs. -/
def legSpinSubst (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ) :
    (L ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (L ×ₗ Fin 2 → ℂ) where
  toFun v g := ∑ β, M (τ.symm (ofLex g).2) β (e (ofLex g).1).2 *
    v (toLex (e.symm ((e (ofLex g).1).1, β), τ.symm (ofLex g).2))
  map_add' v w := funext fun g ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun g ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl fun β _ ↦ by ring

theorem legSpinSubst_apply (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ)
    (v : L ×ₗ Fin 2 → ℂ) (g : L ×ₗ Fin 2) :
    legSpinSubst e τ M v g = ∑ β, M (τ.symm (ofLex g).2) β (e (ofLex g).1).2 *
      v (toLex (e.symm ((e (ofLex g).1).1, β), τ.symm (ofLex g).2)) := rfl

/-- The spin–bar substitution at the chamber legs, in `legSpin` and `legRespin`. -/
theorem legSpinSubst_activityLegChart_apply (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) (v : ActivityLeg N sc s ×ₗ Fin 2 → ℂ)
    (g : ActivityLeg N sc s ×ₗ Fin 2) :
    legSpinSubst activityLegChart τ M v g = ∑ β, M (τ.symm (ofLex g).2) β (legSpin (ofLex g).1) *
      v (toLex (legRespin (ofLex g).1 β, τ.symm (ofLex g).2)) := by
  simp only [legSpinSubst_apply, activityLegChart_apply_snd, activityLegChart_symm_apply_mk]

/-- **Composition of spin–bar substitutions**: `(τ', M') ∘ (τ, M) = (τ' τ, ω ↦ M ω M' (τ ω))`. -/
theorem legSpinSubst_comp (e : L ≃ Λ × s) (τ τ' : Equiv.Perm (Fin 2))
    (M M' : Fin 2 → Matrix s s ℂ) :
    legSpinSubst e τ' M' ∘ₗ legSpinSubst e τ M =
      legSpinSubst e (τ' * τ) fun ω ↦ M ω * M' (τ ω) := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  simp only [LinearMap.comp_apply, legSpinSubst_apply, ofLex_toLex, Equiv.apply_symm_apply,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun γ _ ↦ sum_congr rfl fun β _ ↦ by ring

/-- The spin–bar substitution with `τ = 1`, `M = 1` is the identity. -/
theorem legSpinSubst_one_one [DecidableEq s] (e : L ≃ Λ × s) :
    legSpinSubst e 1 (fun _ ↦ 1) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  rw [legSpinSubst_apply, Fintype.sum_eq_single (e (ofLex g).1).2 fun β hβ ↦ by
    rw [Matrix.one_apply_ne hβ, zero_mul]]
  simp only [Matrix.one_apply_eq, one_mul, Prod.mk.eta, Equiv.symm_apply_apply]
  rfl

/-- **Charge conjugation is an involution** ([RN1, §2.2], `𝖢² = -1`, QED3.tex:8533–8537 at
31a47c5: `𝖢ᵀ = 𝖢⁻¹ = -𝖢`): the substitution `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` squares to
`ψ ↦ -𝖢² ψ = ψ` on both bars, so it is a linear equivalence (`LinearEquiv.ofInvolutive`). -/
theorem legSpinSubst_swap_involutive [DecidableEq s] (e : L ≃ Λ × s) {C : Matrix s s ℂ}
    (hC : C * C = -1) : Function.Involutive (legSpinSubst e (Equiv.swap 0 1) ![C, -C]) := by
  intro v
  have h := legSpinSubst_comp e (Equiv.swap 0 1) (Equiv.swap 0 1) ![C, -C] ![C, -C]
  have hM : (fun ω ↦ ![C, -C] ω * ![C, -C] (Equiv.swap 0 1 ω)) = fun _ ↦ 1 := by
    funext ω
    fin_cases ω <;> simp [hC]
  rw [hM, Equiv.swap_mul_self, legSpinSubst_one_one] at h
  exact LinearMap.congr_fun h v

/-- **Restriction of a spin–bar substitution along a chart embedding**: for `j : L → L'` covering
`j' : Λ → Λ'` and keeping the spin (`e' (j ξ) = (j' (e ξ).1, (e ξ).2)`), the substitution on `L'`
restricted to the generators over `L` is the substitution on `L`. -/
theorem legSpinSubst_comp_lexMap {L' Λ' : Type*} (e : L ≃ Λ × s) (e' : L' ≃ Λ' × s) (j : L → L')
    (j' : Λ → Λ') (hj : ∀ ξ, e' (j ξ) = (j' (e ξ).1, (e ξ).2)) (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) (u : L' ×ₗ Fin 2 → ℂ) :
    legSpinSubst e' τ M u ∘ lexMap j = legSpinSubst e τ M (u ∘ lexMap j) := by
  funext g
  have hj' : ∀ a β, j (e.symm (a, β)) = e'.symm (j' a, β) := fun a β ↦ by
    rw [Equiv.eq_symm_apply, hj, Equiv.apply_symm_apply]
  simp only [Function.comp_apply, legSpinSubst_apply, lexMap, ofLex_toLex, hj, hj']

/-- The restriction of `legSpinSubst_comp_lexMap` as an identity of linear maps:
`(· ∘ j) ∘ S' = S ∘ (· ∘ j)`. -/
theorem funLeft_lexMap_comp_legSpinSubst {L' Λ' : Type*} (e : L ≃ Λ × s) (e' : L' ≃ Λ' × s)
    (j : L → L') (j' : Λ → Λ') (hj : ∀ ξ, e' (j ξ) = (j' (e ξ).1, (e ξ).2))
    (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ) :
    LinearMap.funLeft ℂ ℂ (lexMap j) ∘ₗ legSpinSubst e' τ M =
      legSpinSubst e τ M ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap j) :=
  LinearMap.ext fun u ↦ legSpinSubst_comp_lexMap e e' j j' hj τ M u

/-- **The first-localization substitution restricts to the chamber one** on the activity legs:
`(S u) ∘ inr = S (u ∘ inr)` for the spin–bar substitutions at `firstLegChart` and
`activityLegChart`. -/
theorem legSpinSubst_firstLegChart_comp_lexMap_inr {B₁ : Type*} (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) (u : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :
    legSpinSubst firstLegChart τ M u ∘ lexMap Sum.inr =
      legSpinSubst activityLegChart τ M (u ∘ lexMap Sum.inr) :=
  legSpinSubst_comp_lexMap _ _ _ Sum.inr (fun _ ↦ rfl) τ M u

/-- **A spin–bar substitution commutes with the extension by zero along a chart embedding**: for
an injective `j : L → L'` covering `j' : Λ → Λ'` and keeping the spin, `S' ∘ ext_j = ext_j ∘ S`
(the respin of a leg off the image of `j` stays off it). -/
theorem legSpinSubst_comp_extendByZero {L' Λ' : Type*} (e : L ≃ Λ × s) (e' : L' ≃ Λ' × s)
    {j : L → L'} (hjinj : Function.Injective j) (j' : Λ → Λ')
    (hj : ∀ ξ, e' (j ξ) = (j' (e ξ).1, (e ξ).2)) (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) :
    legSpinSubst e' τ M ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ (lexMap j) =
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap j) ∘ₗ legSpinSubst e τ M := by
  have hJ := lexMap_injective hjinj
  have hj' : ∀ a β, j (e.symm (a, β)) = e'.symm (j' a, β) := fun a β ↦ by
    rw [Equiv.eq_symm_apply, hj, Equiv.apply_symm_apply]
  refine LinearMap.ext fun v ↦ funext fun g' ↦ ?_
  simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, legSpinSubst_apply]
  by_cases h : ∃ g, lexMap j g = g'
  · obtain ⟨g, rfl⟩ := h
    rw [hJ.extend_apply, legSpinSubst_apply]
    refine sum_congr rfl fun β _ ↦ ?_
    have hg : ofLex (lexMap j g) = (j (ofLex g).1, (ofLex g).2) := rfl
    rw [hg, hj, ← hj']
    exact congrArg _ (hJ.extend_apply v 0 (toLex (e.symm ((e (ofLex g).1).1, β),
      τ.symm (ofLex g).2)))
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
    refine sum_eq_zero fun β _ ↦ ?_
    rw [Function.extend_apply' _ _ _ ?_, Pi.zero_apply, mul_zero]
    rintro ⟨g, hg⟩
    refine h ⟨toLex (e.symm ((e (ofLex g).1).1, (e' (ofLex g').1).2), (ofLex g').2), ?_⟩
    have h1 := congrArg (fun q ↦ (ofLex q).1) hg
    simp only [lexMap, ofLex_toLex] at h1
    have h2 : (e' (ofLex g').1).1 = j' (e (ofLex g).1).1 := by
      have := congrArg (fun q ↦ (e' q).1) h1
      simpa [hj] using this.symm
    simp only [lexMap, ofLex_toLex, hj', ← h2, Prod.mk.eta, Equiv.symm_apply_apply]
    rfl

/-- **The first-localization substitution extends the chamber one**: `S_{FirstLeg} ∘ ext_inr =
ext_inr ∘ S` (so `Cg` at `firstLegChart` maps the activity-leg subalgebra to itself, acting there
by `chamberChargeConj`). -/
theorem legSpinSubst_firstLegChart_comp_extendByZero_inr {B₁ : Type*} (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) :
    legSpinSubst firstLegChart τ M ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) =
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap Sum.inr) ∘ₗ legSpinSubst activityLegChart τ M :=
  legSpinSubst_comp_extendByZero _ _ Sum.inr_injective Sum.inr (fun _ ↦ rfl) τ M

/-- **A monomial spin–bar substitution is a monomial substitution**: if every `M ω` is supported
on the graph of one permutation `π`, `(M ω)_{β γ} = 0` for `γ ≠ π β`, then `legSpinSubst e τ M` is
the substitution `e_{(ξ, ω)} ↦ (M ω)_{β, π β} e_{(ξ[π β], τ ω)}`, `β` the spin of `ξ` in the
chart `e`, on the relabelling `legSpinPerm e τ π`. -/
theorem legSpinSubst_eq_monomialSubst (e : L ≃ Λ × s) (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) (π : s ≃ s) (hM : ∀ ω β γ, γ ≠ π β → M ω β γ = 0) :
    legSpinSubst e τ M = monomialSubst (legSpinPerm e τ π) fun g ↦
      M (ofLex g).2 (e (ofLex g).1).2 (π (e (ofLex g).1).2) := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  rw [legSpinSubst_apply, Finset.sum_eq_single (π.symm (e (ofLex g).1).2)]
  · simp [monomialSubst, legSpinPerm_symm_apply, legSpinEquiv_symm_apply]
  · intro β _ hβ
    rw [hM _ β _ fun h ↦ hβ (by rw [h]; simp), zero_mul]
  · simp

/-- **A monomial chamber spin–bar substitution is a monomial substitution**
(`legSpinSubst_eq_monomialSubst` at `activityLegChart`, in `legSpin`):
`e_{(ξ, ω)} ↦ (M ω)_{β, π β} e_{(ξ[π β], τ ω)}`, `β = legSpin ξ`. -/
theorem legSpinSubst_activityLegChart_eq_monomialSubst (τ : Equiv.Perm (Fin 2))
    (M : Fin 2 → Matrix s s ℂ) (π : s ≃ s) (hM : ∀ ω β γ, γ ≠ π β → M ω β γ = 0) :
    (legSpinSubst activityLegChart τ M : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) =
      monomialSubst (legSpinPerm activityLegChart τ π) fun g ↦
        M (ofLex g).2 (legSpin (ofLex g).1) (π (legSpin (ofLex g).1)) := by
  rw [legSpinSubst_eq_monomialSubst activityLegChart τ M π hM]
  simp only [activityLegChart_apply_snd]

/-- **A monomial charge conjugation is a monomial substitution** at every spin chart: for `C`
supported on the graph of `π`, `Cg = legSpinSubst e (swap 0 1) ![C, -C]` (`Cg ψ = 𝖢 ψ̄`,
`Cg ψ̄ = -𝖢 ψ`) is `ψ(ξ) ↦ C_{β, π β} ψ̄(ξ[π β])`, `ψ̄(ξ) ↦ -C_{β, π β} ψ(ξ[π β])`. -/
theorem legSpinSubst_swap_eq_monomialSubst (e : L ≃ Λ × s) {C : Matrix s s ℂ} (π : s ≃ s)
    (hC : ∀ β γ, γ ≠ π β → C β γ = 0) :
    legSpinSubst e (Equiv.swap 0 1) ![C, -C] =
      monomialSubst (legSpinPerm e (Equiv.swap 0 1) π) fun g ↦
        ![C, -C] (ofLex g).2 (e (ofLex g).1).2 (π (e (ofLex g).1).2) :=
  legSpinSubst_eq_monomialSubst e _ _ π fun ω β γ h ↦ by
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) ω
    · exact hC β γ h
    · change -C β γ = 0
      rw [hC β γ h, neg_zero]

/-- **The charge conjugation of the chamber generators** ([RN1, §2.2]): `Cg ψ = 𝖢 ψ̄`,
`Cg ψ̄ = -𝖢 ψ`, by the same rules on the Hölder generators (`legSpinSubst` with the bar
swap), `C = 𝖢`. -/
def chamberChargeConj (C : Matrix s s ℂ) :
    (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  legSpinSubst activityLegChart (Equiv.swap 0 1) ![C, -C]

/-- **A monomial charge conjugation matrix gives a monomial substitution**: for `C` supported on
the graph of `π`, `Cg ψ(ξ) = C_{β, π β} ψ̄(ξ[π β])` and `Cg ψ̄(ξ) = -C_{β, π β} ψ(ξ[π β])`. -/
theorem chamberChargeConj_eq_monomialSubst {C : Matrix s s ℂ} (π : s ≃ s)
    (hC : ∀ β γ, γ ≠ π β → C β γ = 0) :
    (chamberChargeConj C : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) =
      monomialSubst (legSpinPerm activityLegChart (Equiv.swap 0 1) π) fun g ↦
        ![C, -C] (ofLex g).2 (legSpin (ofLex g).1) (π (legSpin (ofLex g).1)) := by
  rw [chamberChargeConj, legSpinSubst_swap_eq_monomialSubst activityLegChart π hC]
  simp only [activityLegChart_apply_snd]

/-- **Charge conjugation of the chamber generators is an involution**, `Cg² = 1` from `𝖢² = -1`
(QED3.tex:8533–8537 at 31a47c5: `𝖢ᵀ = 𝖢⁻¹ = -𝖢`); `LinearEquiv.ofInvolutive` makes it a linear
equivalence. -/
theorem chamberChargeConj_involutive [DecidableEq s] {C : Matrix s s ℂ} (hC : C * C = -1) :
    Function.Involutive (chamberChargeConj (N := N) (sc := sc) C) :=
  legSpinSubst_swap_involutive _ hC

/-- **The charge conjugation of the first-localization generators restricts to that of the chamber
generators**: `Cg` at `firstLegChart` (the rule `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ` of QED3.tex:8637–8644
at 31a47c5 also on the unit generators `Ψ, Ψ̄` of :10891–10895; the source does not print it there,
but it is the action under which `Cg sub_{Y,-B} = sub_{Y,B} Cg`, :10938–10939, holds by the check
`T_Y(-B) 𝖢 = 𝖢 T̄_Y(B)` of :10948–10949) satisfies `(Cg u) ∘ inr = chamberChargeConj 𝖢 (u ∘ inr)`.
-/
theorem legSpinSubst_firstLegChart_swap_comp_lexMap_inr {B₁ : Type*} (C : Matrix s s ℂ)
    (u : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :
    legSpinSubst firstLegChart (Equiv.swap 0 1) ![C, -C] u ∘ lexMap Sum.inr =
      chamberChargeConj C (u ∘ lexMap Sum.inr) :=
  legSpinSubst_firstLegChart_comp_lexMap_inr _ _ u

/-- **The reality map of the chamber generators** ([RN1, §2.2]): the linear part of
`𝐊 = conj ∘ map (chamberReality ϰ)`, so that `𝐊 ψ = ϰ ψ`, `𝐊 ψ̄ = ϰ ψ̄` (the conjugate matrix
on both bars, followed by conjugation of the coefficients), by the same rules on the Hölder
generators. -/
def chamberReality (κ : Matrix s s ℂ) :
    (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  legSpinSubst activityLegChart 1 ![κ.map star, κ.map star]

/-- **A monomial reality matrix gives a monomial substitution**: for `κ` supported on the graph of
`π`, `chamberReality κ` multiplies `e_{(ξ, ω)}` by `conj κ_{β, π β}` and moves it to
`e_{(ξ[π β], ω)}`, `β = spin ξ`. -/
theorem chamberReality_eq_monomialSubst {κ : Matrix s s ℂ} (π : s ≃ s)
    (hκ : ∀ β γ, γ ≠ π β → κ β γ = 0) :
    (chamberReality κ : (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) =
      monomialSubst (legSpinPerm activityLegChart 1 π) fun g ↦
        ![κ.map star, κ.map star] (ofLex g).2 (legSpin (ofLex g).1) (π (legSpin (ofLex g).1)) :=
  legSpinSubst_activityLegChart_eq_monomialSubst _ _ π fun ω β γ h ↦ by
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) ω
    · change star (κ β γ) = 0
      rw [hκ β γ h, star_zero]
    · change star (κ β γ) = 0
      rw [hκ β γ h, star_zero]

omit [Fintype s] in
/-- The charge relabelling preserves the selection of the ordinary pairs of the adjustment. -/
theorem legSpinPerm_map_card_two_ordinary (τ : Equiv.Perm (Fin 2)) (π : s ≃ s)
    (S : Finset (ActivityLeg N sc s ×ₗ Fin 2)) :
    ((S.map (legSpinPerm activityLegChart τ π).toEmbedding).card = 2 ∧
        ∀ g ∈ S.map (legSpinPerm activityLegChart τ π).toEmbedding,
          (ofLex g).1.isRight = false) ↔
      (S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false) := by
  rw [Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · simpa [legSpinPerm_apply] using h _ (Finset.mem_map_of_mem _ hg)
  · obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    simpa [legSpinPerm_apply] using h g' hg'

end SpinBar

/-! ### Charge conjugation of the extraction and of the adjustment -/

section Charge

variable {G : Type*} [Finite G] [LinearOrder G]

/-- A monomial substitution on a generator. -/
theorem map_monomialSubst_gen (τ : G ≃ G) (lam : G → ℂ) (g : G) :
    map (monomialSubst τ lam) (gen g) = lam g • gen (τ g) := by
  rw [gen, map_apply_ι, ← Pi.basisFun_apply, monomialSubst_basisFun, map_smul, Pi.basisFun_apply]

/-- **The pair coefficient is antisymmetric**: `x_{q p} = -x_{p q}` for `p ≠ q`. -/
theorem pairCoeff_swap {p q : G} (hpq : p ≠ q) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff q p x = -pairCoeff p q x := by
  rw [pairCoeff_apply, pairCoeff_apply, Finset.pair_comm]
  rcases lt_or_gt_of_ne hpq with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

variable {C V s : Type*} [DecidableEq C] [Fintype V] [Fintype s] {cube : V → C}
  {ψ ψb : V × s → G}

/-- **Charge conjugation of a diagonal bilinear** ([RN1, proof of prop:rg-extraction], the second
line of eq:rg-extraction-matrix-symmetries): for the substitution `ψ(x, β) ↦ c_β ψ̄(x, π β)`,
`ψ̄(x, β) ↦ -c_β ψ(x, π β)` (a monomial `𝖢`), moving the unbarred leg past the barred one cancels
the sign, and `∫_X ψ̄ᵀ A ψ ↦ ∫_X ψ̄ᵀ A' ψ` with
`A'_{γ' γ} = c_{π⁻¹ γ} c_{π⁻¹ γ'} A_{π⁻¹ γ, π⁻¹ γ'}`. -/
theorem map_monomialSubst_diagBilin (τ : G ≃ G) (lam : G → ℂ) (π : s ≃ s) (c : s → ℂ)
    (hτψ : ∀ a, τ (ψ a) = ψb (a.1, π a.2)) (hτψb : ∀ a, τ (ψb a) = ψ (a.1, π a.2))
    (hlψ : ∀ a, lam (ψ a) = c a.2) (hlψb : ∀ a, lam (ψb a) = -c a.2) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset C) :
    map (monomialSubst τ lam) (diagBilin cube ψ ψb ν A X) =
      diagBilin cube ψ ψb ν (Matrix.of fun γ' γ ↦
        c (π.symm γ) * c (π.symm γ') * A (π.symm γ) (π.symm γ')) X := by
  unfold diagBilin
  simp only [map_sum, map_smul, map_mul, map_monomialSubst_gen, hτψ, hτψb, hlψ, hlψb]
  refine sum_congr rfl fun x _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_equiv π _ _ fun β ↦ Fintype.sum_equiv π _ _ fun β' ↦ ?_
  have hanti : gen (ψ (x, π β)) * gen (ψb (x, π β')) =
      -(gen (ψb (x, π β')) * gen (ψ (x, π β))) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, smul_mul_smul_comm, hanti, smul_neg,
    ← neg_smul, smul_smul]
  congr 1
  ring

omit [Fintype s] in
/-- **Charge conjugation of the local mass matrix** ([RN1, eq:rg-extraction-matrix-symmetries],
second line): for the substitution of `map_monomialSubst_diagBilin`,
`a₂(Cg E₀, X)_{γ' γ} = c_{π⁻¹ γ'} c_{π⁻¹ γ} a₂(E₀, X)_{π⁻¹ γ, π⁻¹ γ'}` (the two kernel variables
exchanged). -/
theorem massCoeff_map_monomialSubst (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G ≃ G) (lam : G → ℂ)
    (π : s ≃ s) (c : s → ℂ) (hτψ : ∀ a, τ (ψ a) = ψb (a.1, π a.2))
    (hτψb : ∀ a, τ (ψb a) = ψ (a.1, π a.2)) (hlψ : ∀ a, lam (ψ a) = c a.2)
    (hlψb : ∀ a, lam (ψb a) = -c a.2) (ν : ℝ) (σs : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) :
    massCoeff cube ψ ψb ν σs (fun Y ↦ map (monomialSubst τ lam) (E₀ Y)) X =
      Matrix.of fun γ' γ ↦ c (π.symm γ) * c (π.symm γ') *
        massCoeff cube ψ ψb ν σs E₀ X (π.symm γ) (π.symm γ') := by
  ext γ' γ
  simp only [massCoeff, Matrix.of_apply]
  rw [Finset.sum_comm (s := sitesOver cube X) (t := sitesOver cube X)
    (f := fun x x' ↦ σs X x * σs X x' * pairCoeff (ψb (x, π.symm γ)) (ψ (x', π.symm γ')) (E₀ X))]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ ?_
  have h1 : ψb (x, γ') = τ (ψ (x, π.symm γ')) := by rw [hτψ]; simp
  have h2 : ψ (x', γ) = τ (ψb (x', π.symm γ)) := by rw [hτψb]; simp
  rw [h1, h2, pairCoeff_map_monomialSubst τ lam (hdisj _ _).symm, hlψ, hlψb,
    pairCoeff_swap (hdisj (x', π.symm γ) (x, π.symm γ'))]
  ring

end Charge

section ChargeFamily

variable {G C V s D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  {cube : V → C} {ψ ψb : V × s → G} [AddCommGroup D]

/-- **The normalized remainder keeps the charge requirement** ([RN1, §3.1], after
eq:rg-remainder-properties: the extraction commutes with charge conjugation): for a monomial
charge conjugation and the zero connection in the domain, `R 𝓔` subtracts from `𝓔(X; ·)` a
constant and the diagonal bilinear of `a₂(𝓔(·; 0))`, and `Cg` fixes both
(`map_monomialSubst_diagBilin`, `massCoeff_map_monomialSubst` with `Cg 𝓔(·; 0) = 𝓔(·; 0)`). -/
theorem IsChargeConjugate.remainderFamily {τ : G ≃ G} {lam : G → ℂ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsChargeConjugate (monomialSubst τ lam) dom E) (h0 : (0 : D) ∈ dom)
    (hdisj : ∀ a b, ψb a ≠ ψ b) (π : s ≃ s) (c : s → ℂ) (hτψ : ∀ a, τ (ψ a) = ψb (a.1, π a.2))
    (hτψb : ∀ a, τ (ψb a) = ψ (a.1, π a.2)) (hlψ : ∀ a, lam (ψ a) = c a.2)
    (hlψb : ∀ a, lam (ψb a) = -c a.2) (𝒮 : Finset (Finset C)) (ν : ℝ) (σs : Finset C → V → ℂ) :
    IsChargeConjugate (monomialSubst τ lam) dom (remainderFamily cube ψ ψb 𝒮 ν σs 0 E) := by
  intro X ζ hζ
  have hE0 : (fun Y ↦ map (monomialSubst τ lam) (E Y 0)) = fun Y ↦ E Y 0 :=
    funext fun Y ↦ by simpa using hE Y 0 h0
  unfold Extraction.remainderFamily remainder
  split_ifs
  · rw [map_sub, map_sub, hE X ζ hζ, map_smul, map_one,
      map_monomialSubst_diagBilin τ lam π c hτψ hτψb hlψ hlψb,
      ← massCoeff_map_monomialSubst hdisj τ lam π c hτψ hτψb hlψ hlψb, hE0]
  · exact hE X ζ hζ

end ChargeFamily

/-- **The charge requirement passes along an intertwining map**: if `cg' ∘ f = f ∘ cg` (e.g. the
extension by zero from the chamber legs to the first-localization legs,
`legSpinSubst_firstLegChart_comp_extendByZero_inr`), then `X ζ ↦ f_* 𝓔(X; ζ)` is charge conjugate
for `cg'` whenever `𝓔` is for `cg`. -/
theorem IsChargeConjugate.map_of_comp {C D G G' : Type*} [AddCommGroup D]
    {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {cg' : (G' → ℂ) →ₗ[ℂ] (G' → ℂ)} {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)}
    (hf : cg' ∘ₗ f = f ∘ₗ cg)
    {dom : Set D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsChargeConjugate cg dom E) :
    IsChargeConjugate cg' dom fun X ζ ↦ map f (E X ζ) := fun X ζ hζ ↦ by
  change map cg' (map f (E X (-ζ))) = map f (E X ζ)
  rw [← hE X ζ hζ, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map, map_comp_map, hf]

section ChargeAdjust

variable {G C D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [NormedAddCommGroup D]

/-- **The shortest-chain adjustment keeps the charge requirement** ([RN1, §3.2], the activity
symmetries for the adjustment: charge conjugation replaces `u_B` by `u_B⁻¹`): if on every small
polymer the chain images at `-ζ` are carried by `Cg` to those at `ζ`,
`Cg (img X (-ζ) g) = λ_g img X ζ (τ g)`, and the selected monomials are `τ`-invariant, then the
adjusted family `𝓔^{nat}` is charge conjugate with `𝓔` (`map_adjust_monomialSubst`). -/
theorem IsChargeConjugate.adjustFamily {τ : G ≃ G} {lam : G → ℂ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsChargeConjugate (monomialSubst τ lam) dom E) (P : Finset G → Prop) [DecidablePred P]
    (hP : ∀ S, P (S.map τ.toEmbedding) ↔ P S) {𝒮 : Finset (Finset C)}
    {img : Finset C → D → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g,
      monomialSubst τ lam (img X (-ζ) g) = lam g • img X ζ (τ g)) :
    IsChargeConjugate (monomialSubst τ lam) dom (adjustFamily P 𝒮 img E) := by
  intro X ζ hζ
  unfold Extraction.adjustFamily
  split_ifs with hX
  · have hc : ∀ g, monomialSubst τ lam (img X (-ζ) g) = (Pi.basisFun ℂ G).constr ℂ (img X ζ)
        (monomialSubst τ lam (Pi.single g 1)) := fun g ↦ by
      rw [himg X hX ζ hζ g, ← Pi.basisFun_apply, monomialSubst_basisFun, map_smul,
        Module.Basis.constr_basis]
    rw [map_adjust_monomialSubst τ lam hc P P hP, hE X ζ hζ]
  · exact hE X ζ hζ

end ChargeAdjust

/-! ### The reality map on the extraction -/

section Reality

variable {G : Type*} [Finite G] [LinearOrder G]

/-- A change of the coefficient ring fixes a generator. -/
theorem mapRingHom_gen (τ : ℂ →+* ℂ) (g : G) : mapRingHom τ (gen g) = gen g := by
  rw [gen, ← Pi.basisFun_apply, mapRingHom_ι_basisFun, Pi.basisFun_apply]

variable {C V s : Type*} [DecidableEq C] [Fintype V] [Fintype s] {cube : V → C}
  {ψ ψb : V × s → G}

/-- **The reality map on a diagonal bilinear** ([RN1, proof of prop:rg-extraction], the third
line of eq:rg-extraction-matrix-symmetries): for `𝐊 = conj ∘ map f` with the bar-preserving
substitution `ψ(x, β) ↦ c_β ψ(x, π β)`, `ψ̄(x, β) ↦ c̄_β ψ̄(x, π β)` (`cb` on the barred legs),
`𝐊 ∫_X ψ̄ᵀ A ψ = ∫_X ψ̄ᵀ A'' ψ` with
`A''_{γ γ'} = conj (cb_{π⁻¹ γ} c_{π⁻¹ γ'} A_{π⁻¹ γ, π⁻¹ γ'})`. -/
theorem mapRingHom_map_monomialSubst_diagBilin (τ : G ≃ G) (lam : G → ℂ) (π : s ≃ s)
    (c cb : s → ℂ) (hτψ : ∀ a, τ (ψ a) = ψ (a.1, π a.2)) (hτψb : ∀ a, τ (ψb a) = ψb (a.1, π a.2))
    (hlψ : ∀ a, lam (ψ a) = c a.2) (hlψb : ∀ a, lam (ψb a) = cb a.2) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset C) :
    mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (diagBilin cube ψ ψb ν A X)) =
      diagBilin cube ψ ψb ν (Matrix.of fun γ γ' ↦
        starRingEnd ℂ (cb (π.symm γ) * c (π.symm γ') * A (π.symm γ) (π.symm γ'))) X := by
  unfold diagBilin
  simp only [map_sum, map_smul, map_mul, map_monomialSubst_gen, hτψ, hτψb, hlψ, hlψb,
    mapRingHom_smul, mapRingHom_gen]
  refine sum_congr rfl fun x _ ↦
    Fintype.sum_equiv π _ _ fun β ↦ Fintype.sum_equiv π _ _ fun β' ↦ ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, smul_mul_smul_comm, smul_smul,
    Complex.conj_ofReal]
  congr 1
  ring

omit [Fintype s] in
/-- **The reality map on the local mass matrix** ([RN1, eq:rg-extraction-matrix-symmetries], third
line): for the substitution of `mapRingHom_map_monomialSubst_diagBilin` and real lift signs,
`a₂(𝐊 E₀, X)_{γ γ'} = conj (cb_{π⁻¹ γ} c_{π⁻¹ γ'} a₂(E₀, X)_{π⁻¹ γ, π⁻¹ γ'})`. -/
theorem massCoeff_mapRingHom_map_monomialSubst (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G ≃ G)
    (lam : G → ℂ) (π : s ≃ s) (c cb : s → ℂ) (hτψ : ∀ a, τ (ψ a) = ψ (a.1, π a.2))
    (hτψb : ∀ a, τ (ψb a) = ψb (a.1, π a.2)) (hlψ : ∀ a, lam (ψ a) = c a.2)
    (hlψb : ∀ a, lam (ψb a) = cb a.2) (ν : ℝ) (σs : Finset C → V → ℂ)
    (hσs : ∀ Y x, starRingEnd ℂ (σs Y x) = σs Y x) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ))
    (X : Finset C) :
    massCoeff cube ψ ψb ν σs
        (fun Y ↦ mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (E₀ Y))) X =
      Matrix.of fun γ γ' ↦ starRingEnd ℂ (cb (π.symm γ) * c (π.symm γ') *
        massCoeff cube ψ ψb ν σs E₀ X (π.symm γ) (π.symm γ')) := by
  ext γ γ'
  simp only [massCoeff, Matrix.of_apply, map_mul, map_sum, map_inv₀, Complex.conj_ofReal, hσs,
    pairCoeff_mapRingHom, Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ ?_
  have h1 : ψb (x, γ) = τ (ψb (x, π.symm γ)) := by rw [hτψb]; simp
  have h2 : ψ (x', γ') = τ (ψ (x', π.symm γ')) := by rw [hτψ]; simp
  rw [h1, h2, pairCoeff_map_monomialSubst τ lam (hdisj _ _), hlψ, hlψb, map_mul, map_mul]
  ring

omit [Fintype s] in
/-- **The reality map on the local vacuum coefficient**: `a₀(𝐊 E₀, X) = conj a₀(E₀, X)`. -/
theorem vacuumCoeff_mapRingHom_map_monomialSubst (τ : G ≃ G) (lam : G → ℂ) (ν : ℝ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) :
    vacuumCoeff cube ν (fun Y ↦ mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (E₀ Y)))
        X = starRingEnd ℂ (vacuumCoeff cube ν E₀ X) := by
  simp only [vacuumCoeff, constCoeff_mapRingHom, constCoeff_map_monomialSubst, map_mul, map_inv₀,
    Complex.conj_ofReal]

end Reality

section RealityFamily

variable {G C V s D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [Fintype V] [Fintype s]
  {cube : V → C} {ψ ψb : V × s → G} [AddCommGroup D] [StarAddMonoid D]

/-- **The reality requirement** ([RN1, §2.2], the real subspace `K_k^x`):
`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)` for every polymer and every connection pair of the domain, where the
antilinear reality map `𝐊 = conj ∘ map kr` is the algebra map of a linear map `kr` of the
generators followed by conjugation of the coefficients (`𝐊 ψ = ϰ ψ` for `kr = ϰ̄`). -/
def IsRealFamily (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (dom : Set D)
    (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) : Prop :=
  ∀ X, ∀ ζ ∈ dom, mapRingHom (starRingEnd ℂ) (map kr (E X (-star ζ))) = E X ζ

omit [Fintype G] [LinearOrder G] [Fintype V] [Fintype s] [DecidableEq C] in
/-- A real family is fixed by `𝐊` at the zero connection. -/
theorem IsRealFamily.zero {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsRealFamily kr dom E) (h0 : (0 : D) ∈ dom)
    (X : Finset C) : mapRingHom (starRingEnd ℂ) (map kr (E X 0)) = E X 0 := by
  simpa using hE X 0 h0

/-- **The normalized remainder keeps the reality requirement** ([RN1, §3.1], after
eq:rg-remainder-properties: the extraction commutes with the reality map): for a bar-preserving
monomial `kr`, real lift signs and the zero connection in the domain, `𝐊` fixes the subtracted
constant and diagonal bilinear (`vacuumCoeff_mapRingHom_map_monomialSubst`,
`mapRingHom_map_monomialSubst_diagBilin`, `massCoeff_mapRingHom_map_monomialSubst` with
`𝐊 𝓔(·; 0) = 𝓔(·; 0)`). -/
theorem IsRealFamily.remainderFamily {τ : G ≃ G} {lam : G → ℂ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsRealFamily (monomialSubst τ lam) dom E)
    (h0 : (0 : D) ∈ dom) (hdisj : ∀ a b, ψb a ≠ ψ b) (π : s ≃ s) (c cb : s → ℂ)
    (hτψ : ∀ a, τ (ψ a) = ψ (a.1, π a.2)) (hτψb : ∀ a, τ (ψb a) = ψb (a.1, π a.2))
    (hlψ : ∀ a, lam (ψ a) = c a.2) (hlψb : ∀ a, lam (ψb a) = cb a.2) (𝒮 : Finset (Finset C))
    (ν : ℝ) (σs : Finset C → V → ℂ) (hσs : ∀ Y x, starRingEnd ℂ (σs Y x) = σs Y x) :
    IsRealFamily (monomialSubst τ lam) dom (remainderFamily cube ψ ψb 𝒮 ν σs 0 E) := by
  intro X ζ hζ
  have hE0 : (fun Y ↦ mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam) (E Y 0))) =
      fun Y ↦ E Y 0 := funext (hE.zero h0)
  have hv : starRingEnd ℂ (vacuumCoeff cube ν (fun Y ↦ E Y 0) X * polymerVolume cube ν X) =
      vacuumCoeff cube ν (fun Y ↦ E Y 0) X * polymerVolume cube ν X := by
    rw [map_mul, Complex.conj_ofReal, ← vacuumCoeff_mapRingHom_map_monomialSubst τ lam, hE0]
  have hd : mapRingHom (starRingEnd ℂ) (map (monomialSubst τ lam)
      (diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σs (fun Y ↦ E Y 0) X) X)) =
        diagBilin cube ψ ψb ν (massCoeff cube ψ ψb ν σs (fun Y ↦ E Y 0) X) X := by
    rw [mapRingHom_map_monomialSubst_diagBilin τ lam π c cb hτψ hτψb hlψ hlψb,
      ← massCoeff_mapRingHom_map_monomialSubst hdisj τ lam π c cb hτψ hτψb hlψ hlψb ν σs hσs, hE0]
  unfold Extraction.remainderFamily remainder
  split_ifs
  · simp only [map_sub, map_smul, map_one, mapRingHom_smul, hv, hd, hE X ζ hζ]
  · exact hE X ζ hζ

end RealityFamily

section RealSpace

variable {C D G : Type*} [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [StarAddMonoid D] {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D}
  {legs : Finset C → Set G} {rd : Finset C → dom → dom → Prop}

omit [Fintype G] [NormedAddCommGroup D] [NormedSpace ℂ D] [StarAddMonoid D] in
/-- **The coefficients of `𝐊 x` depend continuously on those of `x`**: they are conjugates of
fixed linear combinations of them. -/
theorem tendsto_repr_mapRingHom_map [Finite G] {ι : Type*} {l : Filter ι}
    (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    {y : ι → ExteriorAlgebra ℂ (G → ℂ)} {y₀ : ExteriorAlgebra ℂ (G → ℂ)}
    (hy : ∀ T, Filter.Tendsto (fun n ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (y n) T) l
      (nhds ((Pi.basisFun ℂ G).ExteriorAlgebra.repr y₀ T))) (S : Finset G) :
    Filter.Tendsto (fun n ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr
        (mapRingHom (starRingEnd ℂ) (map kr (y n))) S) l
      (nhds ((Pi.basisFun ℂ G).ExteriorAlgebra.repr
        (mapRingHom (starRingEnd ℂ) (map kr y₀)) S)) := by
  have := Fintype.ofFinite G
  set c : Finset G → ℂ := fun T ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr
    (map kr ((Pi.basisFun ℂ G).ExteriorAlgebra T)) S
  have h : ∀ x : ExteriorAlgebra ℂ (G → ℂ), (Pi.basisFun ℂ G).ExteriorAlgebra.repr (map kr x) S =
      ∑ T, (Pi.basisFun ℂ G).ExteriorAlgebra.repr x T * c T := by
    intro x
    rw [map_eq_sum_repr_smul kr x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, c]
  simp only [repr_mapRingHom]
  refine (Complex.continuous_conj.tendsto _).comp ?_
  rw [h y₀]
  exact Filter.Tendsto.congr (fun n ↦ (h (y n)).symm)
    (tendsto_finsetSum _ fun T _ ↦ (hy T).mul_const (c T))

/-- **The real part of the analytic local activity space**: the members of
`holomorphicActivitySpace` fixed by the reality map, `𝐊 E(X; -ζ̄) = E(X; ζ)` (`IsRealFamily` of
the extension by zero); an `ℝ`-subspace. RN1's `K_k^x` ([RN1, §2.2]) is the reality condition on
`K_k^{x,ℂ}` (`chamberActivitySpace`, which adds balance and the gauge, charge and lattice
requirements). -/
def realActivitySpace (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (w : G → NNReal) (κ : ℝ)
    (d : Finset C → ℝ) (dom : Set D) (legs : Finset C → Set G)
    (rd : Finset C → dom → dom → Prop) :
    Submodule ℝ (holomorphicActivitySpace w κ d dom legs rd) where
  carrier := {E | IsRealFamily kr dom
    (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)))}
  add_mem' {E E'} hE hE' X ζ hζ := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, map_add, Pi.add_apply] at hE hE' ⊢
    rw [hE X ζ hζ, hE' X ζ hζ]
  zero_mem' X ζ hζ := by simp
  smul_mem' r {E} hE X ζ hζ := by
    simp only [Set.mem_ofPred_eq] at hE ⊢
    rw [← Complex.coe_smul, Submodule.coe_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
      map_smul, mapRingHom_smul, Complex.conj_ofReal, hE X ζ hζ]
    rfl

theorem mem_realActivitySpace {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)}
    {E : holomorphicActivitySpace w κ d dom legs rd} :
    E ∈ realActivitySpace kr w κ d dom legs rd ↔
      IsRealFamily kr dom (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ))) :=
  Iff.rfl

variable [Fact (∀ g, 0 < w g)]

/-- **The real activity space is closed**: the reality requirement is a pointwise identity between
coefficients, which converge under convergence in the activity norm
(`tendstoUniformly_repr_of_activityNorm`, `tendsto_repr_mapRingHom_map`). -/
theorem isClosed_realActivitySpace (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :
    IsClosed (realActivitySpace kr w κ d dom legs rd :
      Set (holomorphicActivitySpace w κ d dom legs rd)) := by
  have hw : ∀ g, 0 < (w g : ℝ) := fun g ↦ NNReal.coe_pos.2 ((Fact.out : ∀ g, 0 < w g) g)
  refine IsSeqClosed.isClosed fun u E hu hlim ↦ ?_
  have hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
      (↑(u n) - ↑E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    have hfin := activityNorm_lt_top (u n - E)
    rw [dist_eq_norm, norm_holomorphicActivitySpace, Submodule.coe_sub] at h
    rw [Submodule.coe_sub] at hfin
    exact (ENNReal.le_ofReal_iff_toReal_le hfin.ne hε.le).2 h.le
  have hc : ∀ X ζ T, Filter.Tendsto (fun n ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr
      (extendFamily dom (u n : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) T)
      Filter.atTop (nhds ((Pi.basisFun ℂ G).ExteriorAlgebra.repr
        (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) T)) := by
    intro X ζ T
    by_cases hζ : ζ ∈ dom
    · simp only [extendFamily_apply_of_mem _ hζ]
      exact (tendstoUniformly_repr_of_activityNorm hw hconv X T).tendsto_at ⟨ζ, hζ⟩
    · simp only [extendFamily_apply_of_notMem _ hζ]
      exact tendsto_const_nhds
  intro X ζ hζ
  refine (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)
  refine tendsto_nhds_unique (tendsto_repr_mapRingHom_map kr (hc X (-star ζ)) S)
    ((hc X ζ S).congr fun n ↦ ?_)
  rw [hu n X ζ hζ]

/-- **The real activity space is a real Banach space.** -/
instance instCompleteSpaceRealActivitySpace (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :
    CompleteSpace (realActivitySpace kr w κ d dom legs rd) :=
  (isClosed_realActivitySpace kr).completeSpace_coe

end RealSpace

section RealityAdjust

variable {G J : Type*} [Fintype G] [LinearOrder G]

omit [Fintype G] [LinearOrder G] in
/-- **A change of the coefficient ring intertwines generator substitutions**: if
`τ ∘ f v = f' (τ ∘ v)` on the generators, then `mapRingHom τ ∘ map f = map f' ∘ mapRingHom τ`. -/
theorem mapRingHom_map_of_comp (τ : ℂ →+* ℂ) {f f' : (G → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ v, τ ∘ f v = f' (τ ∘ v)) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    mapRingHom τ (map f x) = map f' (mapRingHom τ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mapRingHom_smul]
  | ι v => rw [map_apply_ι, mapRingHom_ι, mapRingHom_ι, map_apply_ι, hf]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

omit [LinearOrder G] in
/-- **A change of the coefficient ring intertwines the chain homomorphisms**:
`mapRingHom τ ∘ Θ_img = Θ_{τ img} ∘ mapRingHom τ`. -/
theorem mapRingHom_chainHom (τ : ℂ →+* ℂ) (img : G → G → ℂ) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    mapRingHom τ (chainHom img x) = chainHom (fun g ↦ τ ∘ img g) (mapRingHom τ x) := by
  unfold chainHom
  refine mapRingHom_map_of_comp τ (fun v ↦ funext fun h ↦ ?_) x
  simp only [Function.comp_apply, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun,
    LinearEquiv.refl_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]

omit [Fintype G] in
/-- **A change of the coefficient ring commutes with the restriction to monomials.** -/
theorem mapRingHom_coeffRestrict [Finite G] (τ : ℂ →+* ℂ) (p : Finset G → Prop) [DecidablePred p]
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    mapRingHom τ (coeffRestrict (Pi.basisFun ℂ G) p x) =
      coeffRestrict (Pi.basisFun ℂ G) p (mapRingHom τ x) := by
  refine (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ ?_)
  rw [repr_mapRingHom, repr_coeffRestrict, repr_coeffRestrict, repr_mapRingHom]
  split_ifs <;> simp

/-- **A change of the coefficient ring intertwines the adjustments**:
`mapRingHom τ (x^{nat}_img) = (mapRingHom τ x)^{nat}_{τ img}`. -/
theorem mapRingHom_adjust (τ : ℂ →+* ℂ) (img : G → G → ℂ) (p : Finset G → Prop)
    [DecidablePred p] (x : ExteriorAlgebra ℂ (G → ℂ)) :
    mapRingHom τ (adjust img p x) = adjust (fun g ↦ τ ∘ img g) p (mapRingHom τ x) := by
  rw [adjust, adjust, map_add, map_sub, mapRingHom_coeffRestrict, mapRingHom_chainHom,
    mapRingHom_coeffRestrict]

variable {C D : Type*} [DecidableEq C] [NormedAddCommGroup D] [StarAddMonoid D]

/-- **The shortest-chain adjustment keeps the reality requirement** ([RN1, §3.2]: the reality map
uses `conj u_{-B̄} = u_B`): if on every small polymer `𝐊` carries the chain images at `-ζ̄` to
those at `ζ`, `conj (f (img X (-ζ̄) g)) = conj λ_g img X ζ (τ g)`, and the selected monomials are
`τ`-invariant, then `𝓔^{nat}` is real with `𝓔` (`map_adjust_monomialSubst`,
`mapRingHom_adjust`). -/
theorem IsRealFamily.adjustFamily {τ : G ≃ G} {lam : G → ℂ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsRealFamily (monomialSubst τ lam) dom E)
    (P : Finset G → Prop) [DecidablePred P] (hP : ∀ S, P (S.map τ.toEmbedding) ↔ P S)
    {𝒮 : Finset (Finset C)} {img : Finset C → D → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g,
      star (monomialSubst τ lam (img X (-star ζ) g)) = star (lam g) • img X ζ (τ g)) :
    IsRealFamily (monomialSubst τ lam) dom (adjustFamily P 𝒮 img E) := by
  intro X ζ hζ
  unfold Extraction.adjustFamily
  split_ifs with hX
  · have hc : ∀ g, monomialSubst τ lam (img X (-star ζ) g) =
        (Pi.basisFun ℂ G).constr ℂ (fun h ↦ star (img X ζ h))
          (monomialSubst τ lam (Pi.single g 1)) := fun g ↦ by
      rw [← Pi.basisFun_apply, monomialSubst_basisFun, map_smul, Module.Basis.constr_basis]
      have h := congrArg star (himg X hX ζ hζ g)
      rwa [star_star, star_smul, star_star] at h
    have hstar : (fun g ↦ (starRingEnd ℂ) ∘ (fun h ↦ star (img X ζ h)) g) = img X ζ :=
      funext fun g ↦ funext fun h ↦ by simp
    rw [map_adjust_monomialSubst τ lam hc P P hP, mapRingHom_adjust, hE X ζ hζ, hstar]
  · exact hE X ζ hζ

end RealityAdjust

/-! ### Charge conjugation of the chain images -/

section ChargeChain

variable {C V G s D : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype s]
  [Finite G] [LinearOrder G] [DecidableEq G] {Gc : SimpleGraph C} [DecidableRel Gc.Adj]
  {cube : V → C} {ctr : C → V → V}

omit [Fintype C] [DecidableEq C] [Fintype V] [Fintype s] in
/-- **A monomial substitution relabels a chain image**: if it multiplies the final leg and the
Hölder legs by one factor `θ`, it carries the image to `θ` times the image of the relabelled
legs (the transports and weights are unchanged). -/
theorem monomialSubst_image_chainOf_relabel (τ : G ≃ G) (lam : G → ℂ) (sg : V → ℂ)
    (tr : V → V → ℂ) (dα : V → V → ℝ) (leg : V → V → G) (l : G) {n : ℕ} (f : Fin (n + 1) → C)
    (v v' : V) {θ : ℂ} (hl : lam l = θ) (hleg : ∀ a b, lam (leg a b) = θ) :
    monomialSubst τ lam (chainOf sg tr dα leg l ctr f v v').image =
      θ • (chainOf sg tr dα (fun a b ↦ τ (leg a b)) (τ l) ctr f v v').image := by
  have hs : ∀ g : G, monomialSubst τ lam (Pi.single g 1) = lam g • Pi.single (τ g) 1 :=
    fun g ↦ by simpa [Pi.basisFun_apply] using monomialSubst_basisFun τ lam g
  simp only [TransportChain.image, TransportChain.partialTransport, chainOf, map_sub, map_smul,
    map_sum, hs, hl, hleg, smul_sub, Finset.smul_sum, smul_smul]
  congr 1
  · congr 1
    ring
  · refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring

omit [Fintype V] [Fintype s] in
/-- **A monomial substitution relabels the mean of the chain images** (`θ` on all its legs). -/
theorem monomialSubst_meanImage_relabel (τ : G ≃ G) (lam : G → ℂ) (X : Finset C) (S : Finset V)
    (sg : V → ℂ) (tr : V → V → ℂ) (dα : V → V → ℝ) (leg : V → V → G) (gen : V → G) (v : V)
    {θ : ℂ} (hgen : ∀ a, lam (gen a) = θ) (hleg : ∀ a b, lam (leg a b) = θ) :
    monomialSubst τ lam (meanImage Gc cube ctr X S sg tr dα leg gen v) =
      θ • meanImage Gc cube ctr X S sg tr dα (fun a b ↦ τ (leg a b)) (fun a ↦ τ (gen a)) v := by
  simp only [meanImage, map_smul, map_sum,
    monomialSubst_image_chainOf_relabel τ lam sg tr dα leg _ _ _ _ (hgen _) hleg,
    Finset.smul_sum, smul_smul]
  refine sum_congr rfl fun v' _ ↦ sum_congr rfl fun f _ ↦ ?_
  congr 1
  ring

omit [Fintype V] [Fintype s] in
/-- **The mean of the chain images reads the transports only on the distinct chain pairs.** -/
theorem meanImage_congr_tr {X : Finset C} {S : Finset V} {sg : V → ℂ} {tr tr' : V → V → ℂ}
    (dα : V → V → ℝ) (leg : V → V → G) (gen : V → G) (v : V)
    (htr : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → tr' a b = tr a b) :
    meanImage Gc cube ctr X S sg tr' dα leg gen v =
      meanImage Gc cube ctr X S sg tr dα leg gen v := by
  have := Fintype.ofFinite G
  have h := monomialSubst_meanImage (Gc := Gc) (cube := cube) (ctr := ctr) (X := X) (S := S)
    (sg := sg) (tr := tr) (tr' := tr') dα leg gen v (θ := fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (lam := fun _ ↦ 1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun a b hab hp ↦ by rw [htr a b hab hp]; ring)
  have hid : ∀ x : G → ℂ, monomialSubst (Equiv.refl G) (fun _ ↦ (1 : ℂ)) x = x :=
    fun x ↦ funext fun j ↦ by simp [monomialSubst]
  rwa [hid, one_smul] at h

variable {ψ ψb : V × s → G} {χ χb : V × V × s → G} {u : D → V → V → ℂ} {dα : V → V → ℝ}
  {σ : Finset C → V → ℂ}

/-- **Charge conjugation of the chain images** ([RN1, §3.2]: charge conjugation replaces `u_B` by
`u_B⁻¹`): for a monomial charge conjugation `ψ ↦ c ψ̄`, `ψ̄ ↦ -c ψ` (spin permuted by `π`, the
same rule on the Hölder legs) and transports with `u_{ζ₁} = u_ζ⁻¹` on the distinct chain pairs of
`X`, `Cg (img X ζ₁ g) = λ_g img X ζ (τ g)`. -/
theorem monomialSubst_chainImg_charge (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G ≃ G) (lam : G → ℂ)
    (π : s ≃ s) (c : s → ℂ) (hτψ : ∀ v β, τ (ψ (v, β)) = ψb (v, π β))
    (hτψb : ∀ v β, τ (ψb (v, β)) = ψ (v, π β))
    (hτχ : ∀ a b β, τ (χ (a, b, β)) = χb (a, b, π β))
    (hτχb : ∀ a b β, τ (χb (a, b, β)) = χ (a, b, π β)) (hlψ : ∀ v β, lam (ψ (v, β)) = c β)
    (hlψb : ∀ v β, lam (ψb (v, β)) = -c β) (hlχ : ∀ a b β, lam (χ (a, b, β)) = c β)
    (hlχb : ∀ a b β, lam (χb (a, b, β)) = -c β) {X : Finset C} {ζ ζ₁ : D}
    (hu : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → u ζ₁ a b = (u ζ a b)⁻¹) (g : G) :
    monomialSubst τ lam (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ₁ g) =
      lam g • chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (τ g) := by
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · rw [chainImg_ψ hψ ζ₁ hv β, hτψ, chainImg_ψb hψb hdisj ζ hv (π β), hlψ,
      monomialSubst_meanImage_relabel (θ := c β) τ lam _ _ _ _ _ _ _ v (fun a ↦ hlψ a β)
        fun a b ↦ hlχ a b β]
    simp only [hτψ, hτχ]
    exact congrArg _ (meanImage_congr_tr _ _ _ v hu)
  · rw [chainImg_ψb hψb hdisj ζ₁ hv β, hτψb, chainImg_ψ hψ ζ hv (π β), hlψb,
      monomialSubst_meanImage_relabel (θ := -c β) τ lam _ _ _ _ _ _ _ v (fun a ↦ hlψb a β)
        fun a b ↦ hlχb a b β]
    simp only [hτψb, hτχb]
    exact congrArg _ (meanImage_congr_tr _ _ _ v fun a b hab hp ↦ by rw [hu a b hab hp, inv_inv])
  · have hτg : ∀ a : V × s, a.1 ∈ sitesOver cube X → ψ a ≠ τ g ∧ ψb a ≠ τ g := by
      rintro ⟨v, β⟩ hv
      refine ⟨fun h ↦ (hg' (v, π.symm β) hv).2 (τ.injective ?_).symm,
        fun h ↦ (hg' (v, π.symm β) hv).1 (τ.injective ?_).symm⟩
      · rw [hτψb, ← h]
        simp
      · rw [hτψ, ← h]
        simp
    rw [chainImg_of_forall ζ₁ hg', chainImg_of_forall ζ hτg]
    simpa [Pi.basisFun_apply] using monomialSubst_basisFun τ lam g

end ChargeChain

/-! ### The reality map on the chain images -/

section RealityChain

variable {C V G s D : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V] [Fintype s]
  [Finite G] [LinearOrder G] [DecidableEq G] {Gc : SimpleGraph C} [DecidableRel Gc.Adj]
  {cube : V → C} {ctr : C → V → V}

omit [Fintype C] [DecidableEq C] [Fintype V] [Fintype s] [Finite G] [LinearOrder G] in
/-- **The conjugate of a chain image** is the chain image of the conjugate signs and transports
(the Hölder weights are real). -/
theorem star_image_chainOf (sg : V → ℂ) (tr : V → V → ℂ) (dα : V → V → ℝ) (leg : V → V → G)
    (l : G) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) :
    star (chainOf sg tr dα leg l ctr f v v').image =
      (chainOf (star sg) (star tr) dα leg l ctr f v v').image := by
  funext h
  simp only [TransportChain.image, TransportChain.partialTransport, chainOf, Pi.star_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Complex.star_def, map_sub,
    map_mul, map_sum, map_prod, apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_ofReal,
    Pi.single_apply]

omit [Fintype V] [Fintype s] [Finite G] [LinearOrder G] in
/-- **The conjugate of the mean of the chain images** (`star_image_chainOf`). -/
theorem star_meanImage (X : Finset C) (S : Finset V) (sg : V → ℂ) (tr : V → V → ℂ)
    (dα : V → V → ℝ) (leg : V → V → G) (gen : V → G) (v : V) :
    star (meanImage Gc cube ctr X S sg tr dα leg gen v) =
      meanImage Gc cube ctr X S (star sg) (star tr) dα leg gen v := by
  simp only [meanImage, star_smul, star_sum, star_image_chainOf, Pi.star_apply, star_inv₀,
    star_natCast]

variable {ψ ψb : V × s → G} {χ χb : V × V × s → G} {u : D → V → V → ℂ} {dα : V → V → ℝ}
  {σ : Finset C → V → ℂ}

/-- **The reality map on the chain images** ([RN1, §3.2]: the reality map uses
`conj u_{-B̄} = u_B`): for a bar-preserving monomial substitution `ψ ↦ c ψ`, `ψ̄ ↦ cb ψ̄` (spin
permuted by `π`, the same rule on the Hölder legs), real lift signs and transports with
`conj u_{ζ₁} = u_ζ` on the distinct chain pairs of `X`,
`conj (f (img X ζ₁ g)) = conj λ_g img X ζ (τ g)`. -/
theorem star_monomialSubst_chainImg (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G ≃ G) (lam : G → ℂ)
    (π : s ≃ s) (c cb : s → ℂ) (hτψ : ∀ v β, τ (ψ (v, β)) = ψ (v, π β))
    (hτψb : ∀ v β, τ (ψb (v, β)) = ψb (v, π β))
    (hτχ : ∀ a b β, τ (χ (a, b, β)) = χ (a, b, π β))
    (hτχb : ∀ a b β, τ (χb (a, b, β)) = χb (a, b, π β)) (hlψ : ∀ v β, lam (ψ (v, β)) = c β)
    (hlψb : ∀ v β, lam (ψb (v, β)) = cb β) (hlχ : ∀ a b β, lam (χ (a, b, β)) = c β)
    (hlχb : ∀ a b β, lam (χb (a, b, β)) = cb β) {X : Finset C} (hσ : star (σ X) = σ X)
    {ζ ζ₁ : D} (hu : ∀ a b, a ≠ b → IsChainPair Gc cube ctr X a b → star (u ζ₁ a b) = u ζ a b)
    (g : G) :
    star (monomialSubst τ lam (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ₁ g)) =
      star (lam g) • chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ (τ g) := by
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg'
  · rw [chainImg_ψ hψ ζ₁ hv β, hτψ, chainImg_ψ hψ ζ hv (π β), hlψ,
      monomialSubst_meanImage_relabel (θ := c β) τ lam _ _ _ _ _ _ _ v (fun a ↦ hlψ a β)
        fun a b ↦ hlχ a b β, star_smul, star_meanImage, hσ]
    simp only [hτψ, hτχ]
    exact congrArg _ (meanImage_congr_tr _ _ _ v fun a b hab hp ↦ hu a b hab hp)
  · rw [chainImg_ψb hψb hdisj ζ₁ hv β, hτψb, chainImg_ψb hψb hdisj ζ hv (π β), hlψb,
      monomialSubst_meanImage_relabel (θ := cb β) τ lam _ _ _ _ _ _ _ v (fun a ↦ hlψb a β)
        fun a b ↦ hlχb a b β, star_smul, star_meanImage, hσ]
    simp only [hτψb, hτχb]
    exact congrArg _ (meanImage_congr_tr _ _ _ v fun a b hab hp ↦ by
      rw [Pi.star_apply, Pi.star_apply, star_inv₀, hu a b hab hp])
  · have hτg : ∀ a : V × s, a.1 ∈ sitesOver cube X → ψ a ≠ τ g ∧ ψb a ≠ τ g := by
      rintro ⟨v, β⟩ hv
      refine ⟨fun h ↦ (hg' (v, π.symm β) hv).1 (τ.injective ?_).symm,
        fun h ↦ (hg' (v, π.symm β) hv).2 (τ.injective ?_).symm⟩
      · rw [hτψ, ← h]
        simp
      · rw [hτψb, ← h]
        simp
    rw [chainImg_of_forall ζ₁ hg', chainImg_of_forall ζ hτg]
    have h := monomialSubst_basisFun τ lam g
    simp only [Pi.basisFun_apply] at h
    rw [h, star_smul, ← Pi.single_star, star_one]

end RealityChain

section RealityReblock

variable {C C' G J D D' : Type*} [DecidableEq C'] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J] [AddCommGroup D] [StarAddMonoid D] [AddCommGroup D'] [StarAddMonoid D']

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The reality requirement of the reblocked family** ([RN1, proof of
prop:rg-activity-contraction]: scaling has real coefficients and commutes with the antilinear
reality map): if the fine family is real for `kr` on `dom`, the connection scaling commutes with
`ζ ↦ -ζ̄` and maps `dom'` into `dom`, and the generator scaling is real and intertwines the reality
maps, `f ∘ kr = kr' ∘ f`, then the reblocked family is real for `kr'` on `dom'`. -/
theorem IsRealFamily.reblockFamily {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {kr' : (J → ℂ) →ₗ[ℂ] (J → ℂ)}
    {dom : Set D} {dom' : Set D'} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsRealFamily kr dom E) (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) {scale : D' → D}
    (hscale : ∀ ζ, scale (-star ζ) = -star (scale ζ)) (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom)
    (hreal : ∀ v, star (f v) = f (star v)) (hf : f ∘ₗ kr = kr' ∘ₗ f) :
    IsRealFamily kr' dom' (reblockFamily 𝒳 cls f scale E) := by
  intro Y ζ hζ
  simp only [Extraction.reblockFamily, map_sum, hscale]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [← AlgHom.comp_apply, map_comp_map, ← hf, ← map_comp_map, AlgHom.comp_apply,
    mapRingHom_map_of_comp (starRingEnd ℂ) (f' := f) (fun v ↦ hreal v), hE X _ (hdom ζ hζ)]

end RealityReblock

/-! ### The chamber generators -/

/-- **The transport of `-B` is the inverse transport**, `U_{-B} = U_B⁻¹` ([RN1, §3.2]: charge
conjugation replaces `u_B` by `u_B⁻¹`). -/
theorem pairTransport_neg_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (q : ℝ)
    (B : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) :
    pairTransport q (-B) c c' = (pairTransport q B c c')⁻¹ := by
  rw [pairTransport, pairTransport, ← Complex.exp_neg, map_neg]
  ring_nf

/-- **The conjugate transport of `-B̄` is the transport of `B`**, `conj U_{-B̄} = U_B` ([RN1, §3.2]:
the reality map uses `conj u_{-B̄} = u_B`). -/
theorem star_pairTransport_neg_star {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (q : ℝ)
    (B : LatticeLink (ι → ZMod m) ι → ℂ) (c c' : ι → ZMod m) :
    star (pairTransport q (-star B) c c') = pairTransport q B c c' := by
  rw [pairTransport, pairTransport, map_neg, LinearMap.complexExtend_star, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

section Chamber

variable {T sc K : ℕ} {s : Type*} [Fintype s] [NeZero T] [NeZero K]
  [LinearOrder (ActivityLeg T sc s)]

/-- **Charge conjugation of the chamber chain images** ([RN1, §3.2] at the carrier objects): for a
charge conjugation matrix `C` supported on the graph of `π`, `Cg` carries the chain images at
`-ζ` to those at `ζ`: `Cg (img X (-ζ) g) = λ_g img X ζ (τ g)`, the hypothesis `himg` of
`IsChargeConjugate.adjustFamily`. -/
theorem monomialSubst_chamberChainImg_neg (hT : sc * K = T) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (C : Matrix s s ℂ) (π : s ≃ s) (g : ActivityLeg T sc s ×ₗ Fin 2) :
    monomialSubst (legSpinPerm activityLegChart (Equiv.swap 0 1) π)
        (fun g ↦ ![C, -C] (ofLex g).2 (legSpin (ofLex g).1) (π (legSpin (ofLex g).1)))
        (chamberChainImg hT n q α σ X (-ζ) g) =
      ![C, -C] (ofLex g).2 (legSpin (ofLex g).1) (π (legSpin (ofLex g).1)) •
        chamberChainImg hT n q α σ X ζ (legSpinPerm activityLegChart (Equiv.swap 0 1) π g) := by
  unfold chamberChainImg
  exact monomialSubst_chainImg_charge (legGen_injective 0) (legGen_injective 1)
    legGen_one_ne_zero _ _ π (fun β ↦ C β (π β)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)
    (fun a b _ _ ↦ by simp only [Prod.fst_neg, Prod.snd_neg, ← neg_add, pairTransport_neg_eq_inv])
    g


/-- **The reality map on the chamber chain images** ([RN1, §3.2] at the carrier objects): for a
reality matrix `κ` supported on the graph of `π` and real extraction signs, `𝐊` carries the chain
images at `-ζ̄` to those at `ζ`: `conj (f (img X (-ζ̄) g)) = conj λ_g img X ζ (τ g)`, the
hypothesis `himg` of `IsRealFamily.adjustFamily`. -/
theorem star_monomialSubst_chamberChainImg (hT : sc * K = T) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (hσ : star (σ X) = σ X)
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (κ : Matrix s s ℂ) (π : s ≃ s) (g : ActivityLeg T sc s ×ₗ Fin 2) :
    star (monomialSubst (legSpinPerm activityLegChart 1 π)
        (fun g ↦ ![κ.map star, κ.map star] (ofLex g).2 (legSpin (ofLex g).1)
          (π (legSpin (ofLex g).1)))
          (chamberChainImg hT n q α σ X (-star ζ) g)) =
      star (![κ.map star, κ.map star] (ofLex g).2 (legSpin (ofLex g).1)
          (π (legSpin (ofLex g).1))) •
        chamberChainImg hT n q α σ X ζ (legSpinPerm activityLegChart 1 π g) := by
  unfold chamberChainImg
  exact star_monomialSubst_chainImg (legGen_injective 0) (legGen_injective 1)
    legGen_one_ne_zero _ _ π (fun β ↦ star (κ β (π β))) (fun β ↦ star (κ β (π β)))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hσ
    (fun a b _ _ ↦ by
      simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_star, Prod.snd_star, ← neg_add, ← star_add,
        star_pairTransport_neg_star])
    g

variable {T' sc' : ℕ}

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem scaleLeg_legRespin (hT : T = T') (hsc : sc ≤ sc') (ξ : ActivityLeg T sc s) (γ : s) :
    scaleLeg hT hsc (legRespin ξ γ) = legRespin (scaleLeg hT hsc ξ) γ := by
  rcases ξ with ξ | ξ <;> rfl

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem legSpin_scaleLeg (hT : T = T') (hsc : sc ≤ sc') (ξ : ActivityLeg T sc s) :
    legSpin (scaleLeg hT hsc ξ) = legSpin ξ := by
  rcases ξ with ξ | ξ <;> rfl

omit [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **The block scaling commutes with the spin–bar substitutions** ([RN1, proof of
prop:rg-activity-contraction]: scaling has real coefficients, preserves the bar index and keeps
the spin, so it commutes with charge conjugation and the spin actions): `S_L a = a' S_L`, the
premise `hf` of `IsChargeConjugate.reblockFamily` for `a = Cg`. -/
theorem chamberLegScaling_comp_legSpinSubst (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ) :
    chamberLegScaling hT hsc L α ∘ₗ legSpinSubst activityLegChart τ M =
      legSpinSubst activityLegChart τ M ∘ₗ chamberLegScaling hT hsc L α := by
  refine LinearMap.ext fun v ↦ funext fun g' ↦ ?_
  simp only [LinearMap.comp_apply, chamberLegScaling, Function.ExtendByZero.linearMap_apply,
    legSpinSubst_activityLegChart_apply, LinearMap.coe_mk, AddHom.coe_mk, monomialSubst,
    Equiv.refl_symm, Equiv.refl_apply]
  set ρ : ActivityLeg T sc s ×ₗ Fin 2 → ActivityLeg T' sc' s ×ₗ Fin 2 :=
    fun g ↦ toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) with hρ
  have hρi : Function.Injective ρ := toLex_scaleLeg_injective hT hsc
  by_cases h : ∃ g, ρ g = g'
  · obtain ⟨g, rfl⟩ := h
    rw [hρi.extend_apply, Finset.mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    have hr : toLex (legRespin (ofLex (ρ g)).1 β, τ.symm (ofLex (ρ g)).2) =
        ρ (toLex (legRespin (ofLex g).1 β, τ.symm (ofLex g).2)) := by
      simp [hρ, scaleLeg_legRespin]
    rw [hr, hρi.extend_apply]
    simp only [hρ, ofLex_toLex, isRight_legRespin, legSpin_scaleLeg]
    exact mul_left_comm _ _ _
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
    refine (Finset.sum_eq_zero fun β _ ↦ ?_).symm
    rw [Function.extend_apply' _ _ _ ?_, Pi.zero_apply, mul_zero]
    rintro ⟨g, hg⟩
    have h' := congrArg ofLex hg
    simp only [hρ, ofLex_toLex, Prod.mk.injEq] at h'
    refine h ⟨toLex (legRespin (ofLex g).1 (legSpin (ofLex g').1), τ (ofLex g).2), ?_⟩
    simp [hρ, scaleLeg_legRespin, h'.1, h'.2]

omit [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **The reblocking intertwines the first-localization and the chamber spin–bar substitutions**
([RN1, proof of prop:rg-activity-contraction] after the restriction to the activity legs):
`(S_L ∘ (· ∘ inr)) ∘ S_{FirstLeg} = S ∘ (S_L ∘ (· ∘ inr))`. At the charge conjugation
(`τ` the bar swap, `M = (𝖢, -𝖢)`) it is the premise `hf` of `IsChargeConjugate.reblockFamily`
for `E_k^*` from the charge symmetry of `E_k^#` under the first-localization `Cg`. -/
theorem chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart {B₁ : Type*} (hT : T = T')
    (hsc : sc ≤ sc') (L α : ℝ) (τ : Equiv.Perm (Fin 2)) (M : Fin 2 → Matrix s s ℂ) :
    (chamberLegScaling hT hsc L α ∘ₗ LinearMap.funLeft ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg T sc s → FirstLeg T sc s B₁))) ∘ₗ
        legSpinSubst firstLegChart τ M =
      legSpinSubst activityLegChart τ M ∘ₗ (chamberLegScaling hT hsc L α ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg T sc s → FirstLeg T sc s B₁))) := by
  rw [LinearMap.comp_assoc, funLeft_lexMap_comp_legSpinSubst activityLegChart firstLegChart
    Sum.inr Sum.inr (fun _ ↦ rfl), ← LinearMap.comp_assoc, chamberLegScaling_comp_legSpinSubst,
    LinearMap.comp_assoc]

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **The block scaling is real**: `conj ∘ S_L = S_L ∘ conj` (the factors `L⁻¹`, `L^{-1-α}` are
real), the premise `hreal` of `IsRealFamily.reblockFamily`. -/
theorem star_chamberLegScaling (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    (v : ActivityLeg T sc s ×ₗ Fin 2 → ℂ) :
    star (chamberLegScaling hT hsc L α v) = chamberLegScaling hT hsc L α (star v) := by
  funext g'
  simp only [Pi.star_apply, chamberLegScaling, LinearMap.comp_apply,
    Function.ExtendByZero.linearMap_apply, monomialSubst, LinearMap.coe_mk, AddHom.coe_mk]
  set ρ : ActivityLeg T sc s ×ₗ Fin 2 → ActivityLeg T' sc' s ×ₗ Fin 2 :=
    fun g ↦ toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) with hρ
  have hρi : Function.Injective ρ := toLex_scaleLeg_injective hT hsc
  by_cases h : ∃ g, ρ g = g'
  · obtain ⟨g, rfl⟩ := h
    rw [hρi.extend_apply, hρi.extend_apply, star_mul']
    congr 1
    exact Complex.conj_ofReal _
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Pi.zero_apply, star_zero]

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **The connection scaling commutes with `ζ ↦ -ζ̄`** (real factor `L^{1/2}`), the premise
`hscale` of `IsRealFamily.reblockFamily`. -/
theorem connectionScale_neg_star {ι : Type*} [LinearOrder ι] (L n N' : ℕ)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)) :
    connectionScale L n N' (-star ζ) = -star (connectionScale L n N' ζ) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_) <;>
    simp [connectionScale, Complex.conj_ofReal]

end Chamber

/-- **The block charge matrices are monomial** (witness of `hC` of
`isChargeConjugate_chamberContraction`): `diag(a σ₂, b σ₂)` on `Fin 2 ⊕ Fin 2` is supported on the
graph of the permutation swapping the two components of each block. RN1's `𝖢 = iγ₂ = iσ₃ ⊗ σ₂`
(`a = i`, `b = -i`, [RN1, §2.1]; the matrix of `chamberChargeConj_spec` from carrier batch 39)
and `σ₂ ⊕ σ₂` (`a = b = 1`) are instances. -/
theorem fromBlocks_smul_pauli_one_eq_zero (a b : ℂ) (β γ : Fin 2 ⊕ Fin 2)
    (h : γ ≠ Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β) :
    Matrix.fromBlocks (a • Matrix.pauli 1) 0 0 (b • Matrix.pauli 1) β γ = 0 := by
  rcases β with i | i <;> rcases γ with j | j <;> fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.pauli]

/-- **The bar sum of a chamber monomial** is the number of its unbarred legs minus the number of
its barred legs. -/
theorem sum_barSign_eq_card_sub_card {A : Type*} (S : Finset (A ×ₗ Fin 2)) :
    ∑ g ∈ S, ((barSign (ofLex g).2 : ℤˣ) : ℤ) =
      (S.filter fun g ↦ (ofLex g).2 = 0).card - (S.filter fun g ↦ (ofLex g).2 = 1).card := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  generalize (ofLex g).2 = ω
  fin_cases ω <;> simp [barSign]

/-- **The block reality matrices are monomial** (witness of `hκ` of
`isRealFamily_chamberContraction`): the off-diagonal block matrix `[[0, a σ₂], [b σ₂, 0]]` on
`Fin 2 ⊕ Fin 2` is supported on the graph of the permutation exchanging the blocks and the two
components of each block. RN1's `ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂` (`a = -i`, `b = i`, [RN1, §2.1]) is an
instance. -/
theorem fromBlocks_zero_smul_pauli_one_eq_zero (a b : ℂ) (β γ : Fin 2 ⊕ Fin 2)
    (h : γ ≠ ((Equiv.sumComm (Fin 2) (Fin 2)).trans
      (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))) β) :
    Matrix.fromBlocks 0 (a • Matrix.pauli 1) (b • Matrix.pauli 1) 0 β γ = 0 := by
  rcases β with i | i <;> rcases γ with j | j <;> fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.pauli]

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

omit [NeZero M] [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The charge requirement of `K_{k+1}^{x,ℂ}`** ([RN1, prop:rg-activity-contraction], the charge
part of `K_k^{x,ℂ} → K_{k+1}^{x,ℂ}`): for a charge conjugation matrix `C` supported on the graph
of a permutation of the spin indices (RN1's `𝖢 = iγ₂`, `fromBlocks_smul_pauli_one_eq_zero`), if
`𝓔` is charge conjugate for `Cg = chamberChargeConj C` on `dom ∋ 0` and the connection scaling
maps `dom'` into `dom` (`connectionScale_mem`), then `𝓛 (R𝓔)^{nat}` is charge conjugate on
`dom'`: the remainder (`IsChargeConjugate.remainderFamily`), the adjustment
(`IsChargeConjugate.adjustFamily` with `monomialSubst_chamberChainImg_neg`) and the reblocking
(`IsChargeConjugate.reblockFamily` with `connectionScale_neg` and
`chamberLegScaling_comp_legSpinSubst`) each keep the requirement. -/
theorem isChargeConjugate_chamberContraction (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {C : Matrix s s ℂ} (π : s ≃ s) (hC : ∀ β γ, γ ≠ π β → C β γ = 0)
    (hE : IsChargeConjugate (chamberChargeConj C) dom 𝓔) :
    IsChargeConjugate (chamberChargeConj C) dom' (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have heq := chamberChargeConj_eq_monomialSubst (N := n * (L * Nu)) (sc := n * M) π hC
  rw [heq] at hE
  refine IsChargeConjugate.reblockFamily ((hE.remainderFamily h0 legGen_one_ne_zero π
      (fun β ↦ C β (π β)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) _ ν
      σ).adjustFamily _ (legSpinPerm_map_card_two_ordinary _ π) fun X _ ζ _ g ↦
        monomialSubst_chamberChainImg_neg hT n e α σ X ζ C π g) 𝒳 _ _
    (connectionScale_neg L n Nu) hdom ?_
  rw [← heq]
  exact chamberLegScaling_comp_legSpinSubst _ _ L α _ _


/-- **The balance requirement of `K_{k+1}^{x,ℂ}`** ([RN1, §2.2]: every monomial has as many
barred as unbarred legs; [RN1, prop:rg-activity-contraction]): for `e ≠ 0` and `𝓔` gauge
covariant as in `isGaugeCovariant_chamberContraction`, the coefficient in `𝓛 (R𝓔)^{nat}` of a
monomial with different numbers of unbarred and barred legs vanishes on `dom'`. Balance is the
constant-gauge case of the gauge requirement (`IsGaugeCovariant.repr_eq_zero_of_sum_ne_zero`). -/
theorem repr_chamberContraction_eq_zero_of_card_ne (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (e α ν : ℝ) (he : e ≠ 0) (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {R : ℕ} (hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex (n * M) (L * Nc))) dom 𝓔)
    (Y : Finset (Fin 3 → ZMod Nc)) {ζ} (hζ : ζ ∈ dom')
    {S : Finset (ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2)}
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ _).ExteriorAlgebra.repr (chamberContraction hMN e α ν σ 𝒳 𝓔 Y ζ) S = 0 := by
  have hq : (L : ℝ) ^ (1 / 2 : ℝ) * e ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne' he
  refine (isGaugeCovariant_chamberContraction hMN hK le_rfl e α ν σ 𝒳 hdom
    hG).repr_eq_zero_of_sum_ne_zero hq Y hζ ?_
  rw [sum_barSign_eq_card_sub_card]
  omega

omit [NeZero M] [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The real subspace `K_{k+1}^x`** ([RN1, prop:rg-activity-contraction]: the map preserves the
real subspaces): for a reality matrix `κ` supported on the graph of a permutation of the spin
indices (RN1's `ϰ = σ₂ ⊗ σ₂`, `fromBlocks_zero_smul_pauli_one_eq_zero`) and real extraction
signs, if `𝓔` is real for `𝐊 = conj ∘ map (chamberReality κ)` on `dom ∋ 0` and the connection
scaling maps `dom'` into `dom`, then `𝓛 (R𝓔)^{nat}` is real on `dom'`: the remainder
(`IsRealFamily.remainderFamily`), the adjustment (`IsRealFamily.adjustFamily` with
`star_monomialSubst_chamberChainImg`) and the reblocking (`IsRealFamily.reblockFamily` with
`connectionScale_neg_star`, `star_chamberLegScaling` and `chamberLegScaling_comp_legSpinSubst`)
each keep the requirement. -/
theorem isRealFamily_chamberContraction (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (hσ : ∀ X, star (σ X) = σ X) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {κ : Matrix s s ℂ} (π : s ≃ s) (hκ : ∀ β γ, γ ≠ π β → κ β γ = 0)
    (hE : IsRealFamily (chamberReality κ) dom 𝓔) :
    IsRealFamily (chamberReality κ) dom' (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have heq := chamberReality_eq_monomialSubst (N := n * (L * Nu)) (sc := n * M) π hκ
  rw [heq] at hE
  refine IsRealFamily.reblockFamily ((hE.remainderFamily h0 legGen_one_ne_zero π
      (fun β ↦ star (κ β (π β))) (fun β ↦ star (κ β (π β))) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ rfl) _ ν σ fun Y x ↦ congrFun (hσ Y) x).adjustFamily _
      (legSpinPerm_map_card_two_ordinary _ π) fun X _ ζ _ g ↦
        star_monomialSubst_chamberChainImg hT n e α σ X (hσ X) ζ κ π g) 𝒳 _ _
    (connectionScale_neg_star L n Nu) hdom (star_chamberLegScaling _ _ L α) ?_
  rw [← heq]
  exact chamberLegScaling_comp_legSpinSubst _ _ L α _ _

end Contraction

end AbelianGauge.Extraction
