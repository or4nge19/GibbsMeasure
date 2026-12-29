/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusIsometry
public import GibbsMeasure.Model.AbelianGauge.CubicPeriods

/-!
# Reflection positivity of the Wilson law of a cubic torus at its coordinate faces

YM4/LP Proposition `prop:lp-finite-rp` (`YM4/LP/YM4_LP.tex` L363–373, upstream `58f1e2e`) at the
coordinate cuts, for the Wilson law of the torus `ℤᵈ ⧸ Γ`, `Γ = 2Nℤᵈ` (the coordinate tori
`Γ_{M,J}` of `lp:lem-fold-domination`, L1011–1013, at `J = Mh`), the action `β (n − Re tr ρ)` on
all plaquettes and a left-invariant probability prior; the reflections are the face reflections
`faceReflection μ hsplit m` in `2 x_μ = m` of `TorusIsometry` (site faces for even `m`, bond faces
for odd `m`), which reverse the `μ`-links. The proof is one bridge to the cubic torus
`(ℤ/2N)ᵈ` and its Osterwalder–Seiler bounds; no half-link argument is redone.

* `gaugeHatReflectionAt_eq_latticeIsometry`: the site reflection of `(ℤ/2N)ᵈ` through `x_k = 0` is
  the lattice isometry of the mirror `2 x_k = 0` (the link reflection is
  `gaugeReflectionAt_eq_latticeIsometry`, the mirror `2 x_k = -1`).
* `isReflectionPositive_wilsonMeasure_of_integral_nonneg`: on every finite lattice, the weighted
  bound `0 ≤ ∫ conj (F (θ U)) F U e^{β ∑ₚ Re tr ρ(U_p)}` gives reflection positivity of the
  normalised Wilson law (`RandomField.IsReflectionPositive`); at `(ℤ/2N)ᵈ`:
  `isReflectionPositive_wilsonMeasure_gaugeReflAt`,
  `isReflectionPositive_wilsonMeasure_gaugeHatReflAt`.
* The identification `cubicQuotientEquiv : ℤᵈ ⧸ Γ ≃ (ℤ/P)ᵈ` (`Γ` the kernel of the projection;
  `ker_cubicProjHom_eq_piPeriods`: `Γ = Pℤᵈ`; `smul_single_mem_of_ker_cubicProjHom`,
  `dvd_apply_of_ker_cubicProjHom`: the hypotheses of `faceReflection`, `mirrorCoord`) is
  equivariant (`cubicQuotientEquiv_smul`), so
  `quotientIsometry Γ G g` is `latticeIsometry G (ZMod P) g` read through it
  (`toFun_quotientIsometry_comp_cubicQuotientEquiv`), the plaquette actions agree
  (`sum_apply_plaquetteHolonomy_comp_cubicQuotientEquiv`), the relabelling of the links preserves
  the product prior, and the weighted bound is transported
  (`integral_conj_quotientIsometry_mul_mul_exp_re_trace_nonneg_of_cubic`).
* The torus-intrinsic closed halves `mirrorPosHalf` of the faces `2 x_μ = -1` and `x_μ = 0` are
  the cubic halves `0 ≤ x_μ ≤ N - 1` and `0 ≤ x_μ ≤ N` (`mem_mirrorPosHalf_single_neg_one_iff`,
  `mem_mirrorPosHalf_single_zero_iff`); their links are links of the cubic halves
  (`val_lt_of_mem_mirrorPosLinks_single_neg_one`; `val_le_of_mem_mirrorPosLinks_single_zero` for
  `N > 1`).
* LP's closed halves are defined by lifts (L352–355: "On a torus a half-space link must have a
  lift lying wholly in the corresponding closed strip"): `mirrorStripLinks Γ n m H`, the torus
  links with a lift in `0 ≤ (2/|n|²) n·y − m ≤ H` (every normal; `mk_mem_mirrorStripLinks`: the
  lifted tests). The strips of the faces `2 x_μ = -1`, `x_μ = 0` at `H = 2N` are read in the
  cubic halves for every `N ≥ 1` (`val_lt_of_mem_mirrorStripLinks_single_neg_one`,
  `val_le_of_mem_mirrorStripLinks_single_zero`), and the face reflection exchanges the strips on
  the two sides of the face (`sites_preimage_mirrorStripLinks_faceReflection`).
* The translation by `c e_μ` conjugates the faces `m` and `m + 2c`
  (`faceReflection_add_two_mul_mul`) and carries their closed halves
  (`sites_preimage_mirrorPosLinks_add_two_mul`, `sites_preimage_mirrorStripLinks_add_two_mul`), so
  reflection positivity moves along the normal for every translation-invariant law
  (`isReflectionPositive_faceReflection_add_two_mul`); the Wilson law of every torus is invariant
  under the lattice isometries whose spins preserve the prior
  (`measurePreserving_quotientIsometry_wilsonMeasure`; every translation,
  `measurePreserving_quotientIsometry_inl_wilsonMeasure`; every isometry for an
  inversion-invariant prior, `measurePreserving_quotientIsometry_spin`).

## Main results

YM4/LP `prop:lp-finite-rp` at the coordinate cuts of the cubic tori `ℤᵈ ⧸ 2Nℤᵈ`, every `N ≥ 1`
("Coordinate cuts allow all `z ≥ 1`", L361), every face `2 x_μ = m` (site or bond):
* `isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks` (`_sub`): reflection
  positivity on the bounded Borel observables of either closed half;
* reflection invariance, for an inversion-invariant prior: of the law,
  `measurePreserving_quotientIsometry_wilsonMeasure` with `measurePreserving_quotientIsometry_spin`;
  of the tilted law, `measurePreserving_faceReflection_tilted_wilsonMeasure`;
* `isReflectionPositive_tilted_wilsonMeasure_faceReflection_mirrorStripLinks` (`_sub`): the law
  with the additional density `e^{E + θE}`, `E` bounded, real and measurable on the closed half
  above the face, is reflection positive on either closed half (L371–373).
On the torus-intrinsic closed half `mirrorPosLinks`, for `N > 1`:
`isReflectionPositive_wilsonMeasure_faceReflection` (at `N = 1` the closed half of a site face is
the whole torus, `mem_mirrorPosHalf_single_zero_of_eq_one`); the tilt:
`isReflectionPositive_tilted_wilsonMeasure_of_isReflectionPositive`.

Generality: any group `G`, any unitary representation `ρ` over `ℂ`, any dimension, `β ≥ 0`.
`RandomField.IsReflectionPositive.map` (a transformation of one set of sites) is not used: the
links of `ℤᵈ ⧸ Γ` and of `(ℤ/2N)ᵈ` are different types, so the bridge is the change of variables
in the weighted integral, before normalisation.

NOT done here (Divergences GIBBS-PERIODIC-LP): `prop:lp-finite-rp` at the coordinate cuts of the
non-cubic split tori `Γ_∥ ⊕ 2zℤe_μ` (not used by `lp:lem-fold-domination`, whose coordinate tori
are cubic at `J = Mh`); the coordinate torus half (iii)–(iv) of `lp:lem-fold-domination`: the slab
chessboard at the coordinate faces and the coordinate limits.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain
open scoped ComplexConjugate ComplexOrder

namespace LatticeGauge

/-! ### The site reflection of the cubic torus is a lattice isometry -/

section SiteFace

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {d N : ℕ}

/-- The reflection `x_k ↦ -x_k` of `(ℤ/2N)ᵈ` through `x_k = 0` is the mirror reflection of the
affine signed permutations in the mirror `2 x_k = 0`. -/
theorem hatReflAt_eq_mirrorReflection_smul (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2) (x : Fin d → ZMod (2 * N)) :
    hatReflAt N k x = mirrorReflection (Pi.single k 1) hk 0 • x := by
  ext i
  rw [mirrorReflection_single_smul_apply]
  rcases eq_or_ne i k with rfl | hi
  · simp
  · simp [hatReflAt_apply_of_ne hi, hi]

/-- **The Osterwalder–Seiler site reflection is a lattice isometry**: the reflection of the gauge
fields of `(ℤ/2N)ᵈ` through the plane `x_k = 0` (`gaugeHatReflectionAt`, acting as
`gaugeHatReflAt`), which moves the links by `linkHatReflAt` and reverses those of direction `k`, is
the action `latticeIsometry` of the mirror reflection in `2 x_k = 0` (the link reflection is
`gaugeReflectionAt_eq_latticeIsometry`, the mirror `2 x_k = -1`). -/
theorem gaugeHatReflectionAt_eq_latticeIsometry (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2) :
    gaugeHatReflectionAt G N k = latticeIsometry G (ZMod (2 * N))
      (mirrorReflection (Pi.single k 1) hk 0) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hr : (mirrorReflection (Pi.single k 1) hk 0).right =
      SemidirectProduct.inl (Pi.mulSingle k (-1)) := SignedPerm.reflection_single k hk
  have hφ (x : Fin d → ZMod (2 * N)) :
      MulAction.toPerm (mirrorReflection (Pi.single k 1) hk 0) x = hatReflAt N k x :=
    (hatReflAt_eq_mirrorReflection_smul k hk x).symm
  rw [latticeIsometry_apply, hr]
  refine Transformation.ext (Equiv.ext fun l ↦ ?_) (funext fun l ↦ ?_)
  · obtain ⟨x, μ⟩ := l
    change linkHatReflAt N k ⟨x, μ⟩ = linkMap _ _ _ _ ⟨x, μ⟩
    rw [linkMap_apply, hφ]
    by_cases hμ : μ = k
    · subst hμ
      simp [linkHatReflAt, edgeLink, h1, Function.Involutive.coe_toPerm]
    · simp [linkHatReflAt, edgeLink, hμ, Function.Involutive.coe_toPerm]
  · by_cases hμ : l.dir = k
    · simp [gaugeHatReflectionAt, cubicalTransformation, hμ, h1]
    · simp [gaugeHatReflectionAt, cubicalTransformation, hμ, Pi.mulSingle_apply]

/-- The reflection of gauge fields through `x_k = 0` acts as the lattice isometry. -/
theorem gaugeHatReflAt_eq_latticeIsometry_toFun (k : Fin d)
    (hk : Pi.single k (1 : ℤ) ⬝ᵥ Pi.single k 1 ∣ 2)
    (U : LatticeLink (Fin d → ZMod (2 * N)) (Fin d) → G) :
    gaugeHatReflAt N k U = (latticeIsometry G (ZMod (2 * N))
      (mirrorReflection (Pi.single k 1) hk 0)).toFun U := by
  rw [← gaugeHatReflectionAt_eq_latticeIsometry, gaugeHatReflectionAt_toFun]

end SiteFace

/-! ### Reflection positivity of the normalised Wilson law from the weighted bound -/

section Normalisation

variable {X ι G n : Type*} [Add X] [LT ι] [Group G] [Fintype n] [DecidableEq n]
  [Fintype (LatticeLink X ι)] [Fintype (LatticePlaquette X ι)] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G]

/-- **Reflection positivity of the normalised Wilson law from the Osterwalder–Seiler bound**: on a
lattice with finitely many links, if `0 ≤ ∫ conj (F (θ U)) F U e^{β ∑ₚ Re tr ρ(U_p)}` against the
product of a probability prior `ν` for every bounded measurable `F` of the links of `P`, the Wilson
law of the action `β (n − Re tr ρ)` on all plaquettes is reflection positive at `(θ, P)`
(`RandomField.IsReflectionPositive`): its density is that weight divided by a positive constant
(`wilsonMeasure_add_const`). -/
theorem isReflectionPositive_wilsonMeasure_of_integral_nonneg {ν : Measure G}
    [IsProbabilityMeasure ν] (e : ι → X) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ)
    {θ : (LatticeLink X ι → G) → LatticeLink X ι → G} {P : Set (LatticeLink X ι)}
    (h : ∀ F : (LatticeLink X ι → G) → ℂ, Measurable F → DependsOn F P →
      ∀ C : ℝ, (∀ U, ‖F U‖ ≤ C) →
      0 ≤ ∫ U, conj (F (θ U)) * F U *
        (Real.exp (β * ∑ p : LatticePlaquette X ι,
          RCLike.re (trace (ρ (plaquetteHolonomy e U p) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν e (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))))
        Finset.univ) θ P := by
  set ψ : G → ℝ := fun g ↦ -(β * RCLike.re (trace (ρ g : Matrix n n ℂ))) with hψ
  have hφ : (fun g : G ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) =
      fun g ↦ ψ g + β * Fintype.card n := funext fun g ↦ by rw [hψ]; ring
  rw [hφ, wilsonMeasure_add_const]
  have hψm : Measurable ψ := (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
    fun i _ ↦ hρ i i)).const_mul β |>.neg
  have hψc : ∀ g, |ψ g| ≤ |β| * Fintype.card n := fun g ↦ by
    rw [hψ, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (UnitaryGroup.abs_re_trace_le_card (ρ g)) (abs_nonneg β)
  intro Λ hΛ F hF ⟨C, hC⟩
  have hFm : Measurable F := hF.mono cylinderEvents_le_pi le_rfl
  have hFd : DependsOn F P := hF.dependsOn_of_cylinderEvents.mono hΛ
  have key := h F hFm hFd C hC
  have hZ : 0 < wilsonPartition ν e ψ Finset.univ := wilsonPartition_pos hψm hψc
  rw [integral_wilsonMeasure (ν := ν) (e := e) (P := Finset.univ) hψm hψc]
  have heq : ∀ U : LatticeLink X ι → G,
      (wilsonWeight e ψ Finset.univ U / wilsonPartition ν e ψ Finset.univ) •
        (conj (F (θ U)) * F U) =
      (((wilsonPartition ν e ψ Finset.univ)⁻¹ : ℝ) : ℂ) *
        (conj (F (θ U)) * F U *
          (Real.exp (β * ∑ p : LatticePlaquette X ι,
            RCLike.re (trace (ρ (plaquetteHolonomy e U p) : Matrix n n ℂ))) : ℂ)) := fun U ↦ by
    rw [wilsonWeight, hψ, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum, Complex.real_smul]
    push_cast
    ring
  rw [integral_congr_ae (ae_of_all _ heq), integral_const_mul]
  exact mul_nonneg (by exact_mod_cast (inv_pos.2 hZ).le) key

end Normalisation

/-! ### The cubic torus: reflection positivity of the normalised law at its faces -/

section CubicTorus

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {d N : ℕ} [NeZero N]

/-- **Reflection positivity of the normalised Wilson law of `(ℤ/2N)ᵈ` at the link reflection**
across `x_k = -1/2` (Osterwalder–Seiler; `integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg`),
on the observables of the links of the closed half `0 ≤ x_k ≤ N - 1`, for `β ≥ 0` and a
left-invariant probability prior. -/
theorem isReflectionPositive_wilsonMeasure_gaugeReflAt {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (k : Fin d) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (Pi.single · 1)
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (gaugeReflAt N k)
      {l | (l.site k).val < N ∧ ((l.site + Pi.single l.dir 1 : Fin d → ZMod (2 * N)) k).val < N} :=
  isReflectionPositive_wilsonMeasure_of_integral_nonneg _ ρ hρ β fun _ hF hFP _ hC ↦
    integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg (𝕜 := ℂ) k ρ hρ hβ hF hFP hC

/-- **Reflection positivity of the normalised Wilson law of `(ℤ/2N)ᵈ` at the site reflection**
through `x_k = 0` (Osterwalder–Seiler; `integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg`),
on the observables of the links of the closed slab `0 ≤ x_k ≤ N`, for `β ≥ 0` and a
left-invariant probability prior. -/
theorem isReflectionPositive_wilsonMeasure_gaugeHatReflAt {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (k : Fin d) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (Pi.single · 1)
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (gaugeHatReflAt N k) {l | (l.site k).val ≤ N ∧ (l.dir = k → (l.site k).val < N)} :=
  isReflectionPositive_wilsonMeasure_of_integral_nonneg _ ρ hρ β fun _ hF hFP _ hC ↦
    integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg (𝕜 := ℂ) k ρ hρ hβ hF hFP hC

end CubicTorus

/-! ### The cubic torus as a quotient of `ℤᵈ` -/

section Quotient

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {P : ℕ}

/-- **The period lattice of the cubic torus `(ℤ/P)ᵈ` is `Pℤᵈ`.** -/
theorem ker_cubicProjHom_eq_piPeriods (P : ℕ) :
    (cubicProjHom fun _ : Fin d ↦ P).ker = Potential.piPeriods fun _ ↦ (P : ℤ) := by
  ext γ
  rw [AddMonoidHom.mem_ker, Potential.mem_piPeriods, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [cubicProjHom_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.mem_zmultiples_iff]

/-- The periods of the cubic torus `(ℤ/P)ᵈ` have coordinates divisible by `P`. -/
theorem dvd_apply_of_ker_cubicProjHom (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ)
    {γ : Fin d → ℤ} (hγ : γ ∈ Γ) (i : Fin d) : (P : ℤ) ∣ γ i := by
  rw [← hΓ, AddMonoidHom.mem_ker] at hγ
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hγ i)

/-- **The cubic torus is split along every coordinate axis**, so it carries the reflections in
all its coordinate faces (`faceReflection`). -/
theorem smul_single_mem_of_ker_cubicProjHom (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ)
    (μ : Fin d) : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
  subst hΓ
  rw [ker_cubicProjHom_eq_piPeriods]
  exact forall_smul_single_mem_piPeriods _ μ

/-- **The identification `ℤᵈ ⧸ Γ ≃ (ℤ/P)ᵈ` is equivariant** for the lattice isometries preserving
`Γ`, acting on the torus through `periodStabilizer Γ` and on `(ℤ/P)ᵈ` as affine maps
(`AffineSignedPerm.smul_intCast`). -/
theorem cubicQuotientEquiv_smul (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ)
    (g : periodStabilizer Γ) (x : (Fin d → ℤ) ⧸ Γ) :
    cubicQuotientEquiv (fun _ ↦ P) hΓ (g • x) =
      (g : AffineSignedPerm (Fin d)) • cubicQuotientEquiv (fun _ ↦ P) hΓ x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [periodStabilizer_smul_mk, cubicQuotientEquiv_mk, cubicQuotientEquiv_mk]
    exact (smul_intCast (R := ZMod P) (g : AffineSignedPerm (Fin d)) y).symm

/-- The identification maps the steps of the torus to the steps of `(ℤ/P)ᵈ`. -/
theorem cubicQuotientEquiv_add_single (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ)
    (x : (Fin d → ℤ) ⧸ Γ) (i : Fin d) :
    cubicQuotientEquiv (fun _ ↦ P) hΓ (x + ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      cubicQuotientEquiv (fun _ ↦ P) hΓ x + Pi.single i 1 := by
  rw [map_add, cubicQuotientEquiv_mk, cubicProjHom_single]

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The torus isometries are the cubic lattice isometries**: read through the identification
`ℤᵈ ⧸ Γ ≃ (ℤ/P)ᵈ` of the sites, `quotientIsometry Γ G g` acts on the gauge fields as
`latticeIsometry G (ZMod P) g` (`toFun_cubicalTransformation_comp_site`). -/
theorem toFun_quotientIsometry_comp_cubicQuotientEquiv
    (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ) (g : periodStabilizer Γ)
    (U : LatticeLink (Fin d → ZMod P) (Fin d) → G) :
    (quotientIsometry Γ G g).toFun
        (fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) =
      fun l ↦ (latticeIsometry G (ZMod P) (g : AffineSignedPerm (Fin d))).toFun U
        ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩ := by
  rw [quotientIsometry_apply, latticeIsometry_apply]
  exact toFun_cubicalTransformation_comp_site (cubicQuotientEquiv (fun _ ↦ P) hΓ).toAddMonoidHom
    (φ := MulAction.toPerm g) (φ' := MulAction.toPerm (g : AffineSignedPerm (Fin d)))
    (fun i ↦ cubicProjHom_single _ i) (fun x ↦ cubicQuotientEquiv_smul hΓ g⁻¹ x) _ _ U

variable [NeZero P] [Fintype ((Fin d → ℤ) ⧸ Γ)]

omit [MeasurableSpace G] [MeasurableInv G] in
/-- **The plaquette action of the torus is that of `(ℤ/P)ᵈ`**, read through the identification
of the sites. -/
theorem sum_apply_plaquetteHolonomy_comp_cubicQuotientEquiv
    (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ) (φ : G → ℝ)
    (U : LatticeLink (Fin d → ZMod P) (Fin d) → G) :
    ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        φ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
          (fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) p) =
      ∑ q : LatticePlaquette (Fin d → ZMod P) (Fin d),
        φ (plaquetteHolonomy (Pi.single · 1) U q) := by
  refine Fintype.sum_equiv
    (LatticePlaquette.congrSite (cubicQuotientEquiv (fun _ ↦ P) hΓ).toEquiv) _ _ fun p ↦ ?_
  simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply,
    cubicQuotientEquiv_add_single, LatticePlaquette.congrSite_apply]
  rfl

omit [Group G] [MeasurableInv G] in
/-- The relabelling `U ↦ U(ψ ·)` of the link variables along the identification `ψ` of the sites
preserves the product of a prior. -/
theorem measurePreserving_comp_cubicQuotientEquiv_pi
    (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ) (ν : Measure G) [SigmaFinite ν] :
    MeasurePreserving (fun (U : LatticeLink (Fin d → ZMod P) (Fin d) → G)
        (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ↦
          U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
  measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν)
    (LatticeLink.congr (cubicQuotientEquiv (fun _ ↦ P) hΓ).toEquiv (Equiv.refl (Fin d))).symm
    (MeasurableEquiv.refl G) fun _ ↦ MeasurePreserving.id ν

/-- **The Osterwalder–Seiler bound of `(ℤ/P)ᵈ` transported to the torus `ℤᵈ ⧸ Γ`**: if the
weighted reflected forms `∫ conj (F (g U)) F U e^{β ∑ₚ Re tr ρ(U_p)}` of the cubic isometry `g`
are nonnegative on the bounded observables of a set `Hc` of links of `(ℤ/P)ᵈ`, those of the torus
isometry `g` are nonnegative on the bounded observables of every set of torus links that the
identification maps into `Hc` (change of variables `U ↦ U(ψ ·)`). -/
theorem integral_conj_quotientIsometry_mul_mul_exp_re_trace_nonneg_of_cubic [MeasurableMul₂ G]
    {n : Type*} [Fintype n] [DecidableEq n] {ν : Measure G} [SigmaFinite ν]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ P).ker = Γ) (g : periodStabilizer Γ)
    (ρ : G →* unitaryGroup n ℂ) (β : ℝ) {Hc : Set (LatticeLink (Fin d → ZMod P) (Fin d))}
    {Ht : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hH : ∀ l ∈ Ht, (⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod P) (Fin d)) ∈ Hc)
    (hc : ∀ F : (LatticeLink (Fin d → ZMod P) (Fin d) → G) → ℂ, Measurable F → DependsOn F Hc →
      ∀ C : ℝ, (∀ U, ‖F U‖ ≤ C) →
      0 ≤ ∫ U, conj (F ((latticeIsometry G (ZMod P) (g : AffineSignedPerm (Fin d))).toFun U)) *
        F U * (Real.exp (β * ∑ q : LatticePlaquette (Fin d → ZMod P) (Fin d),
          RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U q) : Matrix n n ℂ))) : ℂ)
        ∂Measure.pi fun _ ↦ ν)
    {F : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℂ} (hF : Measurable F)
    (hFd : DependsOn F Ht) {C : ℝ} (hC : ∀ V, ‖F V‖ ≤ C) :
    0 ≤ ∫ V, conj (F ((quotientIsometry Γ G g).toFun V)) * F V *
      (Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) V p) :
          Matrix n n ℂ))) : ℂ) ∂Measure.pi fun _ ↦ ν := by
  have hT := measurePreserving_comp_cubicQuotientEquiv_pi hΓ ν
  have key := hc (fun U ↦ F fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩)
    (hF.comp hT.measurable) (fun U U' h ↦ hFd fun l hl ↦ h _ (hH l hl)) C fun U ↦ hC _
  have hpt : ∀ U : LatticeLink (Fin d → ZMod P) (Fin d) → G,
      conj (F ((quotientIsometry Γ G g).toFun
          fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩)) *
          F (fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) *
          (Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
            RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
              (fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) p) :
                Matrix n n ℂ))) : ℂ) =
        conj (F fun l ↦ (latticeIsometry G (ZMod P) (g : AffineSignedPerm (Fin d))).toFun U
            ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) *
          F (fun l ↦ U ⟨cubicQuotientEquiv (fun _ ↦ P) hΓ l.site, l.dir⟩) *
          (Real.exp (β * ∑ q : LatticePlaquette (Fin d → ZMod P) (Fin d),
            RCLike.re (trace (ρ (plaquetteHolonomy (Pi.single · 1) U q) : Matrix n n ℂ))) : ℂ) :=
    fun U ↦ by
      rw [toFun_quotientIsometry_comp_cubicQuotientEquiv hΓ g U,
        sum_apply_plaquetteHolonomy_comp_cubicQuotientEquiv hΓ
          (fun x ↦ RCLike.re (trace (ρ x : Matrix n n ℂ))) U]
  have h := hT.integral_comp' (f := MeasurableEquiv.arrowCongr'
    (LatticeLink.congr (cubicQuotientEquiv (fun _ ↦ P) hΓ).toEquiv (Equiv.refl (Fin d))).symm
      (MeasurableEquiv.refl G))
    fun V ↦ conj (F ((quotientIsometry Γ G g).toFun V)) * F V *
      (Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) V p) :
          Matrix n n ℂ))) : ℂ)
  rw [← h]
  exact key.trans_eq (integral_congr_ae (ae_of_all _ fun U ↦ (hpt U).symm))

end Quotient

/-! ### The closed halves of the coordinate faces of a cubic torus -/

section Halves

variable {d N : ℕ} [NeZero N] {Γ : AddSubgroup (Fin d → ℤ)}

/-- `2c + j`, `j ∈ {0, 1}`, reduced mod `4N` is `j` plus twice `c` reduced mod `2N`. -/
theorem _root_.ZMod.val_intCast_two_mul_add (c : ℤ) {j : ℕ} (hj : j < 2) :
    ((2 * c + j : ℤ) : ZMod (2 * (2 * N))).val = 2 * (c : ZMod (2 * N)).val + j := by
  have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := ZMod.val_intCast (n := 2 * (2 * N)) (2 * c + j)
  have h2 := ZMod.val_intCast (n := 2 * N) c
  rw [show (((2 * (2 * N) : ℕ) : ℤ)) = 2 * (2 * N) by push_cast; ring] at h1
  rw [show (((2 * N : ℕ) : ℤ)) = 2 * N by push_cast; ring] at h2
  have hr0 : 0 ≤ c % (2 * N : ℤ) := Int.emod_nonneg _ (by omega)
  have hr1 : c % (2 * N : ℤ) < 2 * N := Int.emod_lt_of_pos _ (by omega)
  have hc : 2 * c + j = (2 * (c % (2 * N : ℤ)) + j) + 2 * (2 * N) * (c / (2 * N : ℤ)) := by
    have := Int.emod_add_mul_ediv c (2 * N : ℤ)
    linear_combination 2 * this.symm
  have key : (2 * c + j) % (2 * (2 * N : ℤ)) = 2 * (c % (2 * N : ℤ)) + j := by
    rw [hc, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (a := 2 * (c % (2 * N : ℤ)) + j) (b := 2 * (2 * N)) (by omega)
        (by omega)]
  rw [key, ← h2] at h1
  omega

variable (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {μ : Fin d}
  {hΓ' : ∀ γ ∈ Γ, (2 * (2 * N : ℕ) : ℤ) ∣
    2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ)}

include hΓ in
/-- **The closed half of the bond face `2 x_μ = -1`** of the torus `ℤᵈ ⧸ 2Nℤᵈ` is the closed
half `0 ≤ x_μ ≤ N - 1` of `(ℤ/2N)ᵈ`. -/
theorem mem_mirrorPosHalf_single_neg_one_iff {x : (Fin d → ℤ) ⧸ Γ} :
    x ∈ mirrorPosHalf (Pi.single μ 1) (-1) hΓ' ↔
      (cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ x μ).val < N := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change (mirrorCoord (Pi.single μ 1) (-1) hΓ' (y : (Fin d → ℤ) ⧸ Γ)).val ≤ 2 * N ↔ _
    rw [mirrorCoord_single_mk, cubicQuotientEquiv_mk, cubicProjHom_apply,
      show 2 * y μ - -1 = 2 * y μ + ((1 : ℕ) : ℤ) by push_cast; ring,
      ZMod.val_intCast_two_mul_add _ (by norm_num)]
    omega

include hΓ in
/-- **The closed half of the site face `x_μ = 0`** of the torus `ℤᵈ ⧸ 2Nℤᵈ` is the closed slab
`0 ≤ x_μ ≤ N` of `(ℤ/2N)ᵈ`. -/
theorem mem_mirrorPosHalf_single_zero_iff {x : (Fin d → ℤ) ⧸ Γ} :
    x ∈ mirrorPosHalf (Pi.single μ 1) 0 hΓ' ↔
      (cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ x μ).val ≤ N := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change (mirrorCoord (Pi.single μ 1) 0 hΓ' (y : (Fin d → ℤ) ⧸ Γ)).val ≤ 2 * N ↔ _
    rw [mirrorCoord_single_mk, cubicQuotientEquiv_mk, cubicProjHom_apply,
      show 2 * y μ - 0 = 2 * y μ + ((0 : ℕ) : ℤ) by push_cast; ring,
      ZMod.val_intCast_two_mul_add _ (by norm_num)]
    omega

include hΓ in
/-- **At `N = 1` the closed half of the site face `x_μ = 0` is the whole torus** `ℤᵈ ⧸ 2ℤᵈ`. -/
theorem mem_mirrorPosHalf_single_zero_of_eq_one (hN : N = 1) (x : (Fin d → ℤ) ⧸ Γ) :
    x ∈ mirrorPosHalf (Pi.single μ 1) 0 hΓ' := by
  rw [mem_mirrorPosHalf_single_zero_iff hΓ]
  have h : (cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ x μ).val < 2 * N := ZMod.val_lt _
  omega

/-- The links of the closed half of the bond face `2 x_μ = -1` of the torus are links of the
closed half `0 ≤ x_μ ≤ N - 1` of `(ℤ/2N)ᵈ` (both ends there). -/
theorem val_lt_of_mem_mirrorPosLinks_single_neg_one {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    (hl : l ∈ mirrorPosLinks (Pi.single μ 1) (-1) hΓ') :
    (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈
      {c | (c.site μ).val < N ∧
        ((c.site + Pi.single c.dir 1 : Fin d → ZMod (2 * N)) μ).val < N} := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨(mem_mirrorPosHalf_single_neg_one_iff hΓ).1 h1, ?_⟩
  change ((cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site + Pi.single l.dir 1 :
    Fin d → ZMod (2 * N)) μ).val < N
  rw [← cubicQuotientEquiv_add_single hΓ]
  exact (mem_mirrorPosHalf_single_neg_one_iff hΓ).1 h2

/-- The links of the closed half of the site face `x_μ = 0` of the torus are links of the closed
slab `0 ≤ x_μ ≤ N` of `(ℤ/2N)ᵈ`, for `N > 1`: a `μ`-link of the slab starts below `N`. (At
`N = 1` the closed half is the whole torus, `mem_mirrorPosHalf_single_zero_of_eq_one`.) -/
theorem val_le_of_mem_mirrorPosLinks_single_zero (hN : 1 < N)
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    (hl : l ∈ mirrorPosLinks (Pi.single μ 1) 0 hΓ') :
    (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈
      {c | (c.site μ).val ≤ N ∧ (c.dir = μ → (c.site μ).val < N)} := by
  obtain ⟨h1, h2⟩ := hl
  have h1' := (mem_mirrorPosHalf_single_zero_iff hΓ).1 h1
  refine ⟨h1', fun hdir ↦ ?_⟩
  change l.dir = μ at hdir
  change (cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site μ).val < N
  have h2' := (mem_mirrorPosHalf_single_zero_iff hΓ).1 h2
  rw [cubicQuotientEquiv_add_single, hdir, Pi.add_apply, Pi.single_eq_same,
    ZMod.val_add_one_eq_ite] at h2'
  split_ifs at h2' <;> omega

end Halves

/-! ### The face reflections conjugated by the translations along the normal -/

section Translations

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableInv G] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}

/-- **A translation along the normal conjugates the face reflections**: `R_{m+2c} τ = τ R_m`,
`τ` the translation by `c e_μ` (`faceReflection_mul_faceReflection`). -/
theorem faceReflection_add_two_mul_mul (m c : ℤ) :
    faceReflection μ hsplit (m + 2 * c) *
        ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
          inl_mem_periodStabilizer _⟩ =
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
          inl_mem_periodStabilizer _⟩ * faceReflection μ hsplit m := by
  have h1 := faceReflection_mul_faceReflection (hsplit := hsplit) (m + c) m
  have h2 := faceReflection_mul_faceReflection (hsplit := hsplit) (m + 2 * c) (m + c)
  rw [show m + c - m = c by ring] at h1
  rw [show m + 2 * c - (m + c) = c by ring] at h2
  conv_lhs => rw [← h1]
  rw [← mul_assoc, h2]

/-- The face reflections conjugated by the translation by `c e_μ`, on the gauge fields. -/
theorem toFun_quotientIsometry_faceReflection_add_two_mul (m c : ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G (faceReflection μ hsplit (m + 2 * c))).toFun
        ((quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
          inl_mem_periodStabilizer _⟩).toFun U) =
      (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
          inl_mem_periodStabilizer _⟩).toFun
        ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U) := by
  have h := congrArg (fun g ↦ (quotientIsometry Γ G g).toFun U)
    (faceReflection_add_two_mul_mul (hsplit := hsplit) m c)
  simpa only [map_mul, Transformation.mul_def, Transformation.comp_toFun] using h

/-- **The face reflections are involutions on the gauge fields.** -/
theorem toFun_quotientIsometry_faceReflection_toFun (m : ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U) = U := by
  have h := congrArg (fun g ↦ (quotientIsometry Γ G g).toFun U)
    (faceReflection_mul_self (hsplit := hsplit) m)
  simpa only [map_mul, map_one, Transformation.mul_def, Transformation.comp_toFun,
    Transformation.one_def, Transformation.id_toFun] using h

/-- A translation of the torus moves the links by its vector. -/
theorem quotientIsometry_inl_sites (v : Fin d → ℤ) (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩).sites l = ⟨l.site + (v : (Fin d → ℤ) ⧸ Γ), l.dir⟩ := by
  obtain ⟨x, ν⟩ := l
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    simp [quotientIsometry_apply, cubicalTransformation, linkMap_apply, edgeLink,
      periodStabilizer_smul_mk, add_comm]

/-- **The translations act on every prior**: their spins are trivial. -/
theorem measurePreserving_quotientIsometry_inl_spin (ν : Measure G) (v : Fin d → ℤ)
    (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    MeasurePreserving ((quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩).spin l) ν ν := by
  have h : (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩).spin l = MeasurableEquiv.refl G := by
    simp [quotientIsometry_apply, cubicalTransformation]
  rw [h]
  exact MeasurePreserving.id ν

/-- **Every lattice isometry acts on an inversion-invariant prior** (Haar measure of a compact
group): the spins invert or fix the transports. -/
theorem measurePreserving_quotientIsometry_spin (ν : Measure G) [ν.IsInvInvariant]
    (g : periodStabilizer Γ) (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    MeasurePreserving ((quotientIsometry Γ G g).spin l) ν ν := by
  rw [quotientIsometry_apply]
  exact measurePreserving_cubicalTransformation_spin _ _ _ _ ν l

variable {P : ℕ} {hΓ' : ∀ γ ∈ Γ, (2 * P : ℤ) ∣
  2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ)}

/-- The translation by `c e_μ` carries the mirror coordinate of the face `m` to that of `m + 2c`. -/
theorem mirrorCoord_single_add_two_mul (m c : ℤ) (x : (Fin d → ℤ) ⧸ Γ) :
    mirrorCoord (Pi.single μ 1) (m + 2 * c) hΓ'
        (x + ((c • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      mirrorCoord (Pi.single μ 1) m hΓ' x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, mirrorCoord_single_mk, mirrorCoord_single_mk]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring

omit [MeasurableInv G] in
/-- The translation by `c e_μ` pulls the closed half of the face `m + 2c` back onto that of `m`. -/
theorem sites_preimage_mirrorPosLinks_add_two_mul [MeasurableInv G] (m c : ℤ) :
    (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩).sites ⁻¹'
        mirrorPosLinks (Pi.single μ 1) (m + 2 * c) hΓ' ⊆
      mirrorPosLinks (Pi.single μ 1) m hΓ' := by
  rintro ⟨x, ν⟩ ⟨h1, h2⟩
  rw [quotientIsometry_inl_sites] at h1 h2
  refine ⟨?_, ?_⟩
  · simpa only [mirrorPosHalf, Set.mem_ofPred_eq, mirrorCoord_single_add_two_mul] using h1
  · rw [add_right_comm] at h2
    simpa only [mirrorPosHalf, Set.mem_ofPred_eq, mirrorCoord_single_add_two_mul] using h2

/-- **Reflection positivity moves along the normal**: for a law of the torus invariant under the
translation by `c e_μ`, reflection positivity at the face `2 x_μ = m` on a set `S` of links gives
it at the face `2 x_μ = m + 2c` on every set `S'` that the translation pulls back into `S`
(`RandomField.IsReflectionPositive.conj`; the closed halves:
`sites_preimage_mirrorPosLinks_add_two_mul`, `sites_preimage_mirrorStripLinks_add_two_mul`). -/
theorem isReflectionPositive_faceReflection_add_two_mul
    {ϱ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)} (m c : ℤ)
    (hτ : MeasurePreserving (quotientIsometry Γ G
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩).toFun ϱ ϱ)
    {S S' : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hS : (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
      inl_mem_periodStabilizer _⟩).sites ⁻¹' S' ⊆ S)
    (h : RandomField.IsReflectionPositive ϱ
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun S) :
    RandomField.IsReflectionPositive ϱ
      (quotientIsometry Γ G (faceReflection μ hsplit (m + 2 * c))).toFun S' :=
  h.conj hτ (Transformation.measurable_toFun _)
    (fun U ↦ toFun_quotientIsometry_faceReflection_add_two_mul m c U) hS

end Translations

/-! ### The closed halves by lifts: YM4/LP's convention -/

section Strip

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

variable (Γ) in
/-- **The links of the torus `ℤᵈ ⧸ Γ` with a lift in a closed strip**
`0 ≤ (2/|n|²) n·y − m ≤ H` of `ℤᵈ` (YM4/LP L352–355: "On a torus a half-space link must have a
lift lying wholly in the corresponding closed strip. This geometric convention distinguishes the
two links of a shortest periodic circle"); at `H` the normal half period it is LP's closed half of
the cut `m`. -/
def mirrorStripLinks (n : Fin d → ℤ) (m H : ℤ) : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :=
  (fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
    (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))) ''
    {l | ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      0 ≤ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ∧ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ H}

/-- **A link of the closed positive half of `mirror n m` in `ℤᵈ` of height at most `H` gives a
link of the strip** (the torus links of a lifted test, LP L1094–1097). -/
theorem mk_mem_mirrorStripLinks {n : Fin d → ℤ} {m H : ℤ} {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : l ∈ mirrorHalfLinks n m)
    (hle : ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ H) :
    (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈
      mirrorStripLinks Γ n m H := by
  refine ⟨l, fun y hy ↦ ⟨?_, hle y hy⟩, rfl⟩
  have h0 : 0 ≤ mirrorFunctional n m (fun i ↦ (y i : ℝ)) := by
    rcases hy with rfl | rfl
    exacts [hl.1, hl.2]
  rwa [mirrorFunctional_intCast, Int.cast_nonneg_iff] at h0

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Fin d}
  {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}

/-- The translation by `c e_μ` pulls the strip of the face `m + 2c` back onto that of `m`. -/
theorem sites_preimage_mirrorStripLinks_add_two_mul (m c H : ℤ) :
    (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (c • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩).sites ⁻¹'
        mirrorStripLinks Γ (Pi.single μ 1) (m + 2 * c) H ⊆
      mirrorStripLinks Γ (Pi.single μ 1) m H := by
  rintro ⟨x, ν⟩ ⟨⟨y', ν'⟩, hl', hll'⟩
  rw [quotientIsometry_inl_sites] at hll'
  obtain ⟨h1, h2⟩ := LatticeLink.mk.inj hll'
  refine ⟨⟨y' - c • Pi.single μ 1, ν'⟩, fun y hy ↦ ?_, ?_⟩
  · have key (z : Fin d → ℤ) :
        2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ (z - c • Pi.single μ 1)) -
          m = 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ z) - (m + 2 * c) := by
      rw [two_div_mul_single_dotProduct, two_div_mul_single_dotProduct]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    rcases hy with rfl | rfl
    · rw [key]
      exact hl' _ (Set.mem_insert _ _)
    · rw [show y' - c • Pi.single μ 1 + Pi.single ν' 1 =
        (y' + Pi.single ν' 1) - c • Pi.single μ 1 by abel, key]
      exact hl' _ (Set.mem_insert_of_mem _ rfl)
  · dsimp only at h1 h2 ⊢
    rw [QuotientAddGroup.mk_sub, h1, h2, add_sub_cancel_right]

/-- The face reflection on the links: `⟨x, ν⟩ ↦ ⟨R x, ν⟩`, and `⟨x, μ⟩ ↦ ⟨R x − e_μ, μ⟩`. -/
theorem quotientIsometry_faceReflection_sites (m : ℤ)
    (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    (quotientIsometry Γ G (faceReflection μ hsplit m)).sites l =
      if l.dir = μ then ⟨faceReflection μ hsplit m • l.site -
        ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), μ⟩
      else ⟨faceReflection μ hsplit m • l.site, l.dir⟩ := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hr : (faceReflection μ hsplit m : AffineSignedPerm (Fin d)).right =
      SemidirectProduct.inl (Pi.mulSingle μ (-1)) :=
    SignedPerm.reflection_single μ (dotProduct_single_self_dvd_two μ)
  obtain ⟨x, ν⟩ := l
  rw [quotientIsometry_apply]
  by_cases hν : ν = μ
  · subst hν
    simp [cubicalTransformation, linkMap_apply, edgeLink, hr, h1]
  · simp [cubicalTransformation, linkMap_apply, edgeLink, hr, hν, Pi.mulSingle_apply]

/-- **The face reflection exchanges the two closed halves** (strips of height `H` on either side
of the face `2 x_μ = m`). -/
theorem sites_preimage_mirrorStripLinks_faceReflection (m H : ℤ) :
    (quotientIsometry Γ G (faceReflection μ hsplit m)).sites ⁻¹'
        mirrorStripLinks Γ (Pi.single μ 1) m H ⊆
      mirrorStripLinks Γ (Pi.single μ 1) (m - H) H := by
  rintro ⟨x, ν⟩ ⟨⟨y', ν'⟩, hl', hll'⟩
  induction x using QuotientAddGroup.induction_on with
  | H y₀ =>
  set R : (Fin d → ℤ) → Fin d → ℤ := fun z ↦ z + (m - 2 * z μ) • Pi.single μ 1 with hRdef
  have hRμ (z : Fin d → ℤ) : R z μ = m - z μ := by
    simp only [hRdef, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  have hRmk (z : Fin d → ℤ) : faceReflection μ hsplit m • (z : (Fin d → ℤ) ⧸ Γ) = (R z : _) :=
    faceReflection_smul_mk m z
  have hRR (z : Fin d → ℤ) : faceReflection μ hsplit m • (R z : (Fin d → ℤ) ⧸ Γ) = z := by
    rw [← hRmk, smul_smul, faceReflection_mul_self, one_smul]
  have hh (z : Fin d → ℤ) :
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ R z) - (m - H) =
        H - (2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ z) - m) := by
    rw [two_div_mul_single_dotProduct, two_div_mul_single_dotProduct, hRμ]
    ring
  have hb (z : Fin d → ℤ) (hz : 0 ≤ 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) *
      (Pi.single μ 1 ⬝ᵥ z) - m ∧ 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) *
        (Pi.single μ 1 ⬝ᵥ z) - m ≤ H) :
      0 ≤ 2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ R z) - (m - H) ∧
        2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ R z) - (m - H) ≤ H := by
    rw [hh]
    constructor <;> linarith [hz.1, hz.2]
  have hy₁ := hl' _ (Set.mem_insert _ _)
  have hy₂ := hl' _ (Set.mem_insert_of_mem _ rfl)
  rw [quotientIsometry_faceReflection_sites] at hll'
  dsimp only at hll' hy₁ hy₂
  split_ifs at hll' with hν
  · obtain ⟨h1, h2⟩ := LatticeLink.mk.inj hll'
    have hshift : R (y' + Pi.single μ 1) + Pi.single μ 1 = R y' := by
      funext i
      rcases eq_or_ne i μ with rfl | hi
      · simp only [hRdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        ring
      · simp [hRdef, hi]
    refine ⟨⟨R (y' + Pi.single μ 1), μ⟩, fun y hy ↦ ?_, LatticeLink.ext ?_ hν.symm⟩
    · rcases hy with rfl | rfl
      · rw [h2] at hy₂
        exact hb _ hy₂
      · dsimp only
        rw [hshift]
        exact hb _ hy₁
    · dsimp only
      rw [← hRmk, QuotientAddGroup.mk_add, h1, sub_add_cancel, smul_smul,
        faceReflection_mul_self, one_smul]
  · obtain ⟨h1, h2⟩ := LatticeLink.mk.inj hll'
    have hshift : R y' + Pi.single ν 1 = R (y' + Pi.single ν 1) := by
      funext i
      rcases eq_or_ne i μ with rfl | hi
      · simp [hRdef, Ne.symm hν]
      · simp [hRdef, hi]
    refine ⟨⟨R y', ν⟩, fun y hy ↦ ?_, LatticeLink.ext ?_ rfl⟩
    · rcases hy with rfl | rfl
      · exact hb _ hy₁
      · dsimp only
        rw [hshift]
        rw [h2] at hy₂
        exact hb _ hy₂
    · dsimp only
      rw [← hRmk, h1, smul_smul, faceReflection_mul_self, one_smul]

variable {N : ℕ} [NeZero N] (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ)

/-- **The strip `0 ≤ 2 y_μ + 1 ≤ 2N` of the bond face `2 x_μ = -1`** is read by
`ℤᵈ ⧸ 2Nℤᵈ ≃ (ℤ/2N)ᵈ` in the closed half `0 ≤ x_μ ≤ N - 1` of `(ℤ/2N)ᵈ`, for every `N ≥ 1`. -/
theorem val_lt_of_mem_mirrorStripLinks_single_neg_one
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    (hl : l ∈ mirrorStripLinks Γ (Pi.single μ 1) (-1) (2 * N)) :
    (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈
      {c | (c.site μ).val < N ∧
        ((c.site + Pi.single c.dir 1 : Fin d → ZMod (2 * N)) μ).val < N} := by
  obtain ⟨l', hl', rfl⟩ := hl
  have key : ∀ y ∈ ({l'.site, l'.site + Pi.single l'.dir 1} : Set (Fin d → ℤ)),
      ((y μ : ℤ) : ZMod (2 * N)).val < N := fun y hy ↦ by
    obtain ⟨h0, h1⟩ := hl' y hy
    rw [two_div_mul_single_dotProduct] at h0 h1
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hv := ZMod.val_intCast (n := 2 * N) (y μ)
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)] at hv
    omega
  refine ⟨key _ (Set.mem_insert _ _), ?_⟩
  change ((cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ (l'.site : (Fin d → ℤ) ⧸ Γ) +
    Pi.single l'.dir 1 : Fin d → ZMod (2 * N)) μ).val < N
  rw [← cubicQuotientEquiv_add_single hΓ, ← QuotientAddGroup.mk_add]
  exact key _ (Set.mem_insert_of_mem _ rfl)

/-- **The strip `0 ≤ 2 y_μ ≤ 2N` of the site face `x_μ = 0`** is read by
`ℤᵈ ⧸ 2Nℤᵈ ≃ (ℤ/2N)ᵈ` in the closed slab `0 ≤ x_μ ≤ N` of `(ℤ/2N)ᵈ` (a `μ`-link starting below
`N`), for every `N ≥ 1`. -/
theorem val_le_of_mem_mirrorStripLinks_single_zero
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    (hl : l ∈ mirrorStripLinks Γ (Pi.single μ 1) 0 (2 * N)) :
    (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈
      {c | (c.site μ).val ≤ N ∧ (c.dir = μ → (c.site μ).val < N)} := by
  obtain ⟨l', hl', rfl⟩ := hl
  have hval : ∀ y ∈ ({l'.site, l'.site + Pi.single l'.dir 1} : Set (Fin d → ℤ)),
      (((y μ : ℤ) : ZMod (2 * N)).val : ℤ) = y μ ∧ y μ ≤ N := fun y hy ↦ by
    obtain ⟨h0, h1⟩ := hl' y hy
    rw [two_div_mul_single_dotProduct] at h0 h1
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hv := ZMod.val_intCast (n := 2 * N) (y μ)
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)] at hv
    exact ⟨hv, by omega⟩
  obtain ⟨hv1, hle1⟩ := hval _ (Set.mem_insert _ _)
  refine ⟨?_, fun hdir ↦ ?_⟩
  · change ((l'.site μ : ℤ) : ZMod (2 * N)).val ≤ N
    omega
  · change l'.dir = μ at hdir
    change ((l'.site μ : ℤ) : ZMod (2 * N)).val < N
    obtain ⟨-, hle2⟩ := hval _ (Set.mem_insert_of_mem _ rfl)
    rw [Pi.add_apply, hdir, Pi.single_eq_same] at hle2
    omega

end Strip

/-! ### The Wilson law of the cubic torus at its coordinate faces -/

section Wilson

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n]
  [DecidableEq n] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}

/-- **The Wilson law of a torus is invariant under its lattice isometries** whose spins preserve
the prior (every isometry for an inversion-invariant prior,
`measurePreserving_quotientIsometry_spin`; every translation for every prior,
`measurePreserving_quotientIsometry_inl_spin`), for every measurable plaquette action invariant
under conjugation and inversion (`sum_apply_plaquetteHolonomy_cubicalTransformation`). -/
theorem measurePreserving_quotientIsometry_wilsonMeasure (g : periodStabilizer Γ)
    (ν : Measure G) [SigmaFinite ν]
    (hν : ∀ l, MeasurePreserving ((quotientIsometry Γ G g).spin l) ν ν) {φ : G → ℝ}
    (hφm : Measurable φ) (hconj : ∀ c g, φ (c * g * c⁻¹) = φ g) (hinv : ∀ g, φ g⁻¹ = φ g) :
    MeasurePreserving (quotientIsometry Γ G g).toFun
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ)
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ) :=
  ((quotientIsometry Γ G g).measurePreserving_pi hν).withDensity_of_comp_eq
    (ENNReal.measurable_ofReal.comp ((measurable_wilsonWeight _ hφm _).div_const _))
    fun U ↦ by
      rw [wilsonWeight, wilsonWeight, quotientIsometry_apply,
        sum_apply_plaquetteHolonomy_cubicalTransformation
          (fun x i ↦ periodStabilizer_smul_add_single g x i) hconj hinv]

omit [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- Wilson's plaquette action `β (n − Re tr ρ)` is a class function. -/
theorem wilsonAction_conj (ρ : G →* unitaryGroup n ℂ) (β : ℝ) (c g : G) :
    β * (Fintype.card n - RCLike.re (trace (ρ (c * g * c⁻¹) : Matrix n n ℂ))) =
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) := by
  rw [re_trace_conj]

/-- **The Wilson law of a torus is invariant under its translations.** -/
theorem measurePreserving_quotientIsometry_inl_wilsonMeasure (ν : Measure G) [SigmaFinite ν]
    (v : Fin d → ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β : ℝ) :
    MeasurePreserving (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
        inl_mem_periodStabilizer _⟩).toFun
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
  measurePreserving_quotientIsometry_wilsonMeasure _ ν
    (measurePreserving_quotientIsometry_inl_spin ν v) (measurable_wilsonPlaquetteAction ρ hρ β)
    (wilsonAction_conj ρ β) (wilsonAction_inv ρ β)

variable {N : ℕ} [NeZero N]

/-- **Reflection positivity at the bond face `2 x_μ = -1` of `ℤᵈ ⧸ 2Nℤᵈ`** on every set of torus
links that the identification `ℤᵈ ⧸ 2Nℤᵈ ≃ (ℤ/2N)ᵈ` maps into the closed half `0 ≤ x_μ ≤ N - 1`
(the link reflection `integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg` of `(ℤ/2N)ᵈ`,
transported). -/
theorem isReflectionPositive_wilsonMeasure_faceReflection_neg_one {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ)
    {S : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hS : ∀ l ∈ S, (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈ {c | (c.site μ).val < N ∧
        ((c.site + Pi.single c.dir 1 : Fin d → ZMod (2 * N)) μ).val < N})
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit (-1))).toFun S := by
  have hθ : (latticeIsometry G (ZMod (2 * N))
      (faceReflection μ hsplit (-1) : AffineSignedPerm (Fin d))).toFun = gaugeReflAt N μ :=
    funext fun U ↦ (gaugeReflAt_eq_latticeIsometry_toFun μ _ U).symm
  refine isReflectionPositive_wilsonMeasure_of_integral_nonneg _ ρ hρ β fun F hF hFd C hC ↦ ?_
  refine integral_conj_quotientIsometry_mul_mul_exp_re_trace_nonneg_of_cubic hΓ _ ρ β hS
    (fun F' hF' hF'd C' hC' ↦ ?_) hF hFd hC
  rw [hθ]
  exact integral_conj_gaugeReflAt_mul_mul_exp_re_trace_nonneg (𝕜 := ℂ) μ ρ hρ hβ hF' hF'd hC'

/-- **Reflection positivity at the site face `x_μ = 0` of `ℤᵈ ⧸ 2Nℤᵈ`** on every set of torus
links that the identification `ℤᵈ ⧸ 2Nℤᵈ ≃ (ℤ/2N)ᵈ` maps into the closed slab `0 ≤ x_μ ≤ N` (the
site reflection `integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg` of `(ℤ/2N)ᵈ`,
transported). -/
theorem isReflectionPositive_wilsonMeasure_faceReflection_zero {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ)
    {S : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hS : ∀ l ∈ S, (⟨cubicQuotientEquiv (fun _ ↦ 2 * N) hΓ l.site, l.dir⟩ :
      LatticeLink (Fin d → ZMod (2 * N)) (Fin d)) ∈
        {c | (c.site μ).val ≤ N ∧ (c.dir = μ → (c.site μ).val < N)})
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit 0)).toFun S := by
  have hθ : (latticeIsometry G (ZMod (2 * N))
      (faceReflection μ hsplit 0 : AffineSignedPerm (Fin d))).toFun = gaugeHatReflAt N μ :=
    funext fun U ↦ (gaugeHatReflAt_eq_latticeIsometry_toFun μ _ U).symm
  refine isReflectionPositive_wilsonMeasure_of_integral_nonneg _ ρ hρ β fun F hF hFd C hC ↦ ?_
  refine integral_conj_quotientIsometry_mul_mul_exp_re_trace_nonneg_of_cubic hΓ _ ρ β hS
    (fun F' hF' hF'd C' hC' ↦ ?_) hF hFd hC
  rw [hθ]
  exact integral_conj_gaugeHatReflAt_mul_mul_exp_re_trace_nonneg (𝕜 := ℂ) μ ρ hρ hβ hF' hF'd hC'

/-- **YM4/LP Proposition `prop:lp-finite-rp` at the coordinate cuts of the cubic tori, with LP's
closed halves** (`YM4/LP/YM4_LP.tex` L363–373; the halves by lifts, L352–355; "Coordinate cuts
allow all `z ≥ 1`", L361): for every `N ≥ 1`, `β ≥ 0`, a unitary `ρ` and a left-invariant
probability prior, the Wilson law of `ℤᵈ ⧸ 2Nℤᵈ` is reflection positive at the face
`2 x_μ = m`, site or bond, on the bounded Borel observables of the links with a lift in the
closed strip `0 ≤ 2 y_μ − m ≤ 2N`. -/
theorem isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (m : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      (mirrorStripLinks Γ (Pi.single μ 1) m (2 * N)) := by
  obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' m
  · have h := isReflectionPositive_faceReflection_add_two_mul (hsplit := hsplit) 0 c
      (measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
      (S' := mirrorStripLinks Γ (Pi.single μ 1) (0 + 2 * c) (2 * N))
      (sites_preimage_mirrorStripLinks_add_two_mul 0 c _)
      (isReflectionPositive_wilsonMeasure_faceReflection_zero hΓ
        (fun _ hl ↦ val_le_of_mem_mirrorStripLinks_single_zero hΓ hl) ρ hρ hβ)
    rwa [zero_add] at h
  · have h := isReflectionPositive_faceReflection_add_two_mul (hsplit := hsplit) (-1) (c + 1)
      (measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
      (S' := mirrorStripLinks Γ (Pi.single μ 1) (-1 + 2 * (c + 1)) (2 * N))
      (sites_preimage_mirrorStripLinks_add_two_mul (-1) (c + 1) _)
      (isReflectionPositive_wilsonMeasure_faceReflection_neg_one hΓ
        (fun _ hl ↦ val_lt_of_mem_mirrorStripLinks_single_neg_one hΓ hl) ρ hρ hβ)
    rwa [show -1 + 2 * (c + 1) = 2 * c + 1 by ring] at h

/-- **`prop:lp-finite-rp` on the other closed half** (LP: "on either closed half"): the strip
`-2N ≤ 2 y_μ − m ≤ 0` below the face `2 x_μ = m` is the strip above the face `m − 2N`, whose
reflection on the torus is the same (`quotientIsometry_faceReflection_add`). -/
theorem isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks_sub {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (m : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      (mirrorStripLinks Γ (Pi.single μ 1) (m - 2 * N) (2 * N)) := by
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h ⊢
    exact h
  have h := isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks (ν := ν)
    (hsplit := hsplit) hΓ (m - 2 * N) ρ hρ hβ
  rwa [← quotientIsometry_faceReflection_add hP, sub_add_cancel] at h

/-- **Reflection positivity of the Wilson law of `ℤᵈ ⧸ 2Nℤᵈ` at every coordinate face, on the
closed half `mirrorPosLinks`**, for `N > 1` (at `N = 1` the closed half of a site face is the whole
torus, `mem_mirrorPosHalf_single_zero_of_eq_one`; LP's halves by lifts:
`isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks`). -/
theorem isReflectionPositive_wilsonMeasure_faceReflection {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (hN : 1 < N) (m : ℤ)
    {hΓ' : ∀ γ ∈ Γ, (2 * (2 * N : ℕ) : ℤ) ∣
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ)}
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) :
    RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      (mirrorPosLinks (Pi.single μ 1) m hΓ') := by
  obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' m
  · have h := isReflectionPositive_faceReflection_add_two_mul (hsplit := hsplit) 0 c
      (measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
      (S' := mirrorPosLinks (Pi.single μ 1) (0 + 2 * c) hΓ')
      (sites_preimage_mirrorPosLinks_add_two_mul 0 c)
      (isReflectionPositive_wilsonMeasure_faceReflection_zero hΓ
        (fun _ hl ↦ val_le_of_mem_mirrorPosLinks_single_zero hΓ hN hl) ρ hρ hβ)
    rwa [zero_add] at h
  · have h := isReflectionPositive_faceReflection_add_two_mul (hsplit := hsplit) (-1) (c + 1)
      (measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
      (S' := mirrorPosLinks (Pi.single μ 1) (-1 + 2 * (c + 1)) hΓ')
      (sites_preimage_mirrorPosLinks_add_two_mul (-1) (c + 1))
      (isReflectionPositive_wilsonMeasure_faceReflection_neg_one hΓ
        (fun _ hl ↦ val_lt_of_mem_mirrorPosLinks_single_neg_one hΓ hl) ρ hρ hβ)
    rwa [show -1 + 2 * (c + 1) = 2 * c + 1 by ring] at h

/-- **Reflection invariance of the Wilson law of a torus with the additional density `e^{E + θE}`**
at a coordinate face (YM4/LP L367, L371–373): for an inversion-invariant prior (the face
reflections invert the `μ`-links), every measurable plaquette action invariant under conjugation
and inversion, and every measurable `E` (the law itself:
`measurePreserving_quotientIsometry_wilsonMeasure`). -/
theorem measurePreserving_faceReflection_tilted_wilsonMeasure (ν : Measure G) [SigmaFinite ν]
    [ν.IsInvInvariant] (m : ℤ) {φ : G → ℝ} (hφm : Measurable φ)
    (hconj : ∀ c g, φ (c * g * c⁻¹) = φ g) (hinv : ∀ g, φ g⁻¹ = φ g)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ} (hE : Measurable E) :
    MeasurePreserving (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ).tilted
        fun U ↦ E U + E ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U))
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1)) φ Finset.univ).tilted
        fun U ↦ E U + E ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U)) := by
  refine (measurePreserving_quotientIsometry_wilsonMeasure _ ν
    (measurePreserving_quotientIsometry_spin ν _) hφm hconj hinv).tilted
      (hE.add (hE.comp (Transformation.measurable_toFun _))) fun U ↦ ?_
  rw [toFun_quotientIsometry_faceReflection_toFun]
  ring

/-- **The tilt by a bounded function of a set of links preserves reflection positivity on it**
(`RandomField.IsReflectionPositive.tilted` for the Wilson law of a torus, a probability). -/
theorem isReflectionPositive_tilted_wilsonMeasure_of_isReflectionPositive
    {ν : Measure G} [IsProbabilityMeasure ν]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (β : ℝ) {θ : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)
      → G} {S : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (h : RandomField.IsReflectionPositive
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) θ S)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hE : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G) S] E)
    {C : ℝ} (hC : ∀ U, |E U| ≤ C) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ E U + E (θ U)) θ S := by
  classical
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hΛ₀ : (S.toFinset : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))) ⊆ S := by
    rw [Set.coe_toFinset]
  exact h.tilted hΛ₀ (H := E) (by rwa [Set.coe_toFinset]) hC (ae_of_all _ fun _ ↦ rfl)

/-- **`prop:lp-finite-rp` for the law with the additional density `e^{E + θE}`** at the coordinate
cuts of the cubic tori (YM4/LP L371–373): for `E` real, bounded and measurable on the closed half
by lifts above the face `2 x_μ = m`, the tilted law is reflection positive there, every `N ≥ 1`
(`RandomField.IsReflectionPositive.tilted`). -/
theorem isReflectionPositive_tilted_wilsonMeasure_faceReflection_mirrorStripLinks
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (m : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hE : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      (mirrorStripLinks Γ (Pi.single μ 1) m (2 * N))] E) {C : ℝ} (hC : ∀ U, |E U| ≤ C) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ E U + E ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U))
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      (mirrorStripLinks Γ (Pi.single μ 1) m (2 * N)) :=
  isReflectionPositive_tilted_wilsonMeasure_of_isReflectionPositive ρ hρ β
    (isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks hΓ m ρ hρ hβ) hE hC

/-- **The tilted law on the other closed half** (LP: "has the same two properties", on either
closed half): for `E` measurable on the closed half above the face, `E ∘ θ` is measurable on the
one below (`sites_preimage_mirrorStripLinks_faceReflection`) and the tilt is the same. -/
theorem isReflectionPositive_tilted_wilsonMeasure_faceReflection_mirrorStripLinks_sub
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (m : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β)
    {E : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hE : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      (mirrorStripLinks Γ (Pi.single μ 1) m (2 * N))] E) {C : ℝ} (hC : ∀ U, |E U| ≤ C) :
    RandomField.IsReflectionPositive
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ E U + E ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U))
      (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun
      (mirrorStripLinks Γ (Pi.single μ 1) (m - 2 * N) (2 * N)) := by
  have hE' : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      (mirrorStripLinks Γ (Pi.single μ 1) (m - 2 * N) (2 * N))]
      (E ∘ (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun) :=
    ((quotientIsometry Γ G (faceReflection μ hsplit m)).measurable_comp_cylinderEvents hE).mono
      (cylinderEvents_mono (sites_preimage_mirrorStripLinks_faceReflection m _)) le_rfl
  have h := isReflectionPositive_tilted_wilsonMeasure_of_isReflectionPositive ρ hρ β
    (isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks_sub (ν := ν)
      (hsplit := hsplit) hΓ m ρ hρ hβ) hE' (C := C) fun U ↦ hC _
  have htilt : (fun U ↦ E U + E ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U)) =
      fun U ↦ (E ∘ (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun) U +
        (E ∘ (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun)
          ((quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U) := by
    funext U
    rw [Function.comp_apply, Function.comp_apply, toFun_quotientIsometry_faceReflection_toFun,
      add_comm]
  rwa [htilt]

end Wilson

end LatticeGauge
