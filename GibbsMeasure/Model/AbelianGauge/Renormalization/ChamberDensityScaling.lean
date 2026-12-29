/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepMap
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity

/-!
# The scalar rescalings of the density step

The proofs of `prop:rg-step-density-identity` (QED3.tex 31a47c5 l.10863–10871) and of
`thm:rgnl-current-step` (l.12826–12836) turn the incoming mass, vacuum and external terms into
the outgoing ones by three scalar identities. This file proves them at the carrier objects.

* `card_fun_zmod_mul`: the mode count `n_k = L^d n_{k+1}` (l.8154, l.10519: `n_k = ℓ³`,
  `n_{k+1} = (ℓ/L)³`), the sites of the block lattice `(ℤ/L N)^ι` against those of `(ℤ/N)^ι`.
* `exp_neg_mul_card_mul_pi_gaussianReal_sliceBox`: the vacuum coefficient (l.10867–10871). The
  photon box has the mass `μ_I(Box_k) = e^{-n_k δε_k⁰}` (eq:rg-step-box-normalization, the
  photon-side `LatticeGauge.Abelian.pi_gaussianReal_sliceBox_toReal`), so normalizing it adds
  `-δε_k⁰ n_k` to the vacuum term, and `e^{-(ε^v + ε_v) n_k} μ_I(Box_k) = e^{-ε^{v,+} n_{k+1}}`
  with `ε^{v,+} = L^d (ε^v + ε_v + δε_k⁰)`; `…_fin_three` is the printed `d = 3`.
* `map_chamberLegScaling_diagBilin`: the mass pairing (l.10863–10866). The block scaling `S_L`
  (`chamberLegScaling`, eq:rg-leg-scaling) maps the level-`k` chamber pairing `⟨ψ̄, ψ⟩` of site
  measure `ν_k = L³ ν_{k+1}` to `L` times the level-`k+1` pairing: `⟨ψ̄'_L, ψ'_L⟩ = L ⟨ψ̄', ψ'⟩`.
  `map_chamberLegScaling_neg_smul_diagBilin`: hence `-m' ⟨ψ̄'_L, ψ'_L⟩ = -m⁺ ⟨ψ̄', ψ'⟩` with
  `m⁺ = L m'`. `chamberSiteMeasure_eq_pow_mul`: the site measures of the chamber chain
  (`ν (48 (L^k M)³) = M³`) at `k` and `k + 1` satisfy `ν_k = L³ ν_{k+1}`;
  `map_chamberLegScaling_diagBilin_chamberSiteMeasure`: the identity at those measures.
* `chamberExternalStep`: the external scalar map eq:rgnl-external-scalar-map (l.12659–12663),
  `Extraction.externalStep` at `E^d_k = chamberDeterminantTerm`, the classes `X ↦ X̄^L` and the
  scaling `𝒞' ↦ 𝒞'_L` of `Extraction.connectionScale`. `chamberExternalStep_eq`: its determinant
  part is the reblocked `δE_k^det` at `(𝒞', 0)`, i.e. `𝓛E_k^det` (l.12692–12693);
  `sum_chamberExternalStep`: the two scalar sums combine (l.12835–12836);
  `chamberExternalStep_neg`, `conj_chamberExternalStep_star`, `chamberExternalStep_zero`: an even
  and real family `𝔓_k` gives an even and real `𝔓_{k+1}`, and `E_k^det(X, 0) = 0`;
  `exists_ne_zero_even_real_externalFamily`: a witness of the two hypotheses.

## References

* QED3.tex 31a47c5 (NL1 §RGNL): prop:rg-step-density-identity l.10707–10875,
  thm:rgnl-current-step l.12695–12848.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace
  MeasureTheory ProbabilityTheory

namespace AbelianGauge

open Extraction

/-! ### The mode count and the vacuum coefficient -/

/-- **`n_k = L^d n_{k+1}`** (QED3.tex 31a47c5 l.8154, l.10519: `n_k = ℓ³`, `n_{k+1} = (ℓ/L)³`):
the block lattice `(ℤ/L N)^ι` of level `k` has `L^d` times as many sites as the block lattice
`(ℤ/N)^ι` of level `k + 1`, `d = |ι|`. -/
theorem card_fun_zmod_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (L N : ℕ) [NeZero L]
    [NeZero N] :
    Fintype.card (ι → ZMod (L * N)) = L ^ Fintype.card ι * Fintype.card (ι → ZMod N) := by
  simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, mul_pow]

/-- **The vacuum coefficient of the step** (QED3.tex 31a47c5 l.10867–10871 with
eq:rg-step-box-normalization l.10585–10590): for `p₀ ≥ 1` the box of the level-`k` slice
coordinates has the Gaussian mass `μ_I(Box_k) = e^{-n_k δε_k⁰}`, so
`e^{-(ε^v + ε_v) n_k} μ_I(Box_k) = e^{-ε^{v,+} n_{k+1}}`, `ε^{v,+} = L^d (ε^v + ε_v + δε_k⁰)`;
`n_k`, `n_{k+1}` are the numbers of sites of `(ℤ/L N)^ι` and `(ℤ/N)^ι` and
`δε_k⁰ = sliceBoxEnergy` (the printed `d = 3`: `…_fin_three`). -/
theorem exp_neg_mul_card_mul_pi_gaussianReal_sliceBox {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (N : ℕ) [NeZero N] {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (εv ε₀ : ℂ) :
    Complex.exp (-((εv + ε₀) * Fintype.card (ι → ZMod (L * N)))) *
        ((Measure.pi fun _ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦ gaussianReal 0 1)
          (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal =
      Complex.exp (-((L : ℂ) ^ Fintype.card ι * (εv + ε₀ + sliceBoxEnergy ι L κ N p₀) *
        Fintype.card (ι → ZMod N))) := by
  rw [(pi_gaussianReal_sliceBox_toReal b N hp₀).1, Complex.ofReal_exp, ← Complex.exp_add,
    card_fun_zmod_mul ι L N]
  congr 1
  push_cast
  ring

/-- **The vacuum coefficient of the step in dimension three** (QED3.tex 31a47c5 l.10867–10871,
l.12655–12658): `e^{-(ε^v + ε_v) n_k} μ_I(Box_k) = e^{-ε^{v,+} n_{k+1}}` with
`ε^{v,+} = L³ (ε^v + ε_v + δε_k⁰)`. -/
theorem exp_neg_mul_card_mul_pi_gaussianReal_sliceBox_fin_three {L : ℕ} [NeZero L] {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ) [NeZero N]
    {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (εv ε₀ : ℂ) :
    Complex.exp (-((εv + ε₀) * Fintype.card (Fin 3 → ZMod (L * N)))) *
        ((Measure.pi fun _ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N ↦
          gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal =
      Complex.exp (-((L : ℂ) ^ 3 * (εv + ε₀ + sliceBoxEnergy (Fin 3) L κ N p₀) *
        Fintype.card (Fin 3 → ZMod N))) := by
  have h := exp_neg_mul_card_mul_pi_gaussianReal_sliceBox b N hp₀ εv ε₀
  rwa [Fintype.card_fin] at h

/-! ### The mass pairing -/

section Mass

variable {T T' sc sc' : ℕ} {s : Type*} [Fintype s] [DecidableEq s] [NeZero T] [NeZero T']
  [LinearOrder (ActivityLeg T sc s)] [LinearOrder (ActivityLeg T' sc' s)]

omit [Fintype s] [DecidableEq s] in
/-- **The block scaling of an ordinary generator** (eq:rg-leg-scaling):
`S_L ψ_β(x) = L⁻¹ ψ'_β(x/L)`, the photon site read through `siteCast`, both bars. -/
theorem map_chamberLegScaling_gen_inl [Finite s] (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    (a : ChamberSite T × s) (i : Fin 2) :
    ExteriorAlgebra.map (chamberLegScaling hT hsc L α)
        (gen (toLex (Sum.inl a, i) : ActivityLeg T sc s ×ₗ Fin 2)) =
      ((L ^ (-1 : ℝ) : ℝ) : ℂ) •
        gen (toLex (Sum.inl ((siteCast hT a.1.1, a.1.2), a.2), i) :
          ActivityLeg T' sc' s ×ₗ Fin 2) := by
  rw [gen, ExteriorAlgebra.map_apply_ι, chamberLegScaling_single, map_smul]
  rfl

omit [DecidableEq s] in
/-- **The mass pairing under the block scaling** (QED3.tex 31a47c5 l.10863–10866: "The chamber
measure changes by `L³` and each field by `L⁻¹`. Hence `⟨ψ̄'_L, ψ'_L⟩ = L ⟨ψ̄', ψ'⟩`"): for site
measures `ν = L³ ν'` (`ν_k = η_k³/48`, `η_{k+1} = η_k / L`) and any spin matrix `A`, `S_L` maps the
level-`k` pairing `ν ∑_x ψ̄(x)ᵀ A ψ(x)` over all sites (`Extraction.diagBilin`) to `L` times the
level-`k+1` pairing of measure `ν'`. -/
theorem map_chamberLegScaling_diagBilin (hT : T = T') (hsc : sc ≤ sc') {L : ℝ} (hL : 0 < L)
    (α : ℝ) {ν ν' : ℝ} (hν : ν = L ^ 3 * ν') (A : Matrix s s ℂ) {C C' : Type*} [Fintype C]
    [DecidableEq C] [Fintype C'] [DecidableEq C'] (cube : ChamberSite T → C)
    (cube' : ChamberSite T' → C') :
    ExteriorAlgebra.map (chamberLegScaling hT hsc L α)
        (diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν A
          univ) =
      (L : ℂ) • diagBilin cube' (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν'
        A univ := by
  subst hT
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  simp only [diagBilin, sitesOver, mem_univ, filter_true, map_sum, map_smul, map_mul,
    map_chamberLegScaling_gen_inl, siteCast_rfl, Prod.mk.eta, smul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun β _ ↦ sum_congr rfl fun β' _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [hν, Real.rpow_neg_one]
  push_cast
  field_simp

/-- **The outgoing mass** `m⁺ = L m'` (QED3.tex 31a47c5 l.10859–10866): `S_L` maps the level-`k`
mass term `-m' ⟨ψ̄, ψ⟩` to `-(L m') ⟨ψ̄', ψ'⟩` at the level-`k+1` measure. -/
theorem map_chamberLegScaling_neg_smul_diagBilin (hT : T = T') (hsc : sc ≤ sc') {L : ℝ}
    (hL : 0 < L) (α : ℝ) {ν ν' : ℝ} (hν : ν = L ^ 3 * ν') {C C' : Type*} [Fintype C]
    [DecidableEq C] [Fintype C'] [DecidableEq C'] (cube : ChamberSite T → C)
    (cube' : ChamberSite T' → C') (m' : ℂ) :
    ExteriorAlgebra.map (chamberLegScaling hT hsc L α)
        (-(m' • diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν
          (1 : Matrix s s ℂ) univ)) =
      -(((L : ℂ) * m') • diagBilin cube' (fun a ↦ toLex (Sum.inl a, 0))
        (fun a ↦ toLex (Sum.inl a, 1)) ν' (1 : Matrix s s ℂ) univ) := by
  rw [map_neg, map_smul, map_chamberLegScaling_diagBilin hT hsc hL α hν 1 cube cube', smul_smul,
    mul_comm m']

end Mass

/-- **The site measures of the chamber chain at two levels**: C9's convention
`ν (48 (L^k M)³) = M³` for `ν_k = η_k³/48`, `η_k = L^{-k}`, at `k` and `k + 1` gives
`ν_k = L³ ν_{k+1}`. -/
theorem chamberSiteMeasure_eq_pow_mul {L M k : ℕ} (hL : L ≠ 0) (hM : M ≠ 0) {ν ν' : ℝ}
    (h : ν * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3)
    (h' : ν' * (48 * (L ^ (k + 1) * M : ℕ) ^ 3) = M ^ 3) :
    ν = L ^ 3 * ν' := by
  push_cast at h h'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hc : (48 : ℝ) * ((L : ℝ) ^ k * M) ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero k hL') hM'))
  refine mul_right_cancel₀ hc ?_
  rw [h, ← h']
  ring

/-- **The site measure of the chamber chain** at level `k`: `ν_k = M³ / (48 (L^k M)³)` is
positive and satisfies C9's convention `ν_k (48 (L^k M)³) = M³` (the witness of the hypotheses of
`chamberSiteMeasure_eq_pow_mul`). -/
theorem chamberSiteMeasure_spec {L M : ℕ} (hL : L ≠ 0) (hM : M ≠ 0) (k : ℕ) :
    0 < (M : ℝ) ^ 3 / (48 * (L ^ k * M : ℕ) ^ 3) ∧
      (M : ℝ) ^ 3 / (48 * (L ^ k * M : ℕ) ^ 3) * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 := by
  have hLM : ((L ^ k * M : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (pow_ne_zero k hL) hM)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  refine ⟨by positivity, ?_⟩
  field_simp

/-- **The mass pairing at the site measures of the chamber chain** (QED3.tex 31a47c5
l.10863–10866, no hypothesis): with `ν_k = M³ / (48 (L^k M)³)` and `ν_{k+1}` the same at `k + 1`,
`S_L ⟨ψ̄, ψ⟩_{ν_k} = L ⟨ψ̄', ψ'⟩_{ν_{k+1}}`. -/
theorem map_chamberLegScaling_diagBilin_chamberSiteMeasure {T T' sc sc' : ℕ} {s : Type*}
    [Fintype s] [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)]
    [LinearOrder (ActivityLeg T' sc' s)] (hT : T = T') (hsc : sc ≤ sc') {L M : ℕ} (hL : L ≠ 0)
    (hM : M ≠ 0) (k : ℕ) (α : ℝ) (A : Matrix s s ℂ) {C C' : Type*} [Fintype C]
    [DecidableEq C] [Fintype C'] [DecidableEq C'] (cube : ChamberSite T → C)
    (cube' : ChamberSite T' → C') :
    ExteriorAlgebra.map (chamberLegScaling hT hsc L α)
        (diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          ((M : ℝ) ^ 3 / (48 * (L ^ k * M : ℕ) ^ 3)) A univ) =
      (L : ℂ) • diagBilin cube' (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        ((M : ℝ) ^ 3 / (48 * (L ^ (k + 1) * M : ℕ) ^ 3)) A univ := by
  have h := map_chamberLegScaling_diagBilin hT hsc (L := (L : ℝ))
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)) α
    (chamberSiteMeasure_eq_pow_mul hL hM (chamberSiteMeasure_spec hL hM k).2
      (chamberSiteMeasure_spec hL hM (k + 1)).2) A cube cube'
  rw [h, Complex.ofReal_natCast]

/-! ### The external scalar map at the step data -/

section External

variable (ρ : ℝ) (L M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']

/-- **The external scalar map at the step data** (eq:rgnl-external-scalar-map, QED3.tex 31a47c5
l.12659–12663): `𝔓_{k+1}(Y, 𝒞') = ∑_{X ∈ 𝒳, X̄^L = LY} (𝔓_k(X, 𝒞'_L) + E_k^det(X, 𝒞'_L))` with
`E_k^det(X, 𝒞) = E^d_k(X, 𝒞) - E^d_k(X, 0)` of `chamberDeterminantTerm` (l.12643–12644; its
`E^d_k(X, 0)` is the term at the boundary character `A_χ`), the classes
`X ↦ X.image (torusCoarse L K')` (the printed `𝒳 = 𝒫_k`, polymers of `M`-cubes) and the scaling
`𝒞'_L = L^{1/2} 𝒞'` read on the level-`k` torus (`Extraction.connectionScale`,
eq:rg-connection-scaling; `L^{1/2}` in link variables is the printed `L^{-1/2}` of l.9503–9505).
`𝔓_k` is any family of scalar functions of the external connection (l.12665–12666). The argument
`m` is the UNIT-mesh reference mass of `E^d_k` (`chamberDeterminantTerm`; the printed `μ_k` at
mesh `η_k` is `μ_k = L^k m`), not the mass coupling `m` of `I_k^x` and not the `μ_k` of
`chamberInputDensity`; `q = e_k` with link-variable connections. The outgoing family lives on the
level-`k+1` torus of side `L L^k (M K')`, the fine side `T` of the level-`k+1`
`chamberInputDensity` (with `hT : L L^k (M K') = L^(k+1) (M K')`). -/
def chamberExternalStep (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ) :
    Finset (Fin 3 → ZMod K') →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) → ℂ :=
  externalStep 𝒳 (fun X ↦ X.image (torusCoarse L K'))
    (fun c ↦ (connectionScale L (L ^ k) (M * K') (c, 0)).1) 𝔓
    (chamberDeterminantTerm ρ L M K' k m q αχ)

variable {ρ L M K'}

/-- **The determinant part of `𝔓_{k+1}` is `𝓛E_k^det`** (QED3.tex 31a47c5 l.12692–12693:
"Restriction to `𝒞 = 0` gives the same result for `𝓛E_k^det`"):
`𝔓_{k+1}(Y, 𝒞') = ∑_{X̄^L = LY} 𝔓_k(X, 𝒞'_L) + ∑_{X̄^L = LY} δE_k^det(X; (𝒞', 0)_L)`, the second sum
being the scalar of the reblocked determinant shift at the pair `(𝒞', 0)`
(`reblockFamily_determinantShift_chamberDeterminantTerm`). -/
theorem chamberExternalStep_eq (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (Y : Finset (Fin 3 → ZMod K'))
    (c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y c =
      ∑ X ∈ 𝒳 with X.image (torusCoarse L K') = Y,
          𝔓 X (connectionScale L (L ^ k) (M * K') (c, 0)).1 +
        ∑ X ∈ 𝒳 with X.image (torusCoarse L K') = Y,
          determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X
            (connectionScale L (L ^ k) (M * K') (c, 0)) := by
  have h0 : connectionScale L (L ^ k) (M * K') (c, 0) =
      ((connectionScale L (L ^ k) (M * K') (c, 0)).1, 0) :=
    connectionScale_fst_zero L (L ^ k) (M * K') (c, 0)
  simp only [chamberExternalStep, externalStep, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun X _ ↦ ?_
  exact (determinantShift_zero_snd (chamberDeterminantTerm ρ L M K' k m q αχ) X _).symm.trans
    (congrArg (determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X) h0.symm)

/-- **The total external scalar** (QED3.tex 31a47c5 l.12835–12836: "the two scalar external sums
combine into eq:rgnl-external-scalar-map"): over the classes of the fine polymers,
`∑_Y 𝔓_{k+1}(Y, 𝒞') = ∑_X 𝔓_k(X, 𝒞'_L) + ∑_X E_k^det(X, 𝒞'_L)`. -/
theorem sum_chamberExternalStep (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    ∑ Y ∈ 𝒳.image (fun X ↦ X.image (torusCoarse L K')),
        chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y c =
      ∑ X ∈ 𝒳, 𝔓 X (connectionScale L (L ^ k) (M * K') (c, 0)).1 +
        ∑ X ∈ 𝒳, externalDeterminant (chamberDeterminantTerm ρ L M K' k m q αχ) X
          (connectionScale L (L ^ k) (M * K') (c, 0)).1 := by
  rw [← sum_add_distrib]
  exact sum_externalStep 𝒳 _ _ 𝔓 _ (fun X hX ↦ mem_image_of_mem _ hX) c

/-- **At zero external connection `𝔓_{k+1}` is the reblocked `𝔓_k`**: `E_k^det(X, 0) = 0`. -/
theorem chamberExternalStep_zero (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (Y : Finset (Fin 3 → ZMod K')) :
    chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y 0 =
      ∑ X ∈ 𝒳 with X.image (torusCoarse L K') = Y, 𝔓 X 0 := by
  have hs : (connectionScale L (L ^ k) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp only [connectionScale, Pi.zero_apply, mul_zero]
  simp only [chamberExternalStep, externalStep, externalDeterminant, hs, sub_self, add_zero]

/-- **An even external family gives an even outgoing family** (the charge clause for `𝔓`:
`E^d_k` is even, QED3.tex 31a47c5 l.8292): `𝔓_k(X, -a) = 𝔓_k(X, a)` for all `X`, `a` gives
`𝔓_{k+1}(Y, -𝒞') = 𝔓_{k+1}(Y, 𝒞')`. -/
theorem chamberExternalStep_neg (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ}
    (h𝔓 : ∀ X a, 𝔓 X (-a) = 𝔓 X a) (Y : Finset (Fin 3 → ZMod K'))
    (c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y (-c) =
      chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y c := by
  have hs : (connectionScale L (L ^ k) (M * K') (-c, 0)).1 =
      -(connectionScale L (L ^ k) (M * K') (c, 0)).1 := by
    funext l
    simp only [connectionScale, Pi.neg_apply, mul_neg]
  simp only [chamberExternalStep, externalStep, externalDeterminant, hs, h𝔓,
    chamberDeterminantTerm_neg]

/-- **A real external family gives a real outgoing family** (the reality clause for `𝔓`: the
conjugation identity of `E^d_k`, QED3.tex 31a47c5 l.8292):
`conj 𝔓_k(X, ā) = 𝔓_k(X, a)` for all `X`, `a` gives `conj 𝔓_{k+1}(Y, 𝒞'̄) = 𝔓_{k+1}(Y, 𝒞')`. -/
theorem conj_chamberExternalStep_star (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ}
    (h𝔓 : ∀ X a, starRingEnd ℂ (𝔓 X (star a)) = 𝔓 X a) (Y : Finset (Fin 3 → ZMod K'))
    (c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    starRingEnd ℂ (chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y (star c)) =
      chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y c := by
  have hs : (connectionScale L (L ^ k) (M * K') (star c, 0)).1 =
      star (connectionScale L (L ^ k) (M * K') (c, 0)).1 := by
    funext l
    simp [connectionScale, Complex.conj_ofReal]
  have h0 : ∀ X, starRingEnd ℂ (chamberDeterminantTerm ρ L M K' k m q αχ X 0) =
      chamberDeterminantTerm ρ L M K' k m q αχ X 0 := fun X ↦ by
    simpa only [star_zero] using
      conj_chamberDeterminantTerm_star (ρ := ρ) (L := L) (M := M) (K' := K') k m q αχ X 0
  simp only [chamberExternalStep, externalStep, externalDeterminant, hs, map_sum, map_add,
    map_sub, h𝔓, conj_chamberDeterminantTerm_star, h0]

omit [NeZero L] [NeZero M] [NeZero K'] in
/-- **A witness of the hypotheses on `𝔓`**: a nonzero external family that is even and real
(the constant `1`; the outgoing family of `chamberExternalStep` is again one). -/
theorem exists_ne_zero_even_real_externalFamily (k : ℕ) :
    ∃ 𝔓 : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ,
      𝔓 ≠ 0 ∧ (∀ X a, 𝔓 X (-a) = 𝔓 X a) ∧ ∀ X a, starRingEnd ℂ (𝔓 X (star a)) = 𝔓 X a := by
  refine ⟨fun _ _ ↦ 1, fun h ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ map_one _⟩
  have := congrFun (congrFun h ∅) 0
  simp at this

end External

end AbelianGauge
