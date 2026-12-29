/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLegs

/-!
# The extraction signs of the chamber

[RN1, eq:rg-local-extractions]: the extraction reads a small polymer `X` through one lift `X̃`;
the ordinary kernels are antiperiodic, so only the products `σ_X(x) σ_X(x')` of the antiperiodic
signs of the lifted sites enter, and they do not depend on the lift. This file fixes the lift.

* `OddCover.latticeFermionSign_add_smul`: a period shift `x ↦ x + N m` multiplies the antiperiodic
  sign by `(-1)^{∑ m}`.
* `OddCover.polymerSiteLift`: the lift `x̃ = b̃ + valMinAbs (x - b)` of a site relative to the
  corner `b` of a chosen cube of `X` (`polymerBaseCube`), `b̃ ∈ [0, s_c K)^ι`;
  `exists_polymerSiteLift_eq`: on a small covering polymer it is a period translate `z + s_c K m`.
* `Extraction.polymerLiftSign`: the extraction signs `σ_X(x)` of the chamber;
  `exists_polymerLiftSign_eq_mul`, `exists_polymerLiftSign_coverSiteProj`: on a small covering
  polymer they are `ε` times the antiperiodic signs of the covering sites, `ε² = 1` (the
  extraction-sign hypothesis of the cover agreement, CV1 §5.4);
  `adjustFamily_remainderFamily_polymerLiftSign_eq_coverGenMap`: the natural remainder on a flat
  polymer at these signs (the `(R𝓔)^{nat}` entry of CV1 eq:rgcov-reblocked-comparison, no sign
  hypothesis left).

## References

* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex` of the paper host), §2.3,
  eq:rg-local-extractions.
* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §5.4.
-/

@[expose] public section

noncomputable section

open Finset

namespace AbelianGauge.OddCover

section Lift

variable {ι : Type*} [Fintype ι]

/-- **A period shift multiplies the antiperiodic sign by `(-1)^{∑ m}`**:
`latticeFermionSign N (x + N m) = (-1)^{∑_μ m_μ} latticeFermionSign N x`. -/
theorem latticeFermionSign_add_smul (N : ℕ) [NeZero N] (x m : ι → ℤ) :
    latticeFermionSign N (x + (N : ℤ) • m) =
      (((∑ μ, m μ).negOnePow : ℤˣ) : ℤ) * latticeFermionSign N x := by
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : ∀ μ, (x + (N : ℤ) • m) μ / (N : ℤ) = x μ / (N : ℤ) + m μ := fun μ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Int.add_mul_ediv_left _ _ hN
  simp only [latticeFermionSign, h, sum_add_distrib, Int.negOnePow_add, Units.val_mul,
    Int.cast_mul]
  ring

end Lift

section Lift

variable {ι : Type*}

/-- **The base cube of a polymer**: a chosen cube of `X` (`0` for the empty polymer). -/
def polymerBaseCube {K : ℕ} (X : Finset (ι → ZMod K)) : ι → ZMod K :=
  if h : X.Nonempty then h.choose else 0

theorem polymerBaseCube_mem {K : ℕ} {X : Finset (ι → ZMod K)} (h : X.Nonempty) :
    polymerBaseCube X ∈ X := by
  simp only [polymerBaseCube, h, ↓reduceDIte]
  exact h.choose_spec

/-- **The lift of a site relative to a polymer** ([RN1, eq:rg-local-extractions], "for a small `X`
choose one lift `X̃`"): with `b = s_c c₀` the corner of the base cube `c₀` of `X` and
`b̃ = s_c val c₀ ∈ [0, s_c K)^ι` its lift, `x̃ = b̃ + valMinAbs (x - b)` for a site `x` of the
fine torus `(ℤ/T)^ι` (`T = s_c K` in the lemmas below). -/
def polymerSiteLift (sc K : ℕ) {T : ℕ} (X : Finset (ι → ZMod K)) (x : ι → ZMod T) : ι → ℤ :=
  fun μ ↦ ((sc * (polymerBaseCube X μ).val : ℕ) : ℤ) +
    (x μ - ((sc * (polymerBaseCube X μ).val : ℕ) : ZMod T)).valMinAbs

/-- **On a small covering polymer the lift is a period translate**: if the fine sites over the
covering polymer `X ⊆ ℤ^ι` differ by less than half the period `s_c K` in every coordinate, then
there is `m` with `x̃ = z + s_c K m` at the reduction of every site `z` over `X`. -/
theorem exists_polymerSiteLift_eq [Fintype ι] (sc K : ℕ) [NeZero sc] [NeZero K]
    {X : Finset (ι → ℤ)}
    (hsmall : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) :
    ∃ m : ι → ℤ, ∀ z, latticeCoarse sc z ∈ X →
      polymerSiteLift sc K (X.image (latticeProj K)) (latticeProj (sc * K) z) =
        z + ((sc * K : ℕ) : ℤ) • m := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨0, fun z hz ↦ absurd hz (notMem_empty _)⟩
  have hX' : (X.image (latticeProj K)).Nonempty := hX.image _
  obtain ⟨c, hc, hcc⟩ := mem_image.1 (polymerBaseCube_mem hX')
  set c₀ := polymerBaseCube (X.image (latticeProj K))
  have hsc : (sc : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne sc
  have hdvd : ∀ μ, (K : ℤ) ∣ ((c₀ μ).val : ℤ) - c μ := fun μ ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_val,
      ZMod.cast_id', id, ← hcc]
    simp [latticeProj]
  refine ⟨fun μ ↦ (((c₀ μ).val : ℤ) - c μ) / K, fun z hz ↦ funext fun μ ↦ ?_⟩
  have hv : latticeCoarse sc ((sc : ℤ) • c) = c := funext fun ν ↦ by
    simp [latticeCoarse, Int.mul_ediv_cancel_left _ hsc]
  have hzv := hsmall z ((sc : ℤ) • c) hz (by rw [hv]; exact hc) μ
  simp only [Pi.smul_apply, smul_eq_mul] at hzv
  obtain ⟨k, hk⟩ := hdvd μ
  have hb : ((sc * (c₀ μ).val : ℕ) : ZMod (sc * K)) = ((sc * c μ : ℤ) : ZMod (sc * K)) := by
    rw [← Int.cast_natCast, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2]
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination (-(sc : ℤ)) * hk
  have h1 := neg_abs_le (z μ - sc * c μ)
  have h2 := le_abs_self (z μ - sc * c μ)
  have hval : (latticeProj (sc * K) z μ - ((sc * (c₀ μ).val : ℕ) : ZMod (sc * K))).valMinAbs =
      z μ - sc * c μ := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨by simp [latticeProj, hb], ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  have hm : (((c₀ μ).val : ℤ) - c μ) / K = k := by
    rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne K)]
  change ((sc * (c₀ μ).val : ℕ) : ℤ) +
      (latticeProj (sc * K) z μ - ((sc * (c₀ μ).val : ℕ) : ZMod (sc * K))).valMinAbs =
    z μ + ((sc * K : ℕ) : ℤ) * ((((c₀ μ).val : ℤ) - c μ) / K)
  rw [hval, hm]
  push_cast
  linear_combination (sc : ℤ) * hk

end Lift

end AbelianGauge.OddCover

namespace AbelianGauge.Extraction

open OddCover

/-- **The extraction signs of the chamber** `σ_X(x)` ([RN1, eq:rg-local-extractions]: "for a small
`X`, choose one lift `X̃`"): the antiperiodic sign `latticeFermionSign` of the lift
`polymerSiteLift` of the site `x` relative to the base cube of `X`. Only the products
`σ_X(x) σ_X(x')` enter the extraction (`massCoeff`); on a small polymer they do not depend on the
lift (`exists_polymerLiftSign_eq_mul`). The fine torus `(ℤ/T)³` is `T = s_c K` in the lemmas. -/
def polymerLiftSign (sc K : ℕ) {T : ℕ} (X : Finset (Fin 3 → ZMod K)) (x : ChamberSite T) : ℂ :=
  latticeFermionSign T (polymerSiteLift sc K X x.1)

theorem polymerLiftSign_mul_self (sc K : ℕ) {T : ℕ} (X : Finset (Fin 3 → ZMod K))
    (x : ChamberSite T) : polymerLiftSign sc K X x * polymerLiftSign sc K X x = 1 :=
  latticeFermionSign_mul_self _ _

/-- **The extraction signs are the cover signs up to one global sign** (the lift independence of
[RN1, eq:rg-local-extractions]): for a covering polymer `X ⊆ ℤ³` whose fine sites differ by less
than half the period `s_c K` in every coordinate, there is `ε` with `ε² = 1` and
`σ_{pr X}(pr z) = ε · latticeFermionSign z` at every site `z` over `X`. -/
theorem exists_polymerLiftSign_eq_mul (sc K : ℕ) [NeZero sc] [NeZero K] {X : Finset (Fin 3 → ℤ)}
    (hsmall : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) :
    ∃ ε : ℂ, ε * ε = 1 ∧ ∀ z, latticeCoarse sc z ∈ X → ∀ g,
      polymerLiftSign sc K (X.image (latticeProj K)) (latticeProj (sc * K) z, g) =
        ε * latticeFermionSign (sc * K) z := by
  obtain ⟨m, hm⟩ := exists_polymerSiteLift_eq sc K hsmall
  refine ⟨(((∑ μ, m μ).negOnePow : ℤˣ) : ℤ), ?_, fun z hz g ↦ ?_⟩
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · rw [polymerLiftSign, hm z hz]
    have := NeZero.mk (Nat.mul_ne_zero (NeZero.ne sc) (NeZero.ne K))
    exact latticeFermionSign_add_smul (sc * K) z m

/-- **The witness of the extraction-sign hypothesis of the cover agreement** (CV1 §5.4, S18.b):
the chamber extraction signs `polymerLiftSign` at the reduction of a small covering polymer are
`ε` times the antiperiodic signs of the covering sites. -/
theorem exists_polymerLiftSign_coverSiteProj {B : Finset (Fin 3 → ℤ)} (sc K : ℕ) [NeZero sc]
    [NeZero K] {X : Finset (Fin 3 → ℤ)}
    (hsmall : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) :
    ∃ ε : ℂ, ε * ε = 1 ∧ ∀ v : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      polymerLiftSign sc K (X.image (latticeProj K)) (coverSiteProj (sc * K) v) =
        ε * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) := by
  obtain ⟨ε, hε, h⟩ := exists_polymerLiftSign_eq_mul sc K hsmall
  exact ⟨ε, hε, fun v hv ↦ h _ hv v.2⟩

open ExteriorAlgebra LatticeGauge in
/-- **The natural remainder on a flat polymer at the chamber extraction signs** ([CV1, Theorem B],
the `(R𝓔)^{nat}` entry of eq:rgcov-reblocked-comparison, with §5.4; the extraction-sign hypothesis
`hσ` of `adjustFamily_remainderFamily_eq_coverGenMap` discharged): with the torus extraction signs
`σ = polymerLiftSign` of [RN1, eq:rg-local-extractions], a covering polymer `X` whose fine sites
differ by less than half the period `s_c K` gives `(R E')^{nat}(pr X) = ι_N` of the natural
remainder computed on the cover without signs, the other correspondences as there. -/
theorem adjustFamily_remainderFamily_polymerLiftSign_eq_coverGenMap {B : Finset (Fin 3 → ℤ)}
    {sc K : ℕ} {s : Type*} [NeZero sc] [NeZero K] [Fintype s]
    [LinearOrder (CoverLeg B sc s)] [LinearOrder (ActivityLeg (sc * K) sc s)] {D : Type*}
    (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    (hsmall : ∀ z z', latticeCoarse sc z ∈ X → latticeCoarse sc z' ∈ X → ∀ μ,
      2 * |z μ - z' μ| < sc * K) {𝒮 : Finset (Finset (Fin 3 → ℤ))}
    {𝒮' : Finset (Finset (Fin 3 → ZMod K))} (h𝒮 : X.image (latticeProj K) ∈ 𝒮' ↔ X ∈ 𝒮)
    (ν : ℝ) {p : Finset (CoverLeg B sc s ×ₗ Fin 2) → Prop} [DecidablePred p]
    {p' : Finset (ActivityLeg (sc * K) sc s ×ₗ Fin 2) → Prop} [DecidablePred p']
    (hp : ∀ S, p' (S.map ⟨coverGenProj hB, coverGenProj_injective hB⟩) ↔ p S)
    {img : CoverLeg B sc s ×ₗ Fin 2 → CoverLeg B sc s ×ₗ Fin 2 → ℂ}
    {img' : Finset (Fin 3 → ZMod K) → D → ActivityLeg (sc * K) sc s ×ₗ Fin 2 →
      ActivityLeg (sc * K) sc s ×ₗ Fin 2 → ℂ} {ζ₀ ζ : D}
    (himg : X.image (latticeProj K) ∈ 𝒮' → ∀ i, coverGenMap hB (img i) =
      coverGenSign (sc * K) i • img' (X.image (latticeProj K)) ζ (coverGenProj hB i))
    {E' : Finset (Fin 3 → ZMod K) → D →
      ExteriorAlgebra ℂ (ActivityLeg (sc * K) sc s ×ₗ Fin 2 → ℂ)}
    {x x₀ : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ)}
    (hE : E' (X.image (latticeProj K)) ζ = map (coverGenMap hB) x)
    (hE₀ : E' (X.image (latticeProj K)) ζ₀ = map (coverGenMap hB) x₀) :
    adjustFamily p' 𝒮' img' (remainderFamily
        (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) 𝒮' ν (polymerLiftSign sc K) ζ₀ E')
        (X.image (latticeProj K)) ζ =
      map (coverGenMap hB) (if X ∈ 𝒮 then
        adjust img p (remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x)
      else remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x) := by
  obtain ⟨ε, hε, h⟩ := exists_polymerLiftSign_coverSiteProj (B := B) sc K hsmall
  exact adjustFamily_remainderFamily_eq_coverGenMap hB hBX h𝒮 ν hε h hp himg hE hE₀

end AbelianGauge.Extraction
