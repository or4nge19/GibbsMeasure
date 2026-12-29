/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenLiftSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedFieldNonzero

/-!
# The constrained fields on a colour subspace are not trivial

The space of T. Bałaban, CMP 102 (1985), 277, (100), at a real subspace `𝔤 ≠ 0` of the self-adjoint
elements which is invariant under the conjugations: fields with values in the complex span of `𝔤`,
zero averages and the Landau gauge.

* `exists_constrainedField_ne_zero_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

omit [PartialOrder A] [StarOrderedRing A] in
/-- A row of the averages which reads a link based in the block of the origin, of a domain sequence
whose last domain contains the origin, is a row of the last level at one of the two bonds of its
direction at this block. -/
theorem eq_zero_or_of_towerBlockSumAverage_single_ne_zero {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L K Ω)
    (hK : 1 ≤ K) (h0 : 0 ∈ Ω K) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω)
    {x : ι → ZMod (towerSize L N K)} (hx : blockCorner L K x = 0) (μ : ι) (X : selfAdjoint A)
    (h : towerBlockSumAverage contourFamily W (K - r.1.1.1) (Pi.single ⟨x, μ⟩ X)
      ⟨towerIndex L N K (K - r.1.1.1) r.1.1.2, r.1.2⟩ ≠ 0) :
    (r.1.1.1 : ℕ) = K ∧
      (r.1.1.2 = 0 ∨ r.1.1.2 + (L ^ K) • (Pi.single r.1.2 1 : ι → ZMod (towerSize L N K)) = 0) := by
  obtain ⟨⟨⟨⟨m, hm⟩, y⟩, ν⟩, hr⟩ := r
  have hb : IsLevelBond univ L K Ω m y ν := hr
  obtain ⟨hy, hl1, hl2, -⟩ := hb
  change towerBlockSumAverage contourFamily W (K - m) (Pi.single ⟨x, μ⟩ X)
    ⟨towerIndex L N K (K - m) y, ν⟩ ≠ 0 at h
  change m = K ∧ (y = 0 ∨ y + (L ^ K) • (Pi.single ν 1 : ι → ZMod (towerSize L N K)) = 0)
  have hmK : m ≤ K := Nat.lt_succ_iff.1 hm
  have hKm : K - (K - m) = m := by omega
  have hbc : ∀ z z' : ι → ZMod (towerSize L N K),
      towerIndex L N K (K - m) z = towerIndex L N K (K - m) z' →
        blockCorner L m z = blockCorner L m z' := fun z z' hz ↦ by
    have h1 := blockCorner_eq_towerCorner_towerIndex (L := L) (N := N) (Nat.sub_le K m) z
    have h2 := blockCorner_eq_towerCorner_towerIndex (L := L) (N := N) (Nat.sub_le K m) z'
    rw [hKm] at h1 h2
    rw [h1, h2, hz]
  -- the block of the row contains `x`
  have hxy : blockCorner L m x = y ∨
      blockCorner L m x = y + (L ^ m) • (Pi.single ν 1 : ι → ZMod (towerSize L N K)) := by
    by_contra hn
    push Not at hn
    refine h ((towerBlockSumAverage_apply_congr_of_towerIndex isContourChoice_contourFamily W
      (Nat.sub_le K m) _ (Y' := 0) fun l hl _ ↦ ?_).trans
        (congrFun (map_zero (towerBlockSumAverage contourFamily W (K - m))) _))
    refine Pi.single_eq_of_ne (fun h1 ↦ ?_) _
    rw [h1, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hl | hl
    · exact hn.1 ((hbc _ _ hl).trans hy)
    · refine hn.2 ?_
      have h2 := towerIndex_add_single_pow (L := L) (N := N) (Nat.sub_le K m) y ν
      rw [hKm] at h2
      have h3 : (Pi.single ν ((L ^ m : ℕ) : ZMod (towerSize L N K)) :
          ι → ZMod (towerSize L N K)) = (L ^ m) • Pi.single ν 1 := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one]
      rw [h3] at h2
      rw [hbc x _ (hl.trans h2.symm), blockCorner_add_pow_smul_single (NeZero.pos L)
        ((pow_dvd_pow L hmK).trans hgeom.pow_dvd), hy]
  -- so the row has the last level
  have hxΩ : x ∈ Ω K := hgeom.block K hK le_rfl 0 x (by
    rw [hx]
    funext ν
    simp [blockCorner]) h0
  have hlay : layer K Ω x = K := Nat.findGreatest_eq hxΩ
  have hmK' : m = K := le_antisymm hmK <| hlay.symm.le.trans <| by
    rcases hxy with h1 | h1
    · exact hl1 x h1
    · exact hl2 x h1
  subst hmK'
  rw [hx] at hxy
  exact ⟨rfl, hxy.imp Eq.symm Eq.symm⟩

open scoped Matrix.Norms.L2Operator in
/-- **The space of the constrained fields is not zero on a colour subspace, every `L ≥ 2`** (T.
Bałaban, CMP 102 (1985), 277, (100), p. 293): `𝔤 ≠ 0` is a real subspace of the self-adjoint
elements invariant under the conjugations and `d ≥ 2`. There are `ε₀ > 0`, `ϱ₀` and `ν₀`, bound
before the volume, the depth, the domain sequence and the background, such that on every geometry
of depth `K ≥ 2` with the origin in the last domain, at every background with
`‖W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, there is a field `x` with values in the complex span of `𝔤` whose
trace coordinates `c(x) ≠ 0` satisfy `Q c(x) = 0` and `R Dᴴ c(x) = 0`. -/
theorem exists_constrainedField_ne_zero_subrepresentation [Nonempty κ] [FiniteDimensional ℂ A]
    (hd : 2 ≤ Fintype.card ι) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ε₀ ϱ₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧
    ∀ (N K : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), 2 ≤ K → 0 ∈ Ω K →
      IsMultiscaleGeometry L K Ω → ν₀ ≤ N →
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < K → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L K Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    ∃ x, c x ≠ 0 ∧ Q *ᵥ c x = 0 ∧ (R * Dᴴ) *ᵥ c x = 0 ∧
      ∀ l, x l ∈ Submodule.span ℂ (𝔤 : Set A) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ε₀, ϱ₀, ν₀, hε₀, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  refine ⟨ε₀, ϱ₀, ν₀, hε₀, fun N K _ Ω hK h0 hgeom hN ϱ hϱ hsep W hW Q hQ ↦ ?_⟩
  obtain ⟨hB, hKG, hQD, -⟩ := HP N K K Ω hgeom le_rfl hN ϱ hϱ hsep W hW Q hQ
  intro Q' D R c
  have hLK : 4 ≤ L ^ K :=
    (Nat.pow_le_pow_left hL 2).trans (Nat.pow_le_pow_right (by omega) hK)
  have hLn : L ^ K ≤ towerSize L N K := Nat.le_of_dvd (NeZero.pos _) hgeom.pow_dvd
  have hcor : ∀ s : ι → Fin (L ^ K),
      blockCorner L K (fun ν ↦ ((s ν : ℕ) : ZMod (towerSize L N K))) = 0 := fun s ↦ by
    funext ν
    rw [blockCorner, ZMod.val_natCast_of_lt ((s ν).2.trans_le hLn), Nat.div_eq_of_lt (s ν).2,
      zero_mul, Nat.cast_zero, Pi.zero_apply]
  -- at most two rows for each direction and colour read the block of the origin
  have hrow : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
      (∃ (s : ι → Fin (L ^ K)) (μ : ι) (j : κ),
        Q r ((fun ν ↦ ((s ν : ℕ) : ZMod (towerSize L N K)), μ), j) ≠ 0) →
      (r.1.1.1.1 : ℕ) = K ∧ (r.1.1.1.2 = 0 ∨
        r.1.1.1.2 + (L ^ K) • (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) = 0) := by
    rintro r ⟨s, μ, j, hs⟩
    refine eq_zero_or_of_towerBlockSumAverage_single_ne_zero hgeom (by omega) h0 W r.1 (hcor s) μ
      (Submodule.inclusion h𝔤 (b j)) fun h ↦ hs ?_
    rw [hQ, levelBondAverageMatrix, of_apply]
    simp only [h]
    simp
  obtain ⟨v, hv, hne⟩ := exists_mulVec_eq_zero_and_forall_torusDiffMatrix_mulVec_ne hLK hLn hd
    (fun l ↦ ρ𝔤 (W l)) Q (fun r ↦ ((decide (r.1.1.1.2 = 0), r.1.1.2), r.2)) fun r r' h h' e ↦ by
      obtain ⟨h1, h2⟩ := hrow r h
      obtain ⟨h1', h2'⟩ := hrow r' h'
      obtain ⟨⟨⟨⟨m, y⟩, μ⟩, hr⟩, i⟩ := r
      obtain ⟨⟨⟨⟨m', y'⟩, μ'⟩, hr'⟩, i'⟩ := r'
      simp only [Prod.mk.injEq, decide_eq_decide] at e h1 h2 h1' h2'
      obtain ⟨⟨e1, rfl⟩, rfl⟩ := e
      obtain rfl : m = m' := Fin.ext (h1.trans h1'.symm)
      have hy : y = y' := by
        by_cases hy0 : y = 0
        · rw [hy0, e1.1 hy0]
        · exact add_right_cancel ((h2.resolve_left hy0).trans
            (h2'.resolve_left fun h ↦ hy0 (e1.2 h)).symm)
      subst hy
      rfl
  obtain ⟨y, hy0, hy1, hy2⟩ := exists_ne_zero_constrained_of_forall_ne hgeom
    (fun c y h ↦ cellKernelMatrix_apply_ne_zero h) hB hKG hQD hv hne
  -- the field with these coordinates
  have hc : c (fun l ↦ ∑ i, y ((l.site, l.dir), i) • (b i : A)) = y := by
    funext p
    change τ ((b p.2 : A) * ∑ i, y (p.1, i) • (b i : A)) = _
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact ⟨fun l ↦ ∑ i, y ((l.site, l.dir), i) • (b i : A), hc.trans_ne hy0,
    (congrArg (Q *ᵥ ·) hc).trans hy1, (congrArg ((R * Dᴴ) *ᵥ ·) hc).trans hy2, fun l ↦
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)⟩

end LatticeGauge.Multiscale
