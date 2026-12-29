/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityContraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainPairGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TotalConnectionBounds

/-!
# The normalized contraction at the chamber generators

[RN1, prop:rg-activity-contraction] at the carrier objects: the chain images of [RN1, §3.2] on
the chamber generators `ActivityLeg ×ₗ Fin 2` (ActivityLegs), and the premises of the reduction
`activityNorm_reblockFamily_adjustFamily_remainderFamily_le` (ActivityContraction) discharged
there.

* `cubeCentreSite`, `pairGen`: the cube centres with the chamber label of a site, and the pair
  generators `χ(x, x', β)`, `χ̄(x, x', β)` (`HolderPair.ofSites`).
* `torusSupDist_le_of_isChainPair`, `isAdmissible_ofSites_of_isChainPair`: the distinct chain
  pairs of `X` are Hölder pairs admissible for `X` (`K ≥ 5`).
* `exists_near_legSite_of_mem_activityLegs`: the legs of `X` are one step from a site over `X`.
* `chamberChainImg`: [RN1, eq:rg-chain-homomorphism] at the carrier objects (transports
  `pairTransport`, Hölder weights `d_X^α`).
* `chamberLegScaling`, `weightedCoeffNorm_ι_chamberLegScaling`: the block scaling `S_L`
  ([RN1, eq:rg-leg-scaling]) and its gain ([RN1, eq:rg-degree-scaling]).
* The premises at `chamberChainImg`: `ordinaryProj_chamberChainImg_ψ(b)` (`himg`),
  `mem_activityLegs_of_chamberChainImg_apply_ne_zero` (`hloc`),
  `differentiableOn_chamberChainImg_apply` (`han`), `gaugeSubst_chamberChainImg` (`hgauge`),
  `weightedCoeffNorm_ι_chamberChainImg_le` (`hnorm`, [RN1, eq:rg-adjustment-norm], from
  `e^ε ≤ 1/4` and eq:rg-adjustment-charge-condition), `exists_ordinaryGen_of_isRight_eq_false`,
  `toLex_inl_mem_activityLegs_iff`, `sitesOver_nonempty`.
* `activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le`: the first inequality of
  [RN1, eq:rg-contraction-norm] at the carrier objects, at RN1's hypotheses. Its second
  inequality is `rpow_contraction_le` and eq:rg-contraction-window is `le_window_of_le_contraction`
  (ActivityContraction) applied to it.

This file closes the norm clause of the proposition. The proposition `K_k → K_{k+1}` at RN1's
radii, with eq:rg-contraction-norm and eq:rg-contraction-window, is
`chamberContraction_mem_chamberActivitySpace` (ChamberActivitySpace); it assembles the analytic,
locality and norm clauses `norm_chamberContraction_le_of_radius` (HolomorphicContraction) with the
gauge, charge, balance and lattice clauses `isGaugeCovariant_chamberContraction_unit`
(NormalizedMembership), `isChargeConjugate_chamberContraction`,
`repr_chamberContraction_eq_zero_of_card_ne` (NormalizedCharge) and
`isLatticeCovariant_chamberContraction_polymerLiftSign_connected` (ChamberLatticeSign). The
real-subspace clause is `isRealFamily_chamberContraction` (NormalizedCharge).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2 and prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer
  EuclideanSpace SimpleGraph

namespace AbelianGauge.Extraction

/-! ### The cube centres -/

section Centre

variable {ι : Type*} {sc K : ℕ}

/-- **The offset of two block centres** is `s_c` times the periodic offset of the blocks. -/
theorem torusBlockCenter_sub [NeZero sc] [NeZero K] (c c' : ι → ZMod K) (μ : ι) :
    torusBlockCenter sc K c' μ - torusBlockCenter sc K c μ =
      (((sc : ℤ) * (c' μ - c μ).valMinAbs : ℤ) : ZMod (sc * K)) := by
  have hK : ((((c' μ).val : ℤ) - (c μ).val : ℤ) : ZMod K) =
      (((c' μ - c μ).valMinAbs : ℤ) : ZMod K) := by
    rw [ZMod.coe_valMinAbs]
    push_cast
    simp
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hK
  have e1 : torusBlockCenter sc K c' μ - torusBlockCenter sc K c μ =
      (((sc : ℤ) * ((c' μ).val - (c μ).val) : ℤ) : ZMod (sc * K)) := by
    simp only [torusBlockCenter]
    push_cast
    ring
  rw [e1, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨t, by push_cast; linear_combination (sc : ℤ) * ht⟩

end Centre

section Chain

variable {T sc K : ℕ} {s : Type*}

/-- **The centre of a cube with a given label** ([RN1, §3.2]: the inner chain points are the
centres of the cubes of the chain, with the chamber label of the starting point): the chamber site
over the centre `torusBlockCenter` of the cube `c` of side `s_c`, read on the fine torus through
`siteCast`, with the label of `w`. -/
def cubeCentreSite (hT : sc * K = T) (c : Fin 3 → ZMod K) (w : ChamberSite T) : ChamberSite T :=
  (siteCast hT (torusBlockCenter sc K c), w.2)

theorem cubeIndex_cubeCentreSite [NeZero sc] [NeZero K] (hT : sc * K = T) (c : Fin 3 → ZMod K)
    (w : ChamberSite T) : cubeIndex sc K (cubeCentreSite hT c w).1 = c := by
  subst hT
  rw [cubeCentreSite, siteCast_rfl]
  exact torusBlockIndex_torusBlockCenter c

/-- **The pair generators** `χ(x, x', β)` (`b = 0`) and `χ̄(x, x', β)` (`b = 1`) of the chain
images ([RN1, eq:rg-chain-homomorphism]): the Hölder leg of the pair `HolderPair.ofSites x x'`. -/
def pairGen (b : Fin 2) (a : ChamberSite T × ChamberSite T × s) : ActivityLeg T sc s ×ₗ Fin 2 :=
  toLex (Sum.inr (HolderPair.ofSites a.1 a.2.1, a.2.2), b)

/-- Two sites of one cube are at sup distance less than its side. -/
theorem natAbs_valMinAbs_sub_le_of_cubeIndex_eq [NeZero sc] [NeZero K] (hT : sc * K = T)
    {y y' : Fin 3 → ZMod T} (h : cubeIndex sc K y = cubeIndex sc K y') (μ : Fin 3) :
    (y μ - y' μ).valMinAbs.natAbs ≤ sc := by
  have h1 := natAbs_valMinAbs_sub_le_cubeIndex hT y y' μ
  rw [h, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.cast_zero, mul_zero,
    zero_add] at h1
  have : (((y μ - y' μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ sc := h1.trans (by linarith)
  exact_mod_cast this

/-- **The chain pairs are Hölder pairs** ([RN1, §3.2]): the two points of a chain pair are at sup
distance at most the cube side `s_c` (one cube, or the centres of two face-adjacent cubes). -/
theorem torusSupDist_le_of_isChainPair [NeZero sc] [NeZero K] (hT : sc * K = T)
    {X : Finset (Fin 3 → ZMod K)} {a b : ChamberSite T}
    (h : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
      (cubeCentreSite hT) X a b) :
    ZMod.torusSupDist a.1 b.1 ≤ sc := by
  rw [ZMod.torusSupDist_le_iff]
  intro μ
  rcases h with ⟨-, rfl⟩ | ⟨c, -, c', -, hadj, w, rfl, rfl⟩ | ⟨-, w, rfl⟩
  · exact natAbs_valMinAbs_sub_le_of_cubeIndex_eq hT (cubeIndex_cubeCentreSite hT _ a).symm μ
  · subst hT
    simp only [cubeCentreSite, siteCast_rfl]
    rw [torusBlockCenter_sub c' c μ]
    refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    calc sc * (c μ - c' μ).valMinAbs.natAbs ≤ sc * 1 :=
          Nat.mul_le_mul_left _ (natAbs_valMinAbs_sub_le_one (Or.inr hadj.symm) μ)
      _ = sc := mul_one _
  · exact natAbs_valMinAbs_sub_le_of_cubeIndex_eq hT (cubeIndex_cubeCentreSite hT _ w) μ

/-- **The distinct chain pairs are admissible** ([RN1, §2.2, §3.2]): for `K ≥ 5` the pair of two
distinct points of a chain pair of `X` lies in `X` with the six coordinate-order paths between
its photon sites. -/
theorem isAdmissible_ofSites_of_isChainPair [NeZero sc] [NeZero K] (hK : 5 ≤ K)
    (hT : sc * K = T) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T)) {X : Finset (Fin 3 → ZMod K)}
    {a b : ChamberSite T} (hab : a ≠ b)
    (h : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
      (cubeCentreSite hT) X a b) :
    (HolderPair.ofSites (sc := sc) a b).IsAdmissible p sc K X := by
  have hd := torusSupDist_le_of_isChainPair hT h
  obtain ⟨ha, hb, hab'⟩ := h.cube_mem_and (cubeIndex_cubeCentreSite hT)
  unfold HolderPair.IsAdmissible
  rw [HolderPair.ofSites_of_ne hab hd]
  refine Or.inl ⟨ha, hb, fun w hw l hl ↦ ?_⟩
  subst hT
  obtain ⟨h₁, h₂⟩ := torusCoarse_site_of_mem_pathLinks hK hab' hw hl
  refine ⟨?_, ?_⟩
  · change torusCoarse sc K l.site ∈ X
    rcases h₁ with e | e <;> rw [e]
    exacts [ha, hb]
  · change torusCoarse sc K (l.site + Pi.single l.dir 1) ∈ X
    rcases h₂ with e | e <;> rw [e]
    exacts [ha, hb]

/-- A residue with an integer representative of absolute value at most one is within one step. -/
theorem abs_valMinAbs_le_one_of_intCast_eq [NeZero T] {a : ZMod T} {k : ℤ}
    (h : (k : ZMod T) = a) (hk : k.natAbs ≤ 1) : |((a.valMinAbs : ℤ) : ℝ)| ≤ 1 := by
  have := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq h
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast this.trans hk

/-- **The legs of `X` are within one step of a site over `X`** ([RN1, App. B]; `hlegs` of
`exists_centre_hgeom_cubeIndex`): the photon site of an ordinary leg over `X`, and the first photon
site of an admissible pair, which lies over `X` or one bond of type `3` from a photon site over
`X`. -/
theorem exists_near_legSite_of_mem_activityLegs [NeZero T]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {X : Finset (Fin 3 → ZMod K)} {g : ActivityLeg T sc s ×ₗ Fin 2}
    (hg : g ∈ activityLegs p sc K X) :
    ∃ y, cubeIndex sc K y ∈ X ∧
      ∀ σ, |(((legSite (ofLex g).1 σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ 1 := by
  have h0 : ∀ y : Fin 3 → ZMod T, ∀ σ, |(((y σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ 1 := fun y σ ↦ by
    simp
  simp only [activityLegs, Set.mem_ofPred_eq] at hg
  rcases h : (ofLex g).1 with ξ | ζ <;> rw [h] at hg
  · exact ⟨ξ.1.1, hg, h0 _⟩
  · rcases hg with ⟨h₁, -, -⟩ | ⟨hbond, h₁ | h₂⟩
    · exact ⟨ζ.1.1.1.1, h₁, h0 _⟩
    · exact ⟨ζ.1.1.1.1, h₁, h0 _⟩
    · refine ⟨ζ.1.1.2.1, h₂, fun σ ↦ abs_valMinAbs_le_one_of_intCast_eq (k :=
        -((ζ.1.1.1.2.left (ζ.1.1.1.2.right 0) : ℤ) *
          (Pi.single (ζ.1.1.1.2.right 0) (1 : ℤ) : Fin 3 → ℤ) σ))
        ?_ ?_⟩
      · change _ = ζ.1.1.1.1 σ - ζ.1.1.2.1 σ
        rw [hbond, AffineSignedPerm.chamberNeighbor_last_fst, hp]
        by_cases hσ : σ = ζ.1.1.1.2.right 0
        · subst hσ
          simp
        · simp [Pi.single_eq_of_ne hσ]
      · rcases Int.units_eq_one_or (ζ.1.1.1.2.left (ζ.1.1.1.2.right 0)) with hu | hu <;>
          rw [hu] <;> by_cases hσ : σ = ζ.1.1.1.2.right 0 <;> simp [hσ]

/-- **The gauge law of the transports of the chain pairs** (`hu` of `gaugeSubst_chainImg`, from
`pairTransport_chainPair_gauge` on the fine torus `(ℤ/T)³`, `T = s_c K`). -/
theorem pairTransport_chainPair_gauge_cubeCentreSite [NeZero sc] [NeZero K] (R : ℕ) (hK : 5 ≤ K)
    (hT : sc * K = T) {X : Finset (Fin 3 → ZMod K)} (q : ℝ)
    {ζ ζ₁ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (lam lam' : (Fin 3 → ZMod T) → ℝ)
    (h₁ : ∀ l ∈ nearLinks R (cubeIndex sc K) X,
      ζ₁.1 l = ζ.1 l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ nearLinks R (cubeIndex sc K) X,
      ζ₁.2 l = ζ.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) {a b : ChamberSite T}
    (h : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
      (cubeCentreSite hT) X a b) :
    pairTransport q (ζ₁.1 + ζ₁.2) a.1 b.1 =
      Complex.exp (Complex.I * q * ((((lam + lam') a.1 : ℝ) : ℂ) - (((lam + lam') b.1 : ℝ) : ℂ))) *
        pairTransport q (ζ.1 + ζ.2) a.1 b.1 := by
  subst hT
  exact pairTransport_chainPair_gauge R hK (pos := Prod.fst) (fun _ ↦ rfl)
    (cubeIndex_cubeCentreSite rfl) q lam lam' h₁ h₂ h

end Chain

/-! ### The chain images and the block scaling of the chamber generators -/

section Generators

variable {T sc K : ℕ} {s : Type*} [Fintype s] [NeZero T] [NeZero K]
  [LinearOrder (ActivityLeg T sc s)]

/-- **The chain images of the chamber generators** ([RN1, eq:rg-chain-homomorphism] at the carrier
objects): `chainImg` on the face graph of the cubes `(ℤ/K)³`, with the cube `cubeIndex s_c K` of
the photon site of a chamber site, the centres `cubeCentreSite`, the ordinary legs
`ψ(x, β) = (x, β, 0)`, `ψ̄(x, β) = (x, β, 1)`, the pair generators `pairGen`, the transports
`U_{𝒜 + 𝒞}(x, x') = pairTransport q (𝒜 + 𝒞)` of the photon sites, the Hölder weights
`d_X(x, x')^α`, `d_X = max(|c - c'|_∞, η)` with `η = 1/n`, and the extraction signs `σ`. -/
def chamberChainImg (hT : sc * K = T) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (g : ActivityLeg T sc s ×ₗ Fin 2) : ActivityLeg T sc s ×ₗ Fin 2 → ℂ :=
  chainImg (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1) (cubeCentreSite hT)
    (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) (pairGen 0) (pairGen 1)
    (fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (fun a b ↦ (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α) σ X ζ g

variable {T' sc' : ℕ}

/-- **The relabelling of a chamber leg by the block scaling** ([RN1, eq:rg-leg-scaling]: only the
photon coordinate is divided by `L`; chamber label and spin are kept, and a pair keeps its sup
distance): the photon sites read on `(ℤ/T')³` through `siteCast`, the pairs at sup distance at most
`s_c ≤ s_c'`. -/
def scaleLeg (hT : T = T') (hsc : sc ≤ sc') : ActivityLeg T sc s → ActivityLeg T' sc' s :=
  Sum.map (fun ξ ↦ ((siteCast hT ξ.1.1, ξ.1.2), ξ.2)) fun ζ ↦
    (⟨((siteCast hT ζ.1.1.1.1, ζ.1.1.1.2), (siteCast hT ζ.1.1.2.1, ζ.1.1.2.2)), by
      subst hT
      simp only [siteCast_rfl, Prod.mk.eta]
      exact ⟨ζ.1.2.1, ζ.1.2.2.trans hsc⟩⟩, ζ.2)

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem scaleLeg_injective (hT : T = T') (hsc : sc ≤ sc') :
    Function.Injective (scaleLeg (s := s) hT hsc) := by
  subst hT
  rintro (ξ | ζ) (ξ' | ζ') h <;> simp only [scaleLeg, Sum.map_inl, Sum.map_inr, siteCast_rfl,
    Prod.mk.eta, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [Prod.ext_iff] at h
    obtain ⟨h₁, h₂⟩ := h
    have h₁ := congrArg Subtype.val h₁
    simp only at h₁
    exact congrArg Sum.inr (Prod.ext (Subtype.ext h₁) h₂)

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem isRight_scaleLeg (hT : T = T') (hsc : sc ≤ sc') (ξ : ActivityLeg T sc s) :
    (scaleLeg hT hsc ξ).isRight = ξ.isRight := by
  rcases ξ with ξ | ζ <;> rfl

/-- **The block scaling of the chamber generators** `S_L` ([RN1, eq:rg-leg-scaling]):
`ψ(x) ↦ L⁻¹ ψ'(x/L)` and `χ(x, x') ↦ L^{-1-α} χ'(x/L, x'/L)`, both bars, into the generators of
the next level (pairs at sup distance at most `s_c' ≥ s_c`; RN1's image `d_X ≤ M/L`). -/
def chamberLegScaling (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ) :
    (ActivityLeg T sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg T' sc' s ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (fun g ↦ toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2)) ∘ₗ
    monomialSubst (Equiv.refl _) fun g ↦
      (((if (ofLex g).1.isRight then L ^ (-1 - α) else L ^ (-1 : ℝ)) : ℝ) : ℂ)

omit [NeZero K] in
/-- **`hf` for the block scaling of the chamber generators** ([RN1, eq:rg-degree-scaling]): between
the weights `h_k = (e^{-1/4}, e^{-1/4+ε})` and those at `e_{k+1} = L^{1/2} e`, `S_L` scales the
ordinary generators by `L^{-9/8}` and the pair generators by `L^{-1-α-1/8+ε/2}`. -/
theorem weightedCoeffNorm_ι_chamberLegScaling [NeZero T'] [LinearOrder (ActivityLeg T' sc' s)]
    (hT : T = T') (hsc : sc ≤ sc') {L e α ε : ℝ} (hL : 0 < L) (he : 0 < e)
    (g : ActivityLeg T sc s ×ₗ Fin 2) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun j : ActivityLeg T' sc' s ×ₗ Fin 2 ↦
        activityLegWeight ((L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ)) ((L ^ (1 / 2 : ℝ) * e) ^
          (-1 / 4 + ε)) (ofLex j).1)
        (ι ℂ (chamberLegScaling hT hsc L α (Pi.basisFun ℂ _ g))) =
      (if (ofLex g).1.isRight then L ^ (-1 - α - 1 / 8 + ε / 2) else L ^ (-9 / 8 : ℝ)) *
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := by
  have hb : ∀ g : ActivityLeg T sc s ×ₗ Fin 2,
      chamberLegScaling hT hsc L α (Pi.basisFun ℂ _ g) =
        (((if (ofLex g).1.isRight then L ^ (-1 - α) else L ^ (-1 : ℝ)) : ℝ) : ℂ) •
          Pi.basisFun ℂ _ (toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2)) := by
    classical
    intro g
    have hinj : Function.Injective fun g : ActivityLeg T sc s ×ₗ Fin 2 ↦
        toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) :=
      fun a b h ↦ by
        have := congrArg ofLex h
        simp only [ofLex_toLex, Prod.mk.injEq] at this
        exact ofLex.injective (Prod.ext (scaleLeg_injective hT hsc this.1) this.2)
    rw [chamberLegScaling, LinearMap.comp_apply, monomialSubst_basisFun, Equiv.refl_apply,
      map_smul]
    congr 1
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    funext j
    rw [Function.ExtendByZero.linearMap_apply]
    by_cases h : ∃ i : ActivityLeg T sc s ×ₗ Fin 2,
        toLex (scaleLeg hT hsc (ofLex i).1, (ofLex i).2) = j
    · obtain ⟨i, rfl⟩ := h
      rw [hinj.extend_apply, Pi.single_apply, Pi.single_apply]
      exact if_congr hinj.eq_iff.symm rfl rfl
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Pi.single_eq_of_ne]
      rintro rfl
      exact h ⟨g, rfl⟩
  rw [hb, map_smul, weightedCoeffNorm_smul, weightedCoeffNorm_ι_basis,
    Complex.norm_real, Real.norm_eq_abs, ofLex_toLex]
  rcases (ofLex g).1 with ξ | ζ
  · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, scaleLeg, Sum.map_inl,
      activityLegWeight, Sum.elim_inl]
    rw [abs_of_nonneg (Real.rpow_nonneg hL.le _), scalingFactor_ordinary hL he]
  · simp only [Sum.isRight_inr, ↓reduceIte, scaleLeg, Sum.map_inr, activityLegWeight, Sum.elim_inr]
    rw [abs_of_nonneg (Real.rpow_nonneg hL.le _), scalingFactor_pair hL he]

/-! ### The premises of the contraction at the chamber generators -/

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem legGen_injective (b : Fin 2) :
    Function.Injective fun a : ChamberSite T × s ↦
      (toLex (Sum.inl a, b) : ActivityLeg T sc s ×ₗ Fin 2) :=
  fun a a' h ↦ by simpa using congrArg ofLex h

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
theorem legGen_one_ne_zero (a a' : ChamberSite T × s) :
    (toLex (Sum.inl a, 1) : ActivityLeg T sc s ×ₗ Fin 2) ≠ toLex (Sum.inl a', 0) :=
  fun h ↦ by simpa using congrArg (fun g ↦ (ofLex g).2) h

/-- **`himg` at the chamber generators** ([RN1, §3.2]): at the zero connection the projected image
of `ψ(v, β)`, `v` over the connected polymer `X`, is `σ_v ψ_av(β)`. -/
theorem ordinaryProj_chamberChainImg_ψ [NeZero sc] (hT : sc * K = T) (n : ℕ)
    (q α : ℝ) (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {v : ChamberSite T} (hv : v ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X)
    (β : s) :
    ordinaryProj (fun g : ActivityLeg T sc s ×ₗ Fin 2 ↦ (ofLex g).1.isRight)
        (chamberChainImg hT n q α σ X 0 (toLex (Sum.inl (v, β), 0))) =
      σ X v • (((sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X).card : ℂ)⁻¹ •
        ∑ v' ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X,
          σ X v' • Pi.single (toLex (Sum.inl (v', β), 0)) 1) := by
  rw [chamberChainImg]
  exact ordinaryProj_chainImg_ψ (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (dα := fun a b ↦ (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α) (σ := σ)
    (legGen_injective 0) _ (fun _ ↦ rfl) (fun _ ↦ rfl) hX (X := X) (ζ₀ := 0)
    (fun a b ↦ pairTransport_total_zero q Prod.fst a b) hv β

/-- **`himgb` at the chamber generators**: as `ordinaryProj_chamberChainImg_ψ` for `ψ̄(v, β)`. -/
theorem ordinaryProj_chamberChainImg_ψb [NeZero sc] (hT : sc * K = T) (n : ℕ)
    (q α : ℝ) (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {v : ChamberSite T} (hv : v ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X)
    (β : s) :
    ordinaryProj (fun g : ActivityLeg T sc s ×ₗ Fin 2 ↦ (ofLex g).1.isRight)
        (chamberChainImg hT n q α σ X 0 (toLex (Sum.inl (v, β), 1))) =
      σ X v • (((sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X).card : ℂ)⁻¹ •
        ∑ v' ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X,
          σ X v' • Pi.single (toLex (Sum.inl (v', β), 1)) 1) := by
  rw [chamberChainImg]
  exact ordinaryProj_chainImg_ψb (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (dα := fun a b ↦ (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α) (σ := σ)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero _
    (fun _ ↦ rfl) (fun _ ↦ rfl) hX (X := X) (ζ₀ := 0)
    (fun a b ↦ pairTransport_total_zero q Prod.fst a b) hv β

/-- **`hloc` at the chamber generators** ([RN1, §3.2]: all new legs lie over `X` or at its
admissible chain pairs): for `K ≥ 5`, the image of an activity leg of `X` only involves activity
legs of `X`. -/
theorem mem_activityLegs_of_chamberChainImg_apply_ne_zero [NeZero sc] (hK : 5 ≤ K)
    (hT : sc * K = T) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T)) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    {g : ActivityLeg T sc s ×ₗ Fin 2} (hg : g ∈ activityLegs p sc K X)
    {g' : ActivityLeg T sc s ×ₗ Fin 2} (h : chamberChainImg hT n q α σ X ζ g g' ≠ 0) :
    g' ∈ activityLegs p sc K X := by
  rw [chamberChainImg] at h
  exact mem_legs_of_chainImg_apply_ne_zero (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1) (legs := activityLegs p sc K)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun _ ha ↦ ⟨(mem_filter.1 ha).2, (mem_filter.1 ha).2⟩)
    (fun _ _ hab hc _ ↦ ⟨isAdmissible_ofSites_of_isChainPair hK hT p hab hc,
      isAdmissible_ofSites_of_isChainPair hK hT p hab hc⟩) ζ hg h

/-- **`han` at the chamber generators**: the image coefficients are entire in the connection. -/
theorem differentiableOn_chamberChainImg_apply (hT : sc * K = T) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (U : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))) (g g' : ActivityLeg T sc s ×ₗ Fin 2) :
    DifferentiableOn ℂ (fun ζ ↦ chamberChainImg hT n q α σ X ζ g g') U := by
  simp only [chamberChainImg]
  exact differentiableOn_chainImg_apply (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun a b _ ↦ (differentiable_pairTransport_total q Prod.fst a b).differentiableOn)
    (fun _ _ a b _ ↦ pairTransport_ne_zero q _ a.1 b.1) X g g'

/-- **`hgauge` at the chamber generators** ([RN1, §3.2]): with the bar signs `barSign` and the
photon sites `legSite`, for `K ≥ 5` and `ζ₁ = (𝒜 - ∇λ, 𝒞 - ∇λ')` on the bonds near `X`, the images
change like their generators. -/
theorem gaugeSubst_chamberChainImg [NeZero sc] (R : ℕ) (hK : 5 ≤ K) (hT : sc * K = T) (n : ℕ)
    (q α : ℝ) (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) {X : Finset (Fin 3 → ZMod K)}
    {ζ ζ₁ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (lam lam' : (Fin 3 → ZMod T) → ℝ)
    (h₁ : ∀ l ∈ nearLinks R (cubeIndex sc K) X,
      ζ₁.1 l = ζ.1 l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ nearLinks R (cubeIndex sc K) X,
      ζ₁.2 l = ζ.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) (g : ActivityLeg T sc s ×ₗ Fin 2) :
    gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) (lam + lam')
        (chamberChainImg hT n q α σ X ζ₁ g) =
      gaugePhase q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) (lam + lam') g •
        chamberChainImg hT n q α σ X ζ g := by
  simp only [chamberChainImg]
  exact gaugeSubst_chainImg (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero q Prod.fst
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ↦ ⟨rfl, congrArg Prod.fst (HolderPair.ofSites_fst a b)⟩)
    (fun a b _ ↦ ⟨rfl, congrArg Prod.fst (HolderPair.ofSites_fst a b)⟩) (lam + lam')
    (fun _ _ _ hab ↦ pairTransport_chainPair_gauge_cubeCentreSite R hK hT q lam lam' h₁ h₂ hab) g

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **`hτ` at the chamber generators**: a generator that is not a pair generator is an ordinary
leg, unbarred or barred. -/
theorem exists_ordinaryGen_of_isRight_eq_false {g : ActivityLeg T sc s ×ₗ Fin 2}
    (hg : (ofLex g).1.isRight = false) :
    (∃ a, (toLex (Sum.inl a, 0) : ActivityLeg T sc s ×ₗ Fin 2) = g) ∨
      ∃ a, (toLex (Sum.inl a, 1) : ActivityLeg T sc s ×ₗ Fin 2) = g := by
  obtain ⟨g, rfl⟩ := toLex.surjective g
  rcases g with ⟨a | ζ, b⟩
  · fin_cases b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  · simp at hg

omit [Fintype s] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **`hlegsψ` at the chamber generators**: the ordinary legs of `X`, both bars, are those over
`X`. -/
theorem toLex_inl_mem_activityLegs_iff (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T))
    (X : Finset (Fin 3 → ZMod K)) (a : ChamberSite T × s) (b : Fin 2) :
    (toLex (Sum.inl a, b) : ActivityLeg T sc s ×ₗ Fin 2) ∈ activityLegs p sc K X ↔
      a.1 ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X := by
  simp only [sitesOver, mem_filter, mem_univ, true_and]
  exact Iff.rfl

omit [Fintype s] [LinearOrder (ActivityLeg T sc s)] in
/-- **`hne` at the chamber generators**: a nonempty polymer has chamber sites over it. -/
theorem sitesOver_nonempty [NeZero sc] (hT : sc * K = T) {X : Finset (Fin 3 → ZMod K)}
    (hX : X.Nonempty) : (sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X).Nonempty := by
  obtain ⟨c, hc⟩ := hX
  refine ⟨cubeCentreSite hT c (0, 1), ?_⟩
  rw [sitesOver, mem_filter]
  exact ⟨mem_univ _, (cubeIndex_cubeCentreSite hT c _).symm ▸ hc⟩

end Generators

/-! ### The inflation bound at the chamber generators -/

section Norm

variable {s : Type*} [Fintype s] {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]

/-- **The imaginary part of the total connection at the charge constants** ([RN1, §3.2]: the
domain decomposition and `e^ε ≤ 1/4` give `e ‖Im B‖_∞ ≤ e^ε/2`): for `0 ≤ ε ≤ 1/4`,
`e^{1/4 + ε} + e^{2ε} ≤ e^ε / 2`. -/
theorem rpow_add_rpow_imaginary_le_half {e ε : ℝ} (he : 0 < e) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (he4 : e ^ ε ≤ 1 / 4) : e ^ (1 / 4 + ε) + e ^ (2 * ε) ≤ e ^ ε / 2 := by
  have he1 : e ≤ 1 := by
    by_contra h
    have := Real.one_le_rpow (le_of_lt (not_le.1 h)) hε
    linarith
  have h14 : e ^ (1 / 4 : ℝ) ≤ e ^ ε := Real.rpow_le_rpow_of_exponent_ge he he1 hε4
  have h1 : e ^ (1 / 4 + ε) + e ^ (2 * ε) = e ^ ε * (e ^ (1 / 4 : ℝ) + e ^ ε) := by
    rw [mul_add, ← Real.rpow_add he, ← Real.rpow_add he]
    ring_nf
  have h3 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
  rw [h1]
  nlinarith

omit [NeZero N] in
/-- **The Hölder weights of the chain pairs** ([RN1, eq:rg-chain-length]: `d_X^α ≤ max(1, d_X) ≤
M`): `(max(|x - x'|_∞, 1) / n)^α ≤ M` for `0 ≤ α ≤ 1` and the cubes of side `n M`. -/
theorem abs_holderWeight_le_of_isChainPair (hT : n * M * K = n * N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {X : Finset (Fin 3 → ZMod K)} {a b : ChamberSite (n * N)}
    (h : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex (n * M) K v.1)
      (cubeCentreSite hT) X a b) :
    |(max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α| ≤ M := by
  have hd := torusSupDist_le_of_isChainPair hT h
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hx0 : 0 ≤ max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n := by positivity
  have hxM : max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n ≤ M := by
    rw [div_le_iff₀ (by linarith)]
    refine max_le ?_ (by nlinarith)
    have : (ZMod.torusSupDist a.1 b.1 : ℝ) ≤ ((n * M : ℕ) : ℝ) := by exact_mod_cast hd
    push_cast at this
    linarith
  rw [abs_of_nonneg (Real.rpow_nonneg hx0 _)]
  rcases le_total (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) 1 with h1 | h1
  · exact (Real.rpow_le_one hx0 h1 hα0).trans hM
  · refine (Real.rpow_le_rpow_of_exponent_le h1 hα1).trans ?_
    rw [Real.rpow_one]
    exact hxM

variable [LinearOrder (ActivityLeg (n * N) (n * M) s)]

/-- **`hnorm` at the chamber generators** ([RN1, eq:rg-adjustment-norm]): on `R̃_k × 𝔛_k` at the
charge constants (`θ₁ = e^{-3/4+ε}`, `t₁ = e^{-1+2ε}`), under RN1's `e^ε ≤ 1/4` and
`90 c_X L M e^ε ≤ 1` (eq:rg-adjustment-charge-condition), for a wall-connected `X` with
`d_M(X) ≤ L` and unimodular signs, the chain image inflates every generator by at most
`e (1 + 1/30)` in the weights `h_k = (e^{-1/4}, e^{-1/4+ε})`: the shortest chains have
`n + 3 ≤ 3 c_X L` steps, each transport is at most `e^{3 M e^ε}` and each Hölder weight `≤ M`. -/
theorem weightedCoeffNorm_ι_chamberChainImg_le (hT : n * M * K = n * N)
    {R θ θ₂ θ₃ t₂ e ε α L : ℝ} (he : 0 < e) (hε : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (he4 : e ^ ε ≤ 1 / 4)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 1 ≤ L)
    (hcX : 90 * Polymer.sizeConst * L * M * e ^ ε ≤ 1)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hσ : ∀ v, ‖σ X v‖ = 1)
    (hX : ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hXs : Polymer.size K X ≤ L)
    {ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hζ : ζ ∈ connectionDomain n N M R θ (e ^ (-3 / 4 + ε)) θ₂ θ₃ (e ^ (-1 + 2 * ε)) t₂)
    (g : ActivityLeg (n * N) (n * M) s ×ₗ Fin 2) :
    weightedCoeffNorm (Pi.basisFun ℂ _)
        (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        (ι ℂ (chamberChainImg hT n e α σ X ζ g)) ≤
      Real.exp 1 * (1 + 1 / 30) *
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hc : (0 : ℝ) ≤ Polymer.sizeConst := by norm_num [Polymer.sizeConst]
  have hεe : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
  have hP : 0 ≤ Polymer.sizeConst * L * M * e ^ ε := by
    have : (0 : ℝ) ≤ L := by linarith
    positivity
  set A := e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) with hA
  have hA0 : 0 ≤ A := by positivity
  have heA : e * A ≤ e ^ ε / 2 := by
    have m : ∀ x : ℝ, e * e ^ x = e ^ (1 + x) := fun x ↦ by
      rw [Real.rpow_add he, Real.rpow_one]
    have h1 : e * A = e ^ (1 / 4 + ε) + e ^ (2 * ε) := by
      rw [hA, mul_add, m, m]
      ring_nf
    rw [h1]
    exact rpow_add_rpow_imaginary_le_half he hε hε4 he4
  -- the transports of the distinct chain pairs
  have ht : |e| * ((Fintype.card (Fin 3) : ℝ) * (2 * ((n * M : ℕ) : ℝ) - 1)) * (A / n) ≤
      3 * M * e ^ ε := by
    rw [abs_of_pos he, Fintype.card_fin]
    push_cast
    calc e * ((3 : ℕ) * (2 * (n * M) - 1)) * (A / n) = 3 * (2 * (n * M) - 1) / n * (e * A) := by
          push_cast; field_simp
      _ ≤ 6 * M * (e * A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hn]
          nlinarith
      _ ≤ 6 * M * (e ^ ε / 2) := mul_le_mul_of_nonneg_left heA (by positivity)
      _ = 3 * M * e ^ ε := by ring
  have hB : ∀ l, |(ζ.1 l + ζ.2 l).im| ≤ A / n := fun l ↦ by
    simpa using norm_mul_im_le_of_mem_connectionDomain hζ 1 l
  have hh : e ^ (-1 / 4 + ε) = e ^ (-1 / 4 : ℝ) * e ^ ε := Real.rpow_add he _ _
  have h14 : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  simp only [chamberChainImg]
  refine weightedCoeffNorm_ι_chainImg_le (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite (n * N) ↦ cubeIndex (n * M) K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport e (ζ.1 + ζ.2) a.1 b.1)
    (dα := fun a b ↦ (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun g ↦ activityLegWeight_nonneg h14.le (Real.rpow_nonneg he.le _) (ofLex g).1)
    (h := e ^ (-1 / 4 : ℝ)) (h₂ := e ^ (-1 / 4 + ε)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (Real.rpow_nonneg he.le _) hσ (t₀ := 3 * M * e ^ ε) (d := M)
    (Lc := 3 * Polymer.sizeConst * L) (by positivity) (by positivity) (fun a b _ hab ↦ ?_)
    (fun a b _ hab ↦ abs_holderWeight_le_of_isChainPair hT hα0 hα1 hab)
    (fun a ha b hb ↦ chainLength_add_three_le hX hL hXs ha hb) ?_ ?_ g
  · obtain ⟨h1, h2⟩ := norm_pairTransport_chainPair_le (cubeIndex (n * M) K)
      (natAbs_valMinAbs_sub_le_cubeIndex hT) (pos := Prod.fst) (fun _ ↦ rfl)
      (cubeIndex_cubeCentreSite hT) e (by positivity) hB hab
    exact ⟨h1.trans (Real.exp_le_exp.2 ht), h2.trans (Real.exp_le_exp.2 ht)⟩
  · nlinarith
  · rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hcX h14.le]

end Norm

/-! ### The normalized contraction at the carrier objects -/

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

/-- **[RN1, eq:rg-contraction-norm] at the chamber generators** (the norm clause of [RN1,
prop:rg-activity-contraction]): `‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} B`,
`c_fl = 61 c_X K₀`, for `𝓔 ∈ K_k^{x,ℂ}` with `‖𝓔‖_k ≤ B`, under RN1's
eq:rg-adjustment-charge-condition, eq:rg-contraction-parameters and
eq:rg-contraction-polymer-parameters.

The carrier objects: the generators `ActivityLeg ×ₗ Fin 2` of the chamber sites of
`(ℤ/n (L N_u))³` (cubes of side `n M`, `M N_c = N_u`) with the weights
`h_k = (e^{-1/4}, e^{-1/4+ε})`, the activity legs `activityLegs`, RN1's bonds at distance at most
one from a polymer (`nearLinks n`, mesh `1/n`), the bar signs and photon sites as gauge data, the
small polymers `d_M(X) ≤ L` of the wall-connected family `𝒳`, the chain images `chamberChainImg`
(transports `pairTransport e`, Hölder weights `d_X^α`), and the block scaling `chamberLegScaling`.
The torus and radius conditions `hN`, `hR₀`, `hR₀N`, `hR'`, `hNu` are those of the scaled domain
(`connectionScale_mem`, RN1 Prop 5.1) for the radii `R₀`, `R'` of the domains
`connectionDomain`. -/
theorem activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu) {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {rd} (h𝓔 : 𝓔 ∈ activitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) U
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      rd)
    (hDU : connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hG : 𝓔 ∈ gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κ (size (L * Nc))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal B)
    (Cc : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCc : ∀ X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L),
      ∀ ζ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      𝓔 X (-ζ) = map Cc (𝓔 X ζ)) :
    activityNorm (fun j : ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc)
        (connectionDomain (L * n) Nu M R' α (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc))
          (chamberLegScaling (show n * (L * Nu) = L * n * Nu by ring)
            (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
              (Nat.le_mul_of_pos_left n (NeZero.pos L))) L α)
          (connectionScale L n Nu)
          (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (𝒳.filter (fun X ↦ size (L * Nc) X ≤ L))
            (fun X ζ ↦ chamberChainImg (show n * M * (L * Nc) = n * (L * Nu) by rw [← hMN]; ring)
              n e α σ X ζ)
            (remainderFamily (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1)
              (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
              (𝒳.filter (fun X ↦ size (L * Nc) X ≤ L)) ν σ 0 𝓔))) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hK : 5 ≤ L * Nc := by
    have h' : L * M * (13 * L) ≤ L * M * Nc := by
      calc L * M * (13 * L) = 13 * L ^ 2 * M := by ring
        _ ≤ L * Nu := hN
        _ = L * M * Nc := by rw [← hMN]; ring
    have h13 := Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))
    have hNc := Nat.le_mul_of_pos_left Nc (NeZero.pos L)
    have := NeZero.one_le (n := L)
    omega
  have hL4 : 4 ≤ L := by
    have h1 : (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ≤ (L : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_one] at h1
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have h14 : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  have h24 : 0 ≤ e ^ (-1 / 4 + ε) := (Real.rpow_pos_of_pos he _).le
  have hw : ∀ g : ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ Real.coe_toNNReal _ (activityLegWeight_nonneg h14.le h24 _)
  have hp : ∀ μ, (Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3) (Pi.single μ 1) =
      Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have hS : ∀ X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L), ((cubeWallGraph (Fin 3)
      (ZMod (L * Nc))).induce (X : Set (Fin 3 → ZMod (L * Nc)))).Connected ∧
        size (L * Nc) X ≤ L := fun X hX ↦ ⟨h𝒳 X (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩
  have hκ' : decay₀ + 1 ≤ κ := by linarith
  have hLκ' : κ ≤ L * (κ - decay₀ - 2) := by
    have h5 : (0 : ℝ) ≤ L * (5 * decay₀ + 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine activityNorm_reblockFamily_adjustFamily_remainderFamily_le (Fintype.card_fin 3) hn hε
    hεbar hα.le hα1.le he hL h160 h9 (NeZero.pos M) hN hR₀ hR₀N hR' hNu h𝒳
    (fun X hX hS ↦ le_of_lt (not_le.1 fun h ↦ hS (mem_filter.2 ⟨hX, h⟩))) hκ' hLκ'
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun g ↦ (ofLex g).1.isRight) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g hg ↦ exists_ordinaryGen_of_isRight_eq_false hg) (h := e ^ (-1 / 4 : ℝ))
    (fun _ ↦ hw _) (fun _ ↦ hw _) Prod.fst (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) hν hσ
    (fun X hX ↦ sitesOver_nonempty hT (by
      obtain ⟨⟨x, hx⟩⟩ := (hS X hX).1.nonempty
      exact ⟨x, hx⟩)) h𝓔 hDU hG hB0 (by simp only [hw]; exact hB) Cc hCc
    (fun X _ a ↦ ⟨toLex_inl_mem_activityLegs_iff _ X a 0, toLex_inl_mem_activityLegs_iff _ X a 1⟩)
    (fun X _ g g' ↦ differentiableOn_chamberChainImg_apply hT n e α σ X U g g')
    (fun X _ ζ g hg g' h ↦
      mem_activityLegs_of_chamberChainImg_apply_ne_zero hK hT _ n e α σ X ζ hg h)
    (fun X hX ζ hζ g ↦ by
      simp only [hw]
      exact weightedCoeffNorm_ι_chamberChainImg_le hT he hε.le (by linarith) he4 (by linarith)
        hα1.le hL1 h90 σ (fun v ↦ by rcases hσ X v with h | h <;> simp [h]) (hS X hX).1
        (hS X hX).2 hζ g)
    (fun X _ lam lam' _ _ _ _ h₁ h₂ g ↦
      gaugeSubst_chamberChainImg n hK hT n e α σ lam lam' h₁ h₂ g)
    _ _ (fun X hX v hv β ↦ ordinaryProj_chamberChainImg_ψ hT n e α σ (hS X hX).1 hv β)
    (fun X hX v hv β ↦ ordinaryProj_chamberChainImg_ψb hT n e α σ (hS X hX).1 hv β)
    (fun X hX ↦ exists_centre_hgeom_cubeIndex hMN (NeZero.pos M) hL4 (hS X hX).1 (hS X hX).2
      (fun l hl ↦ abs_valMinAbs_le_of_mem_nearLinks hl)
      (fun g hg ↦ exists_near_legSite_of_mem_activityLegs hp hg))
    (fun j ↦ activityLegWeight_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _) _)
    (fun g ↦ by
      rw [hw]
      exact (weightedCoeffNorm_ι_chamberLegScaling _ _ (L := (L : ℝ)) (by positivity) he g).le)

end Contraction

end AbelianGauge.Extraction
