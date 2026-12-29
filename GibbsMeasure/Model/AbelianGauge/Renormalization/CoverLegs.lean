/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverAgreement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransport
public import GibbsMeasure.Model.LatticeGauge.Abelian.LoopCurvature

/-!
# The covering legs and the identification of the torus-local algebras

[CV1, Proposition 5.1]: over a finite set `B` of sites of the covering lattice `ℤ³` on which the
reduction onto the torus `(ℤ/N)³` is injective (an admissible `N(X̃)`), the generators of the
activities of [NL1, §2.2] — the ordinary legs `ψ(x, β)`, `ψ̄(x, β)` and the Hölder legs
`χ(x, x', β)`, `χ̄(x, x', β)`, the generators `ActivityLeg N s_c s ×ₗ Fin 2` of the carrier — have
covering versions `CoverLeg B s_c s ×ₗ Fin 2`. "It identifies covering generator indices ... up to
their antiperiodic signs": reduction is an injection `coverGenProj` of the covering generators into
the torus generators, and with the antiperiodic sign `latticeFermionSign N` of the (first) site of
a leg, the algebra map `map (coverGenMap hB)` is the torus side of `ι_X̃`. Two torus elements agree
on `X̃` ([CV1, eq:rgcov-local-agreement]) when both are images of one covering element.

* `CoverSite`, `CoverPair`, `CoverLeg`: the covering chamber sites, Hölder pairs and legs over `B`;
  `coverSiteProj`, `coverPairProj`, `coverLegProj`, `coverGenProj` and their injectivity.
* `OddCover.latticeFermionSign` (`(-1)^{∑_μ ⌊x_μ / N⌋}`, the lattice form of
  `OddCover.fermionSign`; constant on the blocks, `latticeFermionSign_mul_eq_latticeCoarse`),
  `coverGenSign`, `coverGenMap` (`e_g ↦ σ_N(g) e_{λ_N g}`, `coverGenMap_single`).
* `bijOn_coverSiteProj_sitesOver`: the covering sites over a covering polymer `X̃` (cubes of side
  `s_c`, all of whose sites lie in `B`) correspond to the torus sites over `pr X̃`.
* `adjustFamily_remainderFamily_eq_coverGenMap` (**the natural remainder on a flat polymer**, the
  `(R𝓔)^{nat}` entry of [CV1, eq:rgcov-reblocked-comparison]): the hypotheses of
  `adjustFamily_remainderFamily_eq_map` on these data, with the covering extraction unsigned and
  the torus extraction signed by the lift up to one global sign (`σ' (pr X̃) (pr x) = ε σ_N(x)`,
  `ε² = 1`; witnessed at the chamber signs by
  `Extraction.adjustFamily_remainderFamily_polymerLiftSign_eq_coverGenMap`).
* `reblockFamily_eq_map_sum_coverReblockingSet` (the reblocking index set through
  `reblockingEquiv` and eq:rgcov-scaling-intertwining `S_L ∘ ι = ι' ∘ S̃`): the reblocked family
  at a flat block set is `ι'` of a covering sum (`hS` at the chamber block scaling:
  `chamberLegScaling_comp_coverGenMap`, `CoverScaling`).

* **The transport of a covering pair** (the transports `u` of the chain images, [RN1, §2.1]):
  `torusOffset_latticeProj` (a reduced short pair has the covering offset),
  `pairTransport_latticeProj` (`U_B(pr c, pr c')` is the transport along the six paths of `ℤ^ι` of
  the pulled-back field) and `pairTransport_latticeProj_eq` (the transports of a covering pair on
  two tori agree when the fields have equal lifts on the six-path links): the `u'` entry of the
  correspondence `hpair` of `map_chainImg_of_single`.

The data that the step map takes as parameters — the small polymers, the pair part `p`, the
chain images, the extraction signs — enter through their correspondence hypotheses (`h𝒮`, `hp`,
`himg`, `hσ`); `map_chainImg_of_single` reduces `himg` to the correspondence of the chain data,
`hσ` holds at the chamber extraction signs `polymerLiftSign` (`ExtractionSign`), `hp` at the
chamber's pair part (`pairPart_map_coverGenProj_iff`), and `himg` at the chamber chain images
(`coverGenMap_coverChainImg`, `CoverChainImage`).

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.1 (lines 1418–1505),
  eq:rgcov-local-agreement (line 1515), §5.4.
* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §2.2.
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), §2.1 (`U_B`).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge

namespace AbelianGauge

namespace OddCover

variable {ι : Type*} [Fintype ι]

/-- **The antiperiodic sign of a site of the covering lattice** relative to the torus of side
`N`: `(-1)^{∑_μ ⌊x_μ / N⌋}`, the sign of the lift of an antiperiodic field from the box
`[0, N)^ι` (the lattice form of `fermionSign`). -/
def latticeFermionSign (N : ℕ) (x : ι → ℤ) : ℂ :=
  (((∑ μ, x μ / (N : ℤ)).negOnePow : ℤˣ) : ℤ)

theorem latticeFermionSign_mul_self (N : ℕ) (x : ι → ℤ) :
    latticeFermionSign N x * latticeFermionSign N x = 1 := by
  rw [latticeFermionSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one]

/-- **The antiperiodic sign is constant on the blocks** ([CV1, §5.4]: the two antiperiodic kernel
signs cancel in each trace summand): the sign of a site relative to the torus of side `ℓ J` is the
sign of its block `⌊x / ℓ⌋` relative to the block torus of side `J`. -/
theorem latticeFermionSign_mul_eq_latticeCoarse (ℓ J : ℕ) (x : ι → ℤ) :
    latticeFermionSign (ℓ * J) x = latticeFermionSign J (latticeCoarse ℓ x) := by
  simp only [latticeFermionSign, latticeCoarse,
    Int.ediv_ediv_of_nonneg (Int.natCast_nonneg ℓ), Nat.cast_mul]

end OddCover

namespace Extraction

open OddCover

/-! ### The covering legs over a finite set of sites -/

/-- **The covering chamber sites over a finite set `B`** of sites of the covering lattice. -/
abbrev CoverSite (B : Finset (Fin 3 → ℤ)) : Type := B × SignedPerm (Fin 3)

/-- Shortcut instance (as for `SignedPerm`). -/
instance (B : Finset (Fin 3 → ℤ)) : DecidableEq (CoverSite B) :=
  inferInstanceAs (DecidableEq (B × SignedPerm (Fin 3)))

/-- Shortcut instance (as for `SignedPerm`). -/
instance (B : Finset (Fin 3 → ℤ)) : Fintype (CoverSite B) :=
  inferInstanceAs (Fintype (B × SignedPerm (Fin 3)))

/-- **The covering Hölder pairs over `B`** at cube side `s_c`: ordered pairs of distinct covering
chamber sites whose sites differ by at most `s_c` in every coordinate. -/
def CoverPair (B : Finset (Fin 3 → ℤ)) (sc : ℕ) : Type :=
  {q : CoverSite B × CoverSite B //
    q.1 ≠ q.2 ∧ ∀ μ, |(q.1.1 : Fin 3 → ℤ) μ - (q.2.1 : Fin 3 → ℤ) μ| ≤ sc}

instance (B : Finset (Fin 3 → ℤ)) (sc : ℕ) : DecidableEq (CoverPair B sc) := by
  unfold CoverPair; infer_instance

instance (B : Finset (Fin 3 → ℤ)) (sc : ℕ) : Fintype (CoverPair B sc) := by
  unfold CoverPair; infer_instance

/-- **The covering legs over `B`**: the ordinary legs `(x, β)` and the Hölder legs `(x, x', β)`. -/
abbrev CoverLeg (B : Finset (Fin 3 → ℤ)) (sc : ℕ) (s : Type*) : Type _ :=
  (CoverSite B × s) ⊕ (CoverPair B sc × s)

variable {B : Finset (Fin 3 → ℤ)} {sc N : ℕ} {s : Type*}

/-- The reduction of a covering chamber site onto the torus `(ℤ/N)³`. -/
def coverSiteProj (N : ℕ) (v : CoverSite B) : ChamberSite N :=
  (latticeProj N (v.1 : Fin 3 → ℤ), v.2)

theorem coverSiteProj_injective (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    Function.Injective (coverSiteProj (B := B) N) := by
  rintro ⟨⟨x, hx⟩, g⟩ ⟨⟨y, hy⟩, g'⟩ h
  simp only [coverSiteProj, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  obtain rfl := hB hx hy h1
  rfl

/-- The reduction does not increase the sup distance of two sites. -/
theorem torusSupDist_latticeProj_le [NeZero N] {x y : Fin 3 → ℤ} {r : ℕ}
    (h : ∀ μ, |x μ - y μ| ≤ r) : ZMod.torusSupDist (latticeProj N x) (latticeProj N y) ≤ r :=
  ZMod.torusSupDist_le_iff.2 fun μ ↦
    (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := x μ - y μ)
      (by simp [latticeProj])).trans (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact h μ)

/-- The reduction of a covering Hölder pair, on a set `B` on which the reduction is injective. -/
def coverPairProj [NeZero N] (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (q : CoverPair B sc) : HolderPair N sc :=
  (⟨(coverSiteProj N q.1.1, coverSiteProj N q.1.2), (coverSiteProj_injective hB).ne q.2.1,
    torusSupDist_latticeProj_le q.2.2⟩ :
      {q : ChamberSite N × ChamberSite N // q.1 ≠ q.2 ∧ ZMod.torusSupDist q.1.1 q.2.1 ≤ sc})

theorem coverPairProj_injective [NeZero N]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    Function.Injective (coverPairProj (sc := sc) hB) := by
  rintro ⟨⟨a, b⟩, ha⟩ ⟨⟨a', b'⟩, hb⟩ h
  have h' := congrArg Subtype.val h
  simp only [coverPairProj, Prod.mk.injEq] at h'
  obtain rfl := coverSiteProj_injective hB h'.1
  obtain rfl := coverSiteProj_injective hB h'.2
  rfl

/-- The reduction of a covering leg. -/
def coverLegProj [NeZero N] (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    CoverLeg B sc s → ActivityLeg N sc s :=
  Sum.map (Prod.map (coverSiteProj N) id) (Prod.map (coverPairProj hB) id)

theorem coverLegProj_injective [NeZero N]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    Function.Injective (coverLegProj (sc := sc) (s := s) hB) :=
  ((coverSiteProj_injective hB).prodMap Function.injective_id).sumMap
    ((coverPairProj_injective hB).prodMap Function.injective_id)

/-- **The reduction of the covering generators** `λ_N` ([CV1, Proposition 5.1]): the legs reduce,
the bars are kept. -/
def coverGenProj [NeZero N] (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (g : CoverLeg B sc s ×ₗ Fin 2) : ActivityLeg N sc s ×ₗ Fin 2 :=
  toLex (coverLegProj hB (ofLex g).1, (ofLex g).2)

theorem coverGenProj_injective [NeZero N]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    Function.Injective (coverGenProj (sc := sc) (s := s) hB) := by
  intro g g' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex.injective h)
  exact ofLex.injective (Prod.ext (coverLegProj_injective hB h1) h2)

/-- **The pair part corresponds on the cover** (the premise `hp` of
`adjustFamily_remainderFamily_eq_coverGenMap` at the chamber's pair part, the quadratic monomials
in the ordinary generators, `chamberContraction`): `λ_N` keeps the number of generators and the
kind of each. -/
theorem pairPart_map_coverGenProj_iff [NeZero N]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (S : Finset (CoverLeg B sc s ×ₗ Fin 2)) :
    ((S.map ⟨coverGenProj hB, coverGenProj_injective hB⟩).card = 2 ∧
        ∀ g ∈ S.map ⟨coverGenProj hB, coverGenProj_injective hB⟩, (ofLex g).1.isRight = false) ↔
      S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false := by
  rw [card_map]
  refine and_congr_right fun _ ↦ ?_
  rw [Finset.forall_mem_map]
  refine forall₂_congr fun g _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, coverGenProj, ofLex_toLex, coverLegProj,
    Sum.isRight_map]

/-- **The sign of a covering generator**: the antiperiodic sign of its (first) site. -/
def coverGenSign (N : ℕ) (g : CoverLeg B sc s ×ₗ Fin 2) : ℂ :=
  Sum.elim (fun a ↦ latticeFermionSign N (a.1.1 : Fin 3 → ℤ))
    (fun q ↦ latticeFermionSign N (q.1.1.1.1 : Fin 3 → ℤ)) (ofLex g).1

/-- **The identification of the covering generators with the torus generators** ([CV1,
Proposition 5.1]): `e_g ↦ σ_N(g) e_{λ_N g}`. Its algebra map is the torus side of `ι_X̃`. -/
def coverGenMap [NeZero N] (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) :
    (CoverLeg B sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  Function.ExtendByZero.linearMap ℂ ℂ (coverGenProj hB) ∘ₗ LinearMap.mulLeft ℂ (coverGenSign N)

theorem coverGenMap_single [NeZero N] [DecidableEq (CoverLeg B sc s ×ₗ Fin 2)]
    [DecidableEq (ActivityLeg N sc s ×ₗ Fin 2)]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverGenMap hB (Pi.single g 1) = coverGenSign N g • Pi.single (coverGenProj hB g) 1 :=
  extendByZero_comp_mulLeft_single (coverGenProj_injective hB) _ g

/-! ### Sites over a covering polymer -/

/-- **The sites over a covering polymer and over its reduction correspond** ([CV1, Proposition
5.1]): for cubes of side `s_c` on the torus `(ℤ/s_c K)³`, a covering polymer `X` all of whose sites
lie in `B` has its covering sites mapped bijectively onto the torus sites over `pr X`. -/
theorem bijOn_coverSiteProj_sitesOver {K : ℕ} [NeZero sc] [NeZero K]
    (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) :
    Set.BijOn (coverSiteProj (sc * K))
      (sitesOver (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ)) X :
        Set (CoverSite B))
      (sitesOver (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
        (X.image (latticeProj K)) : Set (ChamberSite (sc * K))) := by
  refine ⟨fun v hv ↦ ?_, (coverSiteProj_injective hB).injOn, fun w hw ↦ ?_⟩
  · have hv' : latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X := (mem_filter.1 (mem_coe.1 hv)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨_, hv', ?_⟩⟩)
    exact (torusCoarse_latticeProj (L := sc) (N' := K) _).symm
  · obtain ⟨z, hz, hzw⟩ := mem_image.1 (mem_filter.1 (mem_coe.1 hw)).2
    obtain ⟨y, hy, hyw⟩ := exists_latticeCoarse_eq (L := sc) (N' := K) (x := w.1) hzw.symm
    refine ⟨(⟨y, hBX y (hy ▸ hz)⟩, w.2), mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
    · simpa [hy] using hz
    · simp [coverSiteProj, hyw]

/-! ### The natural remainder on a flat polymer -/

/-- **The natural remainder on a flat polymer is computed on the cover** ([CV1, Theorem B], the
`(R𝓔)^{nat}` entry of eq:rgcov-reblocked-comparison, with §5.4): on the torus `(ℤ/s_c K)³` with
the generators `ActivityLeg`, the ordinary legs `ψ(x, β) = (x, β, 0)`, `ψ̄(x, β) = (x, β, 1)` and
the cubes `cubeIndex s_c K`, let the covering polymer `X` have all its sites in `B`, the torus
extraction signs over `pr X` be `ε` times the antiperiodic signs of the lift (`ε² = 1`; only the
products `σ σ'` enter; the chamber signs `polymerLiftSign` are such, by
`exists_polymerLiftSign_coverSiteProj`), and the smallness, the pair part and the chain images
correspond. If the family at `pr X` and its value at `ζ₀` are `ι_N x`
and `ι_N x₀`, then `(R E')^{nat}(pr X) = ι_N` of the natural remainder of `x`, `x₀` computed on
the cover without signs. The right side does not depend on the torus. -/
theorem adjustFamily_remainderFamily_eq_coverGenMap {K : ℕ} [NeZero sc] [NeZero K] [Fintype s]
    [LinearOrder (CoverLeg B sc s)] [LinearOrder (ActivityLeg (sc * K) sc s)] {D : Type*}
    (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) {𝒮 : Finset (Finset (Fin 3 → ℤ))}
    {𝒮' : Finset (Finset (Fin 3 → ZMod K))} (h𝒮 : X.image (latticeProj K) ∈ 𝒮' ↔ X ∈ 𝒮)
    (ν : ℝ) {σ' : Finset (Fin 3 → ZMod K) → ChamberSite (sc * K) → ℂ} {ε : ℂ}
    (hε : ε * ε = 1) (hσ : ∀ v : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      σ' (X.image (latticeProj K)) (coverSiteProj (sc * K) v) =
        ε * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ))
    {p : Finset (CoverLeg B sc s ×ₗ Fin 2) → Prop} [DecidablePred p]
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
        (fun a ↦ toLex (Sum.inl a, 1)) 𝒮' ν σ' ζ₀ E') (X.image (latticeProj K)) ζ =
      map (coverGenMap hB) (if X ∈ 𝒮 then
        adjust img p (remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x)
      else remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x) := by
  refine adjustFamily_remainderFamily_eq_map (coverGenProj_injective hB) (coverGenMap_single hB)
    (bijOn_coverSiteProj_sitesOver hB hBX) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun a b h ↦ ?_)
    (fun v _ _ _ ↦ ?_) h𝒮 ν (fun v hv v' hv' β β' ↦ ?_) hp himg hE hE₀
  · have := congrArg (fun g ↦ (ofLex g).2) h
    simp at this
  · exact latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)
  · rw [hσ v (mem_filter.1 hv).2, hσ v' (mem_filter.1 hv').2]
    have ha := latticeFermionSign_mul_self (sc * K) (v.1 : Fin 3 → ℤ)
    have hb := latticeFermionSign_mul_self (sc * K) (v'.1 : Fin 3 → ℤ)
    change ε * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
        (ε * latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ)) *
        (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
          latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ)) = 1 * 1
    linear_combination (latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
        latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ) *
        (latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
          latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ))) * hε +
      latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) *
        latticeFermionSign (sc * K) (v'.1 : Fin 3 → ℤ) * ha + hb

/-! ### The reblocked family over the common reblocking index set -/

/-- **The reblocked family on a flat block set** ([CV1, eq:rgcov-reblocked-comparison] with
eq:rgcov-scaling-intertwining): let the polymers of class `Y` be the torus reblocking index set of
the covering blocks `Yc`, and let each scaled summand at the reduction of a covering polymer `Z`
be `ι (x Z)`. If the scaling of the torus generators intertwines the identifications,
`S_L ∘ ι = ι' ∘ S̃`, the reblocked family at `Y` is `ι'` of the covering sum `∑_Z S̃ (x Z)`
(indexed by `reblockingEquiv`), the same on every torus with these covering summands. At the
chamber block scaling `hS` is `chamberLegScaling_comp_coverGenMap` (`CoverScaling`). -/
theorem reblockFamily_eq_map_sum_coverReblockingSet {ι H C₁ D₀ D₁ J J' G : Type*} [Fintype ι]
    [DecidableEq ι] {L N' : ℕ} [NeZero L] [NeZero N'] {Yc : Finset (ι → ℤ)}
    [Fintype (coverReblockingSet L Yc)] [DecidableEq C₁] [LinearOrder J]
    (hspan : ∀ y ∈ Yc, ∀ y' ∈ Yc, ∀ μ, |y μ - y' μ| + 2 ≤ N')
    {𝒳 : Finset (Finset (ι → ZMod (L * N')))} {cls : Finset (ι → ZMod (L * N')) → Finset C₁}
    {Y : Finset C₁} (h𝒳 : ∀ X, X ∈ 𝒳 ∧ cls X = Y ↔ X ∈ torusReblockingSet L N' Yc)
    (fL : (H → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D₁ → D₀)
    (E : Finset (ι → ZMod (L * N')) → D₀ → ExteriorAlgebra ℂ (H → ℂ)) (ζ : D₁)
    {f : (G → ℂ) →ₗ[ℂ] (H → ℂ)} {S : (G → ℂ) →ₗ[ℂ] (J' → ℂ)} {f' : (J' → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hS : fL ∘ₗ f = f' ∘ₗ S) (x : coverReblockingSet L Yc → ExteriorAlgebra ℂ (G → ℂ))
    (hx : ∀ Z, E (Z.1.image (latticeProj (L * N'))) (scale ζ) = map f (x Z)) :
    reblockFamily 𝒳 cls fL scale E Y ζ = map f' (∑ Z, map S (x Z)) := by
  refine reblockFamily_eq_map_sum 𝒳 cls fL scale E Y ζ f'
    (fun Z ↦ Z.1.image (latticeProj (L * N'))) ⟨fun Z _ ↦ ?_, fun Z _ Z' _ h ↦ ?_, fun X hX ↦ ?_⟩
    (fun Z ↦ map S (x Z)) fun Z ↦ ?_
  · have hZ := (reblockingEquiv hspan Z).2
    rw [reblockingEquiv_apply] at hZ
    exact mem_coe.2 (mem_filter.2 ((h𝒳 _).2 hZ))
  · refine (reblockingEquiv hspan).injective (Subtype.ext ?_)
    rw [reblockingEquiv_apply, reblockingEquiv_apply]
    exact h
  · obtain ⟨hX𝒳, hXY⟩ := mem_filter.1 (mem_coe.1 hX)
    obtain ⟨Z, hZ⟩ := (reblockingEquiv hspan).surjective ⟨X, (h𝒳 X).1 ⟨hX𝒳, hXY⟩⟩
    refine ⟨Z, Set.mem_univ _, ?_⟩
    have := congrArg Subtype.val hZ
    rwa [reblockingEquiv_apply] at this
  · rw [hx, ← AlgHom.comp_apply, map_comp_map, hS, ← map_comp_map, AlgHom.comp_apply]

/-! ### The transport of a covering pair -/

section Transport

open LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **The offset of a reduced short pair is the covering offset**: if `2 |c'_μ - c_μ| < m`,
`torusOffset (pr c) (pr c') = c' - c`. -/
theorem torusOffset_latticeProj {m : ℕ} [NeZero m] {c c' : ι → ℤ}
    (h : ∀ μ, 2 * |c' μ - c μ| < m) :
    torusOffset (latticeProj m c) (latticeProj m c') = c' - c := by
  funext μ
  simp only [torusOffset, latticeProj, Pi.sub_apply, ← Int.cast_sub]
  have ha := neg_abs_le (c' μ - c μ)
  have hb := le_abs_self (c' μ - c μ)
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> linarith [h μ]

/-- **The transport of a reduced short pair is computed on the cover** ([CV1, §5.4], the
pulled-back transport of the chain images): for `2 |c'_μ - c_μ| < m`, `U_B(pr c, pr c')` is the
transport along the six coordinate-order paths of `ℤ^ι` from `c` with offset `c' - c` of the
pulled-back field `B ∘ pr`. -/
theorem pairTransport_latticeProj {m : ℕ} [NeZero m] (q : ℝ)
    (B : LatticeLink (ι → ZMod m) ι → ℂ) {c c' : ι → ℤ} (h : ∀ μ, 2 * |c' μ - c μ| < m) :
    pairTransport q B (latticeProj m c) (latticeProj m c') =
      Complex.exp (Complex.I * q * (contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) c
        (c' - c)).complexExtend fun l ↦ B (linkLatticeProj m l)) := by
  set p : (ι → ℤ) →+ (ι → ZMod m) := (Int.castAddHom (ZMod m)).compLeft ι
  have hp : (fun ν ↦ p (Pi.single ν 1)) = (Pi.single · (1 : ZMod m)) := by
    funext ν μ
    by_cases h' : μ = ν
    · subst h'; simp [p]
    · simp [p, h']
  have key := fun A ↦ contourSumₗ_comp p c (c' - c) A
  rw [hp] at key
  rw [pairTransport, torusOffset_latticeProj h, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply]
  change Complex.exp (Complex.I * q * ((contourSumₗ (Pi.single · (1 : ZMod m)) (p c) (c' - c)
    fun l ↦ (B l).re : ℂ) + Complex.I * (contourSumₗ (Pi.single · (1 : ZMod m)) (p c) (c' - c)
    fun l ↦ (B l).im : ℂ))) = _
  rw [key, key]
  rfl

/-- **The transports of a covering pair agree on two tori** ([CV1, §5.4]): if the two link fields
have equal lifts on the links of the six coordinate-order paths from `c` with offset `c' - c`, and
`2 |c'_μ - c_μ| < m₁, m₂`, the transports of the reductions are equal. -/
theorem pairTransport_latticeProj_eq {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (q : ℝ)
    {B₁ : LatticeLink (ι → ZMod m₁) ι → ℂ} {B₂ : LatticeLink (ι → ZMod m₂) ι → ℂ}
    {c c' : ι → ℤ} (h₁ : ∀ μ, 2 * |c' μ - c μ| < m₁) (h₂ : ∀ μ, 2 * |c' μ - c μ| < m₂)
    (hB : ∀ w ∈ contourFamily (c' - c), ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) c w,
      B₁ (linkLatticeProj m₁ l) = B₂ (linkLatticeProj m₂ l)) :
    pairTransport q B₁ (latticeProj m₁ c) (latticeProj m₁ c') =
      pairTransport q B₂ (latticeProj m₂ c) (latticeProj m₂ c') := by
  rw [pairTransport_latticeProj q B₁ h₁, pairTransport_latticeProj q B₂ h₂,
    LinearMap.complexExtend_apply, LinearMap.complexExtend_apply,
    contourSumₗ_congr _ c _ fun w hw l hl ↦ by rw [hB w hw l hl],
    contourSumₗ_congr _ c (c' - c) (A := fun l ↦ (B₁ (linkLatticeProj m₁ l)).im)
      fun w hw l hl ↦ by rw [hB w hw l hl]]

end Transport

end Extraction

end AbelianGauge
