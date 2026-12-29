/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedContraction

/-!
# The chain images on the cover

[CV1, eq:rgcov-adjustment-intertwining]: "For a small polymer, the adjustment `Θ_{X,B}` uses
averages over shortest chains of `M`-cubes in `X`. Common faces, path membership and transports
are identical on its lift, as are its volume and the coefficients `d_X^α`. Therefore
`ι_X̃ Θ_{X₁,B₁} = Θ_{X₂,B₂} ι_X̃`."

The chain images of the chamber generators (`chamberChainImg`) computed on the covering lattice:

* `CoverCube`, `coverCube`, `coverCentre`, `coverCubeCentre`: the covering cubes of side `s_c` of
  the sites of `B`, the cube of a covering site and the covering chamber site over a cube centre
  `s_c c + ⌊s_c/2⌋`;
* `CoverPair.ofSites`, `coverPairGen`: the covering Hölder pair generators;
* `coverPairTransport`: the transport along the six coordinate-order paths of `ℤ^ι` (the
  covering side of `pairTransport`), `pairTransport_latticeProj_eq_coverPairTransport`;
* `torusSupDist_latticeProj`: the torus sup distance of a reduced short pair is the sup distance
  `dist` of `ℤ^ι`;
* `coverCubeGraph`, `coverPolymer`, `coverChainImg`: `chainImg` on the face graph of the
  covering cubes with these data and the sup distance weights `(max(dist, 1)/n)^α`;
* `coverCube_coverCubeCentre`, `sitesOver_coverPolymer`, `image_coverPolymer`,
  `abs_sub_le_of_isChainPair`: the centres of a cube lie in it, the sites and the reduction of a
  covering polymer, and the points of a chain pair are at sup distance at most `s_c`.

**`coverGenMap_coverChainImg`** (the premise `himg` of
`adjustFamily_remainderFamily_eq_coverGenMap` at the chamber chain images): on the torus
`(ℤ/s_c K)³`, for a covering polymer `X` all of whose sites lie in `B`, of span at most `K - 2` in
every coordinate, with polymer signs `σ' (pr X) (pr v) = σ X v · sgn_N(v)` over `X` and a covering
field that is the lift of the torus field on the six-path links of the short pairs over `X`,
`ι (Θ̃ g) = sgn_N(g) Θ (λ_N g)` for every covering generator `g`.
`adjustFamily_remainderFamily_chamberChainImg_eq_coverGenMap` is
`adjustFamily_remainderFamily_eq_coverGenMap` at these chain images.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.1 and
  eq:rgcov-adjustment-intertwining (line 1891).
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex`), §3.2.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian SimpleGraph

namespace AbelianGauge.Extraction

open OddCover

/-! ### The transport and the distance of a covering pair -/

section Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The transport of a covering pair** (the covering side of `pairTransport`): the transport of
the field `B` along the six coordinate-order paths of `ℤ^ι` from `c` with offset `c' - c`. -/
def coverPairTransport (q : ℝ) (B : LatticeLink (ι → ℤ) ι → ℂ) (c c' : ι → ℤ) : ℂ :=
  Complex.exp (Complex.I * q *
    (contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) c (c' - c)).complexExtend B)

/-- **The torus transport of a reduced short pair is the covering transport** of any field that is
the lift of the torus field on the six-path links (`pairTransport_latticeProj`). -/
theorem pairTransport_latticeProj_eq_coverPairTransport {m : ℕ} [NeZero m] (q : ℝ)
    {B : LatticeLink (ι → ZMod m) ι → ℂ} {B' : LatticeLink (ι → ℤ) ι → ℂ} {c c' : ι → ℤ}
    (h : ∀ μ, 2 * |c' μ - c μ| < m)
    (hB : ∀ w ∈ contourFamily (c' - c), ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) c w,
      B' l = B (linkLatticeProj m l)) :
    pairTransport q B (latticeProj m c) (latticeProj m c') = coverPairTransport q B' c c' := by
  rw [pairTransport_latticeProj q B h, coverPairTransport, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply,
    contourSumₗ_congr _ c (c' - c) (A := fun l ↦ (B (linkLatticeProj m l)).re)
      (A' := fun l ↦ (B' l).re) fun w hw l hl ↦ by rw [hB w hw l hl],
    contourSumₗ_congr _ c (c' - c) (A := fun l ↦ (B (linkLatticeProj m l)).im)
      (A' := fun l ↦ (B' l).im) fun w hw l hl ↦ by rw [hB w hw l hl]]

omit [DecidableEq ι] in
/-- **The torus sup distance of a reduced short pair is the sup distance of `ℤ^ι`**. -/
theorem torusSupDist_latticeProj [Nonempty ι] {m : ℕ} [NeZero m] {x y : ι → ℤ}
    (h : ∀ μ, 2 * |x μ - y μ| < m) :
    (ZMod.torusSupDist (latticeProj m x) (latticeProj m y) : ℝ) = dist x y := by
  have hμ : ∀ μ, ((latticeProj m x μ - latticeProj m y μ).valMinAbs.natAbs : ℝ) =
      dist (x μ) (y μ) := fun μ ↦ by
    have hv : (latticeProj m x μ - latticeProj m y μ).valMinAbs = x μ - y μ := by
      simp only [latticeProj, ← Int.cast_sub]
      have ha := neg_abs_le (x μ - y μ)
      have hb := le_abs_self (x μ - y μ)
      refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> linarith [h μ]
    rw [hv, Int.dist_eq, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  refine le_antisymm ?_ ((dist_pi_le_iff (Nat.cast_nonneg _)).2 fun μ ↦ ?_)
  · obtain ⟨μ, -, hμ'⟩ := Finset.exists_mem_eq_sup (univ : Finset ι) univ_nonempty
      fun μ ↦ (latticeProj m x μ - latticeProj m y μ).valMinAbs.natAbs
    rw [ZMod.torusSupDist, hμ', hμ]
    exact dist_le_pi_dist x y μ
  · rw [← hμ]
    exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist _ _ μ

end Transport

/-! ### The covering cubes, centres and pairs -/

section Cubes

variable {B : Finset (Fin 3 → ℤ)} {sc : ℕ} {s : Type*}

/-- **The covering cubes over `B`**: the cubes `⌊z / s_c⌋` of side `s_c` of the sites `z ∈ B`. -/
abbrev CoverCube (B : Finset (Fin 3 → ℤ)) (sc : ℕ) : Type := B.image (latticeCoarse sc)

/-- **The cube of a covering chamber site.** -/
def coverCube (v : CoverSite B) : CoverCube B sc :=
  ⟨latticeCoarse sc (v.1 : Fin 3 → ℤ), mem_image_of_mem _ v.1.2⟩

/-- **The centre `s_c c + ⌊s_c/2⌋` of the covering cube `c`** (`torusBlockCenter_intCast`). -/
def coverCentre (sc : ℕ) (c : Fin 3 → ℤ) : Fin 3 → ℤ := fun μ ↦ sc * c μ + (sc / 2 : ℕ)

theorem latticeCoarse_coverCentre [NeZero sc] (c : Fin 3 → ℤ) :
    latticeCoarse sc (coverCentre sc c) = c := by
  funext μ
  have h0 : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have h1 : ((sc / 2 : ℕ) : ℤ) < sc := by exact_mod_cast Nat.div_lt_self (by omega) one_lt_two
  simp only [latticeCoarse, coverCentre]
  rw [show (sc : ℤ) * c μ + ((sc / 2 : ℕ) : ℤ) = ((sc / 2 : ℕ) : ℤ) + sc * c μ by ring,
    Int.add_mul_ediv_left _ _ h0.ne', Int.ediv_eq_zero_of_lt (by positivity) h1, zero_add]

/-- **The centre of a covering cube with a given label** (the covering side of
`cubeCentreSite`): the covering chamber site over the centre of the cube `c`, with the label of
`w`, when that centre lies in `B` (otherwise `w`; the chain images read only the cubes of
polymers all of whose sites lie in `B`). -/
def coverCubeCentre (c : CoverCube B sc) (w : CoverSite B) : CoverSite B :=
  if h : coverCentre sc c.1 ∈ B then (⟨_, h⟩, w.2) else w

/-- **The covering Hölder pair of two covering chamber sites** (the covering side of
`HolderPair.ofSites`): `(x, x')` when the sites are distinct at sup distance at most `s_c`;
otherwise the pair of `x` with its relabelling by the sign reversal. -/
def CoverPair.ofSites (x x' : CoverSite B) : CoverPair B sc :=
  ⟨if x ≠ x' ∧ ∀ μ, |(x.1 : Fin 3 → ℤ) μ - (x'.1 : Fin 3 → ℤ) μ| ≤ sc then (x, x')
    else (x, (x.1, x.2 * SemidirectProduct.inl fun _ ↦ -1)), by
    split_ifs with h
    · exact h
    · refine ⟨fun h' ↦ ?_, fun μ ↦ by simp⟩
      have h2 : x.2 = x.2 * SemidirectProduct.inl fun _ ↦ -1 := congrArg Prod.snd h'
      exact ne_mul_inl_neg_one (N := 1) (0, x.2) (Prod.ext rfl h2)⟩

/-- **The covering pair generators** `χ(a, a', β)`, `χ̄(a, a', β)`. -/
def coverPairGen (b : Fin 2) (a : CoverSite B × CoverSite B × s) : CoverLeg B sc s ×ₗ Fin 2 :=
  toLex (Sum.inr (CoverPair.ofSites a.1 a.2.1, a.2.2), b)

end Cubes

theorem CoverPair.ofSites_fst {B : Finset (Fin 3 → ℤ)} {sc : ℕ} (x x' : CoverSite B) :
    (CoverPair.ofSites (sc := sc) x x').1.1 = x := by
  simp only [CoverPair.ofSites]
  split_ifs <;> rfl

/-- **The covering pairs reduce to the torus pairs**: a short pair of distinct covering sites
reduces to the Hölder pair of the reductions. -/
theorem coverPairProj_ofSites {B : Finset (Fin 3 → ℤ)} {sc N : ℕ} [NeZero N]
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ))) {x x' : CoverSite B} (hne : x ≠ x')
    (hd : ∀ μ, |(x.1 : Fin 3 → ℤ) μ - (x'.1 : Fin 3 → ℤ) μ| ≤ sc) :
    coverPairProj hB (CoverPair.ofSites (sc := sc) x x') =
      HolderPair.ofSites (coverSiteProj N x) (coverSiteProj N x') := by
  refine Subtype.ext ?_
  rw [HolderPair.ofSites_of_ne ((coverSiteProj_injective hB).ne hne)
    (torusSupDist_latticeProj_le hd)]
  simp [coverPairProj, CoverPair.ofSites, hne, hd]

/-! ### The chain images on the cover -/

section ChainImage

variable {B : Finset (Fin 3 → ℤ)} {sc : ℕ} {s : Type*}

/-- **The face graph of the covering cubes over `B`.** -/
abbrev coverCubeGraph (B : Finset (Fin 3 → ℤ)) (sc : ℕ) : SimpleGraph (CoverCube B sc) :=
  (cubeWallGraph (Fin 3) ℤ).comap Subtype.val

/-- **A covering polymer as a set of covering cubes over `B`.** -/
def coverPolymer (B : Finset (Fin 3 → ℤ)) (sc : ℕ) (X : Finset (Fin 3 → ℤ)) :
    Finset (CoverCube B sc) :=
  X.subtype (· ∈ B.image (latticeCoarse sc))

theorem mem_coverPolymer {X : Finset (Fin 3 → ℤ)} {c : CoverCube B sc} :
    c ∈ coverPolymer B sc X ↔ c.1 ∈ X :=
  mem_subtype

variable [Fintype s] [DecidableEq s]

/-- **The chain images on the cover** (the covering side of `chamberChainImg`, [CV1,
eq:rgcov-adjustment-intertwining]): `chainImg` on the face graph of the covering cubes of side
`s_c`, with the covering centres `coverCubeCentre`, the ordinary legs `ψ(x, β) = (x, β, 0)`,
`ψ̄(x, β) = (x, β, 1)`, the pair generators `coverPairGen`, the transports
`coverPairTransport q (𝒜̃ + 𝒞̃)` of a covering field, the Hölder weights `d(x, x')^α`,
`d = max(|x - x'|_∞, η)` with `η = 1/n`, and the polymer signs `σ`. -/
def coverChainImg (n : ℕ) (q α : ℝ) (σ : Finset (CoverCube B sc) → CoverSite B → ℂ)
    (X : Finset (CoverCube B sc))
    (ζ : (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ))
    (g : CoverLeg B sc s ×ₗ Fin 2) : CoverLeg B sc s ×ₗ Fin 2 → ℂ :=
  chainImg (coverCubeGraph B sc) coverCube coverCubeCentre
    (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) (coverPairGen 0)
    (coverPairGen 1) (fun ζ a b ↦ coverPairTransport q (ζ.1 + ζ.2) (a.1 : Fin 3 → ℤ) b.1)
    (fun a b ↦ (max (dist (a.1 : Fin 3 → ℤ) b.1) 1 / n) ^ α) σ X ζ g

end ChainImage

/-! ### The cubes, centres and chain pairs of a covering polymer -/

section Polymer

variable {B : Finset (Fin 3 → ℤ)} {sc : ℕ} [NeZero sc] {X : Finset (Fin 3 → ℤ)}

omit [NeZero sc] in
theorem coverCubeCentre_of_mem {c : CoverCube B sc} (h : coverCentre sc c.1 ∈ B)
    (w : CoverSite B) : coverCubeCentre c w = (⟨coverCentre sc c.1, h⟩, w.2) := by
  simp [coverCubeCentre, h]

theorem coverCentre_mem (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) {c : Fin 3 → ℤ}
    (hc : c ∈ X) : coverCentre sc c ∈ B :=
  hBX _ (by rwa [latticeCoarse_coverCentre])

/-- The centres of a cube of a covering polymer lie in it. -/
theorem coverCube_coverCubeCentre (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    {c : CoverCube B sc} (hc : c ∈ coverPolymer B sc X) (w : CoverSite B) :
    coverCube (coverCubeCentre c w) = c := by
  rw [coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hc))]
  exact Subtype.ext (latticeCoarse_coverCentre _)

omit [NeZero sc] in
theorem sitesOver_coverPolymer :
    sitesOver coverCube (coverPolymer B sc X) =
      sitesOver (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ)) X := by
  ext v
  simp only [sitesOver, mem_filter, mem_univ, true_and, mem_coverPolymer, coverCube]

theorem image_coverPolymer (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B) (K : ℕ) :
    (coverPolymer B sc X).image (fun c ↦ latticeProj K c.1) = X.image (latticeProj K) := by
  ext y
  simp only [mem_image, mem_coverPolymer]
  refine ⟨fun ⟨c, hc, hy⟩ ↦ ⟨c.1, hc, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, ?_⟩, hx, hy⟩⟩
  exact mem_image.2 ⟨_, coverCentre_mem hBX hx, latticeCoarse_coverCentre x⟩

/-- A covering site is at sup distance at most `s_c` from the centre of its cube. -/
theorem abs_coverCentre_latticeCoarse_sub_le (z : Fin 3 → ℤ) (μ : Fin 3) :
    |coverCentre sc (latticeCoarse sc z) μ - z μ| ≤ sc := by
  have h0 : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have h1 : ((sc / 2 : ℕ) : ℤ) ≤ sc := by exact_mod_cast Nat.div_le_self _ _
  have h2 : (0 : ℤ) ≤ ((sc / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
  have hr := Int.mul_ediv_add_emod (z μ) sc
  have hr0 := Int.emod_nonneg (z μ) h0.ne'
  have hr1 := Int.emod_lt_of_pos (z μ) h0
  simp only [coverCentre, latticeCoarse]
  rw [abs_le]
  constructor <;> linarith

/-- **The points of a covering chain pair are at sup distance at most `s_c`.** -/
theorem abs_sub_le_of_isChainPair (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    {p q : CoverSite B}
    (h : IsChainPair (coverCubeGraph B sc) coverCube coverCubeCentre (coverPolymer B sc X) p q)
    (μ : Fin 3) : |(q.1 : Fin 3 → ℤ) μ - (p.1 : Fin 3 → ℤ) μ| ≤ sc := by
  rcases h with ⟨hp, rfl⟩ | ⟨c, hc, c', hc', hadj, w, rfl, rfl⟩ | ⟨hq, w, rfl⟩
  · rw [coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hp))]
    exact abs_coverCentre_latticeCoarse_sub_le _ μ
  · rw [coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hc)),
      coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hc'))]
    have h0 : (0 : ℤ) ≤ sc := Nat.cast_nonneg _
    obtain ⟨-, ν, hν | hν⟩ := (cubeWallGraph_adj_iff (R := ℤ)).1 hadj
    · have := congrFun hν μ
      simp only [coverCentre, ← this, Pi.add_apply]
      by_cases h' : μ = ν
      · subst h'
        simp only [Pi.single_eq_same]
        rw [show (sc : ℤ) * (c.1 μ + 1) + ((sc / 2 : ℕ) : ℤ) - (sc * c.1 μ + ((sc / 2 : ℕ) : ℤ))
          = sc by ring, abs_of_nonneg h0]
      · simp [h', h0]
    · have := congrFun hν μ
      simp only [coverCentre, this, Pi.add_apply]
      by_cases h' : μ = ν
      · subst h'; simp only [Pi.single_eq_same]; rw [abs_le]; constructor <;> linarith
      · simp [h', h0]
  · rw [abs_sub_comm, coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hq))]
    exact abs_coverCentre_latticeCoarse_sub_le _ μ

end Polymer

/-! ### The chain images agree on the cover -/

section Agreement

variable {B : Finset (Fin 3 → ℤ)} {sc K : ℕ} [NeZero sc] [NeZero K] {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (ActivityLeg (sc * K) sc s)]

/-- **The chain images of the chamber generators are computed on the cover** ([CV1,
Proposition 5.1 and eq:rgcov-adjustment-intertwining] at the carrier objects; the premise `himg`
of `adjustFamily_remainderFamily_eq_coverGenMap`): on the torus `(ℤ/s_c K)³`, let the covering
polymer `X` have all its sites in `B` (on which the reduction is injective) and span at most
`K - 2` in every coordinate, `K ≥ 3`, let the torus polymer signs over `pr X` be the covering
signs times the antiperiodic signs, and let the covering field `ζc` be the lift of the torus field
`ζ` on the links of the six coordinate-order paths between the sites over `X` at sup distance at
most `s_c`. Then `ι (Θ̃ g) = sgn_N(g) Θ (λ_N g)` for every covering generator `g`: the image of
the covering chain image is the torus chain image of the reduced generator. -/
theorem coverGenMap_coverChainImg (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ)))
    {X : Finset (Fin 3 → ℤ)} (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    (hspan : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 2 ≤ K) (hK : 3 ≤ K) (n : ℕ) (q α : ℝ)
    {σ : Finset (CoverCube B sc) → CoverSite B → ℂ}
    {σ' : Finset (Fin 3 → ZMod K) → ChamberSite (sc * K) → ℂ}
    (hσ : ∀ v : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      σ' (X.image (latticeProj K)) (coverSiteProj (sc * K) v) =
        σ (coverPolymer B sc X) v * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ))
    {ζ : (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ)}
    {ζc : (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ)}
    (hζ : ∀ v v' : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      latticeCoarse sc (v'.1 : Fin 3 → ℤ) ∈ X →
      (∀ μ, |(v'.1 : Fin 3 → ℤ) μ - (v.1 : Fin 3 → ℤ) μ| ≤ sc) →
      ∀ w ∈ contourFamily ((v'.1 : Fin 3 → ℤ) - (v.1 : Fin 3 → ℤ)),
        ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) (v.1 : Fin 3 → ℤ) w,
          ζc.1 l + ζc.2 l = ζ.1 (linkLatticeProj (sc * K) l) + ζ.2 (linkLatticeProj (sc * K) l))
    (g : CoverLeg B sc s ×ₗ Fin 2) :
    coverGenMap hB (coverChainImg n q α σ (coverPolymer B sc X) ζc g) =
      coverGenSign (sc * K) g •
        chamberChainImg rfl n q α σ' (X.image (latticeProj K)) ζ (coverGenProj hB g) := by
  have hsc0 : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have hK' : (3 : ℤ) ≤ K := by exact_mod_cast hK
  have hsmall {x y : Fin 3 → ℤ} (h : ∀ μ, |y μ - x μ| ≤ sc) (μ : Fin 3) :
      2 * |y μ - x μ| < ((sc * K : ℕ) : ℤ) := by
    have := h μ
    push_cast
    nlinarith
  have hctrX : ∀ x ∈ coverPolymer B sc X, ∀ w, coverCube (coverCubeCentre x w) = x :=
    fun x hx w ↦ coverCube_coverCubeCentre hBX hx w
  have hover {v : CoverSite B} (hv : v ∈ sitesOver coverCube (coverPolymer B sc X)) :
      latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X :=
    mem_coverPolymer.1 (mem_filter.1 hv).2
  have hκ : Set.InjOn (fun c : CoverCube B sc ↦ latticeProj K c.1)
      (coverPolymer B sc X : Set (CoverCube B sc)) := fun x hx y hy h ↦
    Subtype.ext (EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt (N := K) h fun μ ↦ by
      linarith [hspan _ (mem_coverPolymer.1 hx) _ (mem_coverPolymer.1 hy) μ])
  have hadj : ∀ x ∈ coverPolymer B sc X, ∀ y ∈ coverPolymer B sc X,
      (cubeWallGraph (Fin 3) (ZMod K)).Adj (latticeProj K x.1) (latticeProj K y.1) ↔
        (coverCubeGraph B sc).Adj x y := by
    intro x hx y hy
    have hxy := hspan _ (mem_coverPolymer.1 hx) _ (mem_coverPolymer.1 hy)
    have hbd (μ : Fin 3) (ν : Fin 3) :
        |(x.1 + Pi.single μ 1 : Fin 3 → ℤ) ν - y.1 ν| < K ∧
          |x.1 ν - (y.1 + Pi.single μ 1 : Fin 3 → ℤ) ν| < K := by
      have h1 : |(Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν| ≤ 1 := by
        by_cases h : ν = μ <;> simp [h]
      have h2 := abs_add_le (x.1 ν - y.1 ν) ((Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν)
      have h3 := abs_add_le (x.1 ν - y.1 ν) (-(Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν)
      rw [abs_neg] at h3
      rw [Pi.add_apply, Pi.add_apply]
      constructor
      · rw [show x.1 ν + (Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν - y.1 ν =
          x.1 ν - y.1 ν + (Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν by ring]
        linarith [hxy ν]
      · rw [show x.1 ν - (y.1 ν + (Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν) =
          x.1 ν - y.1 ν + -(Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν by ring]
        linarith [hxy ν]
    constructor
    · intro h
      obtain ⟨hne, μ, hμ | hμ⟩ := (cubeWallGraph_adj_iff (R := ZMod K)).1 h
      · refine (cubeWallGraph_adj_iff (R := ℤ)).2 ⟨fun h' ↦ hne (by rw [h']), μ, Or.inl ?_⟩
        refine EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt (N := K) ?_ fun ν ↦ (hbd μ ν).1
        change latticeProj K (x.1 + Pi.single μ 1) = latticeProj K y.1
        rw [latticeProj_add, latticeProj_single, hμ]
      · refine (cubeWallGraph_adj_iff (R := ℤ)).2 ⟨fun h' ↦ hne (by rw [h']), μ, Or.inr ?_⟩
        refine EuclideanSpace.eq_of_intCast_eq_of_abs_sub_lt (N := K) ?_ fun ν ↦ (hbd μ ν).2
        change latticeProj K x.1 = latticeProj K (y.1 + Pi.single μ 1)
        rw [latticeProj_add, latticeProj_single, hμ]
    · intro h
      rcases latticeProj_eq_or_adj (n := K) (z := x.1) (z' := y.1) h with he | ha
      · exact absurd (hκ hx hy he) h.ne
      · exact ha
  have hcube : ∀ v : CoverSite B, cubeIndex sc K (coverSiteProj (sc * K) v).1 =
      latticeProj K (coverCube (sc := sc) v).1 :=
    fun v ↦ torusCoarse_latticeProj (L := sc) (N' := K) _
  have hctr : ∀ x ∈ coverPolymer B sc X, ∀ v, coverSiteProj (sc * K) (coverCubeCentre x v) =
      cubeCentreSite rfl (latticeProj K x.1) (coverSiteProj (sc * K) v) := by
    intro x hx v
    rw [coverCubeCentre_of_mem (coverCentre_mem hBX (mem_coverPolymer.1 hx))]
    simp only [coverSiteProj, cubeCentreSite, siteCast_rfl]
    congr 1
    exact (torusBlockCenter_intCast (M := K) sc x.1).symm
  have hsites : sitesOver (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
      ((coverPolymer B sc X).image fun c ↦ latticeProj K c.1) =
        (sitesOver coverCube (coverPolymer B sc X)).image (coverSiteProj (sc * K)) := by
    rw [image_coverPolymer hBX, sitesOver_coverPolymer]
    refine coe_injective ?_
    rw [coe_image, (bijOn_coverSiteProj_sitesOver hB hBX).image_eq]
  have key := map_chainImg_of_single (f := coverGenMap hB) (c := coverGenSign (sc * K))
    (κ := fun c : CoverCube B sc ↦ latticeProj K c.1) (cube := coverCube)
    (cube' := fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1) (ctr := coverCubeCentre)
    (ctr' := cubeCentreSite rfl) (Gc := coverCubeGraph B sc)
    (Gc' := cubeWallGraph (Fin 3) (ZMod K))
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
    (ψb := fun a ↦ (toLex (Sum.inl a, 1) : CoverLeg B sc s ×ₗ Fin 2))
    (ψ' := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
    (ψb' := fun a ↦ (toLex (Sum.inl a, 1) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
    (χ := coverPairGen 0) (χb := coverPairGen 1) (χ' := pairGen 0) (χb' := pairGen 1)
    (u := fun ζ a b ↦ coverPairTransport q (ζ.1 + ζ.2) (a.1 : Fin 3 → ℤ) b.1)
    (u' := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1)
    (dα := fun a b ↦ (max (dist (a.1 : Fin 3 → ℤ) b.1) 1 / n) ^ α)
    (dα' := fun a b ↦ (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α) (σ := σ) (σ' := σ')
    (τ := fun v ↦ latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ)) (ζ := ζc) (ζ' := ζ)
    (coverGenProj_injective hB) (coverGenMap_single hB) (coverSiteProj_injective hB) hκ hadj
    hcube hctr hsites (fun _ _ h ↦ by simpa using h) (fun _ _ h ↦ by simpa using h)
    (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simpa using h) (fun _ _ h ↦ by simpa using h)
    (fun _ _ h ↦ by simp at h) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun v ↦ latticeFermionSign_mul_self _ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hctrX
    (fun v hv ↦ by rw [image_coverPolymer hBX]; exact hσ v (hover hv)) ?_ g
  · rwa [image_coverPolymer hBX] at key
  intro p p' hpp' hne
  have hd := abs_sub_le_of_isChainPair hBX hpp'
  have hd' : ∀ μ, |(p.1 : Fin 3 → ℤ) μ - (p'.1 : Fin 3 → ℤ) μ| ≤ sc := fun μ ↦ by
    rw [abs_sub_comm]; exact hd μ
  refine ⟨?_, ?_, fun β ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact pairTransport_latticeProj_eq_coverPairTransport q (hsmall hd) fun w hw l hl ↦
      hζ p p' (hover (hpp'.fst_mem_sitesOver hctrX)) (hover (hpp'.snd_mem_sitesOver hctrX)) hd w
        hw l hl
  · change (max (ZMod.torusSupDist (latticeProj (sc * K) (p.1 : Fin 3 → ℤ))
        (latticeProj (sc * K) (p'.1 : Fin 3 → ℤ)) : ℝ) 1 / n) ^ α = _
    rw [torusSupDist_latticeProj (hsmall hd')]
  · simp only [coverGenProj, coverPairGen, pairGen, ofLex_toLex, coverLegProj, Sum.map_inr,
      Prod.map, id, coverPairProj_ofSites hB hne hd']
  · simp only [coverGenProj, coverPairGen, pairGen, ofLex_toLex, coverLegProj, Sum.map_inr,
      Prod.map, id, coverPairProj_ofSites hB hne hd']
  · simp only [coverGenSign, coverPairGen, ofLex_toLex, Sum.elim_inr, CoverPair.ofSites_fst]
  · simp only [coverGenSign, coverPairGen, ofLex_toLex, Sum.elim_inr, CoverPair.ofSites_fst]

/-- **The natural remainder on a flat polymer at the chamber chain images** ([CV1, Theorem B], the
`(R𝓔)^{nat}` entry of eq:rgcov-reblocked-comparison, with eq:rgcov-adjustment-intertwining):
`adjustFamily_remainderFamily_eq_coverGenMap` at the torus chain images `chamberChainImg` and the
covering chain images `coverChainImg` with the constant covering sign `ε`, its premise `himg`
discharged by `coverGenMap_coverChainImg`. -/
theorem adjustFamily_remainderFamily_chamberChainImg_eq_coverGenMap
    [LinearOrder (CoverLeg B sc s)]
    (hB : Set.InjOn (latticeProj (sc * K)) (B : Set (Fin 3 → ℤ))) {X : Finset (Fin 3 → ℤ)}
    (hBX : ∀ z, latticeCoarse sc z ∈ X → z ∈ B)
    (hspan : ∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + 2 ≤ K) (hK : 3 ≤ K)
    {𝒮 : Finset (Finset (Fin 3 → ℤ))} {𝒮' : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒮 : X.image (latticeProj K) ∈ 𝒮' ↔ X ∈ 𝒮) (ν : ℝ) (n : ℕ) (q α : ℝ)
    {σ' : Finset (Fin 3 → ZMod K) → ChamberSite (sc * K) → ℂ} {ε : ℂ} (hε : ε * ε = 1)
    (hσ : ∀ v : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      σ' (X.image (latticeProj K)) (coverSiteProj (sc * K) v) =
        ε * latticeFermionSign (sc * K) (v.1 : Fin 3 → ℤ))
    {p : Finset (CoverLeg B sc s ×ₗ Fin 2) → Prop} [DecidablePred p]
    {p' : Finset (ActivityLeg (sc * K) sc s ×ₗ Fin 2) → Prop} [DecidablePred p']
    (hp : ∀ S, p' (S.map ⟨coverGenProj hB, coverGenProj_injective hB⟩) ↔ p S)
    {ζ₀ ζ : (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ)}
    {ζc : (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ℤ) (Fin 3) → ℂ)}
    (hζ : ∀ v v' : CoverSite B, latticeCoarse sc (v.1 : Fin 3 → ℤ) ∈ X →
      latticeCoarse sc (v'.1 : Fin 3 → ℤ) ∈ X →
      (∀ μ, |(v'.1 : Fin 3 → ℤ) μ - (v.1 : Fin 3 → ℤ) μ| ≤ sc) →
      ∀ w ∈ contourFamily ((v'.1 : Fin 3 → ℤ) - (v.1 : Fin 3 → ℤ)),
        ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) (v.1 : Fin 3 → ℤ) w,
          ζc.1 l + ζc.2 l = ζ.1 (linkLatticeProj (sc * K) l) + ζ.2 (linkLatticeProj (sc * K) l))
    {E' : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (sc * K)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (sc * K) sc s ×ₗ Fin 2 → ℂ)}
    {x x₀ : ExteriorAlgebra ℂ (CoverLeg B sc s ×ₗ Fin 2 → ℂ)}
    (hE : E' (X.image (latticeProj K)) ζ = map (coverGenMap hB) x)
    (hE₀ : E' (X.image (latticeProj K)) ζ₀ = map (coverGenMap hB) x₀) :
    adjustFamily p' 𝒮' (chamberChainImg rfl n q α σ') (remainderFamily
        (fun v : ChamberSite (sc * K) ↦ cubeIndex sc K v.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (sc * K) sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) 𝒮' ν σ' ζ₀ E') (X.image (latticeProj K)) ζ =
      map (coverGenMap hB) (if X ∈ 𝒮 then
        adjust (coverChainImg n q α (fun _ _ ↦ ε) (coverPolymer B sc X) ζc) p
          (remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
            (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x)
      else remainder (fun v : CoverSite B ↦ latticeCoarse sc (v.1 : Fin 3 → ℤ))
          (fun a ↦ (toLex (Sum.inl a, 0) : CoverLeg B sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) 𝒮 ν (fun _ _ ↦ 1) (fun _ ↦ x₀) X x) :=
  adjustFamily_remainderFamily_eq_coverGenMap hB hBX h𝒮 ν hε hσ hp
    (fun _ i ↦ coverGenMap_coverChainImg hB hBX hspan hK n q α (σ := fun _ _ ↦ ε) hσ hζ i) hE hE₀

end Agreement

end AbelianGauge.Extraction
