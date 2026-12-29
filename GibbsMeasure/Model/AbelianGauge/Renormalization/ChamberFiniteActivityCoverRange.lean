/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityCopyLiftChain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivityCoverRange
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstCopy

/-!
# The finite activity at the levels `k ≥ 1` lies in the image of the two cover maps

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (l.13262–13266: "the component proof in
prop:rgnl-finite-locality confines the surviving fermion columns to `U_i` itself ... thus these
are polynomials in just the identified generators") at `k ≥ 1`, with the legs of l.13100–13102
("ordinary legs over `X̃` and admissible pair legs lie in `X̃^{~1}`"): on the torus
`(ℤ/L^k N₁)³` with cubes of side `s_c`, for a covering set `Ỹ`, a set `B` of covering sites on
which the reduction is injective and which contains the sites over the cubes within one of `Ỹ`,
a set `B_u` of covering unit sites containing the blocks of the sites of `B`, and a polymer set
`Y` in the reduction of `Ỹ`, the finite activity `F(Y)` is the image under the two cover maps
(`coverUnitGenMap` on the unit modes, `coverFirstGenMap` on the generators of the first
localization) of its signed pullback to the covering generators over `B_u` and `B`. It is the
level `k ≥ 1` form of `map_coverSpinorGenMap_prodMap_coverGenMap_levelZeroFiniteActivity`
(`Renormalization/LevelZeroFiniteActivityCoverRange`).

* `Extraction.coverUnitGenMap_pullback_single`, `Extraction.coverFirstGenMap_pullback_single`:
  each cover map after its signed pullback fixes the generators of the reduced covering modes
  and generators.
* **`map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity`** (the RANGE statement
  with its explicit preimage) and
  `chamberFiniteActivity_mem_range_map_coverUnitGenMap_prodMap_coverFirstGenMap`: from the mode
  locality `chamberFiniteActivity_mem_localSubalgebra` and the leg locality
  `chamberFiniteActivity_mem_adjoin_isActivityLeg` at the aligned coarse blocks.
* **`exists_chamberFiniteActivity_eq_map_cover_and_copyFirstAlgMap_eq`**: one covering element
  whose image under the cover maps of the smaller torus is `F(Y)` and whose image under the
  cover maps of a top torus is `copyFirstAlgMap (F(Y))`.

The statements hold for every photon field, polymer set, mass and connection pair and for all
incoming activities with their legs admissible for their polymers: they are statements on
generators only. NOT HERE, said first: the cover local term and the comparison of the logarithms.
Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

namespace AbelianGauge

namespace Extraction

open OddCover

variable {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **The signed cover map on the unit modes after its signed pullback fixes the generator of a
reduced covering unit mode**: for a unit site `z` of `B_u`, on which the reduction to
`(ℤ/N_u)³` is injective, `e_{(pr z, a), b} ↦ σ_{N_u}(z) e_{(z, a), b} ↦ e_{(pr z, a), b}`
(`extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single`). -/
theorem coverUnitGenMap_pullback_single {Nu : ℕ}
    {_d : DecidableEq (((Fin 3 → ZMod Nu) × s) ×ₗ Fin 2)}
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ))) {z : Fin 3 → ℤ} (hz : z ∈ Bu)
    (a : s) (b : Fin 2) :
    coverUnitGenMap Bu s Nu
        ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
            latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
          LinearMap.funLeft ℂ ℂ
            (lexMap (Prod.map (fun b : Bu ↦ latticeProj Nu (b : Fin 3 → ℤ)) (id : s → s))))
          (Pi.single (toLex ((latticeProj Nu z, a), b) : ((Fin 3 → ZMod Nu) × s) ×ₗ Fin 2) 1)) =
      Pi.single (toLex ((latticeProj Nu z, a), b) : ((Fin 3 → ZMod Nu) × s) ×ₗ Fin 2) 1 :=
  extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single (_dJ := _d)
    (lexMap_injective (injective_prodMap_latticeProj_unit hBu))
    (c := fun g : (Bu × s) ×ₗ Fin 2 ↦
      latticeFermionSign Nu (((ofLex g).1.1 : Bu) : Fin 3 → ℤ))
    (toLex (((⟨z, hz⟩ : Bu), a), b)) (latticeFermionSign_mul_self Nu z)

/-- **The cover map on the generators of the first localization after its signed pullback fixes
the generator of a reduced covering generator** (`coverFirstGenSign_mul_self`,
`coverFirstLegProj_injective`). -/
theorem coverFirstGenMap_pullback_single {N Nu sc : ℕ} [NeZero N]
    {_d : DecidableEq (FirstLeg N sc s (Fin 3 → ZMod Nu) ×ₗ Fin 2)}
    (hBu : Set.InjOn (latticeProj Nu) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (g : CoverFirstLeg Bu B sc s ×ₗ Fin 2) :
    coverFirstGenMap Nu hB
        ((LinearMap.mulLeft ℂ (coverFirstGenSign N Nu : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
          LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj Nu hB)))
          (Pi.single (lexMap (coverFirstLegProj Nu hB) g) 1)) =
      Pi.single (lexMap (coverFirstLegProj Nu hB) g) 1 :=
  extendByZero_comp_mulLeft_mulLeft_comp_funLeft_single (_dJ := _d)
    (lexMap_injective (coverFirstLegProj_injective hBu hB))
    (c := (coverFirstGenSign N Nu : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ)) g
    (coverFirstGenSign_mul_self N Nu g)

end Extraction

open Extraction OddCover Polymer

/-- HYPOTHESES, said first: the torus `(ℤ/L^k N₁)³` with cubes of side `s_c`
(`s_c L K' = L^k N₁`), the unit blocks `torusBlockIndex (L^k) N₁`, aligned coarse blocks `π` of
side `L L^k ∣ s_c` (QED3.tex 31a47c5 l.7859–7860); the reductions injective on `B_u` and `B`,
`B` contains the sites over the cubes at distance at most one from `Ỹ`, the blocks of the sites
of `B` lie in `B_u`, and `Y` lies in the reduction of `Ỹ`; `hEs`, `hys`: the incoming activities
`E`, `y` are polynomials in the legs admissible for their polymers (l.8612–8614). No analytic
premise.
**The finite activity `F(Y)` at the levels `k ≥ 1` over the reduction of a covering set is the
image under the two cover maps of its signed pullback** (the RANGE statement; QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13262–13266 at `k ≥ 1`, "these are polynomials in just the
identified generators"): the algebra map of the cover maps (`coverUnitGenMap`,
`coverFirstGenMap`) carries the algebra map of the signed pullbacks (`v ↦ σ * (v ∘ pr)` on the
unit modes and on the generators of the first localization) of `F(Y; 𝒜, 𝒞)` back to
`F(Y; 𝒜, 𝒞)`, for every photon field, polymer set, mass and connection pair
(`ExteriorAlgebra.map_prodMap_map_prodMap_eq_self_of_mem_localSubalgebra_of_mem_adjoin`). By
l.11584–11586 ("`F(Y)` has ordinary legs over `Y` and pair legs admissible for `Y`, and has
fluctuation generators only at unit indices in `Y`"): the
unit modes of `F(Y)` lie over `Y` (`chamberFiniteActivity_mem_localSubalgebra` at the cubes of
the unit blocks), a unit label over `Y` is the reduction of a unit site of `B_u`
(`exists_mem_latticeProj_eq_of_mem_unitLabelsOver_setOf`), the legs of `F(Y)` are admissible for
`Y` (`chamberFiniteActivity_mem_adjoin_isActivityLeg`) and an admissible leg is the reduction of
a covering leg over `B` (`exists_coverLegProj_eq_of_isActivityLeg`). -/
theorem map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity
    {L k N₁ K' Kp sc : ℕ} [NeZero L] [NeZero N₁] [NeZero K'] [NeZero Kp] [NeZero sc]
    {s : Type*} [DecidableEq s] [Fintype s] {Bc : Type*} [DecidableEq Bc]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder ((Fin 3 → ZMod N₁) × s)]
    (hK₁ : sc * (L * K') = L ^ k * N₁) (hdvd : L * L ^ k ∣ sc)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod N₁) → Bc)
    (hπ : IsTorusBlocks (L * L ^ k) (π ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod Kp) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))
    {Yt Bu B : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    ExteriorAlgebra.map ((coverUnitGenMap Bu s N₁).prodMap
          (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB))
        (ExteriorAlgebra.map
          ((LinearMap.mulLeft ℂ (fun g : (Bu × s) ×ₗ Fin 2 ↦
                latticeFermionSign N₁ (((ofLex g).1.1 : Bu) : Fin 3 → ℤ)) ∘ₗ
              LinearMap.funLeft ℂ ℂ (lexMap
                (Prod.map (fun b : Bu ↦ latticeProj N₁ (b : Fin 3 → ℤ)) (id : s → s)))).prodMap
            (LinearMap.mulLeft ℂ
                (coverFirstGenSign (L ^ k * N₁) N₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
              LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj N₁ hB))))
          (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁))
            (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
            ζ Y)) =
      chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁)) (torusBlockIndex (L ^ k) N₁) m Γ
        τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y := by
  have hk : L ^ k ∣ sc := (dvd_mul_left (L ^ k) L).trans hdvd
  have hsc : 0 < sc := Nat.pos_of_ne_zero (NeZero.ne sc)
  have hBY' : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B := fun z hz ↦ hBY z _ hz fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one
  have hblk : ∀ (v : (Fin 3 → ZMod N₁) × s) (d : Fin 3 → ZMod (L ^ k * N₁)),
      π (torusBlockIndex (L ^ k) N₁ d) = π v.1 →
      ∃ d' : Fin 3 → ZMod (L ^ k * N₁),
        cubeIndex sc (L * K') d' = cubeIndex (sc / L ^ k) (L * K') v.1 ∧
          ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc :=
    fun v d hd ↦ exists_cubeIndex_eq_div_of_isTorusBlocks hk hdvd hπ v d hd
  refine map_prodMap_map_prodMap_eq_self_of_mem_localSubalgebra_of_mem_adjoin
    (_dκ := Classical.decEq _)
    (M := WeightedEven.modesOf
      (fun v : (Fin 3 → ZMod N₁) × s ↦ cubeIndex (sc / L ^ k) (L * K') v.1) Y)
    (A := Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') Y ξ}) _ _ _ _
    (fun q hq ↦ ?_) (fun v hv ↦ ?_)
    (chamberFiniteActivity_mem_localSubalgebra γ w ρ (ZMod.torusCast (L ^ k * N₁))
      (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ hK₁ hsc
      (fun v : (Fin 3 → ZMod N₁) × s ↦ cubeIndex (sc / L ^ k) (L * K') v.1) hblk c' V V' bT μT
      hT ν' m' E y 𝒳 Zf ζ Y)
    (chamberFiniteActivity_mem_adjoin_isActivityLeg γ w ρ (ZMod.torusCast (L ^ k * N₁))
      (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ hK₁ hsc
      (cubeIndex (sc / L ^ k) (L * K')) (cubeIndex_div_torusBlockIndex hk) (fun _ ↦ rfl) hblk
      c' V V' bT μT hT ν' m' hEs hys 𝒳 Zf ζ subset_rfl)
  · obtain ⟨⟨⟨x, a₀⟩, b⟩, rfl⟩ := toLex.surjective q
    have hx : cubeIndex (sc / L ^ k) (L * K') x ∈ Y := (mem_filter.1 (mem_pairSupp.1 hq)).2
    obtain ⟨bt, hbt, hbtx⟩ :=
      exists_mem_latticeProj_eq_of_mem_unitLabelsOver_setOf (s := s) hK₁ hBY' hBBu hY (x, a₀) (by
        simp only [unitLabelsOver, mem_filter, mem_univ, true_and]
        intro c hc
        have hcx : torusBlockIndex (L ^ k) N₁ c = x := hc
        change cubeIndex sc (L * K') c ∈ Y
        rw [← cubeIndex_div_torusBlockIndex hk c, hcx]
        exact hx)
    have hbtx' : latticeProj N₁ bt = x := hbtx
    subst hbtx'
    exact coverUnitGenMap_pullback_single hBu hbt a₀ b
  · refine (LinearMap.comp_apply _ _ v).symm.trans
      (apply_eq_self_of_mem_supportSpan
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB ∘ₗ
          (LinearMap.mulLeft ℂ
              (coverFirstGenSign (L ^ k * N₁) N₁ : CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ) ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (coverFirstLegProj N₁ hB)))) (fun g hg ↦ ?_) hv)
    obtain ⟨⟨ξ', b⟩, rfl⟩ := toLex.surjective g
    obtain ⟨ξ, hξ, hξ'⟩ := hg
    have hξ'' : Sum.inr ξ = ξ' := hξ'
    subst hξ''
    obtain ⟨lg, hlg⟩ := exists_coverLegProj_eq_of_isActivityLeg hK₁ hB hBY hY hξ
    subst hlg
    rw [LinearMap.comp_apply]
    exact coverFirstGenMap_pullback_single hBu hB (toLex (Sum.inr lg, b))

/-- **The finite activity at the levels `k ≥ 1` over the reduction of a covering set lies in the
range of the algebra map of the two cover maps** (the RANGE statement in its membership form;
hypotheses and source as in
`map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity`). -/
theorem chamberFiniteActivity_mem_range_map_coverUnitGenMap_prodMap_coverFirstGenMap
    {L k N₁ K' Kp sc : ℕ} [NeZero L] [NeZero N₁] [NeZero K'] [NeZero Kp] [NeZero sc]
    {s : Type*} [DecidableEq s] [Fintype s] {Bc : Type*} [DecidableEq Bc]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder ((Fin 3 → ZMod N₁) × s)]
    (hK₁ : sc * (L * K') = L ^ k * N₁) (hdvd : L * L ^ k ∣ sc)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod N₁) → Bc)
    (hπ : IsTorusBlocks (L * L ^ k) (π ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod Kp) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))
    {Yt Bu B : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁))
        (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y ∈
      (ExteriorAlgebra.map ((coverUnitGenMap Bu s N₁).prodMap
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB))).range :=
  (AlgHom.mem_range _).2 ⟨_,
    map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity hK₁ hdvd γ w ρ m Γ τ π hπ ψc
    q a b' α ℓ₁ c' V V' bT μT hT ν' m' hEs hys 𝒳 Zf ζ hBu hB hBY hBBu hY⟩

/-- HYPOTHESES, said first: those of
`map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity`, a top torus of side
`L^k N₂` with `N₁ ∣ N₂`, and `2 s_c < L^k N₁`.
**One covering polynomial for the finite activity and for its image under the signed generator
map** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13076 with the proof of
thm:rgcov-step-comparison l.13262–13266, "these are polynomials in just the identified
generators"): there is one element `x` of the algebra of the covering generators over `B_u` and
`B` whose image under the cover maps of the smaller torus is `F(Y)` and whose image under the
cover maps of the top torus is `copyFirstAlgMap (F(Y))`: `x` is the signed pullback of `F(Y)`
(the RANGE statement), and `copyFirstAlgMap` after the cover maps of the smaller torus is the
algebra map of the cover maps of the top torus
(`copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap`). -/
theorem exists_chamberFiniteActivity_eq_map_cover_and_copyFirstAlgMap_eq {N₂ : ℕ} [NeZero N₂]
    {L k N₁ K' Kp sc : ℕ} [NeZero L] [NeZero N₁] [NeZero K'] [NeZero Kp] [NeZero sc]
    {s : Type*} [DecidableEq s] [Fintype s] {Bc : Type*} [DecidableEq Bc]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder ((Fin 3 → ZMod N₁) × s)]
    (hK₁ : sc * (L * K') = L ^ k * N₁) (hdvd : L * L ^ k ∣ sc)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (π : (Fin 3 → ZMod N₁) → Bc)
    (hπ : IsTorusBlocks (L * L ^ k) (π ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ)}
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (hys : ∀ X, y X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s |
      IsActivityLeg (ZMod.torusCast (L ^ k * N₁)) sc (L * K') X ξ}))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod Kp) → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))
    {Yt Bu B : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    [LinearOrder (ActivityLeg (L ^ k * N₁) sc s)] [LinearOrder (ActivityLeg (L ^ k * N₂) sc s)]
    (hN : N₁ ∣ N₂) (h2 : 2 * sc < L ^ k * N₁) :
    ∃ x : ExteriorAlgebra ℂ (((Bu × s) ×ₗ Fin 2 → ℂ) × (CoverFirstLeg Bu B sc s ×ₗ Fin 2 → ℂ)),
      chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁))
        (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y =
          ExteriorAlgebra.map ((coverUnitGenMap Bu s N₁).prodMap
        (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₁ hB)) x ∧
        copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
            (chamberFiniteActivity γ w ρ (ZMod.torusCast (L ^ k * N₁))
        (torusBlockIndex (L ^ k) N₁) m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y) =
          ExteriorAlgebra.map ((coverUnitGenMap Bu s N₂).prodMap
            (coverFirstGenMap (Bu := Bu) (sc := sc) (s := s) N₂
              (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB))) x := by
  have hr :=
    map_coverUnitGenMap_prodMap_coverFirstGenMap_chamberFiniteActivity hK₁ hdvd γ w ρ m Γ τ π hπ ψc
    q a b' α ℓ₁ c' V V' bT μT hT ν' m' hEs hys 𝒳 Zf ζ hBu hB hBY hBBu hY
  have hc := copyFirstAlgMap_comp_map_coverUnitGenMap_prodMap_coverFirstGenMap (sc := sc)
    (s := s) (mul_dvd_mul_left (L ^ k) hN) hN hBu hB h2
  refine ⟨_, hr.symm, ?_⟩
  refine (congrArg (copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s) hr.symm).trans ?_
  exact (AlgHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun hc _)

end AbelianGauge
