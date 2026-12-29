/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeparatedTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionJetNorm

/-!
# Configurations on the inner bonds: the extension by the identity and its locality

`YM3/YM3_main.tex` @5d883a6 (YM3), Theorem I-58-22 (L30254–30275): "the critical configurations
over `e^{iB} V₀` in `𝔘′_k(a_orb)` form the nonempty orbit `{U°(B)^g : g ∈ 𝒢^res(𝐁^♭)}`". YM3's
configurations live on the inner bare bonds of `Ω₀` (L30196–30197, L3102–3103); the carrier's are
fields on all links. The **extension by the identity** of a configuration on the inner bonds
`𝔟 = innerBonds (Pi.single · 1) (Ω 0)` is Mathlib's `Set.mulIndicator 𝔟 U` (`U` on `𝔟`, `1`
elsewhere; idempotent, `Set.mulIndicator_mulIndicator`); a configuration on the inner bonds is a
field with `𝔟.mulIndicator U = U` (the first condition of `IsAxialCritical`). Residual gauges do
not preserve that extension (a link with one end point in `Ω₀`), but the extension of a gauge
transform reads only the inner values (`mulIndicator_gaugeTransform_mulIndicator`): the orbit of
YM3 is `{𝔟.mulIndicator (U°^g) : g ∈ residualGaugeGroup …}`.

The objects of the class `𝔘′_k(r)` and of criticality read only the inner bonds:

* `domainWilsonAction_mulIndicator_innerBonds`: the action `A_{Ω₀}` (the plaquettes with all
  corners in `Ω₀`);
* `mulIndicator_innerBonds_mem_regularCriticalDomain_iff`: the class `𝔘′_k(r)` (inner plaquettes
  and the divergence at the full links, `plaquetteDivergence_congr_of_links`);
* `finestAverage_mulIndicator_innerBonds_of_twoBlock`: the reduced datum map `M_{𝐁♭}`, for
  two-block-local one-step maps (the Lie mean: `lieMeanExtendedBlockAverageMap_apply_congr`), on a
  row whose two blocks have their links inner;
* `isCriticalConfiguration_proj_iff`: criticality transfers along a projection which fixes the
  action and the datum map (`mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock`, a
  reduction under the premise `hblk` that the links in the two blocks of every reduced row are
  inner).
* `mem_innerBonds_of_isSeparatedTower`: **`hblk` holds for a separated region sequence**
  (`IsSeparatedTower` from the bare level, L30157–30163) with `2 L ≤ R₁ 𝔐` (implied by I-58-22's
  `R₁ 𝔐 ≥ L² ρ`): at the bare level the blocks are sites of `Ω₀`; at level `j ≥ 1` one end point
  of a reduced row lies in `Λ_j`, whose block lies in an `𝔐`-cube of `Ω_j`, and the adjacent block
  is within `2 L^j ≤ R₁ 𝔐 L^{j-1}` of it (`natAbs_valMinAbs_sub_le_of_towerIndex`), hence in
  `Ω_{j-1}` (`mem_of_towerIndex_mem_reducedRows`). Hence
  `mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_isSeparatedTower`: at YM3's `𝓜` (the Lie
  mean) the reduced critical set of a separated region sequence reads only the inner bonds.

* `isFreeNodeAxial_mulIndicator_innerBonds_iff_of_twoBlock`, `…_lieMean`: **the free-node axial
  gauge `Ax°` reads only the inner bonds** for a separated region sequence and a comb order
  without repetition: its combs stay in one block (`torusBlockIndex_of_mem_pathLinks_axialWord`)
  inside the block of a `Λ_j`-site, whose fine sites lie in `Ω₀`
  (`mem_of_towerIndex_mem_levelSites`).

* `sq_max_mul_norm_regionCovariantDiff_le_of_notMem` (I-45-14, L23940–23943): for a separated
  region sequence the zero-extension differences of the configuration norm `regionJetData` (a
  translate off the inner bonds) are dominated by the norm, so the inner-pair reading of
  `‖·‖_{X,𝐁}` (I-58-22, L30217–30219) equals the zero-extension reading.

Not here: the statement of the orbit clause itself (Theorem I-58-22, lgt Divergences
SPEC-YM3-MAIN-BC, SPEC-YM3's restatement from these lemmas).
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge

/-! ### The extension of a gauge transform -/

/-- **The extension by the identity reads only the extended values**: on a set of links `s`, the
extension of the gauge transform of the extension of `U` is the extension of the gauge transform
of `U`, for every gauge `u` (a gauge transform reads `U` on the link itself). -/
theorem mulIndicator_gaugeTransform_mulIndicator {Lk S G : Type*} [Group G] (src tgt : Lk → S)
    (u : S → G) (U : Lk → G) (s : Set Lk) :
    s.mulIndicator (gaugeTransform src tgt u (s.mulIndicator U)) =
      s.mulIndicator (gaugeTransform src tgt u U) := by
  funext l
  by_cases hl : l ∈ s
  · rw [Set.mulIndicator_of_mem hl, Set.mulIndicator_of_mem hl, gaugeTransform_apply,
      gaugeTransform_apply, Set.mulIndicator_of_mem hl]
  · rw [Set.mulIndicator_of_notMem hl, Set.mulIndicator_of_notMem hl]

/-! ### Locality of Bałaban's divergence -/

section Divergence

variable {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] (e : ι → X)

/-- **Bałaban's `D⋆_U ∂U` at a link reads only the links of the plaquettes containing it**
(`plaquetteDivergence_apply`: the squares at `x` and `x - e_ν` spanned by `μ = l.dir` and `ν`,
and the transport `U⟨x - e_ν, ν⟩`, an edge of the second). -/
theorem plaquetteDivergence_congr_of_links (η : ℝ) {U U' : LatticeLink X ι → unitary A}
    {l : LatticeLink X ι}
    (h : ∀ p : LatticePlaquette X ι, l ∈ p.links e → ∀ l' ∈ p.links e, U l' = U' l') :
    plaquetteDivergence e η U l = plaquetteDivergence e η U' l := by
  rw [plaquetteDivergence_apply, plaquetteDivergence_apply]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hx : l.site - e ν + e ν = l.site := sub_add_cancel _ _
  split_ifs with h₁ h₂
  · have hp₁ : l ∈ (⟨l.site - e ν, ν, l.dir, h₁⟩ : LatticePlaquette X ι).links e :=
      LatticePlaquette.mem_links.2 (Or.inr (Or.inl (LatticeLink.ext hx.symm rfl)))
    have hp₂ : l ∈ (⟨l.site, ν, l.dir, h₁⟩ : LatticePlaquette X ι).links e :=
      LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl)))
    have e₁ : squareHolonomy e U (l.site - e ν) ν l.dir =
        squareHolonomy e U' (l.site - e ν) ν l.dir :=
      plaquetteHolonomy_congr_of_links (p := ⟨l.site - e ν, ν, l.dir, h₁⟩) (h _ hp₁)
    have e₂ : squareHolonomy e U l.site ν l.dir = squareHolonomy e U' l.site ν l.dir :=
      plaquetteHolonomy_congr_of_links (p := ⟨l.site, ν, l.dir, h₁⟩) (h _ hp₂)
    have e₃ : U ⟨l.site - e ν, ν⟩ = U' ⟨l.site - e ν, ν⟩ :=
      h _ hp₁ _ (LatticePlaquette.mem_links.2 (Or.inl rfl))
    rw [e₁, e₂, e₃]
  · have hp₁ : l ∈ (⟨l.site - e ν, l.dir, ν, h₂⟩ : LatticePlaquette X ι).links e :=
      LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl (LatticeLink.ext hx.symm rfl))))
    have hp₂ : l ∈ (⟨l.site, l.dir, ν, h₂⟩ : LatticePlaquette X ι).links e :=
      LatticePlaquette.mem_links.2 (Or.inl rfl)
    have e₁ : squareHolonomy e U (l.site - e ν) l.dir ν =
        squareHolonomy e U' (l.site - e ν) l.dir ν :=
      plaquetteHolonomy_congr_of_links (p := ⟨l.site - e ν, l.dir, ν, h₂⟩) (h _ hp₁)
    have e₂ : squareHolonomy e U l.site l.dir ν = squareHolonomy e U' l.site l.dir ν :=
      plaquetteHolonomy_congr_of_links (p := ⟨l.site, l.dir, ν, h₂⟩) (h _ hp₂)
    have e₃ : U ⟨l.site - e ν, ν⟩ = U' ⟨l.site - e ν, ν⟩ :=
      h _ hp₁ _ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl))))
    rw [e₁, e₂, e₃]
  · rfl

end Divergence

/-! ### Criticality along a projection -/

/-- **Criticality transfers along a projection** `P` which fixes the action and the datum map
(`S ∘ P = S`, `M ∘ P = M`), given a merge `Q` with `Q U (P U) = U` and `P (Q U W) = P W`, both
preserving the differentiability of curves in the coordinates `j`: `P U` is critical (in the class
`Set.univ`) iff `U` is. Through `U` the curves are the merges `Q U ∘ γ` of the curves `γ` through
`P U`; through `P U` they are the projections `P ∘ γ`. -/
theorem isCriticalConfiguration_proj_iff {C D E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : C → E} {S : C → ℝ} {M : C → D} {V : D} (P : C → C) (Q : C → C → C)
    (hS : ∀ W, S (P W) = S W) (hM : ∀ W, M (P W) = M W) (hPQ : ∀ U W, P (Q U W) = P W)
    (hQ : ∀ U, Q U (P U) = U)
    (hjQ : ∀ (U : C) (γ : ℝ → C), DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j (Q U (γ t))) 0)
    (hjP : ∀ γ : ℝ → C, DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j (P (γ t))) 0) {U : C} :
    IsCriticalConfiguration j S M Set.univ V (P U) ↔
      IsCriticalConfiguration j S M Set.univ V U := by
  constructor
  · rintro ⟨-, hV, h⟩
    refine ⟨Set.mem_univ _, (hM U).symm.trans hV, fun γ hγ hev hd ↦ ?_⟩
    have key : HasDerivAt (fun t ↦ S (P (γ t))) 0 0 := h (fun t ↦ P (γ t))
      (by show P (γ 0) = P U; rw [hγ])
      (hev.mono fun t ht ↦ ⟨Set.mem_univ _, (hM _).trans ht.2⟩) (hjP γ hd)
    simpa only [hS] using key
  · rintro ⟨-, hV, h⟩
    refine ⟨Set.mem_univ _, (hM U).trans hV, fun γ hγ hev hd ↦ ?_⟩
    have key : HasDerivAt (fun t ↦ S (Q U (γ t))) 0 0 := h (fun t ↦ Q U (γ t))
      (by show Q U (γ 0) = U; rw [hγ, hQ])
      (hev.mono fun t ht ↦ ⟨Set.mem_univ _, by
        show M (Q U (γ t)) = V
        rw [← hM, hPQ, hM]
        exact ht.2⟩) (hjQ U γ hd)
    have hfun : (fun t ↦ S (Q U (γ t))) = fun t ↦ S (γ t) :=
      funext fun t ↦ by rw [← hS, hPQ, hS]
    rwa [hfun] at key

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

open scoped Matrix.Norms.L2Operator

/-! ### The action and the class `𝔘′_k(r)` -/

/-- **The action on `Ω₀` reads only the inner bonds** (YM3 L30146–30152: the plaquettes with all
corners in `Ω₀`): the extension by the identity off the inner bonds does not change it. -/
theorem domainWilsonAction_mulIndicator_innerBonds {m : ℕ}
    (Ω₀ : Finset (ι → ZMod (towerSize L N m))) (U : LevelField ι n L N m) :
    domainWilsonAction (↑Ω₀ : Set (ι → ZMod (towerSize L N m)))
        (Set.mulIndicator
          (↑(innerBonds (Pi.single · 1) Ω₀) : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι))
          U) =
      domainWilsonAction (↑Ω₀ : Set (ι → ZMod (towerSize L N m))) U :=
  domainWilsonAction_congr _ fun _ hl ↦ Set.mulIndicator_of_mem
    (Finset.mem_coe.2 ((mem_innerBonds _).2 (endpoints_mem_of_mem_domainLinks hl))) U

/-- **The class `𝔘′_k(r)` reads only the inner bonds** (YM3 L30192–30199): the inner plaquettes
(all corners in `Ω₀`) and the full links (every plaquette through them inner), whose divergence
reads the plaquettes through them (`plaquetteDivergence_congr_of_links`). -/
theorem mulIndicator_innerBonds_mem_regularCriticalDomain_iff {Ω : ℕ → Finset (BareSite ι L N K)}
    {r : ℝ} {U : LevelField ι n L N K} :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
        regularCriticalDomain L N K Ω r ↔ U ∈ regularCriticalDomain L N K Ω r := by
  set s := (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)) with hs
  have hU : ∀ l ∈ s, toUnitaryLevelField (s.mulIndicator U) l = toUnitaryLevelField U l :=
    fun l hl ↦ by simp only [toUnitaryLevelField, Set.mulIndicator_of_mem hl]
  have hlinks : ∀ p : LatticePlaquette (BareSite ι L N K) ι,
      p.corners (Pi.single · 1) ⊆ ↑(Ω 0) → ∀ l ∈ p.links (Pi.single · 1), l ∈ s :=
    fun p hp l hl ↦ Finset.mem_coe.2 ((mem_innerBonds _).2
      (endpoints_mem_of_mem_domainLinks ⟨p, hp, hl⟩))
  simp only [regularCriticalDomain, guardedRegularSet, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun p hp ↦ ?_) (forall₂_congr fun b hb ↦ ?_)
  · rw [plaquetteHolonomy_congr_of_links fun l hl ↦ hU l (hlinks p hp l hl)]
  · rw [plaquetteDivergence_congr_of_links _ 1 fun p hbp l hl ↦ hU l (hlinks p (hb p hbp) l hl)]

/-! ### The reduced datum map and criticality -/

/-- **The average of a row reads only the inner bonds** when the links with both end points in
the blocks of its end points are inner, for two-block-local one-step maps `A`
(`finestAverage_congr_of_twoBlock`). -/
theorem finestAverage_mulIndicator_innerBonds_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {Ω : ℕ → Finset (BareSite ι L N K)} {i : ℕ} (hi : i ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : ∀ l : LatticeLink (BareSite ι L N K) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (U : LevelField ι n L N K) :
    finestAverage L N i
        ((↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
          U) c A =
      finestAverage L N i U c A :=
  finestAverage_congr_of_twoBlock hA hi fun l h₁ h₂ ↦
    Set.mulIndicator_of_mem (Finset.mem_coe.2 (hc l h₁ h₂)) U

/-- **The reduced critical set reads only the inner bonds** (reduction, see the module
documentation): for two-block-local one-step maps `A` and a region sequence whose reduced rows
have their two-block links inner (`hblk`), a configuration is critical over `V` iff its extension
by the identity off the inner bonds is (`isCriticalConfiguration_proj_iff` with the projection
`𝔟.mulIndicator` and the merge `𝔟.piecewise`; the action, `domainWilsonAction_mulIndicator_
innerBonds`, and the datum map, `finestAverage_mulIndicator_innerBonds_of_twoBlock`, are fixed). -/
theorem mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {Ω : ℕ → Finset (BareSite ι L N K)}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {U : LevelField ι n L N K} :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
        reducedCriticalSet L N K Ω A V ↔ U ∈ reducedCriticalSet L N K Ω A V := by
  classical
  set s := (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)) with hs
  have hM : ∀ W : LevelField ι n L N K,
      (fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦
        finestAverage L N i (s.mulIndicator W) b.1 A) =
      fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦ finestAverage L N i W b.1 A :=
    fun W ↦ funext fun i ↦ funext fun b ↦ finestAverage_mulIndicator_innerBonds_of_twoBlock hA
      (Nat.le_of_lt_succ i.2) (hblk i b) W
  have hj (Z : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) (γ : ℝ → LevelField ι n L N K)
      (hd : DifferentiableAt ℝ (fun t l ↦ (γ t l : Matrix n n ℂ)) 0) :
      DifferentiableAt ℝ (fun t l ↦ if l ∈ s then (γ t l : Matrix n n ℂ) else Z l) 0 := by
    refine differentiableAt_pi.2 fun l ↦ ?_
    by_cases hl : l ∈ s
    · simp only [hl, ↓reduceIte]
      exact differentiableAt_pi.1 hd l
    · simp only [hl, ↓reduceIte]
      exact differentiableAt_const _
  have hPQ (U W : LevelField ι n L N K) : s.mulIndicator (s.piecewise W U) = s.mulIndicator W := by
    funext l
    by_cases hl : l ∈ s
    · rw [Set.mulIndicator_of_mem hl, Set.mulIndicator_of_mem hl, Set.piecewise_eq_of_mem _ _ _ hl]
    · rw [Set.mulIndicator_of_notMem hl, Set.mulIndicator_of_notMem hl]
  have hQ (U : LevelField ι n L N K) : s.piecewise (s.mulIndicator U) U = U := by
    funext l
    by_cases hl : l ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hl, Set.mulIndicator_of_mem hl]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hl]
  have hjQ (U : LevelField ι n L N K) (γ : ℝ → LevelField ι n L N K)
      (hd : DifferentiableAt ℝ (fun t l ↦ (γ t l : Matrix n n ℂ)) 0) :
      DifferentiableAt ℝ (fun t l ↦ (s.piecewise (γ t) U l : Matrix n n ℂ)) 0 := by
    refine (hj (fun l ↦ (U l : Matrix n n ℂ)) γ hd).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ funext fun l ↦ ?_)
    by_cases hl : l ∈ s
    · simp only [Set.piecewise_eq_of_mem _ _ _ hl, hl, ↓reduceIte]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hl, hl, ↓reduceIte]
  have hjP (γ : ℝ → LevelField ι n L N K)
      (hd : DifferentiableAt ℝ (fun t l ↦ (γ t l : Matrix n n ℂ)) 0) :
      DifferentiableAt ℝ
        (fun t l ↦ ((s.mulIndicator (γ t) : LevelField ι n L N K) l : Matrix n n ℂ)) 0 := by
    refine (hj (fun _ ↦ 1) γ hd).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ funext fun l ↦ ?_)
    by_cases hl : l ∈ s
    · simp only [Set.mulIndicator_of_mem hl, hl, ↓reduceIte]
    · simp only [Set.mulIndicator_of_notMem hl, hl, ↓reduceIte, OneMemClass.coe_one]
  exact isCriticalConfiguration_proj_iff
    (j := fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
    (S := domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K)))
    (M := fun (W : LevelField ι n L N K) (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦
      finestAverage L N i W b.1 A) (V := V) (s.mulIndicator) (fun U W ↦ s.piecewise W U)
    (fun W ↦ domainWilsonAction_mulIndicator_innerBonds (Ω 0) W) hM hPQ hQ hjQ hjP

/-- **The reduced critical set reads only the inner bonds at the Lie-mean maps**
(`lieMeanExtendedBlockAverageMap`, every threshold `ω`; YM3's `𝓜`, I-3-34), under the
two-block premise `hblk` of `mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock`
(reduction, see the module documentation). -/
theorem mulIndicator_innerBonds_mem_reducedCriticalSet_iff_lieMean (ω : ℝ)
    {Ω : ℕ → Finset (BareSite ι L N K)}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {U : LevelField ι n L N K} :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
        reducedCriticalSet L N K Ω
          (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i)) V ↔
      U ∈ reducedCriticalSet L N K Ω
          (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i)) V :=
  mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock
    (fun i _ _ _ hV ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L N i) hV) hblk

/-- **Witness of the two-block premise** `hblk` of
`mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock`: it holds for the empty region
sequence, which has no reduced rows. -/
theorem mem_innerBonds_of_reducedRows_empty (i : Fin (K + 1))
    (c : ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i))
    (l : LatticeLink (BareSite ι L N K) ι) :
    (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) ((fun _ ↦ (∅ : Finset (BareSite ι L N K))) 0) :=
  absurd c.2 (Finset.eq_empty_iff_forall_notMem.1 (reducedRows_empty i) c.1)

/-! ### The blocks of the reduced rows of a separated region sequence -/

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero N] in
/-- **Two fine sites in blocks `δ` apart in a coordinate are at most `(δ + 1) L^{K-i}` apart**
there: if the level-`i` block index of `y μ` is that of `x μ` plus `δ`, then
`|x μ - y μ|_{ℤ/L^K N} ≤ (δ + 1) L^{K-i}`. -/
theorem natAbs_valMinAbs_sub_le_of_towerIndex [NeZero N] {i : ℕ} (hi : i ≤ K)
    {x y : ι → ZMod (towerSize L N K)} (μ : ι) (δ : ℕ)
    (h : towerIndex L N K i y μ = towerIndex L N K i x μ + (δ : ZMod (towerSize L N i))) :
    (x μ - y μ).valMinAbs.natAbs ≤ (δ + 1) * L ^ (K - i) := by
  have hs0 : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  have hT : (towerSize L N K : ℤ) = (L ^ (K - i) : ℕ) * (towerSize L N i : ℕ) := by
    rw [towerSize_eq, towerSize_eq, ← Nat.cast_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hab' : (((y μ).val / L ^ (K - i) : ℕ) : ZMod (towerSize L N i)) =
      ((((x μ).val / L ^ (K - i) : ℕ) + δ : ℕ) : ZMod (towerSize L N i)) := by
    rw [Nat.cast_add]
    exact h
  have hab : ((((y μ).val / L ^ (K - i) : ℕ) : ℤ) : ZMod (towerSize L N i)) =
      (((((x μ).val / L ^ (K - i) : ℕ) + δ : ℕ) : ℤ) : ZMod (towerSize L N i)) := by
    rw [Int.cast_natCast, Int.cast_natCast]
    exact hab'
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hab
  have hx : ((x μ).val : ℤ) = (L ^ (K - i) : ℕ) * (((x μ).val / L ^ (K - i) : ℕ) : ℤ) +
      (((x μ).val % L ^ (K - i) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ (L ^ (K - i))).symm
  have hy : ((y μ).val : ℤ) = (L ^ (K - i) : ℕ) * (((y μ).val / L ^ (K - i) : ℕ) : ℤ) +
      (((y μ).val % L ^ (K - i) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod _ (L ^ (K - i))).symm
  have hrx : (((x μ).val % L ^ (K - i) : ℕ) : ℤ) < (L ^ (K - i) : ℕ) := by
    exact_mod_cast Nat.mod_lt _ hs0
  have hry : (((y μ).val % L ^ (K - i) : ℕ) : ℤ) < (L ^ (K - i) : ℕ) := by
    exact_mod_cast Nat.mod_lt _ hs0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = -(δ : ℤ) * (L ^ (K - i) : ℕ) +
      (((x μ).val % L ^ (K - i) : ℕ) : ℤ) - (((y μ).val % L ^ (K - i) : ℕ) : ℤ) := ⟨_, rfl⟩
  have hdiff : ((x μ).val : ℤ) - (y μ).val = k + (towerSize L N K : ℤ) * q := by
    rw [hk, hT]
    rw [Nat.cast_add] at hq
    linear_combination hx - hy + ((L ^ (K - i) : ℕ) : ℤ) * hq
  have hkc : ((k : ℤ) : ZMod (towerSize L N K)) = x μ - y μ := by
    have h2 := congrArg (fun z : ℤ ↦ (z : ZMod (towerSize L N K))) hdiff
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] at h2
    exact h2.symm
  have hDS : (0 : ℤ) ≤ (δ : ℤ) * (L ^ (K - i) : ℕ) := by positivity
  have hrx0 : (0 : ℤ) ≤ (((x μ).val % L ^ (K - i) : ℕ) : ℤ) := by positivity
  have hry0 : (0 : ℤ) ≤ (((y μ).val % L ^ (K - i) : ℕ) : ℤ) := by positivity
  have hkabs : (k.natAbs : ℤ) ≤ ((δ + 1) * L ^ (K - i) : ℕ) := by
    rw [Int.natCast_natAbs, abs_le, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hk]
    constructor <;> linarith
  exact (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hkc).trans (by exact_mod_cast hkabs)

/-- **The blocks of the end points of a reduced row lie in `Ω₀`** (YM3 L30157–30170) for a region
sequence separated with `𝔐, R₁` (`IsSeparatedTower` from the bare level) and `2 L ≤ R₁ 𝔐` (implied
by I-58-22's `R₁ 𝔐 ≥ L² ρ`, `ρ ≥ 1`, `L ≥ 2`): at the bare level the blocks are sites of `Ω₀`;
at level `j = K - i ≥ 1` one end point lies in `Λ_j`, whose block lies in the `𝔐`-cubes of
`Ω_j`, and the adjacent block is within `2 L^j ≤ R₁ 𝔐 L^{j-1}` of it, hence in `Ω_{j-1}`. -/
theorem mem_of_towerIndex_mem_reducedRows {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : 2 * L ≤ R₁ * 𝔐)
    {i : Fin (K + 1)} {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ reducedRows L N K Ω i) {x : BareSite ι L N K}
    (hx : towerIndex L N K i x = c.site ∨
      towerIndex L N K i x = c.site + Pi.single c.dir 1) : x ∈ Ω 0 := by
  obtain ⟨hret, hs, ht⟩ := mem_reducedRows.1 hc
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hanti : ∀ t, t ≤ K → Ω t ⊆ Ω 0 := by
    intro t
    induction t with
    | zero => exact fun _ ↦ subset_rfl
    | succ t ih => exact fun ht ↦ (hΩ.1 t (by omega)).trans (ih (by omega))
  have hcube : ∀ t, t ≤ K → L ^ (K - i) ∣ 𝔐 * L ^ (0 + t) → ∀ {x₀ x : BareSite ι L N K},
      x₀ ∈ Ω t → towerIndex L N K i x = towerIndex L N K i x₀ → x ∈ Ω t := by
    intro t ht hdvd x₀ x hx₀ hxx
    refine (hΩ.2.1 t ht).1 x₀ hx₀ x fun μ ↦ div_eq_div_of_dvd hdvd ?_
    have h := congrFun hxx μ
    rw [← (ZMod.val_injective _).eq_iff, val_towerIndex hiK, val_towerIndex hiK] at h
    exact h
  by_cases hj : (i : ℕ) = K
  · have hdvd : L ^ (K - i) ∣ 𝔐 * L ^ (0 + 0) := by
      rw [hj, Nat.sub_self, pow_zero]
      exact one_dvd _
    rcases hx with hx | hx
    · obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.1 hs
      exact hcube 0 (Nat.zero_le _) hdvd hx₀ (hx.trans hx₀c.symm)
    · obtain ⟨x₀, hx₀, hx₀c⟩ := Finset.mem_image.1 ht
      exact hcube 0 (Nat.zero_le _) hdvd hx₀ (hx.trans hx₀c.symm)
  have hj1 : 1 ≤ K - (i : ℕ) := by omega
  have key : ∀ e₁ e₂ : ι → ZMod (towerSize L N i), e₁ ∈ levelSites L N K Ω i →
      (∀ μ, ∃ δ : ℕ, δ ≤ 1 ∧ (e₂ μ = e₁ μ + δ ∨ e₁ μ = e₂ μ + δ)) →
      ∀ x : BareSite ι L N K, (towerIndex L N K i x = e₁ ∨ towerIndex L N K i x = e₂) →
        x ∈ Ω 0 := by
    intro e₁ e₂ he₁ hadj x hx
    obtain ⟨x₀, hx₀f, hx₀e⟩ := Finset.mem_image.1 he₁
    obtain ⟨-, hx₀l⟩ := Finset.mem_filter.1 hx₀f
    have hx₀j : x₀ ∈ Ω (K - i) := Nat.findGreatest_of_ne_zero hx₀l (by omega)
    rcases hx with hx | hx
    · exact hanti (K - i) (by omega) (hcube (K - i) (by omega)
        (by rw [Nat.zero_add]; exact Dvd.intro_left _ rfl) hx₀j (hx.trans hx₀e.symm))
    · by_contra hx0
      have hxj : x ∉ Ω (K - i - 1) := fun h ↦ hx0 (hanti (K - i - 1) (by omega) h)
      have hsep := hΩ.2.2 (K - i - 1) (by omega) x₀ (by rw [Nat.sub_add_cancel hj1]; exact hx₀j)
        x hxj
      have hdist : ZMod.torusSupDist x₀ x ≤ 2 * L ^ (K - i) := by
        refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
        obtain ⟨δ, hδ, hδ'⟩ := hadj μ
        have hx₀μ : towerIndex L N K i x₀ μ = e₁ μ := congrFun hx₀e μ
        have hxμ : towerIndex L N K i x μ = e₂ μ := congrFun hx μ
        have h2 : (δ + 1) * L ^ (K - i) ≤ 2 * L ^ (K - i) :=
          Nat.mul_le_mul_right _ (by omega)
        rcases hδ' with h' | h'
        · exact (natAbs_valMinAbs_sub_le_of_towerIndex hiK μ δ (x := x₀) (y := x)
            (by rw [hxμ, hx₀μ, h'])).trans h2
        · rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
          exact (natAbs_valMinAbs_sub_le_of_towerIndex hiK μ δ (x := x) (y := x₀)
            (by rw [hxμ, hx₀μ, h'])).trans h2
      have h2 : 2 * L ^ (K - i) ≤ R₁ * 𝔐 * L ^ (0 + (K - i - 1)) := by
        rw [Nat.zero_add]
        calc 2 * L ^ (K - i) = 2 * L * L ^ (K - i - 1) := by
              rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          _ ≤ R₁ * 𝔐 * L ^ (K - i - 1) := Nat.mul_le_mul_right _ hR
      omega
  obtain ⟨hlev, -, -⟩ := mem_retainedBonds.1 hret
  have hadj (μ : ι) : ∃ δ : ℕ, δ ≤ 1 ∧
      ((c.site + Pi.single c.dir 1 : ι → ZMod (towerSize L N i)) μ = c.site μ + δ ∨
        c.site μ = (c.site + Pi.single c.dir 1 : ι → ZMod (towerSize L N i)) μ + δ) := by
    refine ⟨if μ = c.dir then 1 else 0, by split_ifs <;> omega, Or.inl ?_⟩
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp
  rcases hlev with hl | hl
  · exact key c.site (c.site + Pi.single c.dir 1) hl hadj x hx
  · exact key (c.site + Pi.single c.dir 1) c.site hl
      (fun μ ↦ (hadj μ).imp fun _ h ↦ ⟨h.1, h.2.symm⟩) x hx.symm

/-- **The two-block premise holds for a separated region sequence** with `2 L ≤ R₁ 𝔐`: every link
with both end points in the blocks of the end points of a reduced row is inner
(`mem_of_towerIndex_mem_reducedRows`). -/
theorem mem_innerBonds_of_isSeparatedTower {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : 2 * L ≤ R₁ * 𝔐)
    (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i)) (l : LatticeLink (BareSite ι L N K) ι) :
    (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0) :=
  fun h₁ h₂ ↦ (mem_innerBonds _).2
    ⟨mem_of_towerIndex_mem_reducedRows hΩ hR c.2 h₁, mem_of_towerIndex_mem_reducedRows hΩ hR c.2 h₂⟩

/-- **The reduced critical set of a separated region sequence reads only the inner bonds** (YM3
L30157–30199, at the Lie-mean maps `lieMeanExtendedBlockAverageMap`, YM3's `𝓜`): for a region
sequence separated with `𝔐, R₁` from the bare level and `2 L ≤ R₁ 𝔐` (I-58-22's regime), a
configuration is critical over `V` iff its extension by the identity off the inner bonds of `Ω₀`
is. -/
theorem mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_isSeparatedTower (ω : ℝ)
    {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : 2 * L ≤ R₁ * 𝔐)
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {U : LevelField ι n L N K} :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U ∈
        reducedCriticalSet L N K Ω
          (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i)) V ↔
      U ∈ reducedCriticalSet L N K Ω
          (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i)) V :=
  mulIndicator_innerBonds_mem_reducedCriticalSet_iff_lieMean ω
    (mem_innerBonds_of_isSeparatedTower hΩ hR)

/-! ### The free-node axial gauge -/

omit [LinearOrder ι] in
/-- **A block of `Λ`-sites lies in `Ω₀`** for a separated region sequence: a fine site whose site
of level `m` lies in `levelSites L N K Ω m` (`Λ_{K-m}`: the blocks containing a site of `Ω₀` of
layer `K - m`) lies in `Ω₀` (the block lies in an `𝔐`-cube of `Ω_{K-m}`). -/
theorem mem_of_towerIndex_mem_levelSites {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) {m : ℕ} (hm : m ≤ K)
    {y : BareSite ι L N K} (hy : towerIndex L N K m y ∈ levelSites L N K Ω m) : y ∈ Ω 0 := by
  obtain ⟨x₀, hx₀f, hx₀e⟩ := Finset.mem_image.1 hy
  obtain ⟨hx₀0, hx₀l⟩ := Finset.mem_filter.1 hx₀f
  have hanti : ∀ t, t ≤ K → Ω t ⊆ Ω 0 := by
    intro t
    induction t with
    | zero => exact fun _ ↦ subset_rfl
    | succ t ih => exact fun ht ↦ (hΩ.1 t (by omega)).trans (ih (by omega))
  have hcube : ∀ t, t ≤ K → L ^ (K - m) ∣ 𝔐 * L ^ (0 + t) → x₀ ∈ Ω t → y ∈ Ω t := by
    intro t ht hdvd hx₀t
    refine (hΩ.2.1 t ht).1 x₀ hx₀t y fun μ ↦ div_eq_div_of_dvd hdvd ?_
    have h := congrFun hx₀e μ
    rw [← (ZMod.val_injective _).eq_iff, val_towerIndex hm, val_towerIndex hm] at h
    exact h.symm
  by_cases hj : K - m = 0
  · exact hcube 0 (Nat.zero_le _) (by rw [hj, pow_zero]; exact one_dvd _) hx₀0
  · exact hanti (K - m) (by omega) (hcube (K - m) (by omega)
      (by rw [Nat.zero_add]; exact Dvd.intro_left _ rfl) (Nat.findGreatest_of_ne_zero hx₀l hj))

/-- **The free-node axial gauge reads only the inner bonds** (YM3 `Ax°(𝐁^♭, U₀)`, Definition
I-3-95; the axial condition of I-58-22, L30190–30191), for two-block-local one-step maps `A`, a
region sequence separated from the bare level and a comb order without repetition: the combs of
`IsFreeNodeAxial` stay in one block (`torusBlockIndex_of_mem_pathLinks_axialWord`) inside the
block of a `Λ_j`-site (the pillar condition), whose links are inner
(`mem_of_towerIndex_mem_levelSites`). -/
theorem isFreeNodeAxial_mulIndicator_innerBonds_iff_of_twoBlock
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    {𝔐 R₁ : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) {o : List ι} (ho : o.Nodup)
    (R : RowFamily ι L N K) (U₀ U : LevelField ι n L N K) :
    IsFreeNodeAxial L N K o Ω R A U₀
        ((↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
          U) ↔
      IsFreeNodeAxial L N K o Ω R A U₀ U := by
  set s := (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)) with hs
  unfold IsFreeNodeAxial
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun x ↦
    forall_congr' fun hpil ↦ forall_congr' fun _ ↦ ?_
  have hn : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ torusBlockOffset L (towerSize L N i) x ν ∧
      torusBlockOffset L (towerSize L N i) x ν < L - (L / 2 : ℕ) := fun ν ↦ by
    have := Nat.mod_lt (x ν).val (NeZero.pos L)
    simp only [torusBlockOffset]
    omega
  obtain ⟨j, hj1, hj2, hjΛ⟩ := hpil
  have hblock : ∀ y : BareSite ι L N K, torusBlockIndex L (towerSize L N i)
      (towerIndex L N K (i + 1) y) = torusBlockIndex L (towerSize L N i) x → y ∈ Ω 0 := by
    intro y hy
    have hyi : towerIndex L N K i y = torusBlockIndex L (towerSize L N i) x := by
      rw [← towerIndex_towerIndex (Nat.le_succ i) (by omega) y,
        towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self, hy]
    refine mem_of_towerIndex_mem_levelSites hΩ (m := K - j) (by omega) ?_
    rw [← towerIndex_towerIndex (by omega : K - j ≤ i) (by omega) y, hyi,
      ← towerIndex_levelEmbedN (L := L) (N := N) (K := K) (by omega : i ≤ K)
        (torusBlockIndex L (towerSize L N i) x),
      towerIndex_towerIndex (by omega : K - j ≤ i) (by omega)]
    exact hjΛ
  have hpath : pathHolonomy (Pi.single · 1)
      (fun b ↦ finestAverage L N (i + 1) (s.mulIndicator U) b A)
      (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
      (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
    pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (i + 1) U b A)
      (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
      (axialWord o (torusBlockOffset L (towerSize L N i) x)) := by
    refine pathHolonomy_congr fun b hb ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho
      (torusBlockIndex L (towerSize L N i) x) hn hb
    refine finestAverage_mulIndicator_innerBonds_of_twoBlock hA (by omega) (fun l h₁ h₂ ↦ ?_) U
    refine (mem_innerBonds _).2 ⟨hblock _ ?_, hblock _ ?_⟩
    · rcases h₁ with h₁ | h₁ <;> rw [h₁]
      · exact hb₁
      · exact hb₂
    · rcases h₂ with h₂ | h₂ <;> rw [h₂]
      · exact hb₁
      · exact hb₂
  rw [hpath]

/-- **The free-node axial gauge reads only the inner bonds at the Lie-mean maps**
(`lieMeanExtendedBlockAverageMap`, YM3's `𝓜`), for a separated region sequence and a comb order
without repetition. -/
theorem isFreeNodeAxial_mulIndicator_innerBonds_iff_lieMean (ω : ℝ) {𝔐 R₁ : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) {o : List ι} (ho : o.Nodup)
    (R : RowFamily ι L N K) (U₀ U : LevelField ι n L N K) :
    IsFreeNodeAxial L N K o Ω R (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i))
        U₀ ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator U) ↔
      IsFreeNodeAxial L N K o Ω R (fun i ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N i))
        U₀ U :=
  isFreeNodeAxial_mulIndicator_innerBonds_iff_of_twoBlock
    (fun i _ _ _ hV ↦ lieMeanExtendedBlockAverageMap_apply_congr (N := towerSize L N i) hV) hΩ ho
    R U₀ U

/-! ### The zero-extension differences of the configuration norm -/

/-- **The zero-extension differences are dominated by the configuration norm** (YM3 I-45-14,
L23940–23943: "If one of the translated bonds is not inner, its nonzero neighbour has scale `η`,
and the normalized difference is bounded by `|A|_{(-1)}`. Hence the zero-extension differences
give the same `X` norm as its inner pairs"): for a region sequence separated from the bare level
with `R₁ 𝔐 ≥ 1`, at an inner bond `b` whose translate `b + e_ν` is not inner, both bonds have
local scale `η = L^{-K}` (their end points are within `2` of a site off `Ω₀`, hence off `Ω₁`), the
difference is `-η⁻¹ A(b)`, and `max (𝖫(b), 𝖫(b + e_ν))² |∇_ν A(b)| ≤ ‖A‖_{X,𝐁}`. So weighting
these differences as the inner ones (`regionJetData` gives them the weight `0`) does not change
the norm. -/
theorem sq_max_mul_norm_regionCovariantDiff_le_of_notMem {𝔐 R₁ : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    (hΩ : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω) (hR : 1 ≤ R₁ * 𝔐)
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
    (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) (ν : ι)
    (hν : (⟨b.1.site + Pi.single ν 1, b.1.dir⟩ : LatticeLink (BareSite ι L N K) ι) ∉
      innerBonds (Pi.single · 1) (Ω 0)) :
    max ((L : ℝ) ^ linkLayer (Pi.single · 1) K Ω b.1 * levelSpacing L K)
        ((L : ℝ) ^ linkLayer (Pi.single · 1) K Ω ⟨b.1.site + Pi.single ν 1, b.1.dir⟩ *
          levelSpacing L K) ^ 2 *
      ‖(regionCovariantDiff n (Pi.single · 1) (Ω 0) (levelSpacing L K) U A (b, ν) :
        Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun (regionJetData n (Pi.single · 1) Ω K L U) A‖ := by
  have hη : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have hb := (mem_innerBonds _).1 b.2
  -- unit steps
  have hstep (y : BareSite ι L N K) (κ : ι) : ZMod.torusSupDist y (y + Pi.single κ 1) ≤ 1 := by
    rw [ZMod.torusSupDist_le_iff]
    intro κ'
    by_cases h : κ' = κ
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, sub_add_cancel_left]
      exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (a := (-1 : ZMod (towerSize L N K)))
        (k := -1) (by simp)
    · simp [Pi.single_eq_of_ne h]
  have hstep' (y : BareSite ι L N K) (κ : ι) : ZMod.torusSupDist (y + Pi.single κ 1) y ≤ 1 := by
    rw [ZMod.torusSupDist_comm]
    exact hstep y κ
  set x := b.1.site with hx
  set μ := b.1.dir with hμ
  -- a site of `b + e_ν` off `Ω₀`, within `2` of the four sites
  have hfar : ∃ z : BareSite ι L N K, z ∉ Ω 0 ∧
      ∀ y ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single ν 1 + Pi.single μ 1} :
        Finset (BareSite ι L N K)), ZMod.torusSupDist y z ≤ 2 := by
    have hcomm : x + Pi.single μ 1 + Pi.single ν 1 = x + Pi.single ν 1 + Pi.single μ 1 :=
      add_right_comm _ _ _
    by_cases h₁ : x + Pi.single ν 1 ∈ Ω 0
    · have h₂ : x + Pi.single ν 1 + Pi.single μ 1 ∉ Ω 0 := fun h₂ ↦
        hν ((mem_innerBonds _).2 ⟨h₁, h₂⟩)
      refine ⟨_, h₂, fun y hy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (ZMod.torusSupDist_triangle _ (x + Pi.single ν 1) _).trans
          (add_le_add (hstep _ _) (hstep _ _))
      · rw [← hcomm]
        exact (hstep _ _).trans (by norm_num)
      · exact (hstep _ _).trans (by norm_num)
      · simp
    · refine ⟨_, h₁, fun y hy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (hstep _ _).trans (by norm_num)
      · exact (ZMod.torusSupDist_triangle _ x _).trans (add_le_add (hstep' _ _) (hstep _ _))
      · simp
      · exact (hstep' _ _).trans (by norm_num)
  obtain ⟨z, hz, hzd⟩ := hfar
  have hlayer : ∀ y ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, (x + Pi.single ν 1 +
      Pi.single μ 1)} : Finset (BareSite ι L N K)), Multiscale.layer K Ω y = 0 := by
    intro y hy
    refine Nat.findGreatest_eq_zero_iff.2 fun j hj hjK hyj ↦ ?_
    have hy1 : y ∈ Ω 1 := by
      have hanti : ∀ t, 1 ≤ t → t ≤ K → Ω t ⊆ Ω 1 := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          intro htK
          rcases Nat.eq_zero_or_pos t with rfl | ht'
          · exact subset_rfl
          · exact (hΩ.1 t (by omega)).trans (ih ht' (by omega))
      exact hanti j hj hjK hyj
    have hsep := hΩ.2.2 0 (by omega) y hy1 z hz
    have := hzd y hy
    rw [Nat.zero_add, pow_zero, mul_one] at hsep
    omega
  have hl₁ : linkLayer (Pi.single · 1) K Ω b.1 = 0 := by
    simp only [linkLayer, Nat.max_eq_zero_iff]
    exact ⟨hlayer _ (by simp [hx]), hlayer _ (by simp [hx, hμ])⟩
  have hl₂ : linkLayer (Pi.single · 1) K Ω
      (⟨x + Pi.single ν 1, μ⟩ : LatticeLink (BareSite ι L N K) ι) = 0 := by
    simp only [linkLayer, Nat.max_eq_zero_iff]
    exact ⟨hlayer _ (by simp), hlayer _ (by simp)⟩
  have hval : (regionCovariantDiff n (Pi.single · 1) (Ω 0) (levelSpacing L K) U A (b, ν) :
      Matrix n n ℂ) = -((levelSpacing L K)⁻¹ • (A b : Matrix n n ℂ)) := by
    change covariantGradOn _ _ _ U _ ν b.1 = _
    have hbmem : b.1 ∈ (↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)) := Finset.mem_coe.2 b.2
    have hνmem : (⟨x + Pi.single ν 1, μ⟩ : LatticeLink (BareSite ι L N K) ι) ∉
        (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)) :=
      fun h ↦ hν (Finset.mem_coe.1 h)
    by_cases hc : (⟨x, ν⟩ : LatticeLink (BareSite ι L N K) ι) ∈
        (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι))
    · rw [covariantGradOn_of_mem hc, Set.indicator_of_notMem hνmem, smul_zero, zero_sub,
        Set.indicator_of_mem hbmem, smul_neg, innerExtend_apply_of_mem _ A b.2]
    · rw [covariantGradOn_of_notMem hc, Set.indicator_of_mem hbmem,
        innerExtend_apply_of_mem _ A b.2]
  have hw : (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω b.1 * levelSpacing L K *
      ‖(A b : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun (regionJetData n (Pi.single · 1) Ω K L U) A‖ :=
    ((norm_ofFun_regionJetData_le_iff (norm_nonneg _)).1 le_rfl).1 b
  rw [hl₁, pow_zero, one_mul] at hw
  rw [hl₁, hl₂, hval, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le), pow_zero,
    one_mul, max_self]
  calc levelSpacing L K ^ 2 * ((levelSpacing L K)⁻¹ * ‖(A b : Matrix n n ℂ)‖)
      = levelSpacing L K * ‖(A b : Matrix n n ℂ)‖ := by field_simp
    _ ≤ _ := hw

end LargeField

end LatticeGauge
