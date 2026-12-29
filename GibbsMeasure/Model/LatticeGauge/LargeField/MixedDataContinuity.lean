/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitDomain

/-!
# The mixed data are continuous on the region regular set of a domain sequence

D2 (b5) (i) at a general domain sequence. The block average of a coarse link is continuous on
its own domain (`blockAverageDomain`, the loops of its double-contour average in the slit plane),
and both the domain and the coarse plaquettes are controlled by the plaquettes near the centre of
its block (`…LocalAverageBound`, CMP 98 Proposition 1 near a block,
`norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near`). So the average on
a link of level `i` is continuous wherever the plaquettes of the finest field are small on a
thickened cone of the link, with no condition elsewhere.

* `torusDist_le_of_mem_blockAverageReadLinks`, `mem_blockAverageDomain_of_eqOn_readLinks`,
  `mem_blockAverageDomain_of_near`, `continuousOn_torusSpecialUnitaryBlockAverageMap_apply`: one
  step, link by link (the read links lie within `2 (d + 1) L` of the centre; the domain reads only
  them; small plaquettes within `2 (d + 1) L + 1` of the centre put the field in it; the average
  on the link is continuous there).
* `LargeField.continuousOn_finestAverage_apply_of_near`: along the tower. For site sets `Z j`
  closed under "within `(2 d + 3) L + 1` of a block centre of `Z (j - 1)`" and bounds `δ j` with
  `Φ(δ_{j+1}) ≤ δ_j` and the smallness of one step, a bound `δ_K` on the plaquettes of the finest
  field at the sites of `Z K` makes every average of level `i` continuous on the links from `Z i`,
  with plaquettes within `δ_i` there.
* `LargeField.continuousOn_mixedData_domainRegularSet`: **D2 (b5) (i).** On a domain sequence
  with separation `ϱ ≥ (7 d + 9) L`, the mixed data of the sequence truncated after `k` steps are
  continuous on the region regular set on `Ω₀` (`domainRegularSet` at the constant plaquette
  threshold `ε₀`, any link observable and thresholds), if `L ≥ 2`, the torus of level `K - k`
  has `2 ((2 d + 3) L + 1) ≤ L N_{K-k}` and `L² ε₀` has the smallness of J2 (a). The thickened
  cone of a retained bond of level `i < K` lies in `Ω_{K-i-1}` (separation), where the
  plaquettes are within `ε₀ L^{-2(K-i-1)}`.

**Conditions of the argument, not of the source.** The separation `ϱ ≥ (7 d + 9) L` (CMP 99
(1.4): `ϱ = R M₁` with `R` a large power of `L`; every `ϱ` at `Ω_j = T`, `isDomainSequence_univ`)
and the smallness at `L² ε₀` (one layer coarser than the cone, the loss `L²` of a bond at the edge
of `Ω_{K-i}`). CMP 102b does not prove the continuity of the constraint; it is the input of the
Borel structure of the minimisers (`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section OneStep

variable {L N : ℕ} {A : Type*} [CStarAlgebra A]

/-- **The links read by the block average lie near the centre**: within `2 (d + 1) L` of the
centre of the block of the coarse link (the straight transport has length `L`, the loops at most
`2 (d + 1) L`). -/
theorem torusDist_le_of_mem_blockAverageReadLinks [NeZero L] [NeZero N]
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ blockAverageReadLinks L N c) :
    torusDist l.site (torusBlockCenter L N c.site) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
  rcases hl with hl | ⟨t, ht, hl⟩
  · refine (torusDist_le_of_mem_pathLinks hl).trans ?_
    rw [List.length_replicate]
    exact_mod_cast Nat.le_mul_of_pos_left L (by omega)
  · refine (torusDist_le_of_mem_pathLinks hl).trans ?_
    exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir

/-- **The domain of the block average on a link reads only its links**: two fields equal on the
links read by the average on `c` (`blockAverageReadLinks`) lie in its domain together. -/
theorem mem_blockAverageDomain_of_eqOn_readLinks
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → unitary A} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, V l = V' l)
    (hV : V ∈ blockAverageDomain (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir) :
    V' ∈ blockAverageDomain (Pi.single · 1) L (torusBlockCenter L N c.site) c.dir := by
  intro m hm Γ hΓ Γ' hΓ'
  rw [← pathHolonomy_congr fun l hl ↦
    h l (Or.inr ⟨⟨m, Γ, Γ'⟩, mem_loopIndex.2 ⟨hm, hΓ, hΓ'⟩, hl⟩)]
  exact hV m hm Γ hΓ Γ' hΓ'

/-- **Small plaquettes near the centre put the field in the domain of the block average**: on the
torus `(ℤ/M)^ι` with `M ≥ 2 (2 (d + 1) L + 1)`, if the plaquettes within `2 (d + 1) L + 1` of `y`
are within `δ` of `1` and `(2 (d + 1) L)² δ < 1`, the field lies in the domain of the average on
the coarse link from `y` (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`). -/
theorem mem_blockAverageDomain_of_near {M : ℕ} [NeZero M]
    {V : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ) (y : ι → ZMod M) {L : ℕ}
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hsmall : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1) (μ : ι) :
    V ∈ blockAverageDomain (Pi.single · 1) L y μ := fun m hm Γ hΓ Γ' hΓ' ↦
  spectrum_subset_slitPlane_of_norm_sub_one_lt
    ((norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ y hRM hp μ
      (t := ⟨m, Γ, Γ'⟩) (mem_loopIndex.2 ⟨hm, hΓ, hΓ'⟩)).trans_lt hsmall)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The special unitary block average on one link is continuous on the domain of that link**
(the generator is continuous on `blockAverageDomain`, `continuousOn_blockAverageGenerator`). -/
theorem continuousOn_torusSpecialUnitaryBlockAverageMap_apply [NeZero L] [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) :
    ContinuousOn (fun U ↦ torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) L N U c)
      (toUnitaryField ⁻¹' blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir) := by
  have hY : ContinuousOn (fun U ↦ torusSpecialUnitaryBlockGenerator (ι := ι) (n := n) L N U c)
      (toUnitaryField ⁻¹' blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (continuousOn_blockAverageGenerator _ _ _ _).comp continuous_toUnitaryField.continuousOn
      fun U hU ↦ hU
  exact (Matrix.specialUnitaryGroup.continuous_expTracelessPart.comp_continuousOn hY).mul
    (continuous_pathHolonomy _ _).continuousOn

end OneStep

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-! ### Along the tower -/

omit [NeZero L] [NeZero N] in
/-- **On the finest level the average by any one-step maps is the field.** -/
theorem finestAverage_self_apply_of_map {K : ℕ} (U : LevelField ι n L N K)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    finestAverage L N K U l A = U l := by
  unfold finestAverage
  simp only [le_refl, ↓reduceDIte]
  have key : ∀ (j : ℕ) (hj : j = 0) (e : LevelField ι n L N K = LevelField ι n L N (K + j)),
      levelAverage L N K j (cast e U) l A = U l := by
    intro j hj e
    subst hj
    rfl
  exact key _ (Nat.sub_self K) _

omit [NeZero L] [NeZero N] in
/-- **The averages along the tower of local one-step maps are continuous near a set of sites**
(the tower induction of `continuousOn_finestAverage_apply_of_near` for any one-step maps `A`;
a reduction: its hypotheses are the one-step properties, proved for the double-contour average
there). On the torus of level `j`, `i ≤ j < K`, the value of `A j V` on a coarse link `c` reads
only the links `Rd j c` (within `r` of the centre of the block of `c`); it is continuous on a set
`D j c` which reads only `Rd j c` and contains every field whose plaquettes within `r` of that
centre are within `δ (j + 1)` of `1`; and the plaquette of `A j V` at a site `z` is within
`δ j` of `1` when the plaquettes of `V` within `r` of the centre of the block of `z` are within
`δ (j + 1)`. Let `Z j` be sets of sites with every site within `r` of a block centre of `Z j` in
`Z (j + 1)`. If on the set `R` of finest fields every plaquette at a site of `Z K` is within `δ K`
of `1`, then on `R` the average on level `i` is continuous on every link from `Z i`, and its
plaquettes at the sites of `Z i` are within `δ i` of `1`. -/
theorem continuousOn_finestAverage_apply_of_near_of_local {K i : ℕ} (hiK : i ≤ K)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    {R : Set (LevelField ι n L N K)} (Z : (j : ℕ) → Set (ι → ZMod (towerSize L N j)))
    (δ : ℕ → ℝ) (r : ℝ)
    (Rd : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι →
      Set (LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι))
    (D : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Set (LevelField ι n L N (j + 1)))
    (hZ : ∀ j, i ≤ j → j < K → ∀ z ∈ Z j, ∀ x : ι → ZMod (towerSize L N (j + 1)),
      torusDist x (torusBlockCenter L (towerSize L N j) z) ≤ r → x ∈ Z (j + 1))
    (hRd : ∀ j, i ≤ j → j < K → ∀ c, ∀ l ∈ Rd j c,
      torusDist l.site (torusBlockCenter L (towerSize L N j) c.site) ≤ r)
    (hloc : ∀ j, i ≤ j → j < K → ∀ c (V V' : LevelField ι n L N (j + 1)),
      (∀ l ∈ Rd j c, V l = V' l) → (V ∈ D j c → V' ∈ D j c) ∧ A j V c = A j V' c)
    (hcont : ∀ j, i ≤ j → j < K → ∀ c, ContinuousOn (fun V ↦ A j V c) (D j c))
    (hdom : ∀ j, i ≤ j → j < K → ∀ c (V : LevelField ι n L N (j + 1)),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N j) c.site) ≤ r →
          ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ (j + 1)) → V ∈ D j c)
    (hgrow : ∀ j, i ≤ j → j < K → ∀ (V : LevelField ι n L N (j + 1))
      (p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι),
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
        torusDist q.site (torusBlockCenter L (towerSize L N j) p.site) ≤ r →
          ‖((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ (j + 1)) →
      ‖((plaquetteHolonomy (Pi.single · 1) (A j V) p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ j)
    (hK : ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Z K →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ K) :
    (∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site ∈ Z i →
        ContinuousOn (fun U ↦ finestAverage L N i U c A) R) ∧
      ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι, p.site ∈ Z i →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N i U b A) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ i := by
  suffices key : ∀ j (hj : j ≤ K), i ≤ j →
      (∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, c.site ∈ Z j →
        ContinuousOn (fun U ↦ finestAverage L N j U c A) R) ∧
      ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι, p.site ∈ Z j →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N j U b A) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ j from key i hiK le_rfl
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _
    refine ⟨fun c _ ↦ ?_, fun U hU p hp ↦ ?_⟩
    · simp only [finestAverage_self_apply_of_map]
      exact (continuous_apply c).continuousOn
    · have e : (fun b ↦ finestAverage L N K U b A) = U :=
        funext fun b ↦ finestAverage_self_apply_of_map U b A
      rw [e]
      exact hK U hU p hp
  | of_succ j hjK ih =>
    intro hij
    obtain ⟨ihC, ihP⟩ := ih (by omega)
    have hsucc (U : LevelField ι n L N K) : (fun b ↦ finestAverage L N j U b A) =
        A j (fun b ↦ finestAverage L N (j + 1) U b A) :=
      finestAverage_succ (by omega) U A
    have hnear (U : LevelField ι n L N K) (hU : U ∈ R) (z : ι → ZMod (towerSize L N j))
        (hz : z ∈ Z j) (p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι)
        (hp : torusDist p.site (torusBlockCenter L (towerSize L N j) z) ≤ r) :
        ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (j + 1) U b A) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ (j + 1) :=
      ihP U hU p (hZ j hij hjK z hz p.site hp)
    refine ⟨fun c hc ↦ ?_, fun U hU p hp ↦ ?_⟩
    · classical
      let Vc : LevelField ι n L N K → LevelField ι n L N (j + 1) := fun U l ↦
        if l ∈ Rd j c then finestAverage L N (j + 1) U l A else 1
      have hVc : ContinuousOn Vc R := by
        refine continuousOn_pi.2 fun l ↦ ?_
        by_cases hl : l ∈ Rd j c
        · simp only [Vc, hl, ↓reduceIte]
          exact ihC l (hZ j hij hjK c.site hc l.site (hRd j hij hjK c l hl))
        · simp only [Vc, hl, ↓reduceIte]
          exact continuousOn_const
      have hag (U : LevelField ι n L N K) :
          ∀ l ∈ Rd j c, finestAverage L N (j + 1) U l A = Vc U l :=
        fun l hl ↦ (ite_eq_left (show l ∈ Rd j c from hl)).symm
      have heq (U : LevelField ι n L N K) : finestAverage L N j U c A = A j (Vc U) c :=
        (congrFun (hsucc U) c).trans (hloc j hij hjK c _ _ (hag U)).2
      have hmaps : Set.MapsTo Vc R (D j c) := fun U hU ↦
        (hloc j hij hjK c _ _ (hag U)).1 (hdom j hij hjK c _ fun p hp ↦ hnear U hU c.site hc p hp)
      exact ((hcont j hij hjK c).comp hVc hmaps).congr fun U _ ↦ heq U
    · rw [hsucc U]
      exact hgrow j hij hjK _ p fun q hq ↦ hnear U hU p.site hp q hq

/-- **The averages along the tower are continuous near a set of sites** (CMP 98 (1985) 17,
Proposition 1 near the blocks, with the continuity of each step on its domain): let `Z j` be sets
of sites of the levels `i ≤ j ≤ K` such that every site within `(2 d + 3) L + 1` of the centre of
the block of a site of `Z j` lies in `Z (j + 1)`, and `δ j` bounds with `Φ(δ_{j+1}) ≤ δ_j`
(`plaquetteGrowth`) and the smallness of one step at `δ_{j+1}`, on tori with
`2 ((2 d + 3) L + 1) ≤ L N_j`. If on the set `R` of finest fields every plaquette at a site of
`Z K` is within `δ_K` of `1`, then on `R` the average on level `i` is continuous on every link
from a site of `Z i`, and its plaquettes at the sites of `Z i` are within `δ_i` of `1`. -/
theorem continuousOn_finestAverage_apply_of_near {K i : ℕ} (hiK : i ≤ K)
    {R : Set (LevelField ι n L N K)} (Z : (j : ℕ) → Set (ι → ZMod (towerSize L N j)))
    (δ : ℕ → ℝ)
    (hN : ∀ j, i ≤ j → j < K → 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N j)
    (hZ : ∀ j, i ≤ j → j < K → ∀ z ∈ Z j, ∀ x : ι → ZMod (towerSize L N (j + 1)),
      torusDist x (torusBlockCenter L (towerSize L N j) z) ≤
        (2 * Fintype.card ι + 3) * L + 1 → x ∈ Z (j + 1))
    (hδ : ∀ j, i ≤ j → j < K → 0 ≤ δ (j + 1) ∧
      42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 * δ (j + 1)) ≤ 1 ∧
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (j + 1)) < 2 ∧
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (j + 1) < 1 ∧
      plaquetteGrowth ι L (δ (j + 1)) ≤ δ j)
    (hK : ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Z K →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ K) :
    (∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site ∈ Z i →
        ContinuousOn (fun U ↦ finestAverage L N i U c) R) ∧
      ∀ U ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι, p.site ∈ Z i →
        ‖((plaquetteHolonomy (Pi.single · 1) (finestAverage L N i U) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ i := by
  have hr : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ≤ (2 * Fintype.card ι + 3) * L + 1 := by
    push_cast
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  -- the plaquettes of a field of level `j + 1`, in `U(n)`
  have hU (j : ℕ) (V : LevelField ι n L N (j + 1))
      (p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι) {δ' : ℝ}
      (h : ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ') :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ' := by
    have e := coe_plaquetteHolonomy_toUnitary V p (Pi.single · 1)
    change ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (V l)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ'
    rw [e]
    exact h
  refine continuousOn_finestAverage_apply_of_near_of_local hiK
    (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U)
    Z δ ((2 * Fintype.card ι + 3) * L + 1)
    (fun j c ↦ blockAverageReadLinks L (towerSize L N j) c)
    (fun j c ↦ toUnitaryField ⁻¹' blockAverageDomain (A := Matrix n n ℂ) (Pi.single · 1) L
      (torusBlockCenter L (towerSize L N j) c.site) c.dir)
    hZ (fun j _ _ c l hl ↦ (torusDist_le_of_mem_blockAverageReadLinks hl).trans hr)
    (fun j _ _ c V V' h ↦ ⟨mem_blockAverageDomain_of_eqOn_readLinks fun l hl ↦ by
      simp only [toUnitaryField, h l hl], torusSpecialUnitaryBlockAverageMap_apply_congr h⟩)
    (fun j _ _ c ↦ continuousOn_torusSpecialUnitaryBlockAverageMap_apply c) ?_ ?_ hK
  · intro j hij hjK c V hV
    obtain ⟨hδ0, -, -, hdom, -⟩ := hδ j hij hjK
    have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N j := by
      refine le_trans ?_ (hN j hij hjK)
      have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
        Nat.mul_le_mul_right L (by omega)
      omega
    exact mem_blockAverageDomain_of_near (A := Matrix n n ℂ) (V := toUnitaryField V) hδ0 _ hRM
      (fun p hp ↦ hU j V p (hV p (hp.trans (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))))
      hdom c.dir
  · intro j hij hjK V p hV
    obtain ⟨-, h42, hn, -, hgrow⟩ := hδ j hij hjK
    obtain ⟨z, μ, ν, hμν⟩ := p
    exact (norm_plaquetteHolonomy_torusSpecialUnitaryBlockAverageMap_sub_one_le_of_near V z hμν
      (fun q hq ↦ hU j V q (hV q hq)) (hN j hij hjK) h42 hn).trans hgrow


omit [NeZero L] [NeZero N] in
/-- **On the finest level the average is the field**, continuous in it (`finestAverage_self`). -/
theorem continuous_finestAverage_apply_of_eq {K i : ℕ} (h : i = K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    Continuous fun U : LevelField ι n L N K ↦ finestAverage L N i U c := by
  subst h
  simp only [finestAverage_self_apply]
  exact continuous_apply c

/-! ### The thickened cone of a retained bond -/

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype n] [DecidableEq n] in
/-- **A retained bond of level `i` is near `Ω_{K-i}`**: some site of `Ω_{K-i}` is within
`L^{K-i} + d (L^{K-i} - 1)` of the finest lift of its initial site (an end point of the bond lies
in a block of `Λ_{K-i}`, `levelSites`; blocking expands distances by at most the block side,
`torusDist_le_pow_mul_torusDist_towerIndex`). -/
theorem exists_mem_torusDist_towerLift_le_of_mem_retainedBonds {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) :
    ∃ y ∈ Ω (K - i), torusDist y (towerLift L N K i b.site) ≤
      (L : ℝ) ^ (K - i) + Fintype.card ι * ((L : ℝ) ^ (K - i) - 1) := by
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hs (s : ι → ZMod (towerSize L N i)) (hs : s ∈ levelSites L N K Ω i)
      (hsb : torusDist s b.site ≤ 1) :
      ∃ y ∈ Ω (K - i), torusDist y (towerLift L N K i b.site) ≤
        (L : ℝ) ^ (K - i) + Fintype.card ι * ((L : ℝ) ^ (K - i) - 1) := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hy0, hyl⟩ := Finset.mem_filter.1 hy
    refine ⟨y, (hΩ.mem_iff_le_layer (Nat.sub_le K i) hy0).2 hyl.ge, ?_⟩
    have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hiK y
      (towerLift L N K i b.site)
    rw [towerIndex_towerLift hiK] at h
    have hP : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
    nlinarith
  rcases (mem_retainedBonds.1 hb).1 with h | h
  · exact hs _ h (by rw [torusDist_self]; exact zero_le_one)
  · exact hs _ h (by rw [torusDist_comm]; exact torusDist_add_single_le b.site b.dir)

omit [Fintype n] [DecidableEq n] in
/-- **The separation of a domain sequence in the `ℓ¹` distance**: a site within `ϱ L^j` of a
site of `Ω_{j+1}` lies in `Ω_j` (CMP 99 (1.4); the graph distance is at most the `ℓ¹` distance,
`Multiscale.dist_le_torusNatDist`). -/
theorem mem_of_torusDist_le_of_mem_succ {K M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω) {j : ℕ}
    (hj : j < K) {x y : ι → ZMod (towerSize L N K)} (hy : y ∈ Ω (j + 1))
    (hxy : torusDist x y ≤ ϱ * (L : ℝ) ^ j) : x ∈ Ω j := by
  refine Classical.byContradiction fun hx ↦ ?_
  have hsep := hΩ.separated j hj x hx y hy
  have hd : (((𝕋 (towerSize L N K)).dist x y : ℕ) : ℝ) ≤ torusDist x y := by
    rw [Multiscale.torusDist_eq_torusNatDist]
    exact_mod_cast Multiscale.dist_le_torusNatDist x y
  linarith

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **One level finer, a site near a block centre of a site near the target stays near the
target**: if `z` is within `r` of the site of level `j` of `y` and `x` within `s` of the centre of
the block of `z`, then `x` is within `s + L r + d L` of the site of level `j + 1` of `y`. -/
theorem torusDist_towerIndex_succ_le_of_near {K j : ℕ} (hj : j + 1 ≤ K)
    (y : ι → ZMod (towerSize L N K)) {z : ι → ZMod (towerSize L N j)}
    {x : ι → ZMod (towerSize L N (j + 1))} {r s : ℝ}
    (hz : torusDist z (towerIndex L N K j y) ≤ r)
    (hx : torusDist x (torusBlockCenter L (towerSize L N j) z) ≤ s) :
    torusDist x (towerIndex L N K (j + 1) y) ≤ s + L * r + Fintype.card ι * L := by
  obtain ⟨c, hc⟩ : ∃ c : ι → ZMod (towerSize L N (j + 1)),
      c = torusBlockCenter L (towerSize L N j) z := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ι → ZMod (towerSize L N (j + 1)),
      c' = torusBlockCenter L (towerSize L N j) (towerIndex L N K j y) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ι → ZMod (towerSize L N (j + 1)), t = towerIndex L N K (j + 1) y :=
    ⟨_, rfl⟩
  rw [← hc] at hx
  rw [← ht]
  have h1 : torusDist c c' ≤ L * torusDist z (towerIndex L N K j y) := by
    rw [hc, hc']
    exact torusDist_torusBlockCenter_le (L := L) z (towerIndex L N K j y)
  have h2 : torusDist c' t ≤ Fintype.card ι * L := by
    have h := Abelian.torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j)
      (towerIndex L N K (j + 1) y)
    rw [torusBlockIndex_towerIndex_succ hj] at h
    rw [torusDist_comm, hc', ht]
    exact h
  have h3 := torusDist_triangle x c t
  have h4 := torusDist_triangle c c' t
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h5 : (L : ℝ) * torusDist z (towerIndex L N K j y) ≤ L * r :=
    mul_le_mul_of_nonneg_left hz hL
  linarith

/-! ### The region regular set -/

omit [LinearOrder ι] [DecidableEq n] [NeZero L] [NeZero N] in
/-- **The smallness of the steps of a cone one layer coarser**: for `t ≤ s`, the bound
`Φ^t(ε₀ L^{-2s})` after `t` steps from `ε₀ L^{-2s}` has the smallness of one step
(`iterate_plaquetteGrowth_small` at `L² ε₀`), and `(2 (d + 1) L)² Φ^t(ε₀ L^{-2s}) < 1` (the domain
of the average near a block, `mem_blockAverageDomain_of_near`), if `L ≥ 2` and `L² ε₀` has the
smallness of J2 (a). -/
theorem iterate_plaquetteGrowth_small_of_le [Nonempty n] (hL : 2 ≤ L) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) < 1)
    {s t : ℕ} (hts : t ≤ s) :
    0 ≤ (plaquetteGrowth ι L)^[t] (ε₀ * levelSpacing L s ^ 2) ∧
      42 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) *
        (L ^ 2 * (plaquetteGrowth ι L)^[t] (ε₀ * levelSpacing L s ^ 2)) ≤ 1 ∧
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (plaquetteGrowth ι L)^[t] (ε₀ * levelSpacing L s ^ 2)) < 2 ∧
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (plaquetteGrowth ι L)^[t] (ε₀ * levelSpacing L s ^ 2) < 1 := by
  set a := ε₀ * levelSpacing L s ^ 2 with ha_def
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have ha : 0 < a := by
    simp only [ha_def, levelSpacing]
    positivity
  have hsa : (L : ℝ) ^ (2 * (s + 1)) * a = (L : ℝ) ^ 2 * ε₀ := by
    simp only [ha_def, levelSpacing]
    rw [show 2 * (s + 1) = 2 + s * 2 by ring, pow_add, pow_mul, inv_pow]
    field_simp
  have ht : (L : ℝ) ^ (2 * (t + 1)) * a ≤ (L : ℝ) ^ 2 * ε₀ := by
    rw [← hsa]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha.le
  obtain ⟨hpos, h42, hn, -⟩ := iterate_plaquetteGrowth_small (n := n) hL hC hεn ha t ht
  refine ⟨hpos.le, h42, hn, ?_⟩
  have ht' : (L : ℝ) ^ (2 * t) * a ≤ (L : ℝ) ^ 2 * ε₀ :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha.le) ht
  have h2 := iterate_sq_add_le_two_mul hL2 (by positivity) hC ha.le ht'
  have hΦ : (plaquetteGrowth ι L)^[t] a = (fun x ↦ (L : ℝ) ^ 2 * x +
      432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
        ((L : ℝ) ^ 2 * x) ^ 2)^[t] a := rfl
  rw [← hΦ] at h2
  have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have e : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a =
      4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a) := by
    push_cast
    ring
  rw [e]
  have hd : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by positivity
  have h3 : (L : ℝ) ^ 2 * (plaquetteGrowth ι L)^[t] a ≤ 2 * ((L : ℝ) ^ 2 * ε₀) := by
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
    have e2 : (L : ℝ) ^ 2 * (2 * ((L : ℝ) ^ (2 * t) * a)) =
        2 * ((L : ℝ) ^ (2 * (t + 1)) * a) := by ring
    linarith
  have hε' : 0 ≤ (L : ℝ) ^ 2 * ε₀ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hd, mul_nonneg (sub_nonneg.2 hn1) (mul_nonneg hd hε')]

/-- **The plaquettes of a field of the region class on the thickened cone of a retained bond**:
on a domain sequence with separation `ϱ ≥ (7 d + 9) L`, for a retained bond of level `i < K` of the
domains truncated after `k` steps and a field of the region class on `Ω₀` at the constant
plaquette threshold `ε₀`, every plaquette at a site within `(6 d + 8)(L^{K-i} - 1)` of the finest
lift of the bond is within `ε₀ L^{-2(K-i-1)}` of `1`: the site lies in `Ω_{K-i-1}`
(`exists_mem_torusDist_towerLift_le_of_mem_retainedBonds`, `mem_of_torusDist_le_of_mem_succ`), so
the layer of the plaquette is at least `K - i - 1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_retainedBonds {K M k : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (7 * Fintype.card ι + 9) * (L : ℝ) ≤ ϱ) (hL : 2 ≤ L) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ)
    {i : Fin (K + 1)} (hiK : (i : ℕ) < K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K (truncatedDomains Ω k) i) {U : LevelField ι n L N K}
    (hU : U ∈ (domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀) εl (truncatedDomains Ω k) k
      (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : torusDist p.site (towerLift L N K i b.site) ≤
      (6 * Fintype.card ι + 8) * ((L : ℝ) ^ (K - i) - 1)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L (K - i - 1) ^ 2 := by
  have hΩ' := isDomainSequence_truncatedDomains hΩ k
  have hL1 : 1 ≤ L := by omega
  obtain ⟨y, hy, hyd⟩ := exists_mem_torusDist_towerLift_le_of_mem_retainedBonds hΩ' hb
  have hKi : K - i ≤ k := by
    by_contra h
    simp only [truncatedDomains, h, ↓reduceIte] at hy
    exact Finset.notMem_empty _ hy
  have hj : K - i - 1 + 1 = K - i := by omega
  have hP : (L : ℝ) ^ (K - i) = L * L ^ (K - i - 1) := by rw [← pow_succ', hj]
  have hmem : p.site ∈ truncatedDomains Ω k (K - i - 1) := by
    refine mem_of_torusDist_le_of_mem_succ hΩ' (j := K - i - 1) (by omega) (y := y)
      (by rwa [hj]) ?_
    have h1 := torusDist_triangle p.site (towerLift L N K i b.site) y
    rw [torusDist_comm (towerLift L N K i b.site) y] at h1
    have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := one_le_pow₀ (by exact_mod_cast hL1)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (7 * Fintype.card ι + 9) * (L : ℝ) * L ^ (K - i - 1) ≤ ϱ * L ^ (K - i - 1) :=
      mul_le_mul_of_nonneg_right hϱ (by positivity)
    rw [hP] at hp hyd
    nlinarith [mul_nonneg hd (mul_nonneg hL0 (by linarith : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1)))]
  have hmeets : p.Meets (Pi.single · 1) (truncatedDomains Ω k 0 : Set (ι → ZMod
      (towerSize L N K))) :=
    Or.inl (Finset.mem_coe.2 (hΩ'.antitone_le (Nat.zero_le _) (by omega) hmem))
  have h := (Set.mem_preimage.1 hU).1 p hmeets
  beta_reduce at h
  change ‖((plaquetteHolonomy (Pi.single · 1)
    (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) p : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - 1‖ < _ at h
  rw [coe_plaquetteHolonomy_toUnitary] at h
  have hlayer : K - i - 1 ≤ plaquetteLayer (Pi.single · 1) k (truncatedDomains Ω k) p := by
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
    exact Nat.le_findGreatest (by omega) hmem
  refine h.le.trans (mul_le_mul_of_nonneg_left ?_ hε₀.le)
  exact pow_le_pow_left₀ (levelSpacing_nonneg _ _) (levelSpacing_anti hL1 hlayer) 2


/-- **D2 (b5) (i): the mixed data are continuous on the region regular set** of a domain
sequence (the constraint of the region problem of CMP 102b (5)–(6) on `Ω₀`; the input of
`measurableSet_setOf_isMinimalConfiguration_of_continuousOn`): on a domain sequence with
separation `ϱ ≥ (7 d + 9) L`, for `L ≥ 2`, the torus of level `K - k` (the coarsest level of
the data) with `2 ((2 d + 3) L + 1) ≤ L N_{K-k}`, and
`ε₀ > 0` with `432 κ² L² ε₀ ≤ 1/3` and `4 (|n| + 1) (d + 1)² L² ε₀ < 1`, the mixed data of the
domains truncated after `k` steps (the double-contour average) are continuous on the fields of
the region class on `Ω₀` at the constant plaquette threshold `ε₀` (any link observable `S`, any
link thresholds). A retained bond of level `i < K` reads, through every step, only links near the
centres of its blocks (`continuousOn_finestAverage_apply_of_near` at the sites within
`(6 d + 8)(L^{j-i} - 1)` of its lift); there the plaquettes of the field are within
`ε₀ L^{-2(K-i-1)}` (`norm_plaquetteHolonomy_sub_one_le_of_mem_retainedBonds`). The separation and
the smallness at `L² ε₀` are conditions of this argument, not of the source. -/
theorem continuousOn_mixedData_domainRegularSet [Nonempty n] {K M k : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (7 * Fintype.card ι + 9) * (L : ℝ) ≤ ϱ) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (K - k)) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) ≤ 1 / 3)
    (hεn : 4 * ((Fintype.card n : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      ((L : ℝ) ^ 2 * ε₀) < 1)
    (S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) (εl : ℕ → ℝ) :
    ContinuousOn (fun (U : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) U i b)
      ((domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀) εl (truncatedDomains Ω k) k
        (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K)))).preimage
          toUnitaryLevelField) := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun b ↦ ?_
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  rcases eq_or_lt_of_le hiK with hiK' | hiK'
  · exact (continuous_finestAverage_apply_of_eq hiK' b.1).continuousOn
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨y, hy, -⟩ := exists_mem_torusDist_towerLift_le_of_mem_retainedBonds
    (isDomainSequence_truncatedDomains hΩ k) b.2
  have hKi : K - i ≤ k := by
    by_contra h
    simp only [truncatedDomains, h, ↓reduceIte] at hy
    exact Finset.notMem_empty _ hy
  have key := continuousOn_finestAverage_apply_of_near (n := n) hiK
    (R := (domainRegularSet (Pi.single · 1) S L (fun _ ↦ ε₀) εl (truncatedDomains Ω k) k
      (truncatedDomains Ω k 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)
    (fun j ↦ {x | torusDist x (towerIndex L N K j (towerLift L N K i b.1.site)) ≤
      (6 * Fintype.card ι + 8) * ((L : ℝ) ^ (j - i) - 1)})
    (fun j ↦ (plaquetteGrowth ι L)^[K - j] (ε₀ * levelSpacing L (K - i - 1) ^ 2))
    (fun j hij _ ↦ hN.trans (Nat.mul_le_mul_left L (by
      rw [towerSize_eq, towerSize_eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L) (by omega)))))
    (fun j hij hjK z hz x hx ↦ by
      have h := torusDist_towerIndex_succ_le_of_near (by omega : j + 1 ≤ K)
        (towerLift L N K i b.1.site) hz hx
      refine h.trans ?_
      rw [show j + 1 - i = j - i + 1 by omega, pow_succ]
      have hP : (1 : ℝ) ≤ (L : ℝ) ^ (j - i) := one_le_pow₀ (by linarith)
      have e : (6 * (Fintype.card ι : ℝ) + 8) * ((L : ℝ) ^ (j - i) * L - 1) -
          ((2 * Fintype.card ι + 3) * L + 1 +
            L * ((6 * Fintype.card ι + 8) * ((L : ℝ) ^ (j - i) - 1)) + Fintype.card ι * L) =
          (3 * Fintype.card ι + 5) * L - (6 * Fintype.card ι + 9) := by ring
      nlinarith)
    (fun j hij hjK ↦ by
      obtain ⟨h0, h42, hn, hdom⟩ := iterate_plaquetteGrowth_small_of_le (n := n) hL hε₀ hC hεn
        (s := K - i - 1) (t := K - (j + 1)) (by omega)
      refine ⟨h0, h42, hn, hdom, le_of_eq ?_⟩
      rw [show K - j = K - (j + 1) + 1 by omega, Function.iterate_succ_apply'])
    (fun U hU p hp ↦ by
      rw [Nat.sub_self, Function.iterate_zero_apply]
      refine norm_plaquetteHolonomy_sub_one_le_of_mem_retainedBonds hΩ hϱ hL hε₀ S εl hiK' b.2
        hU p ?_
      have hp' : torusDist p.site (towerIndex L N K K (towerLift L N K i b.1.site)) ≤
          (6 * Fintype.card ι + 8) * ((L : ℝ) ^ (K - i) - 1) := hp
      rwa [towerIndex_self] at hp')
  refine key.1 b.1 ?_
  change torusDist b.1.site (towerIndex L N K i (towerLift L N K i b.1.site)) ≤
    (6 * Fintype.card ι + 8) * ((L : ℝ) ^ ((i : ℕ) - i) - 1)
  rw [towerIndex_towerLift hiK, torusDist_self, Nat.sub_self, pow_zero, sub_self, mul_zero]

end LatticeGauge.LargeField
