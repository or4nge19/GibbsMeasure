/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartFamily
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic

/-!
# The step chart of a member of `IsBlockAverage`

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125), with a member `𝓐` of
`IsBlockAverage` in place of the double-contour average (0.4) of CMP 109; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. O1 of review RV95, Ruling
6, on every torus.

* `mem_blockOffsets_of_mem_pathLinks_contourFamily`, `pathHolonomy_eq_of_mem_contourFamily`,
  `relativeLogAverageUnits_eq_of_mem_blockOffsets` — **the contours of a block stay in the block**:
  every link of a contour of `contourFamily m` from the centre (`m` an offset of the block) has both
  end points among the offsets of the block, so the transports along these contours, and the
  normaliser `ν` (the contour average of the logarithms of the contour variables, CMP 98 (62)/(105)
  with the mean over the contour family of CMP 109 p. 252 in place of the single contour `Γ_{y,x}`),
  read the field on the block only.
* `relativeLogAverageUnits_eq_of_box` — **the normaliser has the finite pattern**: two fields that
  agree on the box of the pair of blocks, read from the centres (the box of
  `IsBlockAverage.apply_eq_of_box`), have the same normalisers `ν(c₋)` and `ν(c₊)`; the centre of
  `c₊` is the centre of `c₋` plus `L e_μ` (`torusBlockCenter_target_add_torusCast`).
* `IsBlockAverage.exists_isStepChart` — **the step chart of a member, with the agreement clause**:
  for every member `𝓐` there is a step `S` satisfying `IsStepChart L M₀ S r B` such that on every
  torus `M ≥ M₀`, at `SU(n)` fields `exp (i Z)` with `Z` Hermitian traceless and `‖Z‖ < ρ`,
  `S M (exp (i Z)) c = exp (-ν(c₋)) 𝓐 M (exp (i Z)) c exp (ν(c₊))`, the normalised member of
  CMP 98 (63), (89). Without this clause the existence of a step chart says nothing about the
  member (the line sums give one for every `L`, `M₀`: `exists_isStepChart_stepOfChart_lineSum`).
* Witnesses: at the double-contour average (0.4)
  (`exists_isStepChart_torusSpecialUnitaryBlockAverageMap`, `M₀ = 1`) and at the Lie mean
  (`exists_isStepChart_lieMeanExtendedBlockAverageMap`, at a threshold `ω`, `M₀ = 3`).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Contour

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [LinearOrder ι] in
/-- **The links of a block contour stay in the block** (on `ℤ^ι`, from the centre `0`): every link
of a contour of `contourFamily m`, `m` an offset of the block (`blockOffsets L`), has both end
points among the offsets of the block. -/
theorem mem_blockOffsets_of_mem_pathLinks_contourFamily [DecidableEq ι] {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m)
    {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ pathLinks (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) 0 Γ) :
    l.site ∈ (blockOffsets L : Finset (ι → ℤ)) ∧
      l.site + Pi.single l.dir 1 ∈ (blockOffsets L : Finset (ι → ℤ)) := by
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  have hL := NeZero.pos L
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord
    (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ)) ho (n := m) (p := 0)
    (fun κ ↦ ⟨min_le_left _ _, le_max_left _ _⟩) (fun κ _ ↦ rfl) (x := 0) (l := l)
    (by simpa using hl)
  have hq' : l.site = q := by
    rw [hsite, zero_add]
    funext ν
    simp [Finset.sum_apply, Pi.single_apply]
  have hmb := mem_blockOffsets.1 hm
  have hb : ∀ κ, -((L / 2 : ℕ) : ℤ) ≤ q κ ∧ q κ < (L : ℤ) - (L / 2 : ℕ) := fun κ ↦ by
    have h1 := hq κ
    have h2 := hmb κ
    exact ⟨(le_min (by omega) h2.1).trans h1.1, h1.2.trans_lt (max_lt (by omega) h2.2)⟩
  refine ⟨by rw [hq']; exact mem_blockOffsets.2 hb, mem_blockOffsets.2 fun κ ↦ ?_⟩
  rw [hq', Pi.add_apply]
  by_cases hκ : κ = l.dir
  · subst hκ
    rw [Pi.single_eq_same]
    have h1 := hq l.dir
    have h2 := hmb l.dir
    constructor
    · have := (le_min (by omega) h2.1).trans h1.1
      omega
    · exact lt_of_le_of_lt hqd (max_lt (by omega) h2.2)
  · rw [Pi.single_eq_of_ne hκ, add_zero]
    exact hb κ

omit [CStarAlgebra A] [LinearOrder ι] in
/-- **The transports along block contours read the block only**: on tori of any sides, two fields
that agree, read from `y` and `y'`, on the links with both end points among the offsets of a block,
have the same transports from `y` and `y'` along every contour of `contourFamily m`, `m` an offset
of the block (`pathHolonomy_add_map`, `pathHolonomy_congr`). -/
theorem pathHolonomy_eq_of_mem_contourFamily [DecidableEq ι] {G : Type*} [Group G] {M M' : ℕ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → G} {U' : LatticeLink (ι → ZMod (L * M')) ι → G}
    {y : ι → ZMod (L * M)} {y' : ι → ZMod (L * M')}
    (h : ∀ (v : ι → ℤ) (ν : ι), v ∈ (blockOffsets L : Finset (ι → ℤ)) →
      v + Pi.single ν 1 ∈ (blockOffsets L : Finset (ι → ℤ)) →
      U ⟨y + ZMod.torusCast (L * M) v, ν⟩ = U' ⟨y' + ZMod.torusCast (L * M') v, ν⟩)
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) :
    pathHolonomy (Pi.single · 1) U y Γ = pathHolonomy (Pi.single · 1) U' y' Γ := by
  have hy := pathHolonomy_add_map (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
    (e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (L * M))) (ZMod.torusCast (L * M))
    (fun μ ↦ ZMod.torusCast_single (L * M) μ) y U 0 Γ
  have hy' := pathHolonomy_add_map (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
    (e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (L * M'))) (ZMod.torusCast (L * M'))
    (fun μ ↦ ZMod.torusCast_single (L * M') μ) y' U' 0 Γ
  rw [map_zero, add_zero] at hy hy'
  rw [hy, hy']
  exact pathHolonomy_congr fun l hl ↦
    h l.site l.dir (mem_blockOffsets_of_mem_pathLinks_contourFamily hm hΓ hl).1
      (mem_blockOffsets_of_mem_pathLinks_contourFamily hm hΓ hl).2

/-- **The normaliser reads the block only** (CMP 98 (105) with the mean over the contour family of
CMP 109 p. 252 in place of the single contour `Γ_{y,x}`; at the flat background (`U₀ = 1`), the §F
use of CMP 102b; the regular-background form is owed): two fields of units that agree, read from `y`
and `y'`, on the links with both end points among the offsets of a block have the same contour
average of the logarithms of the contour variables at `y` and `y'`. -/
theorem relativeLogAverageUnits_eq_of_mem_blockOffsets {M M' : ℕ}
    {W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {W' : LatticeLink (ι → ZMod (L * M')) ι → Aˣ}
    {y : ι → ZMod (L * M)} {y' : ι → ZMod (L * M')}
    (h : ∀ (v : ι → ℤ) (ν : ι), v ∈ (blockOffsets L : Finset (ι → ℤ)) →
      v + Pi.single ν 1 ∈ (blockOffsets L : Finset (ι → ℤ)) →
      W ⟨y + ZMod.torusCast (L * M) v, ν⟩ = W' ⟨y' + ZMod.torusCast (L * M') v, ν⟩) :
    relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W y =
      relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W' y' := by
  simp only [relativeLogAverageUnits, contourAverage]
  refine sum_congr rfl fun m hm ↦ ?_
  congr 1
  refine sum_congr rfl fun Γ hΓ ↦ ?_
  rw [pathHolonomy_eq_of_mem_contourFamily h hm hΓ,
    pathHolonomy_eq_of_mem_contourFamily (U := (1 : LatticeLink (ι → ZMod (L * M)) ι → Aˣ))
      (U' := (1 : LatticeLink (ι → ZMod (L * M')) ι → Aˣ)) (y := y) (y' := y')
      (fun _ _ _ _ ↦ rfl) hm hΓ]

omit [CStarAlgebra A] [Fintype ι] in
/-- The centre of the block of `c₊` is the centre of the block of `c₋` plus `L e_μ`. -/
theorem torusBlockCenter_target_add_torusCast {M : ℕ} [NeZero M]
    (c : LatticeLink (ι → ZMod M) ι) (v : ι → ℤ) :
    torusBlockCenter L M (c.target (Pi.single · 1)) + ZMod.torusCast (L * M) v =
      torusBlockCenter L M c.site + ZMod.torusCast (L * M) (Pi.single c.dir (L : ℤ) + v) := by
  rw [LatticeLink.target, torusBlockCenter_add_single, map_add, add_assoc]
  congr 2
  funext ν
  rw [ZMod.torusCast_apply]
  by_cases hν : ν = c.dir
  · subst hν
    simp
  · simp [Pi.single_eq_of_ne hν]

/-- **The normaliser has the finite pattern** (CMP 98 (105) with the mean over the contour family of
CMP 109 p. 252 in place of the single contour `Γ_{y,x}`; at the flat background (`U₀ = 1`), the §F
use of CMP 102b; the regular-background form is owed): on tori of any sides, two fields of units
that agree, read from the centres of the blocks of `c` and `c'` (same direction), on the links of
the box `[-⌊L/2⌋, L - ⌊L/2⌋ - 1]^ι` extended by `L` along the direction (the box of
`IsBlockAverage.apply_eq_of_box`), have the same normalisers at the centres of `c₋` and of `c₊`: the
contours of a block stay in the block, and the block of `c₊` is the block of `c₋` moved by `L e_μ`
inside the box. -/
theorem relativeLogAverageUnits_eq_of_box {M M' : ℕ} [NeZero M] [NeZero M']
    {W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ} {W' : LatticeLink (ι → ZMod (L * M')) ι → Aˣ}
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (hbox : ∀ (v : ι → ℤ) (ν : ι),
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      v + Pi.single ν 1 ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') →
      W ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) v, ν⟩ =
        W' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') v, ν⟩) :
    relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W (torusBlockCenter L M c.site) =
        relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W'
          (torusBlockCenter L M' c'.site) ∧
      relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W
          (torusBlockCenter L M (c.target (Pi.single · 1))) =
        relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 W'
          (torusBlockCenter L M' (c'.target (Pi.single · 1))) := by
  have hmem : ∀ v : ι → ℤ, v ∈ (blockOffsets L : Finset (ι → ℤ)) → ∀ s : ℤ, 0 ≤ s → s ≤ L →
      Pi.single c.dir s + v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') := by
    intro v hv s hs0 hsL ν'
    have h := mem_blockOffsets.1 hv ν'
    by_cases hν : ν' = c.dir
    · subst hν
      simp only [Pi.add_apply, Pi.single_eq_same]
      constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hν, zero_add, add_zero]
      constructor <;> omega
  have hmem0 : ∀ v : ι → ℤ, v ∈ (blockOffsets L : Finset (ι → ℤ)) →
      v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun ν' ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) ν') :=
    fun v hv ↦ by
      have := hmem v hv 0 le_rfl (Nat.cast_nonneg L)
      rwa [Pi.single_zero, zero_add] at this
  refine ⟨relativeLogAverageUnits_eq_of_mem_blockOffsets fun v ν hv hv' ↦
    hbox v ν (hmem0 v hv) (hmem0 _ hv'), relativeLogAverageUnits_eq_of_mem_blockOffsets
      fun v ν hv hv' ↦ ?_⟩
  rw [torusBlockCenter_target_add_torusCast, torusBlockCenter_target_add_torusCast, ← hdir]
  have h1 := hmem v hv L (Nat.cast_nonneg L) le_rfl
  have h2 := hmem _ hv' L (Nat.cast_nonneg L) le_rfl
  rw [← add_assoc] at h2
  exact hbox _ ν h1 h2

end Contour

section Member

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **The step chart of a member of `IsBlockAverage`, with the agreement clause** (O1 of review
RV95, Ruling 6, on every torus; CMP 98 (63), (89), (105), (121)–(125) with the member `𝓐` in place
of (0.4)). At the flat background (`U₀ = 1`), the §F use of CMP 102b; the two-argument step at a
background is owed (O4). The agreement clause is required: without it the statement is satisfied by
the line-sum step. The normalised member `exp (-ν(c₋)) 𝓐 (exp (i Z)) c exp (ν(c₊))` is CMP 98 (63),
(89) with `𝓐` in place of the printed average and with the normaliser of the carrier's (0.4) step
(CMP 98 (62)/(105) with the mean over the contour family); a READING, not a printed object.
Agreement is on `SU(n)` fields near the flat field only; reality and tracelessness of the chart on
complex fields are not asserted. For every member `𝓐` there are a step `S` on fields of units, a
radius `r` and a bound `B` with `IsStepChart L M₀ S r B`, and a radius `ρ > 0` such that on EVERY
torus `M ≥ M₀`, for `Z` Hermitian traceless with `‖Z‖ < ρ`,
`S M (exp (i Z)) c = exp (-ν(c₋)) 𝓐 M (exp (i Z)) c exp (ν(c₊))`, `ν` the contour average of the
logarithms of the contour variables of `exp (i Z)` at the block centres (the normaliser of (0.4),
CMP 98 (62)/(105) with the mean over the contour family of CMP 109 p. 252 in place of the single
contour `Γ_{y,x}`). The step is `stepOfChart` of the chart family
(`exists_chartFamily_of_transport`) carried from the normalised chart of `𝓐` on the torus `max M₀ 3`
(`IsBlockAverage.exists_normalisedChart`); the agreement on every torus comes from the finite
patterns of `𝓐` (`IsBlockAverage.apply_eq_of_box`) and of the normaliser
(`relativeLogAverageUnits_eq_of_box`). The agreement clause is what ties `S` to `𝓐`: the bare
existence of a step chart holds for every `L`, `M₀` (`exists_isStepChart_stepOfChart_lineSum`). -/
theorem IsBlockAverage.exists_isStepChart
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L M₀ S r B ∧ ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((𝓐 M (specialUnitaryField Z hZ htr) c : Matrix.specialUnitaryGroup n ℂ) :
                  Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) := by
  classical
  have h3 : 3 ≤ max M₀ 3 := le_max_right _ _
  have : NeZero (max M₀ 3) := ⟨(Nat.lt_of_lt_of_le (by norm_num) h3).ne'⟩
  obtain ⟨T₀, r₀, hr₀, han, hB, h0, hlin, hag⟩ := h𝓐.exists_normalisedChart (le_max_left M₀ 3)
  obtain ⟨T, r, hr, hS, hT⟩ :=
    exists_isStepChart_stepOfChart_of_transport M₀ h3 hr₀ han hB h0 hlin
  refine ⟨stepOfChart T, r, 1 + L * r₀, hS, min r r₀, lt_min hr hr₀,
    fun M _ hM Z hZ htr hZn c ↦ ?_⟩
  obtain ⟨hSe, hP⟩ := hT M hM
  obtain ⟨P, hPn, hP0, hPv, hPbox, hPT⟩ := hP c
  have hZs : fieldStar (P Z) = P Z := by
    funext l
    change star (P Z l) = P Z l
    by_cases hl : l ∈ LargeField.doubleBlockLinks L (max M₀ 3) ⟨0, c.dir⟩
    · obtain ⟨l', -, -, hl'⟩ := hPv l hl
      rw [hl' Z]
      exact congrFun hZ l'
    · rw [hP0 Z l hl, star_zero]
  have hPtr : P Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * max M₀ 3)) ι) := fun l ↦ by
    by_cases hl : l ∈ LargeField.doubleBlockLinks L (max M₀ 3) ⟨0, c.dir⟩
    · obtain ⟨l', -, -, hl'⟩ := hPv l hl
      rw [hl' Z]
      exact htr l'
    · rw [hP0 Z l hl]
      exact Matrix.trace_zero n ℂ
  have hPZn : ‖P Z‖ < r₀ := (hPn Z).trans_lt (hZn.trans_le (min_le_right _ _))
  have key := hag (P Z) hZs hPtr hPZn ⟨0, c.dir⟩
  have h𝓐eq : 𝓐 (max M₀ 3) (specialUnitaryField (P Z) hZs hPtr) ⟨0, c.dir⟩ =
      𝓐 M (specialUnitaryField Z hZ htr) c :=
    h𝓐.apply_eq_of_box (le_max_left M₀ 3) hM _ _ ⟨0, c.dir⟩ c rfl fun v ν hv hv' ↦
      Subtype.ext (congrArg (fun X ↦ NormedSpace.exp (I • X)) (hPbox Z v ν hv hv'))
  have hν := relativeLogAverageUnits_eq_of_box (W := expField (P Z)) (W' := expField Z)
    ⟨0, c.dir⟩ c rfl fun v ν hv hv' ↦ congrArg (fun X ↦ expUnit (I • X)) (hPbox Z v ν hv hv')
  rw [hSe Z (mem_ball_zero_iff.2 (hZn.trans_le (min_le_left _ _))), coe_expField, hPT Z htr, key,
    h𝓐eq, hν.1, hν.2]

/-- **Witness at the double-contour average (0.4) of CMP 109** (`M₀ = 1`; at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed): the step chart of the
member `torusSpecialUnitaryBlockAverageMap` (`isBlockAverage_torusSpecialUnitaryBlockAverageMap`)
is, at `SU(n)` fields `exp (i Z)` near the flat field on every torus, the normalised average
`exp (-ν(c₋)) (0.4)(exp (i Z)) c exp (ν(c₊))` of CMP 98 (63), (89). -/
theorem exists_isStepChart_torusSpecialUnitaryBlockAverageMap :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 1 S r B ∧ ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 1 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((torusSpecialUnitaryBlockAverageMap L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) :=
  (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n) (L := L)).exists_isStepChart

/-- **Witness at the Lie mean `𝓜` of CMP 109 (0.10)** (at the flat background (`U₀ = 1`), the §F use
of CMP 102b; the regular-background form is owed; at a threshold `ω` of `IsLieMeanThreshold`, which
exists at every rank `n ≥ 1`: `isLieMeanThreshold_of_lt`; `M₀ = 3`): the step chart of
`lieMeanExtendedBlockAverageMap ω L` (`isBlockAverage_lieMeanExtendedBlockAverageMap`) is, at
`SU(n)` fields near the flat field on every torus `M ≥ 3`, the normalised Lie mean
`exp (-ν(c₋)) 𝓜(exp (i Z)) c exp (ν(c₊))`. -/
theorem exists_isStepChart_lieMeanExtendedBlockAverageMap {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) :
    ∃ (S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ) →
        LatticeLink (ι → ZMod M) ι → (Matrix n n ℂ)ˣ) (r B : ℝ),
      IsStepChart L 3 S r B ∧ ∃ ρ > 0, ∀ (M : ℕ) [NeZero M], 3 ≤ M →
        ∀ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)), ‖Z‖ < ρ →
          ∀ c : LatticeLink (ι → ZMod M) ι,
            ((S M (expField Z) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
              NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M c.site)) *
                ((lieMeanExtendedBlockAverageMap ω L M (specialUnitaryField Z hZ htr) c :
                  Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
                NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
                  (expField Z) (torusBlockCenter L M (c.target (Pi.single · 1)))) :=
  (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_isStepChart

end Member

end LatticeGauge
