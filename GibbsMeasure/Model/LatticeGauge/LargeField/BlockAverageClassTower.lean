/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryOrbitDatum

/-!
# The lemmas of the members of `IsBlockAverage` along the tower

For a member `𝓐` of `LatticeGauge.IsBlockAverage L M₀ 𝓐`, the one-step maps of the tower are
`fun j ↦ 𝓐 (towerSize L N j)`. The carrier's theorems about the averages along the
tower and the mixed data of CMP 102b (7) take the properties of the one-step maps as hypotheses;
here they are discharged from the fields of the class:

* covariance (`gaugeTransform`): `IsBlockAverage.finestAverage_gaugeTransform`,
  `IsBlockAverage.mixedData_gaugeTransform_eq` (the hypothesis `hA` of
  `finestAverage_gaugeTransform_of_covariant`, `mixedData_gaugeTransform_eq_of_covariant`);
* cone locality (`congr`): `IsBlockAverage.apply_congr_of_twoBlock` (the hypothesis form of the
  carrier), `IsBlockAverage.levelAverage_apply_congr`, `IsBlockAverage.mixedData_congr_of_meets`
  (the hypothesis `hA` of `levelAverage_apply_congr_of_twoBlock`,
  `mixedData_congr_of_meets_of_twoBlock`);
* exactness on face-constant fields (CMP 102b (11), `V̄₀ = V`; from `map_one`, `gaugeTransform`
  and `congr`): `IsBlockAverage.apply_faceExtension`, on tori of at least three blocks per
  direction (on the double block the face extension is a block-constant gauge transform of `1`,
  `faceExtension_eq_gaugeTransform_of_mem_doubleBlockLinks`), and CMP 119 (1.3) for every member,
  `IsBlockAverage.finestAverage_gaugeBlockLift` (the hypothesis `hA` of
  `finestAverage_gaugeBlockLift_of_faceExtension`).

Witness of the hypothesis `IsBlockAverage`: the double-contour average (0.4),
`isBlockAverage_torusSpecialUnitaryBlockAverageMap`.
-/

@[expose] public section

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-! ### The face-constant extension on a double block -/

/-- **On the double block of `c` the face-constant extension is a gauge transform of `1`**, by the
block-constant gauge equal to `1` on the block of `c₋` and to `V(c)⁻¹` on the block of `c₊`, on
tori of at least three blocks per direction (with two blocks the double block also contains the
links across the far face of the block of `c₊`). -/
theorem faceExtension_eq_gaugeTransform_of_mem_doubleBlockLinks {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {c : LatticeLink (ι → ZMod M) ι} {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ doubleBlockLinks L M c) :
    faceExtension L M V l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      ((fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1) ∘ torusBlockIndex L M)
      1 l := by
  have hM2 : 2 ≤ M := by omega
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM2 c.dir (add_eq_left.1 h)
  set v : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ :=
    fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1 with hv
  have hv0 : v c.site = 1 := by simp [hv, Ne.symm hz]
  have hv1 : v (c.site + Pi.single c.dir 1) = (V c)⁻¹ := by simp [hv]
  obtain ⟨hs, ht⟩ := mem_doubleBlockLinks.1 hl
  rw [gaugeTransform_apply, Pi.one_apply, mul_one, Function.comp_apply, Function.comp_apply]
  change faceExtension L M V l = v (torusBlockIndex L M l.site) *
    (v (torusBlockIndex L M (l.site + Pi.single l.dir 1)))⁻¹
  rw [faceExtension_apply hM2]
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  by_cases htop : (l.site l.dir).val % L = L - 1
  · rw [ite_eq_left htop] at hstep
    rw [ite_eq_left htop, hstep]
    rw [hstep] at ht
    rcases hs with hs | hs <;> rw [hs] at ht ⊢
    · rcases ht with ht | ht
      · exact absurd (add_eq_left.1 ht) (pi_single_ne_zero hM2 _)
      · have hκ : l.dir = c.dir := by
          by_contra hκ
          have h1 := congrFun (add_left_cancel ht) l.dir
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hκ] at h1
          exact zmod_one_ne_zero hM2 h1
        rw [hκ, hv0, hv1, inv_inv, one_mul]
    · exfalso
      rcases ht with ht | ht
      · rw [add_assoc] at ht
        have h0 := congrFun (add_eq_left.1 ht) c.dir
        by_cases hκ : l.dir = c.dir
        · -- the far face: `2 = 0` in `ZMod M`, impossible for `M ≥ 3`
          rw [hκ] at h0
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h0
          have h2 : ((2 : ℕ) : ZMod M) = 0 := by
            rw [← h0]
            push_cast
            ring
          rw [ZMod.natCast_eq_zero_iff] at h2
          have := Nat.le_of_dvd (by norm_num) h2
          omega
        · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hκ),
            add_zero, Pi.zero_apply] at h0
          exact zmod_one_ne_zero hM2 h0
      · exact pi_single_ne_zero hM2 _ (add_eq_left.1 ht)
  · rw [ite_eq_right htop] at hstep
    rw [ite_eq_right htop, hstep, add_zero, mul_inv_cancel]

namespace IsBlockAverage

variable {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
  LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}

/-! ### Locality -/

/-- **Two-block locality in the form of the carrier's hypotheses**: a member reads on `c` only
the links with both end points in the blocks of `c₋` and `c₊` (`congr`). -/
theorem apply_congr_of_twoBlock (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} [NeZero M]
    {c : LatticeLink (ι → ZMod M) ι}
    {U U' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    𝓐 M U c = 𝓐 M U' c :=
  h𝓐.congr M U U' c fun l hl ↦ h l (mem_doubleBlockLinks.1 hl).1 (mem_doubleBlockLinks.1 hl).2

/-- **The read cone of a member along the tower** (RS11 Corollary 3.2 for the class): the
`k`-fold average on `b` reads only the links of level `m + k` whose end points lie in the blocks
of the end points of `b` (`levelAverage_apply_congr_of_twoBlock`, its hypothesis from `congr`). -/
theorem levelAverage_apply_congr (h𝓐 : IsBlockAverage L M₀ 𝓐) {N : ℕ} [NeZero N] (m k : ℕ)
    {U U' : LevelField ι n L N (m + k)} {b : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      (towerIndex L N (m + k) m l.site = b.site ∨
        towerIndex L N (m + k) m l.site = b.site + Pi.single b.dir 1) →
      (towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      U l = U' l) :
    levelAverage L N m k U b (fun j ↦ 𝓐 (towerSize L N j)) =
      levelAverage L N m k U' b (fun j ↦ 𝓐 (towerSize L N j)) :=
  levelAverage_apply_congr_of_twoBlock (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j _ _ _ hV ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L N j) hV) m k h

/-- **DATA-X for every member** (CMP 109 (iv) for the class): on a domain sequence with separation
`ϱ ≥ L`, two finest fields equal on the links meeting `Ω₀` have the same mixed data by the member
(`mixedData_congr_of_meets_of_twoBlock`, its hypothesis from `congr`). -/
theorem mixedData_congr_of_meets (h𝓐 : IsBlockAverage L M₀ 𝓐) {N K M : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U l = U' l) :
    (fun i b ↦ mixedData Ω U i b fun j ↦ 𝓐 (towerSize L N j)) =
      fun i b ↦ mixedData Ω U' i b fun j ↦ 𝓐 (towerSize L N j) :=
  mixedData_congr_of_meets_of_twoBlock hΩ hϱ (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j _ _ _ hV ↦ h𝓐.apply_congr_of_twoBlock (M := towerSize L N j) hV) h

/-! ### Covariance -/

/-- **Covariance of the averages of a member along the tower** (CMP 98 (11) iterated;
`finestAverage_gaugeTransform_of_covariant`, its hypothesis from `gaugeTransform`). -/
theorem finestAverage_gaugeTransform (h𝓐 : IsBlockAverage L M₀ 𝓐) {N K : ℕ} [NeZero N] {i : ℕ}
    (hi : i ≤ K) (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N i
        (LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b
        (fun j ↦ 𝓐 (towerSize L N j))) =
      LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ towerLift L N K i) (fun b ↦ finestAverage L N i U b fun j ↦ 𝓐 (towerSize L N j)) :=
  finestAverage_gaugeTransform_of_covariant (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j u U ↦ h𝓐.gaugeTransform (towerSize L N j) u U) hi u U

/-- **A gauge transformation trivial at the lifted end points of the retained bonds keeps the
mixed data of a member** (CMP 102b (7); `mixedData_gaugeTransform_eq_of_covariant`, its
hypothesis from `gaugeTransform`). -/
theorem mixedData_gaugeTransform_eq (h𝓐 : IsBlockAverage L M₀ 𝓐) {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n L N K)
    (hu : ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      b ∈ retainedBonds L N K Ω i →
        u (towerLift L N K i b.site) = 1 ∧
          u (towerLift L N K i (b.target (Pi.single · 1))) = 1) :
    (fun i b ↦ mixedData Ω
        (LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i b
        fun j ↦ 𝓐 (towerSize L N j)) =
      fun i b ↦ mixedData Ω U i b fun j ↦ 𝓐 (towerSize L N j) :=
  mixedData_gaugeTransform_eq_of_covariant (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j u U ↦ h𝓐.gaugeTransform (towerSize L N j) u U) u U hu

/-! ### Exactness on face-constant fields -/

/-- **A member averages the face-constant extension back to the coarse field** (CMP 102b (11),
`V̄₀ = V`), on tori of at least three blocks per direction: by `congr` the average on `c` sees the
block-constant gauge transform of `1`
(`faceExtension_eq_gaugeTransform_of_mem_doubleBlockLinks`), which `gaugeTransform` and `map_one`
average to `V(c)`. -/
theorem apply_faceExtension (h𝓐 : IsBlockAverage L M₀ 𝓐) {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    𝓐 M (faceExtension L M V) = V := by
  funext c
  have hM2 : 2 ≤ M := by omega
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM2 c.dir (add_eq_left.1 h)
  rw [h𝓐.congr M _ _ c fun l hl ↦ faceExtension_eq_gaugeTransform_of_mem_doubleBlockLinks hM V hl,
    h𝓐.gaugeTransform, h𝓐.map_one, LatticeGauge.gaugeTransform_apply]
  simp only [Function.comp_apply, LatticeLink.target, torusBlockIndex_torusBlockCenter,
    Pi.one_apply, mul_one, Ne.symm hz, ↓reduceIte, inv_inv, one_mul]

/-- **CMP 119 (1.3) for every member**: `𝓐^{K-i} Q^{s*}_{K←m} U = Q^{s*}_{i←m} U` for
`m ≤ i ≤ K`, on coarse tori of at least three blocks per direction
(`finestAverage_gaugeBlockLift_of_faceExtension`, its hypothesis from `apply_faceExtension`). -/
theorem finestAverage_gaugeBlockLift (h𝓐 : IsBlockAverage L M₀ 𝓐) {N K : ℕ} [NeZero N]
    (hN : 3 ≤ N) {m i : ℕ} (hmi : m ≤ i) (hiK : i ≤ K) (U : LevelField ι n L N m) :
    (fun b ↦ finestAverage L N i (gaugeBlockLift L N K m U) b fun j ↦ 𝓐 (towerSize L N j)) =
      gaugeBlockLift L N i m U :=
  finestAverage_gaugeBlockLift_of_faceExtension (A := fun j ↦ 𝓐 (towerSize L N j))
    (fun j V ↦ h𝓐.apply_faceExtension (hN.trans (le_towerSize j)) V) hmi hiK U

end IsBlockAverage

end LatticeGauge
