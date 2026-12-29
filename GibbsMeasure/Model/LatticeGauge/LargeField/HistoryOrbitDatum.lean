/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryDomainCheck
public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryCoveredCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCoreTrivial
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDistCube

/-!
# The tested-orbit datum identity and (II-5-41)

`YM3/YM3_main.tex` (upstream `5d883a6`), proof of (II-5-41), L34036–34067: "For `j ≥ 1`, all
corners of such a plaquette lie in `□^∼`, and its bonds are top datum bonds of the tower of
`□^{∼4}`. Thus its block holonomy is that of `𝓜^j U` for an element `U` of the tested orbit. All
bare blocks over its four corners lie in `□^∼`." Then the local iteration
(`norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered`) with `α < ε_j` above
`L^{2j} 𝗆_{j,□}(V_j)`.

* `mem_ruleTower_two_of_forall_torusSupDist_le`: a site whose sup-distance ball of radius
  `∑_{s<t} 2 M₁ L^{i+s+1}` lies in `Ω₀` lies in the depth-`t` member of the `𝔯₂`-tower of `Ω₀`
  (the cube of side `M₁ L^{i+s+1}` of a site of the ball of radius `ρ_{s+1}` keeps the ball of
  radius `ρ_s` of each of its sites, at distance `≥ M₁ L^{i+s+1} + 1` from the complement);
* `lieMeanExtendedBlockAverageMap_faceExtension`: **[CA]'s Lie mean `𝓜` averages the face
  extension back to the coarse field** (the analogue for `𝓜` of CMP 102b (11)), on coarse tori of
  side `≥ 3`, at every threshold of the Lie-mean predicate (gauge covariance, `𝓜 1 = 1`,
  locality);
  `finestAverage_gaugeBlockLift_of_faceExtension` (any one-step maps with this property) and
  `ConstructionData.finestAverage_gaugeBlockLift_stepMean`: `𝓜^{K-m} Q^{s*} V = V`;
* `ConstructionData.mem_reducedRows_cubeTower`: a level-`(K - j)` bond whose two end points have
  their block centres in the depth-`j` member of the tower is a reduced row of the tower ("top
  datum bonds", `j` = the depth);
* `ConstructionData.finestAverage_cubeOrbitRep_eq`: **the tested-orbit datum identity**: on these
  rows the level-`(K - j)` average of the tested orbit `cubeOrbitRep` is `V_j`;
* `ConstructionData.forall_corners_mem_cubeTower_and_covered`: the geometry of L34036–34041 for a
  plaquette with a corner in a density cube `□` of level `j`;
* `ConstructionData.norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`: **(II-5-41) at
  `1 ≤ j ≤ K`** at `SU(2)`, three directions, the admitted constants and the standing assumption;
  `forall_hasUniqueGroupMean_of_domainCheck_fin_two` (the domain check at the source's hypothesis
  alone) and `sum_historyComplexMeasure_eq_fin_two` ((II-5-73) at `SU(2)`, `d = 3`, at the
  printed hypothesis `ε_j ≤ c₂^SO`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

namespace LatticeGauge.LargeField

/-! ### The `𝔯₂`-tower contains the balls of its region -/

section Tower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} [NeZero T]

/-- **The `𝔯₂`-tower contains the balls of its region**: a site whose sup-distance ball of radius
`ρ_t = ∑_{s<t} 2 M₁ L^{i+s+1}` lies in `Ω₀` lies in `Ω_t` (when the cubes of the levels
`i + 1, …, i + t` exist): the `M₁ L^{i+s+1}`-cube of such a site lies in `Ω_s` and is at distance
`≥ M₁ L^{i+s+1} + 1` from its complement. -/
theorem mem_ruleTower_two_of_forall_torusSupDist_le {L 𝔐 R₁ M₁ i : ℕ} (hM₁ : 0 < M₁)
    (hL : 0 < L) {Ω₀ : Finset (ι → ZMod T)} (t : ℕ)
    (hdvd : ∀ s < t, M₁ * L ^ (i + s + 1) ∣ T) {x : ι → ZMod T}
    (hx : ∀ z, ZMod.torusSupDist x z ≤ ∑ s ∈ range t, 2 * (M₁ * L ^ (i + s + 1)) → z ∈ Ω₀) :
    x ∈ ruleTower .two L 𝔐 R₁ M₁ i Ω₀ t := by
  induction t generalizing x with
  | zero => exact hx x (by simp)
  | succ t ih =>
    have hs : 0 < M₁ * L ^ (i + t + 1) := Nat.mul_pos hM₁ (pow_pos hL _)
    have ih' : ∀ {w : ι → ZMod T}, (∀ z, ZMod.torusSupDist w z ≤
        ∑ s ∈ range t, 2 * (M₁ * L ^ (i + s + 1)) → z ∈ Ω₀) →
        w ∈ ruleTower .two L 𝔐 R₁ M₁ i Ω₀ t :=
      fun {w} hw ↦ ih (x := w) (fun s hs' ↦ hdvd s (by omega)) hw
    have hρ : ∑ s ∈ range (t + 1), 2 * (M₁ * L ^ (i + s + 1)) =
        ∑ s ∈ range t, 2 * (M₁ * L ^ (i + s + 1)) + 2 * (M₁ * L ^ (i + t + 1)) :=
      Finset.sum_range_succ _ _
    rw [hρ] at hx
    refine mem_ruleTower_succ.2 ⟨hdvd t (by omega), fun y hy ↦ ?_⟩
    have hxy : ZMod.torusSupDist x y ≤ M₁ * L ^ (i + t + 1) - 1 :=
      ZMod.torusSupDist_le_sub_one_of_div_eq hs hy
    refine ⟨ih' fun z hz ↦ hx z ?_, fun z hz ↦ ?_⟩
    · have := ZMod.torusSupDist_triangle x y z
      omega
    · change M₁ * L ^ (i + t + 1) + 1 ≤ ZMod.torusSupDist y z
      by_contra hlt
      refine hz (ih' fun w hw ↦ hx w ?_)
      have h1 := ZMod.torusSupDist_triangle x y w
      have h2 := ZMod.torusSupDist_triangle y z w
      omega

/-- **The members of a rule tower lie in its region** (the tower decreases). -/
theorem ruleTower_subset (r : TowerRule) (L 𝔐 R₁ M₁ i : ℕ) (Ω₀ : Finset (ι → ZMod T)) :
    ∀ t, ruleTower r L 𝔐 R₁ M₁ i Ω₀ t ⊆ Ω₀
  | 0 => subset_rfl
  | t + 1 =>
    (ruleTower_succ_subset r L 𝔐 R₁ M₁ i Ω₀ t).trans (ruleTower_subset r L 𝔐 R₁ M₁ i Ω₀ t)

end Tower

/-! ### The block lift is a right inverse of the Lie-mean averages -/

section FaceExtension

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **[CA]'s Lie mean `𝓜` averages the face extension back to the coarse field** (the analogue
for `𝓜` of CMP 102b (11), `torusSpecialUnitaryBlockAverageMap_faceExtension`), on coarse tori of
side `M ≥ 3`, at every threshold of the Lie-mean predicate: on the links read by `𝓜` on `c`
(both end points in the two blocks of `c`, `lieMeanExtendedBlockAverageMap_apply_congr`) the
extension is the gauge transform of `1` by the block-constant gauge equal to `1` on the block of
`c₋` and to `V(c)⁻¹` on the block of `c₊`; `𝓜` is gauge covariant
(`lieMeanExtendedBlockAverageMap_gaugeTransform`) and fixes `1`. -/
theorem lieMeanExtendedBlockAverageMap_faceExtension {L : ℕ} [NeZero L] {ω : ℝ}
    (hT : IsLieMeanThreshold ι n L ω) {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    lieMeanExtendedBlockAverageMap ω L M (faceExtension L M V) = V := by
  funext c
  have hM2 : 2 ≤ M := by omega
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM2 c.dir (add_eq_left.1 h)
  set v : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ :=
    fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1 with hv
  have hv0 : v c.site = 1 := by simp [hv, Ne.symm hz]
  have hv1 : v (c.site + Pi.single c.dir 1) = (V c)⁻¹ := by simp [hv]
  have hFG : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      (torusBlockIndex L M l.site = c.site ∨
        torusBlockIndex L M l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L M (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      faceExtension L M V l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (v ∘ torusBlockIndex L M) 1 l := by
    intro l hs ht
    rw [gaugeTransform_apply, Pi.one_apply, mul_one, Function.comp_apply, Function.comp_apply]
    change faceExtension L M V l = v (torusBlockIndex L M l.site) *
      (v (torusBlockIndex L M (l.site + Pi.single l.dir 1)))⁻¹
    unfold faceExtension
    by_cases hsame : torusBlockIndex L M (l.site + Pi.single l.dir 1) = torusBlockIndex L M l.site
    · rw [ite_eq_left hsame, hsame, mul_inv_cancel]
    rw [ite_eq_right hsame]
    have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
    have hnext : torusBlockIndex L M (l.site + Pi.single l.dir 1) =
        torusBlockIndex L M l.site + Pi.single l.dir 1 := by
      by_cases htop : (l.site l.dir).val % L = L - 1
      · rw [hstep, ite_eq_left htop]
      · rw [hstep, ite_eq_right htop, add_zero] at hsame ⊢
        exact absurd rfl hsame
    rw [hnext] at ht ⊢
    rcases hs with hs | hs <;> rw [hs] at ht ⊢
    · rcases ht with ht | ht
      · exact absurd (add_eq_left.1 ht) (pi_single_ne_zero hM2 _)
      · have hκ : l.dir = c.dir := by
          by_contra hκ
          have h1 := congrFun (add_left_cancel ht) l.dir
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hκ] at h1
          exact zmod_one_ne_zero hM2 h1
        rw [ht, hv0, hv1, inv_inv, one_mul, hκ]
    · exfalso
      rcases ht with ht | ht
      · rw [add_assoc] at ht
        have h0 := congrFun (add_eq_left.1 ht) c.dir
        by_cases hκ : l.dir = c.dir
        · rw [hκ] at h0
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h0
          have h2 : ((2 : ℕ) : ZMod M) = 0 := by
            rw [Nat.cast_ofNat, ← one_add_one_eq_two]
            exact h0
          rw [ZMod.natCast_eq_zero_iff] at h2
          exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
        · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hκ),
            add_zero, Pi.zero_apply] at h0
          exact zmod_one_ne_zero hM2 h0
      · exact pi_single_ne_zero hM2 _ (add_eq_left.1 ht)
  rw [lieMeanExtendedBlockAverageMap_apply_congr hFG,
    lieMeanExtendedBlockAverageMap_gaugeTransform hT, lieMeanExtendedBlockAverageMap_one,
    gaugeTransform_apply]
  simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter, Pi.one_apply, mul_one]
  change v c.site * (v (c.site + Pi.single c.dir 1))⁻¹ = V c
  rw [hv0, hv1, inv_inv, one_mul]

end FaceExtension

section BlockLift

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **`Q^{s*}` is a right inverse of the averages by any one-step maps that average the face
extension back** (CMP 119 (1.3); `finestAverage_gaugeBlockLift` at the double-contour
average): `𝓜^{K-i} Q^{s*}_{K←m} U = Q^{s*}_{i←m} U` for `m ≤ i ≤ K`. -/
theorem finestAverage_gaugeBlockLift_of_faceExtension
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ j (V : LevelField ι n L N j), A j (faceExtension L (towerSize L N j) V) = V)
    {m i : ℕ} (hmi : m ≤ i) (hiK : i ≤ K) (U : LevelField ι n L N m) :
    (fun b ↦ finestAverage L N i (gaugeBlockLift L N K m U) b A) = gaugeBlockLift L N i m U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiK
  induction d generalizing i with
  | zero => exact funext fun b ↦ finestAverage_self_apply_of_map _ b A
  | succ d ih =>
    rw [finestAverage_succ (by omega) _ A, show i + (d + 1) = i + 1 + d by omega,
      ih (by omega) (by omega), gaugeBlockLift_succ hmi, hA]

/-- **The Lie-mean tower averages the block lift back** (the analogue for `𝓜` of CMP 119 (1.3),
`finestAverage_gaugeBlockLift_self`):
`𝓜^{K-m} Q^{s*} U = U` along the carrier's one-step maps `stepMean`, at a threshold of the
Lie-mean predicate (`isLieMeanThreshold_meanThreshold_fin_two` at two colours and `d ≤ 3`), on
coarse tori of side `N ≥ 3`. -/
theorem ConstructionData.finestAverage_gaugeBlockLift_stepMean (D : ConstructionData ι n)
    [NeZero D.L] (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (hN : 3 ≤ N) {m : ℕ}
    (hmK : m ≤ K) (U : LevelField ι n D.L N m) :
    (fun b ↦ finestAverage D.L N m (gaugeBlockLift D.L N K m U) b (stepMean D N)) = U := by
  have hle (j : ℕ) : N ≤ towerSize D.L N j := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos D.L) j)
  have hA : ∀ j (V : LevelField ι n D.L N j),
      stepMean D N j (faceExtension D.L (towerSize D.L N j) V) = V :=
    fun j V ↦ lieMeanExtendedBlockAverageMap_faceExtension hT (hN.trans (hle j)) V
  rw [finestAverage_gaugeBlockLift_of_faceExtension hA le_rfl hmK,
    gaugeBlockLift_self (by have := hle m; omega)]

end BlockLift

/-! ### The reduced rows of the cube towers -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

omit [Fintype n] [DecidableEq n] in
/-- The members of the tower of depth `j` beyond `j` are empty. -/
theorem cubeTower_of_lt {j k : ℕ} (hjk : j < k) (R : Finset (BareSite ι D.L N K)) :
    D.cubeTower N K j R k = ∅ := by
  simp only [cubeTower, truncatedDomains]
  exact ite_eq_right (by omega)

omit [Fintype n] [DecidableEq n] in
/-- The members of the tower of depth `j` up to `j` are those of the `𝔯₂`-tower. -/
theorem cubeTower_of_le {j k : ℕ} (hkj : k ≤ j) (R : Finset (BareSite ι D.L N K)) :
    D.cubeTower N K j R k = ruleTower .two D.L D.𝔐 (D.L ^ D.r₁') (D.L ^ D.m₁') 0 R k := by
  simp only [cubeTower, truncatedDomains]
  exact ite_eq_left hkj

omit [Fintype n] [DecidableEq n] in
/-- **Every site has layer at most `j`** in the tower of depth `j`. -/
theorem layer_cubeTower_le (j : ℕ) (R : Finset (BareSite ι D.L N K)) (x : BareSite ι D.L N K) :
    Multiscale.layer K (D.cubeTower N K j R) x ≤ j := by
  by_contra h
  have hx : x ∈ D.cubeTower N K j R (Multiscale.layer K (D.cubeTower N K j R) x) :=
    Nat.findGreatest_of_ne_zero (m := Multiscale.layer K (D.cubeTower N K j R) x) rfl (by omega)
  rw [D.cubeTower_of_lt N K (by omega)] at hx
  exact Finset.notMem_empty x hx

omit [Fintype n] [DecidableEq n] in
/-- **A site of the depth-`j` member has layer `j`** in the tower of depth `j ≤ K`. -/
theorem layer_cubeTower_eq {j : ℕ} (hjK : j ≤ K) (R : Finset (BareSite ι D.L N K))
    {x : BareSite ι D.L N K} (hx : x ∈ D.cubeTower N K j R j) :
    Multiscale.layer K (D.cubeTower N K j R) x = j :=
  le_antisymm (D.layer_cubeTower_le N K j R x)
    (Nat.le_findGreatest (P := fun i ↦ x ∈ D.cubeTower N K j R i) hjK hx)

omit [Fintype n] [DecidableEq n] in
/-- **The top datum bonds of a cube tower** (YM3_main.tex L34038–34039: "its bonds are top datum
bonds of the tower of `□^{∼4}`"): a level-`(K - j)` bond whose two end points have their block
centres in the depth-`j` member of the tower of depth `j ≤ K` of a region is a reduced row of the
tower (`Γ_j^♭`: retained, with layer `j`, both end points over the region). -/
theorem mem_reducedRows_cubeTower {j : ℕ} (hjK : j ≤ K) (R : Finset (BareSite ι D.L N K))
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - j))) ι}
    (hs : levelEmbedN D.L N K (K - j) b.site ∈ D.cubeTower N K j R j)
    (ht : levelEmbedN D.L N K (K - j) (b.site + Pi.single b.dir 1) ∈ D.cubeTower N K j R j) :
    b ∈ reducedRows D.L N K (D.cubeTower N K j R) ⟨K - j, by omega⟩ := by
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have h0 (y : ι → ZMod (towerSize D.L N (K - j)))
      (hy : levelEmbedN D.L N K (K - j) y ∈ D.cubeTower N K j R j) :
      levelEmbedN D.L N K (K - j) y ∈ D.cubeTower N K j R 0 := by
    rw [D.cubeTower_of_le N K (Nat.zero_le j)]
    rw [D.cubeTower_of_le N K le_rfl] at hy
    exact ruleTower_subset _ _ _ _ _ _ _ j hy
  have himg (y : ι → ZMod (towerSize D.L N (K - j)))
      (hy : levelEmbedN D.L N K (K - j) y ∈ D.cubeTower N K j R j) :
      y ∈ (D.cubeTower N K j R 0).image (towerIndex D.L N K (K - j)) :=
    Finset.mem_image.2 ⟨_, h0 y hy, towerIndex_levelEmbedN (Nat.sub_le K j) y⟩
  have hinner (y : ι → ZMod (towerSize D.L N (K - j))) :
      y ∉ levelInnerSites D.L N K (D.cubeTower N K j R) (K - j) := by
    intro hy
    obtain ⟨z, hz, -⟩ := Finset.mem_image.1 hy
    have h1 := (Finset.mem_filter.1 hz).2
    have h2 := D.layer_cubeTower_le N K j R z
    omega
  refine mem_reducedRows.2 ⟨mem_retainedBonds.2 ⟨Or.inl ?_, hinner _, hinner _⟩, himg _ hs,
    himg _ ht⟩
  exact Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨h0 _ hs,
    (D.layer_cubeTower_eq N K hjK R hs).trans hKj.symm⟩,
    towerIndex_levelEmbedN (Nat.sub_le K j) _⟩

/-- **The tested-orbit datum identity** (YM3_main.tex L34039–34040: "Thus its block holonomy is
that of `𝓜^j U` for an element `U` of the tested orbit"): if the reduced minimal orbit of the
tower of depth `j ≤ K` of a region over the datum of a level-`j` field `V` exists
(`cubeOrbitDefined`), then on every reduced row of level `K - j` (a top datum bond) the
level-`(K - j)` average `𝓜^j` of its element `cubeOrbitRep` is `V`: the orbit is critical over the
datum `M_𝐁(Q^{s*} V)` (`reducedCriticalSet`), and `𝓜^j Q^{s*} V = V`
(`finestAverage_gaugeBlockLift_stepMean`), on coarse tori of side `N ≥ 3`. -/
theorem finestAverage_cubeOrbitRep_eq (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    (hN : 3 ≤ N) {j : ℕ} (hjK : j ≤ K) {R : Finset (BareSite ι D.L N K)}
    {V : LevelField ι n D.L N (K - j)} (hV : D.cubeOrbitDefined N K j R V)
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - j))) ι}
    (hb : b ∈ reducedRows D.L N K (D.cubeTower N K j R) ⟨K - j, by omega⟩) :
    finestAverage D.L N (K - j) (D.cubeOrbitRep N K j R V) b (stepMean D N) = V b := by
  have hc := (orbitRep_mem_criticalClass hV).2.1
  have h1 := congrFun (congrFun hc.2.1 ⟨K - j, by omega⟩) ⟨b, hb⟩
  exact h1.trans (congrFun (D.finestAverage_gaugeBlockLift_stepMean hT hN (Nat.sub_le K j) V) b)

/-! ### The geometry of a plaquette with a corner in a density cube -/

omit [Fintype n] [DecidableEq n] in
/-- **The block centres of the corners of a plaquette of level `m`** are within `4 L^{K-m}` of the
block centre of its site. -/
theorem torusSupDist_levelEmbedN_le_of_mem_corners {m : ℕ} (hm : m ≤ K)
    {p : LatticePlaquette (ι → ZMod (towerSize D.L N m)) ι} {y : ι → ZMod (towerSize D.L N m)}
    (hy : y ∈ p.corners (Pi.single · 1)) :
    ZMod.torusSupDist (levelEmbedN D.L N K m y) (levelEmbedN D.L N K m p.site) ≤
      4 * D.L ^ (K - m) := by
  have h1 (w : ι → ZMod (towerSize D.L N m)) (μ : ι) :=
    D.torusSupDist_levelEmbedN_add_single_le N K hm w μ
  rw [corners_eq] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · simp
  · rw [ZMod.torusSupDist_comm]
    have := h1 p.site p.dir1
    omega
  · rw [ZMod.torusSupDist_comm]
    have := h1 p.site p.dir2
    omega
  · have h2 := ZMod.torusSupDist_triangle
      (levelEmbedN D.L N K m (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1))
      (levelEmbedN D.L N K m (p.site + Pi.single p.dir1 1)) (levelEmbedN D.L N K m p.site)
    have h3 := h1 (p.site + Pi.single p.dir1 1) p.dir2
    have h4 := h1 p.site p.dir1
    rw [ZMod.torusSupDist_comm] at h3 h4
    omega

omit [Fintype n] [DecidableEq n] in
/-- **The bare sites near a plaquette with a corner in a density cube lie in `□^∼`** (YM3_main.tex
L34037–34038: "all corners of such a plaquette lie in `□^∼`"): if a level-`(K - j)` plaquette has
a corner whose block centre lies in the density cube `□` of level `j`, every bare site within `ρ`
of the block centre of one of its corners lies in `□^∼` when `ρ + 8 L^j` is at most the layer
side `M₂ Ř_j L^j` (which divides the torus). -/
theorem mem_densityNbhd_of_torusSupDist_levelEmbedN_le (x : ℕ → ℝ) {j : ℕ} (hjK : j ≤ K)
    (q : D.HistoryCube x N K j)
    (hside : D.M₂ * D.cellLength x j * D.L ^ j ∣ towerSize D.L N K)
    {p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι}
    (hp : ∃ c ∈ p.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q}))
    {ρ : ℕ} (hρ : ρ + 8 * D.L ^ j ≤ D.M₂ * D.cellLength x j * D.L ^ j)
    {y : ι → ZMod (towerSize D.L N (K - j))} (hy : y ∈ p.corners (Pi.single · 1))
    {z : BareSite ι D.L N K} (hz : ZMod.torusSupDist z (levelEmbedN D.L N K (K - j) y) ≤ ρ) :
    z ∈ D.densityNbhd x (towerSize D.L N K) j 1 q := by
  obtain ⟨c, hc, hcq⟩ := hp
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have h1 := D.torusSupDist_levelEmbedN_le_of_mem_corners N K (Nat.sub_le K j) hy
  have h2 := D.torusSupDist_levelEmbedN_le_of_mem_corners N K (Nat.sub_le K j) hc
  rw [hKj] at h1 h2
  rw [ZMod.torusSupDist_comm] at h2
  have h3 := ZMod.torusSupDist_triangle z (levelEmbedN D.L N K (K - j) y)
    (levelEmbedN D.L N K (K - j) p.site)
  have h4 := ZMod.torusSupDist_triangle z (levelEmbedN D.L N K (K - j) p.site)
    (levelEmbedN D.L N K (K - j) c)
  have hzc : ZMod.torusSupDist z (levelEmbedN D.L N K (K - j) c) ≤
      D.M₂ * D.cellLength x j * D.L ^ j := by
    omega
  exact D.mem_densityNbhd_of_torusSupDist_le N K x (a := 0) q hside hzc
    (D.preimage_densityCube_subset_densityNbhd x _ j 0 q hcq)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] in
/-- **The radius of the tower of depth `j` fits in a layer** under the admission: the ball radius
`∑_{s<j} 2 M₁ L^{s+1}` of `mem_ruleTower_two_of_forall_torusSupDist_le` plus `8 L^j` is at most
the layer side `M₂ Ř_j L^j = L² M₁ Ř_j L^j` (`∑_{s<j} L^s < L^j`, `L ≥ 13`). -/
theorem towerRadius_add_le_layerSide (hD : D.HistoryAdmission) (x : ℕ → ℝ) (j : ℕ) :
    ∑ s ∈ range j, 2 * (D.L ^ D.m₁' * D.L ^ (0 + s + 1)) + 8 * D.L ^ j ≤
      D.M₂ * D.cellLength x j * D.L ^ j := by
  have hL : 13 ≤ D.L := hD.thirteen_le_L
  have hgeom : ∑ s ∈ range j, D.L ^ s < D.L ^ j :=
    Nat.geomSum_lt (by omega) fun k hk ↦ Finset.mem_range.1 hk
  have hsum : ∑ s ∈ range j, 2 * (D.L ^ D.m₁' * D.L ^ (0 + s + 1)) =
      2 * D.L ^ D.m₁' * D.L * ∑ s ∈ range j, D.L ^ s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [zero_add, pow_succ]
    ring
  have hR : 1 ≤ D.cellLength x j := by
    rw [cellLength_eq_pow]
    exact Nat.one_le_pow _ _ (by omega)
  have hM : 1 ≤ D.L ^ D.m₁' := Nat.one_le_pow _ _ (by omega)
  rw [hsum, M₂_eq]
  generalize D.L ^ D.m₁' = M at hM ⊢
  generalize D.cellLength x j = R at hR ⊢
  generalize D.L ^ j = J at hgeom ⊢
  generalize ∑ s ∈ range j, D.L ^ s = S at hgeom ⊢
  have hJ : 2 * M * D.L * S + 8 * J ≤ (2 * M * D.L + 8) * J := by
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hgeom.le) _
  have hc : 2 * M * D.L + 8 ≤ D.L ^ 2 * M := by
    have h1 : 13 * M ≤ D.L * M := Nat.mul_le_mul_right M hL
    have h2 : 13 * (D.L * M) ≤ D.L * (D.L * M) := Nat.mul_le_mul_right _ hL
    have e1 : D.L ^ 2 * M = D.L * (D.L * M) := by ring
    have e2 : 2 * M * D.L = 2 * (D.L * M) := by ring
    rw [e1, e2]
    omega
  calc 2 * M * D.L * S + 8 * J ≤ (2 * M * D.L + 8) * J := hJ
    _ ≤ D.L ^ 2 * M * J := Nat.mul_le_mul_right J hc
    _ ≤ D.L ^ 2 * M * R * J := by
      have : D.L ^ 2 * M ≤ D.L ^ 2 * M * R := Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right J this

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The layer side divides the torus** at the admitted constants and the standing assumption
(`L M₂ ∣ M`, `coarseSide_dvd_towerSize`). -/
theorem layerSide_dvd_towerSize (hD : D.HistoryAdmission) (x : ℕ → ℝ) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {j : ℕ} (hjK : j ≤ K) : D.M₂ * D.cellLength x j * D.L ^ j ∣ towerSize D.L N K := by
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  have hM₂ : D.M₂ ∣ D.M := Nat.dvd_trans (Nat.dvd_mul_left _ _) hD.dvd_M
  exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hM₂ _) _).trans
    (D.coarseSide_dvd_towerSize x N K hL hN hjK (hst j hjK))

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The coarse torus has side at least `3`** under the admission and the standing assumption
(`L^m ≥ M Ř_K ≥ M ≥ L⁴`). -/
theorem three_le_of_historyStanding (hD : D.HistoryAdmission) (x : ℕ → ℝ) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i)) :
    3 ≤ N := by
  have hL : 13 ≤ D.L := hD.thirteen_le_L
  have h1 := hst K le_rfl
  rw [show m + K - K = m by omega] at h1
  have h3 : 1 ≤ D.cellLength x K := by
    rw [cellLength_eq_pow]
    exact Nat.one_le_pow _ _ (by omega)
  have h4 : 1 ≤ D.L ^ D.m₁' := Nat.one_le_pow _ _ (by omega)
  have h5 : 2 ≤ D.L ^ m := calc
    2 ≤ D.L := by omega
    _ ≤ D.L ^ 4 := Nat.le_self_pow (by norm_num) _
    _ ≤ D.L ^ 4 * D.L ^ D.m₁' := Nat.le_mul_of_pos_right _ h4
    _ ≤ D.M := hD.M₁_le_M
    _ ≤ D.M * D.cellLength x K := Nat.le_mul_of_pos_right _ h3
    _ ≤ D.L ^ m := h1
  omega

omit [Fintype n] [DecidableEq n] in
/-- **The geometry of (II-5-41)'s proof** (YM3_main.tex L34037–34041) for a level-`(K - j)`
plaquette `p`, `j ≤ K`, with a corner in the density cube `□` of level `j`, under the admission
and the standing assumption: the block centres of the corners of `p` lie in the depth-`j` member
of the tower of `□^{∼4}` (so its bonds are top datum bonds, `mem_reducedRows_cubeTower`), and the
bare blocks over its corners lie in `□^∼` (`p` is covered with respect to `𝖹 = □^∼`). -/
theorem forall_corners_mem_cubeTower_and_covered (hD : D.HistoryAdmission) (x : ℕ → ℝ) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {j : ℕ} (hjK : j ≤ K) (q : D.HistoryCube x N K j)
    {p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι}
    (hp : ∃ c ∈ p.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) :
    ∀ y ∈ p.corners (Pi.single · 1),
      levelEmbedN D.L N K (K - j) y ∈
          D.cubeTower N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) j ∧
        ∀ z : BareSite ι D.L N K, towerIndex D.L N K (K - j) z = y →
          z ∈ D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q) := by
  intro y hy
  have hside := D.layerSide_dvd_towerSize N K hD x hN hst hjK
  have hrad := D.towerRadius_add_le_layerSide hD x j
  have hL : 0 < D.L := NeZero.pos D.L
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [D.cubeTower_of_le N K le_rfl]
    refine mem_ruleTower_two_of_forall_torusSupDist_le (pow_pos hL _) hL j (fun s hs ↦ ?_)
      fun z hz ↦ ?_
    · refine Dvd.dvd.trans ?_ hside
      rw [layerSide_eq_pow, ← pow_add]
      exact pow_dvd_pow _ (by omega)
    · have h := D.mem_densityNbhd_of_torusSupDist_levelEmbedN_le N K x hjK q hside hp hrad hy
        (z := z) (by rwa [ZMod.torusSupDist_comm] at hz)
      simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact D.densityNbhd_mono x _ j (by norm_num : 1 ≤ 4) q h
  · have hy1 := D.mem_densityNbhd_of_torusSupDist_levelEmbedN_le N K x hjK q hside hp
      (ρ := 0) (by omega) hy (z := levelEmbedN D.L N K (K - j) y) (by simp)
    simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact D.mem_densityNbhd_of_towerIndex_eq N K x le_rfl hjK q hy1 hz

end ConstructionData

/-! ### (II-5-41) -/

/-- **(II-5-41) at `1 ≤ j ≤ K`** (YM3_main.tex L34030–34067: "if `χ_j(□) = 1` and
`ε_j ≤ c₂^SO`, then `|∂V_j(p) - 1| < 2ε_j` when `p` has a corner in `□`"), at `SU(2)`, three
directions, the admitted constants and the standing assumption `M Ř_i ≤ L^{m+K-i}` on the torus
`2 L^{m+K}` (eq:history-standing, L33561–33564), at the carrier's level-`j` density test
`densityPass` (eq:history-density-test) and `V_j = blockField j U`, in the operator norm. Proof
(L34036–34067): the passed test gives the reduced minimal orbit `U′ = cubeOrbitRep` of the tower
of `□^{∼4}` and `𝗆_{j,□}(V_j) < ε_j L^{-2j}`; the bonds of `p` are top datum bonds, so `∂V_j(p)`
is the block holonomy of `𝓜^j U′` (`finestAverage_cubeOrbitRep_eq`); `p` is covered with respect
to `𝖹 = □^∼`, whose bare plaquettes have curvature `≤ 𝗆_{j,□}(V_j) < α L^{-2j}` for
`α = (L^{2j} 𝗆_{j,□} + ε_j)/2 < ε_j ≤ c₂^SO`; the local iteration
(`norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered`) gives `< 2α < 2ε_j`. -/
theorem ConstructionData.norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul {ι : Type*}
    [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ)
    [NeZero D.L] [NeZero N] (hd : Fintype.card ι = 3) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {j : ℕ} (hj : 1 ≤ j) (hjK : j ≤ K) (q : D.HistoryCube x N K j)
    (U : LevelField ι (Fin 2) D.L N K) (hU : D.blockField N K j U ∈ D.densityPass N K x j q)
    (hε : smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι)
    (hp : ∃ c ∈ p.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) :
    ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
      2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ := by
  classical
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hN3 := D.three_le_of_historyStanding N K hD x hN hst
  have hT := isLieMeanThreshold_meanThreshold_fin_two (L := D.L) hd.le
  have hgeo := D.forall_corners_mem_cubeTower_and_covered N K hD x hN hst hjK q hp
  -- the passed test (eq:history-density-test)
  have hpass := hU
  rw [densityPass, ite_eq_right (by omega : ¬ j = 0)] at hpass
  obtain ⟨⟨O, -, hVO, hOdom, -⟩, hlt⟩ := hpass
  have hdef : D.cubeOrbitDefined N K j
      (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) (D.blockField N K j U) :=
    hOdom hVO
  -- the block holonomy is that of `𝓜^j U′` (L34039–34040)
  have hhol : plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p =
      plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage D.L N (K - j)
        (D.cubeOrbitRep N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q))
          (D.blockField N K j U)) b (stepMean D N)) p := by
    refine plaquetteHolonomy_congr_of_links fun l hl ↦ ?_
    obtain ⟨hs, ht⟩ := mem_corners_of_mem_links hl
    exact (D.finestAverage_cubeOrbitRep_eq N K hT hN3 hjK hdef
      (D.mem_reducedRows_cubeTower N K hjK _ (hgeo _ hs).1 (hgeo _ ht).1)).symm
  rw [hhol]
  -- the choice of `α` (L34066–34067)
  have hA : (0 : ℝ) < ((D.L : ℝ) ^ 2) ^ j := by positivity
  have hinv1 : (((D.L : ℝ) ^ j)⁻¹) ^ 2 = (((D.L : ℝ) ^ 2) ^ j)⁻¹ := by
    rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hinv2 : (((D.L : ℝ) ^ 2)⁻¹) ^ j = (((D.L : ℝ) ^ 2) ^ j)⁻¹ := inv_pow _ _
  rw [hinv1] at hlt
  have hμ0 : 0 ≤ D.cubeCurvature N K x j q (D.blockField N K j U) := NNReal.coe_nonneg _
  have hμA : D.cubeCurvature N K x j q (D.blockField N K j U) * ((D.L : ℝ) ^ 2) ^ j <
      smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ := by
    rwa [lt_mul_inv_iff₀ hA] at hlt
  have hε0 : 0 < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ :=
    lt_of_le_of_lt (mul_nonneg hμ0 hA.le) hμA
  set α : ℝ := (D.cubeCurvature N K x j q (D.blockField N K j U) * ((D.L : ℝ) ^ 2) ^ j +
    smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹) / 2 with hα_def
  have hα : 0 < α := by
    rw [hα_def]
    have := mul_nonneg hμ0 hA.le
    linarith
  have hαε : α < smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ := by
    rw [hα_def]
    linarith
  -- the bare plaquettes of `□^∼` (L33597–33600)
  have hU' : ∀ p₀ : LatticePlaquette (BareSite ι D.L N K) ι,
      p₀.corners (Pi.single · 1) ⊆
        ↑(D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q)) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (D.cubeOrbitRep N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q))
            (D.blockField N K j U)) p₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ α * ((D.L : ℝ) ^ 2)⁻¹ ^ j := by
    intro p₀ hp₀
    have hle : ‖((plaquetteHolonomy (Pi.single · 1)
          (D.cubeOrbitRep N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q))
            (D.blockField N K j U)) p₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        D.cubeCurvature N K x j q (D.blockField N K j U) := by
      unfold cubeCurvature maxCurvature
      have hmem : p₀ ∈ univ.filter fun p' : LatticePlaquette (BareSite ι D.L N K) ι ↦
          p'.corners (Pi.single · 1) ⊆
            ↑(D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hp₀⟩
      have h := Finset.le_sup (f := fun p' : LatticePlaquette (BareSite ι D.L N K) ι ↦
        ‖((plaquetteHolonomy (Pi.single · 1)
          (D.cubeOrbitRep N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q))
            (D.blockField N K j U)) p' : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖₊) hmem
      exact_mod_cast h
    refine hle.trans ?_
    rw [hinv2, le_mul_inv_iff₀ hA, hα_def]
    linarith
  have key := D.norm_plaquetteHolonomy_finestAverage_sub_one_lt_of_covered hd hL hN3 hjK _ hα
    (hαε.le.trans hε) hU' j le_rfl p fun y hy ↦ (hgeo y hy).2
  rw [hinv2, mul_assoc (2 * α), mul_inv_cancel₀ hA.ne', mul_one] at key
  linarith

/-- **(II-5-41)** (YM3_main.tex L34030–34067, every level `j ≤ K`): if `χ_j(□) = 1` and
`ε_j ≤ c₂^SO`, then `|∂V_j(p) - 1| < 2ε_j` when `p` has a corner in `□`, at `SU(2)`, three
directions, the admitted constants and the standing assumption. At `j = 0` the bound is the
stronger `ε_0` (`norm_plaquetteHolonomy_blockField_zero_sub_one_lt`, "a one-bond extension of `□`
lies in `□^∼`"); for `j ≥ 1` it is `norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`. -/
theorem ConstructionData.norm_plaquetteHolonomy_blockField_sub_one_lt {ι : Type*}
    [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ)
    [NeZero D.L] [NeZero N] (hd : Fintype.card ι = 3) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {j : ℕ} (hjK : j ≤ K) (q : D.HistoryCube x N K j)
    (U : LevelField ι (Fin 2) D.L N K) (hU : D.blockField N K j U ∈ D.densityPass N K x j q)
    (hε : smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (p : LatticePlaquette (ι → ZMod (towerSize D.L N (K - j))) ι)
    (hp : ∃ c ∈ p.corners (Pi.single · 1),
      c ∈ D.levelSitesOf N K j (D.densityCube x (towerSize D.L N K) j ⁻¹' {q})) :
    ‖((plaquetteHolonomy (Pi.single · 1) (D.blockField N K j U) p :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
      2 * smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hside := D.layerSide_dvd_towerSize N K hD x hN hst hjK
    have hlt := D.norm_plaquetteHolonomy_blockField_zero_sub_one_lt x N K hD hside q hU p hp
    have h0 := norm_nonneg (((plaquetteHolonomy (Pi.single · 1) (D.blockField N K 0 U) p :
      Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1)
    linarith
  · exact D.norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul x N K hd hD hN hst hj hjK q U
      hU hε p hp

/-- **The domain check of (II-5-73) at the source's hypothesis alone** (YM3_main.tex
L34082–34093), at `SU(2)`, three directions, the admitted constants and the standing assumption:
under `ε_j ≤ c₂^SO` for `0 ≤ j < k` (L33859), every mean of the gauge factor of every step
`t = j + 1 ≤ k` exists on the support of `𝟏_{h|_j} 𝟏_t^P`
(`forall_hasUniqueGroupMean_of_domainCheck` with (II-5-41) PROVED,
`norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul`). -/
theorem ConstructionData.forall_hasUniqueGroupMean_of_domainCheck_fin_two {ι : Type*}
    [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ)
    [NeZero D.L] [NeZero N] (hd : Fintype.card ι = 3) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {k : ℕ} (hk : k ≤ K)
    (hε : ∀ j < k, smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L) :
    ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y) :=
  D.forall_hasUniqueGroupMean_of_domainCheck x N K (by simp) hd.le hD hN hst hk hε
    fun _ hj1 hj q U hU hεj p hp ↦ D.norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul x N K
      hd hD hN hst hj1 (by omega) q U hU hεj p hp

open Classical in
/-- **(II-5-73) at `SU(2)`, `d = 3`, at the printed hypothesis** (YM3_main.tex (II-5-73),
L33857–33866: "If `ε_j ≤ c₂^SO` for `0 ≤ j < k` and `ς` is gauge invariant, then
`∑_{h∈ℋ_k} τ_h[ς] = (ℳ^k)_*(ς dU)`"), at the admitted constants and the standing assumption
eq:history-standing on the torus `2L^m`, depth `K` (L33561–33564), for histories that are finite
in number at every depth `≤ k` (`hfin`), `1 < x_i` for `i < k`, and a Borel bounded gauge-invariant
`ς`: the residual-gauge invariance (`historyEvent_residualGauge_iff_fin_two`), the domain check
(`forall_hasUniqueGroupMean_of_domainCheck_fin_two`) and (II-5-41) are PROVED; the only hypothesis
on the couplings is the source's `ε_j ≤ c₂^SO`. -/
theorem ConstructionData.sum_historyComplexMeasure_eq_fin_two {ι : Type*} [Fintype ι]
    [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L]
    [NeZero N] (hd : Fintype.card ι = 3) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) (hst : ∀ i ≤ K, D.M * D.cellLength x i ≤ D.L ^ (m + K - i))
    {k : ℕ} (hk : k ≤ K) (hx : ∀ i < k, 1 < x i)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hε : ∀ j < k, smallFieldThreshold D.A₀ D.p₀ (Real.sqrt (x j))⁻¹ ≤
      iteratedCurvatureRadius (Fintype.card ι) D.L)
    (ς : LevelField ι (Fin 2) D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (U : LevelField ι (Fin 2) D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((MeasureTheory.Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar (Fin 2)).withDensityᵥ ς).map (D.blockField N K k) :=
  D.sum_historyComplexMeasure_eq_of_curvatureBound_fin_two x N K hd.le hD hN hst hk hx hfin hε
    (fun _ hj1 hj q U hU hεj p hp ↦ D.norm_plaquetteHolonomy_blockField_sub_one_lt_two_mul x N K
      hd hD hN hst hj1 (by omega) q U hU hεj p hp) ς hςm hςb hςu

end LatticeGauge.LargeField
