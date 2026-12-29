/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.BlockSumStep

/-!
# The axial gauge on every level of the tower

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75 (CMP 99a), (1.15)–(1.19): the space `Ax_k(𝔅_k, U₀)` of the
configurations whose averages on every level are in the block axial gauge relative to `U₀`. CMP 102b
§F starts the one step of its Proposition 8 there (F.md:7: "Applying a gauge transformation to
`U_k` we get a configuration `U′_k` such, that `U′_k ∈ Ax_k(𝔖̃^{(k)}, 1)` …").

* `comp_towerIndex_comp_towerLift_eq_one`, `comp_towerIndex_comp_towerLift_self`: a gauge
  transformation of the level `j + 1`, lifted to the finest level by the block indices, acts on the
  average of the level `j + 1` as itself and, if it is `1` at the block centres, is `1` at the
  finest lifts of the coarser levels `i ≤ j`;
* `exists_isTowerRelativeAxial_one`: **every finest field has a gauge transform in
  `Ax_k(𝔅_k, 1)`**, the relative axial gauge of the flat field on every level
  (`IsTowerRelativeAxial … 1`, single-contour form (1.15)): the levels are fixed from the coarsest
  down by `exists_torusBlockAxialGauge`, each gauge lifted by the block indices. The averaged
  contour form of CMP 109 (2.2) is `LargeField.exists_axialGauge` (`CellBackground`).
* `comp_towerIndex_comp_towerLift_of_le`: a gauge transformation of a level `m` lifted by the
  block indices acts on every finer level by the block indices of that level (it is constant on
  the blocks of the level `m`);
* `exists_baseAxial_finestAverage`: **the generalized axial gauge of a cube** (CMP 102b F.md:7,
  CMP 99a §F before (1.129)): gauge transforms `U″ ∈ Ax_k(𝔅_k, 1)` and `U′` of `U` with `U′` in
  the axial gauge relative to `1` below the level `m` and the average of `U′` on the level `m` the
  axial gauge from `y` (`baseAxial`) of the average of `U″`. With
  `norm_baseAxial_levelAverage_sub_one_le` (`AxialEstimateCone`) this is (145) for `U′`; with
  `norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks` from the level `m` it gives (146)
  on the read cones;
* `exists_gaugeTransform_norm_finestAverage_sub_one_le`: **CMP 102b (145)–(146) on a cube**, the
  assembly: if the plaquettes of the finest field are within `α₀ η²` of `1` on the read cones of the
  cube's links, a gauge transform `U′` has `|Ū′^i - 1| ≤ R (α₀ + 2 C₀ α₀²) +
  C_L ∑_{m < j ≤ i} (α_j + 2 C₀ α_j²)`, `α_j = α₀ L^{-2(j - m)}`, on every level `i ≥ m` (helpers
  `norm_plaquetteHolonomy_finestAverage_sub_one_le_of_near` (CMP 98 Proposition 2 for the averages
  of a finest field), `isPlaquetteBoundOver_finestAverage_of_near`,
  `norm_coe_plaquetteHolonomy_gaugeTransform_sub_one`, `coe_baseAxial_toUnitaryLevelField`,
  `card_mul_sq_mul_lt_two`). The constants are the carrier's (the printed (146) has
  `11 d² ε₀ + 8 d L² M ε₀`); that the read cones of the cube of CMP 102b (144) lie in `Ω_{k-1}`
  (where (2) gives `α₀ = L² ε₀`) is `LargeField.DomainCube`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **A gauge transformation of the level `j + 1` lifted by the block indices is `1` at the finest
lifts of the coarser levels** `i ≤ j` if it is `1` at the block centres: their lifts to the level
`j + 1` are block centres. -/
theorem comp_towerIndex_comp_towerLift_eq_one {G : Type*} [Group G] {i j : ℕ} (hij : i ≤ j)
    (hj : j < K) (v : (ι → ZMod (towerSize L N (j + 1))) → G)
    (hv : ∀ z, v (torusBlockCenter L (towerSize L N j) z) = 1) :
    (v ∘ towerIndex L N K (j + 1)) ∘ towerLift L N K i = 1 := by
  funext z
  simp only [Function.comp_apply, Pi.one_apply]
  rw [towerLift_eq_levelEmbed (by omega)]
  have hcomp := levelEmbed_comp (L := L) (N := N) K ⟨i, by omega⟩ ⟨j + 1, by omega⟩
    (by simp only; omega) z
  have hcs : levelEmbed L N (j + 1) ⟨i, by omega⟩ z =
      torusBlockCenter L (towerSize L N j) (levelEmbed L N j ⟨i, by omega⟩ z) :=
    levelEmbed_castSucc_apply j ⟨i, by omega⟩ z
  rw [hcomp, towerIndex_levelEmbed K ⟨j + 1, by omega⟩, hcs]
  exact hv _

omit [Fintype ι] [LinearOrder ι] in
/-- **A gauge transformation of a level lifted by the block indices acts on that level as
itself.** -/
theorem comp_towerIndex_comp_towerLift_self {G : Type*} [Group G] {j : ℕ} (hj : j ≤ K)
    (v : (ι → ZMod (towerSize L N j)) → G) :
    (v ∘ towerIndex L N K j) ∘ towerLift L N K j = v := by
  funext z
  simp only [Function.comp_apply]
  rw [towerLift_eq_levelEmbed hj]
  exact congrArg v (towerIndex_levelEmbed K ⟨j, Nat.lt_succ_of_le hj⟩ z)

/-- **Every finest field has a gauge transform in `Ax_k(𝔅_k, 1)`** (CMP 99a (1.15)–(1.19), the
single-contour axial gauge on every level): for an ordering `o` of all directions, every field `U`
of the finest level `K` has a gauge transform whose averages on every level `i + 1 ≤ K` have the
transports of the flat field, `1`, along the axial words from the block centres
(`IsTowerRelativeAxial L N o 1`). The levels are fixed from the coarsest down: the axial gauge of
the level `j + 1` (`exists_torusBlockAxialGauge`) is `1` at the block centres; lifted by the block
indices it moves the average of the level `j + 1` by itself
(`comp_towerIndex_comp_towerLift_self`) and keeps the coarser levels
(`comp_towerIndex_comp_towerLift_eq_one`). -/
theorem exists_isTowerRelativeAxial_one {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LevelField ι n L N K) :
    ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      IsTowerRelativeAxial L N o 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  suffices h : ∀ j, ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      ∀ i < j, i < K → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1 by
    obtain ⟨u, hu⟩ := h K
    refine ⟨u, fun i hi x ↦ ?_⟩
    rw [hu i hi hi x, finestAverage_one]
    exact (pathHolonomy_one _ _ _).symm
  intro j
  induction j with
  | zero => exact ⟨1, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hj : j < K
    · set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
        with hU₁
      obtain ⟨v, hv₁, hv⟩ := exists_torusBlockAxialGauge (L := L) (N := towerSize L N j) ho ho'
        (finestAverage L N (j + 1) U₁)
      refine ⟨(v ∘ towerIndex L N K (j + 1)) * u, fun i hi hiK x ↦ ?_⟩
      rw [gaugeTransform_mul, ← hU₁, finestAverage_gaugeTransform (i := i + 1) (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have e₁ : (v ∘ towerIndex L N K (j + 1)) ∘ towerLift L N K (i + 1) = 1 :=
          comp_towerIndex_comp_towerLift_eq_one (i := i + 1) (by omega) hj v hv₁
        rw [e₁, gaugeTransform_one]
        exact hu i hi hiK x
      · have e₂ : (v ∘ towerIndex L N K (i + 1)) ∘ towerLift L N K (i + 1) = v :=
          comp_towerIndex_comp_towerLift_self (j := i + 1) (by omega) v
        rw [e₂]
        exact hv x
    · exact ⟨u, fun i hi hiK ↦ hu i (by omega) hiK⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **A gauge transformation of a level `m` lifted by the block indices acts on a finer level
`j ≥ m` by the block indices of that level**: it is constant on the blocks of the level `m`. -/
theorem comp_towerIndex_comp_towerLift_of_le {G : Type*} [Group G] {j m : ℕ} (hmj : m ≤ j)
    (hjK : j ≤ K) (v : (ι → ZMod (towerSize L N m)) → G) :
    (v ∘ towerIndex L N K m) ∘ towerLift L N K j = v ∘ towerIndex L N j m := by
  funext z
  simp only [Function.comp_apply]
  rw [← towerIndex_towerIndex hmj hjK, towerLift_eq_levelEmbed hjK]
  exact congrArg (fun w ↦ v (towerIndex L N j m w))
    (towerIndex_levelEmbed K ⟨j, Nat.lt_succ_of_le hjK⟩ z)

/-- **The generalized axial gauge of a cube** (CMP 102b F.md:7: "`U′_k ∈ Ax_k(𝔖̃^{(k)}, 1)`, and
`Ū′_k^k` satisfies the generalized axial gauge conditions on `𝔖̃^{(k)}`"; CMP 99a §F before
(1.129): "`Ū′₀^k` satisfies the global axial gauge conditions on `𝔖̃^{(k)}` …
`Ū′₀^k(Γ_{y,x}) = 1`"): for an ordering `o` of all directions, every field `U` of the level
`m + k` and every site `y` of the level `m` have gauge transforms `U″ ∈ Ax_k(𝔅_k, 1)`
(`exists_isTowerRelativeAxial_one`) and `U′` whose averages are in the axial gauge relative to
`1` on the levels `m < i + 1 ≤ m + k` and whose average on the level `m` is the axial gauge from
`y` (`baseAxial`) of the average of `U″`. `U′` is `U″` transformed by the frames of the level `m`
lifted by the block indices: constant on the blocks of the level `m`
(`comp_towerIndex_comp_towerLift_of_le`), this keeps the axial transports of the finer levels. -/
theorem exists_baseAxial_finestAverage {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m k : ℕ}
    (U : LevelField ι n L N (m + k)) (y : ι → ZMod (towerSize L N m)) :
    ∃ u₁ u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ,
      IsTowerRelativeAxial L N o 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) ∧
      (∀ i, m ≤ i → i < m + k → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1) ∧
      (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b) =
        baseAxial (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) b) y := by
  obtain ⟨u₁, hu₁⟩ := exists_isTowerRelativeAxial_one ho ho' U
  set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U with hU₁
  set W : LevelField ι n L N m := fun b ↦ finestAverage L N m U₁ b with hW
  refine ⟨u₁, (baseFrame W y ∘ towerIndex L N (m + k) m) * u₁, hu₁, fun i hmi hik x ↦ ?_, ?_⟩
  · rw [gaugeTransform_mul, ← hU₁, finestAverage_gaugeTransform (i := i + 1) (by omega)]
    have e₁ : (baseFrame W y ∘ towerIndex L N (m + k) m) ∘ towerLift L N (m + k) (i + 1) =
        baseFrame W y ∘ towerIndex L N (i + 1) m :=
      comp_towerIndex_comp_towerLift_of_le (by omega) (by omega) _
    have h1 : pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (i + 1) U₁ b)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1 :=
      (hu₁ i hik x).trans (by rw [finestAverage_one]; exact pathHolonomy_one _ _ _)
    have hend : pathEnd (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
        (axialWord o (torusBlockOffset L (towerSize L N i) x)) = x := by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
      exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
    have hidx : towerIndex L N (i + 1) m
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)) =
        towerIndex L N (i + 1) m x := by
      have h₁ := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hmi
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
      have h₂ := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hmi x
      rw [torusBlockIndex_torusBlockCenter] at h₁
      exact h₁.trans h₂.symm
    rw [e₁]
    refine (pathHolonomy_gaugeTransform (fun b ↦ finestAverage L N (i + 1) U₁ b)
      (baseFrame W y ∘ towerIndex L N (i + 1) m) _ _).trans ?_
    rw [h1, mul_one, mul_inv_eq_one]
    exact (congrArg (baseFrame W y) hidx).trans
      (congrArg (fun z ↦ baseFrame W y (towerIndex L N (i + 1) m z)) hend.symm)
  · rw [gaugeTransform_mul, ← hU₁, finestAverage_gaugeTransform (i := m) (by omega)]
    have e₂ : (baseFrame W y ∘ towerIndex L N (m + k) m) ∘ towerLift L N (m + k) m =
        baseFrame W y :=
      comp_towerIndex_comp_towerLift_self (j := m) (by omega) _
    rw [e₂]
    rfl

/-! ### CMP 102b (145)–(146) on a cube -/

/-- **CMP 98 Proposition 2 on the read cone, for the averages of a finest field** (CMP 99a
(1.128); F.md:9): `norm_plaquetteHolonomy_levelAverage_sub_one_le_of_near` on the level `i ≤ K`
of the tower of finest level `K` (`finestAverage_eq_levelAverage`), the iterated block centre
being the finest lift `towerLift`. -/
theorem norm_plaquetteHolonomy_finestAverage_sub_one_le_of_near (hL : 2 ≤ L) {i : ℕ}
    (hiK : i ≤ K) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i)
    (U : LevelField ι n L N K) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (z : ι → ZMod (towerSize L N i)) (r : ℝ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerLift L N K i z) ≤ (L : ℝ) ^ (K - i) * r +
        ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ Finset.range (K - i), (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i)))
    (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) (hp : torusDist p.site z ≤ r) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N i U b) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α₀ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' hiK).symm⟩
  have hk : i + k - i = k := Nat.add_sub_cancel_left i k
  have htl : towerLift L N (i + k) i z = levelCenter L N i k z := by
    rw [towerLift_eq_levelEmbed hiK]
    exact levelEmbed_eq_levelCenter i k z
  rw [hk, htl] at hU
  rw [finestAverage_eq_levelAverage]
  exact norm_plaquetteHolonomy_levelAverage_sub_one_le_of_near hL hN k U hα₀ hC hn z r hU p hp

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The plaquettes of a special unitary field are gauge invariant in norm.** -/
theorem norm_coe_plaquetteHolonomy_gaugeTransform_sub_one {M : ℕ}
    (g : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) V p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ := by
  rw [plaquetteHolonomy_gaugeTransform]
  have h := norm_coe_specialUnitary_mul_mul_sub (g p.site) (g p.site)⁻¹
    (plaquetteHolonomy (Pi.single · 1) V p) 1
  rwa [mul_one, mul_inv_cancel, OneMemClass.coe_one] at h

omit [NeZero L] [NeZero N] in
/-- **The axial gauge from a site commutes with the inclusion `SU(n) ⊂ U(n)`.** -/
theorem coe_baseAxial_toUnitaryLevelField {m : ℕ} [NeZero (towerSize L N m)]
    (W : LevelField ι n L N m) (y : ι → ZMod (towerSize L N m))
    (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ((baseAxial (toUnitaryLevelField W) y l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((baseAxial W y l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  have hf : Matrix.specialUnitaryGroup.toUnitary ∘ baseFrame W y =
      baseFrame (toUnitaryLevelField W) y := by
    funext x
    exact map_pathHolonomy W Matrix.specialUnitaryGroup.toUnitary y _
  have h : baseAxial (toUnitaryLevelField W) y = toUnitaryLevelField (baseAxial W y) := by
    rw [baseAxial, baseAxial, toUnitaryLevelField_gaugeTransform, hf]
  rw [h]
  rfl

/-- **The plaquette bounds over the two blocks of a coarse link from the read cone** (CMP 98
Proposition 2 on the level `i + 1`, `norm_plaquetteHolonomy_finestAverage_sub_one_le_of_near`): a
plaquette of the level `i + 1` over the blocks `z`, `z + e_μ` has its corner within `(d + 1) L`
of the centre of `z` (`torusDist_torusBlockCenter_le_of_mem_pair`). -/
theorem isPlaquetteBoundOver_finestAverage_of_near (hL : 2 ≤ L) {i : ℕ} (hiK : i + 1 ≤ K)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N (i + 1))
    (U : LevelField ι n L N K) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (z : ι → ZMod (towerSize L N i)) (μ : ι)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerLift L N K (i + 1) (torusBlockCenter L (towerSize L N i) z)) ≤
        (L : ℝ) ^ (K - (i + 1)) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) +
          ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ Finset.range (K - (i + 1)), (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - (i + 1)))) :
    IsPlaquetteBoundOver L (towerSize L N i) {z, z + Pi.single μ 1}
      (α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α₀ ^ 2) (toUnitaryLevelField (fun b ↦ finestAverage L N (i + 1) U b)) := by
  intro p hp
  have hsite : torusBlockIndex L (towerSize L N i) p.site ∈
      ({z, z + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N i))) := by
    have h := hp p.site (by simp)
    simpa using h
  have hd := torusDist_torusBlockCenter_le_of_mem_pair hsite
  have h := norm_plaquetteHolonomy_finestAverage_sub_one_le_of_near hL hiK hN U hα₀ hC hn
    (torusBlockCenter L (towerSize L N i) z) (((Fintype.card ι + 1) * L : ℕ) : ℝ) hU p hd
  have e : plaquetteHolonomy (Pi.single · 1)
      (toUnitaryLevelField (fun b ↦ finestAverage L N (i + 1) U b)) p =
      Matrix.specialUnitaryGroup.toUnitary
        (plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (i + 1) U b) p) := by
    simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  exact (congrArg (fun M : unitary (Matrix n n ℂ) ↦ ‖(M : Matrix n n ℂ) - 1‖) e).trans_le h

omit [DecidableEq n] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The special unitary condition of the local Lemma 1 at the plaquette bound of Proposition 2:
`n (2 (d + 1) L)² (α + 2 C₀ α²) < 2` for `L² α ≤ α₀`, `C₀ α ≤ 1/3`, `4 n (d + 1)² α₀ < 1`. -/
theorem card_mul_sq_mul_lt_two {α α₀ : ℝ} (hα : 0 ≤ α) (hLα : (L : ℝ) ^ 2 * α ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1) :
    (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
      (α + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
        α ^ 2)) < 2 := by
  set C := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hCdef
  have h1 : α + 2 * C * α ^ 2 ≤ 2 * α := by
    have : C * α * α ≤ 1 / 3 * α := mul_le_mul_of_nonneg_right hC hα
    nlinarith
  have e : (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) ^ 2 =
      4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 := by
    push_cast
    ring
  rw [e]
  have hd0 : (0 : ℝ) ≤ 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have k1 : 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * (α + 2 * C * α ^ 2) ≤
      4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (2 * α₀) := by
    have : (L : ℝ) ^ 2 * (α + 2 * C * α ^ 2) ≤ 2 * α₀ := by nlinarith
    calc 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 * (α + 2 * C * α ^ 2)
        = 4 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * (α + 2 * C * α ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hd0
  have k2 := mul_le_mul_of_nonneg_left k1 hn0
  nlinarith

/-- **CMP 102b (145)–(146) on a cube** (F.md:7–15; CMP 99a §F (1.128)–(1.130)): let `L ≥ 2`,
`0 ≤ α₀`, `C₀ α₀ ≤ 1/3`, `4 n (d + 1)² α₀ < 1`, the torus of the level `m` have side at least
`2 ((2 d + 3) L + 1) / L` and `2 (R + 1)`, and let `S i` (`m ≤ i ≤ m + k`) be the links of the
levels of a cube about the site `y` of the level `m`: those of `S m` within `R` of `y`, the
coarse link of a link of `S (i + 1)` in `S i`. If the plaquettes of the finest field `U` (level
`m + k`, spacing `η = L^{-k}` in the units of the level `m`) are within `α₀ η²` of `1` on the read
cones — of the ball of radius `R + 1` about `y`, and of the two blocks of the coarse link of every
link of `S (i + 1)` — then there are gauge transforms `U″ ∈ Ax_k(𝔅_k, 1)` and `U′` of `U`
(`exists_baseAxial_finestAverage`: the generalized axial gauge of the cube; both returned, with
the axial transports of `U′` on the levels `m < i + 1 ≤ m + k` and `Ū′^m = baseAxial (Ū″^m) y`,
for the consumers of the same gauge, (147)–(160)) such that `U′` has on every level
`m ≤ i ≤ m + k` and every link of `S i`
`|Ū′^i - 1| ≤ R (α₀ + 2 C₀ α₀²) + C_L ∑_{m < j ≤ i} (α_j + 2 C₀ α_j²)`, `α_j = α₀ L^{-2 (j - m)}`,
`C_L = π (2 (d + 1) L)² + 2 (2 d L + L + 1)²`. The first term is (145) (`|x - y| 2 L² ε₀` at
`α₀ = L² ε₀`, `norm_baseAxial_levelAverage_sub_one_le`); the descent is (146) by the local Lemma 1
(`norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks`) with the plaquette bounds of
Proposition 2 on every level (`isPlaquetteBoundOver_finestAverage_of_near`). The printed (146) has
`11 d² ε₀ + 8 d L² M ε₀`; the constants here are the carrier's. That the read cones of the cube of
CMP 102b (144) lie in `Ω_{k-1}`, where (2) gives `α₀ = L² ε₀`, is
`exists_gaugeTransform_cube_of_mem_domainRegularSet` (`LargeField.DomainCube`). -/
theorem exists_gaugeTransform_norm_finestAverage_sub_one_le (hL : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {m k : ℕ}
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m)
    (U : LevelField ι n L N (m + k)) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hC : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hn : 4 * (Fintype.card n : ℝ) * ((Fintype.card ι : ℝ) + 1) ^ 2 * α₀ < 1)
    (y : ι → ZMod (towerSize L N m)) {R : ℕ} (hRM : 2 * (R + 1) ≤ towerSize L N m)
    (S : (i : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N i)) ι))
    (hSm : ∀ l ∈ S m, torusDist l.site y ≤ R)
    (hS : ∀ i, m ≤ i → i < m + k → ∀ l ∈ S (i + 1),
      (⟨torusBlockIndex L (towerSize L N i) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N i)) ι) ∈ S i)
    (hUm : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist p.site (levelCenter L N m k y) ≤ (L : ℝ) ^ k * (R + 1) +
        ((2 * Fintype.card ι + 3) * L + 1) * ∑ j ∈ Finset.range k, (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * k))
    (hUi : ∀ i, m ≤ i → i < m + k → ∀ l ∈ S (i + 1),
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (m + k))) ι,
      torusDist p.site (towerLift L N (m + k) (i + 1)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) l.site))) ≤
        (L : ℝ) ^ (m + k - (i + 1)) * (((Fintype.card ι + 1) * L : ℕ) : ℝ) +
          ((2 * Fintype.card ι + 3) * L + 1) *
            ∑ j ∈ Finset.range (m + k - (i + 1)), (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * k)) :
    ∃ u₁ u : (ι → ZMod (towerSize L N (m + k))) → Matrix.specialUnitaryGroup n ℂ,
      IsTowerRelativeAxial L N o 1
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) ∧
      (∀ i, m ≤ i → i < m + k → ∀ x : ι → ZMod (L * towerSize L N i),
        pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) = 1) ∧
      (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b) =
        baseAxial (fun b ↦ finestAverage L N m
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U) b) y ∧
      ∀ i, m ≤ i → i ≤ m + k → ∀ l ∈ S i,
        ‖((finestAverage L N i
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        R * (α₀ + 2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
          α₀ ^ 2) +
        (Real.pi * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2)) *
          ∑ j ∈ Finset.Icc (m + 1) i, (α₀ / (L : ℝ) ^ (2 * (j - m)) +
            2 * (432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2) *
              (α₀ / (L : ℝ) ^ (2 * (j - m))) ^ 2) := by
  obtain ⟨u₁, u, hax₁, hax, hbase⟩ := exists_baseAxial_finestAverage ho ho' U y
  refine ⟨u₁, u, hax₁, hax, hbase, ?_⟩
  set C₀ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hC₀
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hU'
  set U₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u₁ U with hU₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  -- the scaled plaquette bound of the level `j`
  have hαj (j : ℕ) : 0 ≤ α₀ / (L : ℝ) ^ (2 * (j - m)) := by positivity
  have hαj_le (j : ℕ) : α₀ / (L : ℝ) ^ (2 * (j - m)) ≤ α₀ :=
    div_le_self hα₀ (one_le_pow₀ hL1)
  have hNj (j : ℕ) (hj : m ≤ j) :
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N j := by
    refine hN.trans (Nat.mul_le_mul_left L ?_)
    rw [towerSize_eq, towerSize_eq]
    exact Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by omega) hj)
  -- the axial gauge relative to `1` below the level `m`
  have hax' : ∀ i, m ≤ i → i < m + k → ∀ x : ι → ZMod (L * towerSize L N i),
      pathHolonomy (Pi.single · 1) (finestAverage L N (i + 1) U')
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) =
        pathHolonomy (Pi.single · 1)
          (finestAverage L N (i + 1) (1 : LevelField ι n L N (m + k)))
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))
          (axialWord o (torusBlockOffset L (towerSize L N i) x)) := fun i hmi hik x ↦
    (hax i hmi hik x).trans (by rw [finestAverage_one]; exact (pathHolonomy_one _ _ _).symm)
  -- the plaquette bounds on the levels below `m`
  have hδ : ∀ i, m ≤ i → i < m + k → 0 ≤ α₀ / (L : ℝ) ^ (2 * (i + 1 - m)) +
      2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i + 1 - m))) ^ 2 := fun i _ _ ↦ by positivity
  have hn' : ∀ i, m ≤ i → i < m + k → (Fintype.card n : ℝ) *
      (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (α₀ / (L : ℝ) ^ (2 * (i + 1 - m)) +
        2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i + 1 - m))) ^ 2)) < 2 := by
    intro i hmi _
    refine card_mul_sq_mul_lt_two (hαj (i + 1)) ?_ ((mul_le_mul_of_nonneg_left (hαj_le _)
      (by positivity)).trans hC) hn
    have hpow : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (2 * (i + 1 - m)) :=
      pow_le_pow_right₀ hL1 (by omega)
    rw [mul_div_assoc']
    exact div_le_of_le_mul₀ (by positivity) hα₀
      ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hpow hα₀))
  have hp₀ : ∀ i, m ≤ i → i < m + k → ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      IsPlaquetteBoundOver L (towerSize L N i)
        {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1}
        (α₀ / (L : ℝ) ^ (2 * (i + 1 - m)) + 2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i + 1 - m))) ^ 2)
        (toUnitaryLevelField (finestAverage L N (i + 1) (1 : LevelField ι n L N (m + k)))) := by
    intro i hmi hik l p _
    have e : toUnitaryLevelField (fun b ↦ finestAverage L N (i + 1)
        (1 : LevelField ι n L N (m + k)) b) =
        (1 : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → unitary (Matrix n n ℂ)) := by
      rw [finestAverage_one, toUnitaryLevelField_one]
      rfl
    rw [e]
    simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    exact hδ i hmi hik
  have hp₁ : ∀ i, m ≤ i → i < m + k → ∀ l ∈ S (i + 1),
      IsPlaquetteBoundOver L (towerSize L N i)
        {torusBlockIndex L (towerSize L N i) l.site,
          torusBlockIndex L (towerSize L N i) l.site + Pi.single l.dir 1}
        (α₀ / (L : ℝ) ^ (2 * (i + 1 - m)) + 2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i + 1 - m))) ^ 2)
        (toUnitaryLevelField (finestAverage L N (i + 1) U')) := by
    intro i hmi hik l hl
    rw [hU', finestAverage_gaugeTransform (i := i + 1) (by omega)]
    refine IsPlaquetteBoundOver.gaugeTransform ?_ _
    refine isPlaquetteBoundOver_finestAverage_of_near hL (by omega) (hNj (i + 1) (by omega)) U
      (hαj (i + 1)) ((mul_le_mul_of_nonneg_left (hαj_le _) (by positivity)).trans hC)
      ((mul_le_mul_of_nonneg_left (hαj_le _) (by positivity)).trans_lt hn) _ l.dir
      (fun p hp ↦ (hUi i hmi hik l hl p hp).trans_eq ?_)
    rw [div_div, ← pow_add]
    congr 2
    omega
  -- (145) on the level `m`
  have h0 : ∀ l ∈ S m, ‖((finestAverage L N m U' l : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - finestAverage L N m (1 : LevelField ι n L N (m + k)) l‖ ≤
      R * (α₀ + 2 * C₀ * α₀ ^ 2) := by
    intro l hl
    rw [finestAverage_one_apply, OneMemClass.coe_one,
      show finestAverage L N m U' l =
        baseAxial (fun b ↦ finestAverage L N m U₁ b) y l from congrFun hbase l,
      ← coe_baseAxial_toUnitaryLevelField, finestAverage_eq_levelAverage]
    exact norm_baseAxial_levelAverage_sub_one_le hL hN k U₁ hα₀ hC hn y hRM
      (fun p hp ↦ (norm_coe_plaquetteHolonomy_gaugeTransform_sub_one u₁ U p).trans_le
        (hUm p hp)) l (hSm l hl)
  intro i hmi hik l hl
  have key := norm_finestAverage_sub_le_of_isTowerRelativeAxial_of_blocks (m₀ := m) ho ho'
    hax' (δ := fun j ↦ α₀ / (L : ℝ) ^ (2 * (j - m)) + 2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (j - m))) ^ 2)
    hδ hn' S h0 (fun i hmi hik l hl ↦ Or.inr ⟨hS i hmi hik l hl, hp₀ i hmi hik l,
      hp₁ i hmi hik l hl⟩) i hmi hik l hl
  rw [finestAverage_one_apply, OneMemClass.coe_one] at key
  exact key

end LatticeGauge.LargeField
