/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FourthPotential

/-!
# The window domain on an octet

YM3_main.tex (upstream `5d883a6`), §"Inner substitution on an octet", L40312–40320: for an octet
`□` of level `n` (the eight cubes of `π_{n-1}` meeting a vertex, `cubeOctet`) and `Z = □^{∼5}`,
the **window domain on `Z`** with radii `α₀, α₁` consists of the pairs `(U, A′)` on `Bd(Z)`, `U`
real, whose decomposition `𝐔 = e^{iη_n A′} U` satisfies conditions (i), (ii) and the curvature
inequality of (iii) of II-16-12 with radii `α₀, α₁`, and the tower conditions of II-16-12 for
`p = n`, the region `Z`, the rule `𝔯₁`, every truncation `1 ≤ q ≤ n`, the complex and the real
data, with `c = α₀` in (eq:analytic-core-tower-bounds).

* `octetWindowRegion`: `Z = □^{∼5}` (`touchRegion` five times), a region of level `n - 1`.
* `octetWindowDomain D oc aorb N K A n q α₀ α₁`: the window domain, read as the carrier reads
  II-16-12 (`simpleDomain`, `analyticCoreTriple`): the simple clauses on the stencils whose links
  meet the sites of `Z` (`Bd(Z)`), at the construction's `𝔬`, `B^{(cg)}` (`boxRatio`,
  `cubeGaugeBound`); the tower conditions `IsTowerBackground` on the truncated `𝔯₁` tower of `Z`
  (`coreTower`) with `|∂U_q - 1| < α₀ L^{-2n}`, `|J_q| < α₀ L^{2(q-n)}` on `Z^{≀n}`
  (`twoLayerInterior`).
* `mk_mem_simpleDomain_iff`: the simple clauses are those of II-16-12: `(U, A′, 𝐉)` lies in
  `𝒬_n(Z; α₀, α₁, c₀)` iff `(U, A′)` satisfies the window's clauses (i), (ii), curvature (iii) and
  `|𝐉| < c₀`.
* `octetWindowDomain_mono`: the window increases with the radii.
* `isTowerBackground_of_mem_octetWindowDomain` (L40430–40434, "In particular its `𝔯₁` tower
  exists and has the corresponding curvature and current bounds on `□^{∼3}`"): through
  `□^{∼3} ⊆ Z^{≀n}` (`touchRegion_iterate_three_subset_twoLayerInterior`).
* `trivialPair_mem_octetWindowDomain_zero` (witness): at `n = 0` (no truncation) the trivial
  pair `(1, 0)` lies in every window with positive radii.

The background data — the combs `oc`, the class constant `a_orb` and the one-step real maps `A` —
are parameters, as in `analyticCore`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### Regions -/

section Region

variable {L N K M j : ℕ}

/-- The touching enlargement is monotone. -/
theorem touchRegion_mono {Y Y' : Region ι L N K M j} (h : Y ⊆ Y') :
    touchRegion L N K M j Y ⊆ touchRegion L N K M j Y' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- **`Y^{∼3}` lies in the two-layer interior of `Y^{∼5}`**: every cube of `Y^{∼3}` has its
twice enlarged neighbourhood inside `Y^{∼5}`. -/
theorem touchRegion_iterate_three_subset_twoLayerInterior (Y : Region ι L N K M j) :
    (touchRegion L N K M j)^[3] Y ⊆
      twoLayerInterior L N K M j ((touchRegion L N K M j)^[5] Y) := by
  have h5 : (touchRegion L N K M j)^[5] Y =
      touchRegion L N K M j (touchRegion L N K M j ((touchRegion L N K M j)^[3] Y)) := by
    simp only [Function.iterate_succ_apply']
  intro c hc
  rw [twoLayerInterior, Finset.mem_filter, h5]
  refine ⟨subset_touchRegion _ (subset_touchRegion _ hc), ?_⟩
  exact touchRegion_mono (touchRegion_mono (Finset.singleton_subset_iff.2 hc))

end Region

/-! ### The tower condition on smaller sets -/

section Tower

/-- The tower condition passes to smaller sets of bounds. -/
theorem IsTowerBackground.mono_set {L N K : ℕ} [NeZero L] [NeZero N] {o : List ι}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb : ℝ}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {W : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ} {U : LevelField ι n L N K}
    {η c₁ c₂ : ℝ} {Y Y' : Set (BareSite ι L N K)}
    (h : IsTowerBackground L N K o A aorb Ω W U η c₁ c₂ Y) (hY : Y' ⊆ Y) :
    IsTowerBackground L N K o A aorb Ω W U η c₁ c₂ Y' := by
  obtain ⟨h0, ρ, hρ, hb⟩ := h
  exact ⟨h0, ρ, hρ, fun p hp ↦ hb.1 p (hp.mono hY), fun l hl ↦ hb.2 l (hl.mono hY)⟩

end Tower

/-! ### The window domain -/

section Window

variable (D : ConstructionData ι n) [NeZero D.L]

variable (N K : ℕ) in
/-- **The region of the window** `Z = □^{∼5}` (L40306–40307), `□` the octet of level `k` at the
upper corner of the level-`(k - 1)` cube `q` (`cubeOctet`). -/
def octetWindowRegion (k : ℕ) (q : Cubes ι D.L N K D.M (k - 1)) : Region ι D.L N K D.M (k - 1) :=
  (touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)

/-- **The window domain on `Z = □^{∼5}`** (YM3_main.tex L40312–40320) with radii `α₀, α₁`: the
pairs `P = (U, A′)` (a real configuration and a complex traceless form on the bare torus) with
1. `|∂U - 1| < α₀ η_k²`, and every injective cubic box in `Z` of side at most `𝔬 L M` admits a
   real gauge `U^w = e^{i η_k A}` on its inner bonds with `|A|, |∇^{η_k} A| < 𝔬 L M B^{(cg)} α₀`;
2. `|A′|, |∇_U^{η_k} A′| < α₁`;
3. `|∂𝐔 - 1| < α₀ η_k²`, `𝐔 = e^{i η_k A′} U` (`triplePair` of `(U, A′, 0)`; the current
   inequality of (iii) is not part of the window);
each on the stencils whose links meet the sites of `Z` (as `simpleDomain`); and, for every
truncation `1 ≤ m ≤ k` and both `W = 𝐔` and `W = U`, the tower condition (`IsTowerBackground`)
on the `𝔯₁` tower of `Z` truncated at `m` (`coreTower`): the averaged data exist, the quotients
lie in the logarithm ball, the continued background exists, and its curvature and current
(spacing `η_m`) satisfy `|∂U_m - 1| < α₀ L^{-2k}`, `|J_m| < α₀ L^{2(m-k)}` on `Z^{≀k}`
(eq:analytic-core-tower-bounds at `p = n = k`, `c = α₀`). -/
def octetWindowDomain (oc : List ι) (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (α₀ α₁ : ℝ) :
    Set (RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)) :=
  {P | PlaquettesNearOne (Pi.single · 1)
        (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
        (α₀ * levelSpacing D.L k ^ 2)
        (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) ∧
      HasCubeGaugeOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
        (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
        (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
        (levelSpacing D.L k) ⌊D.boxRatio * D.L * D.M * (D.L : ℝ) ^ k⌋₊
        (D.boxRatio * D.L * D.M * D.cubeGaugeBound * α₀)
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) ∧
      IsSmallTwist (Pi.single · 1)
        (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
        (levelSpacing D.L k) α₁ (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
        (fun l ↦ ((P.2 l : tracelessSubmodule n) : Matrix n n ℂ)) ∧
      PlaquettesNearOne (Pi.single · 1)
        (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
        (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1 ∧
      ∀ m, 1 ≤ m → m ≤ k →
        ∀ W ∈ ({(triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1,
            fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l))} :
              Set (LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ)),
          IsTowerBackground D.L N K oc A aorb
            (coreTower N K D TowerRule.one (k - 1) (octetWindowRegion D N K k q) m) W P.1
            (levelSpacing D.L m) (α₀ * levelSpacing D.L k ^ 2)
            (α₀ * levelSpacing D.L (k - m) ^ 2)
            (domainSites (towerSize D.L N K) D.M D.L (k - 1)
              (twoLayerInterior D.L N K D.M (k - 1) (octetWindowRegion D N K k q)))}

variable {D} {oc : List ι} {aorb : ℝ} {N K : ℕ} [NeZero N]
  {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i} {k : ℕ}
  {q : Cubes ι D.L N K D.M (k - 1)}

omit [NeZero D.L] [NeZero N] in
/-- **The window's clauses are those of II-16-12**: `(U, A′, 𝐉)` lies in the simple domain
`𝒬_k(Z; α₀, α₁, c₀)` iff `(U, A′)` satisfies the window's clauses (i), (ii) and the curvature
inequality of (iii), and `|𝐉| < c₀` on the links meeting `Z`. -/
theorem mk_mem_simpleDomain_iff (P : RealConfig ι n (BareSite ι D.L N K) ×
      Form ι n (BareSite ι D.L N K)) (J : Form ι n (BareSite ι D.L N K)) {α₀ α₁ c₀ : ℝ} :
    (P.1, P.2, J) ∈ simpleDomain D D.boxRatio D.cubeGaugeBound N K k
        (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
        α₀ α₁ c₀ ↔
      (PlaquettesNearOne (Pi.single · 1)
          (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
          (α₀ * levelSpacing D.L k ^ 2)
          (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) ∧
        HasCubeGaugeOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
          (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n)
          (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
          (levelSpacing D.L k) ⌊D.boxRatio * D.L * D.M * (D.L : ℝ) ^ k⌋₊
          (D.boxRatio * D.L * D.M * D.cubeGaugeBound * α₀)
          (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) ∧
        IsSmallTwist (Pi.single · 1)
          (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
          (levelSpacing D.L k) α₁ (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
          (fun l ↦ ((P.2 l : tracelessSubmodule n) : Matrix n n ℂ)) ∧
        PlaquettesNearOne (Pi.single · 1)
          (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q))
          (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1) ∧
      ∀ l, l.Meets (Pi.single · 1)
          (domainSites (towerSize D.L N K) D.M D.L (k - 1) (octetWindowRegion D N K k q)) →
        ‖((J l : tracelessSubmodule n) : Matrix n n ℂ)‖ < c₀ := by
  rw [mem_simpleDomain_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1.1, h1.2, h2, h3⟩, h4⟩,
    fun ⟨⟨h1, h1', h2, h3⟩, h4⟩ ↦ ⟨⟨h1, h1'⟩, h2, h3, h4⟩⟩

/-- **The window increases with the radii** (for `𝔬, B^{(cg)} ≥ 0`). -/
theorem octetWindowDomain_mono (ho : 0 ≤ D.boxRatio) (hB : 0 ≤ D.cubeGaugeBound)
    {α₀ α₁ α₀' α₁' : ℝ} (h₀ : α₀ ≤ α₀') (h₁ : α₁ ≤ α₁') :
    octetWindowDomain D oc aorb N K A k q α₀ α₁ ⊆
      octetWindowDomain D oc aorb N K A k q α₀' α₁' := by
  rintro P ⟨hi, hii, hiii, hiv, ht⟩
  have hs := (mk_mem_simpleDomain_iff (q := q) P 0 (c₀ := 1)).2
    ⟨⟨hi, hii, hiii, hiv⟩, fun l _ ↦ by simp⟩
  obtain ⟨⟨hi', hii', hiii', hiv'⟩, -⟩ := (mk_mem_simpleDomain_iff (q := q) P 0).1
    (simpleDomain_mono ho hB le_rfl h₀ h₁ le_rfl hs)
  refine ⟨hi', hii', hiii', hiv', fun m hm hmk W hW ↦ (ht m hm hmk W hW).mono ?_ ?_⟩
  · exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)

/-- **The tower of a window pair on `□^{∼3}`** (L40430–40434: "In particular its `𝔯₁` tower
exists and has the corresponding curvature and current bounds on `□^{∼3}`"): for `P` in the
window, every truncation `1 ≤ m ≤ k` and both data, the tower condition holds with the bounds on
the sites of `□^{∼3}`. -/
theorem isTowerBackground_of_mem_octetWindowDomain {α₀ α₁ : ℝ}
    {P : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)}
    (hP : P ∈ octetWindowDomain D oc aorb N K A k q α₀ α₁) (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (W : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ)
    (hW : W ∈ ({(triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1,
        fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (P.1 l))} :
          Set (LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ))) :
    IsTowerBackground D.L N K oc A aorb
      (coreTower N K D TowerRule.one (k - 1) (octetWindowRegion D N K k q) m) W P.1
      (levelSpacing D.L m) (α₀ * levelSpacing D.L k ^ 2) (α₀ * levelSpacing D.L (k - m) ^ 2)
      (domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[3] (cubeOctet D.L N K D.M k q))) :=
  (hP.2.2.2.2 m hm hmk W hW).mono_set (cubeSites_mono _ _ (Finset.coe_subset.2
    (touchRegion_iterate_three_subset_twoLayerInterior _)))

/-- **Witness of the window domain**: at `k = 0` (no truncation `1 ≤ m ≤ k`) the trivial pair
`(1, 0)` lies in every window with positive radii, for `L, 𝔬, B^{(cg)} > 0`. -/
theorem trivialPair_mem_octetWindowDomain_zero (hL : 0 < D.L) (ho : 0 < D.boxRatio)
    (hB : 0 < D.cubeGaugeBound) {q : Cubes ι D.L N K D.M (0 - 1)} {α₀ α₁ : ℝ} (h₀ : 0 < α₀)
    (h₁ : 0 < α₁) :
    ((1, 0) : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)) ∈
      octetWindowDomain D oc aorb N K A 0 q α₀ α₁ := by
  obtain ⟨⟨hi, hii, hiii, hiv⟩, -⟩ := (mk_mem_simpleDomain_iff (k := 0) (q := q)
    ((1, 0) : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)) 0
    (c₀ := 1)).1 (trivialTriple_mem_simpleDomain hL ho hB h₀ h₁ one_pos)
  exact ⟨hi, hii, hiii, hiv, fun m hm hm0 ↦ absurd (hm.trans hm0) (by norm_num)⟩

end Window

end LatticeGauge.LargeField
