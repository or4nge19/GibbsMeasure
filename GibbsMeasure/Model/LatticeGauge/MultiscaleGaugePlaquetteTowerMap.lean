/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernelTowerMap
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame

/-!
# Cell coercivity of the kernel of a tower on every periodic volume

The funnel of the block-spin family,
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map`
(the kernel of the double-contour average (0.4) of T. Bałaban, CMP 109 (1987), 249, on the tower
`levelFieldN`), restated on a background tower map `𝒯 : TowerMap ι G L` read through
`φ : G →* unitary B`, from the three tower properties of `TowerMap.lean`:
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette`. Its hypotheses
on the tower are `TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀` (with `c₀, c₁ ≥ 0`, `d ≤ r₀`),
`TowerCovariant L 𝒯` and `TowerTorusReduce L M₀ 𝒯`; its one side condition is `M₀ ≤ L N` on the
base torus (the guard of the descent at the lowest level read). The covering torus of the proof
has side `(n₀ + 2) N`, where `n₀ ≤ L (n₀ + 2) N` and `2 ≤ (n₀ + 2) N` hold for every `N ≥ 1`.

From a global plaquette bound `ε ℓ(p)^{-2}` on a geometry separated by `2 r₀ L` (error at `L² ε`):
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette` and its second conjunct
`TowerNearIdentity.exists_isCellAverage_of_plaquette` (the generic forms of the carrier's
`..._of_plaquette_map` theorems), and the coarse-inverse entry decay on every union of cells
`TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette`.

The section `Instances` derives the carrier's statements on `levelFieldN` from the generic ones
(`example`s).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **Cell coercivity of the kernel of a tower on every periodic volume, from plaquette control
near positive-layer corners** (the generic form of
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map`;
assumes `TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀`, `TowerCovariant L 𝒯` and `TowerTorusReduce L M₀ 𝒯`
with `c₀, c₁ ≥ 0`, `d ≤ r₀`, `L ≥ 2`): there are `γ, ε₁ > 0` (the statement chooses them after
every hypothesis; the proof's choice is that of
`Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer`) such that on every
torus with `M₀ ≤ L N`, for every depth, multiscale geometry, choice of contours and field whose
plaquettes within `r₀ ℓ(c)` of each positive-layer corner `c` are within `ε ℓ(c)^{-2}` of `1`
(read through `φ`), `ε ≤ ε₁`, the kernel of the tower is an averaging kernel within
`Cρ d (2 d + c₁) ε` of the axial cell sum and an averaging of the cells with lower bound `γ`.
Proof: the generic coercivity on the covering torus of side `(n₀ + 2) N` (where `n₀ ≤ L (n₀ + 2) N`
and `2 ≤ (n₀ + 2) N`), and the descent of the kernel
(`gaugeAverageKernelOfTower_filter_torusReduce`, `TowerTorusReduce` at the lowest level read
`K - k + 1`, of side `≥ L N ≥ M₀`), of the averaging kernel and of the cell averages. -/
theorem TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ M₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯)
    (hP5 : TowerTorusReduce L M₀ 𝒯) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ r₀ * layerScale L k Ω c →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l)))
          (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ)
          (Cρ * (Fintype.card ι * (2 * Fintype.card ι + c₁)) * ε) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ))
          a γ := by
  obtain ⟨γ, ε₀, hγ, hε₀, hcell⟩ :=
    Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer φ hP2 hP3 hc₀ hc₁
      hr₀ ρ hCρ hρ hL ha
  refine ⟨γ, ε₀, hγ, hε₀, fun N K _ k Ω hgeom hkK hM₀ o ho ho' F hF U ε hε hε₁ hU ↦ ?_⟩
  have : NeZero ((n₀ + 2) * N) := ⟨Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne N)⟩
  have hNP : N ∣ (n₀ + 2) * N := Dvd.intro_left _ rfl
  have hK := towerSize_dvd_towerSize (L := L) hNP K
  have hgeom' := hgeom.filter_torusReduce hK
  have hNq : n₀ + 2 ≤ (n₀ + 2) * N := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  have hN : n₀ ≤ L * ((n₀ + 2) * N) :=
    (by omega : n₀ ≤ (n₀ + 2) * N).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hN2 : 2 ≤ (n₀ + 2) * N := (by omega : 2 ≤ n₀ + 2).trans hNq
  have hM₀' : M₀ ≤ towerSize L N (K - k + 1) := by
    refine hM₀.trans ?_
    rw [towerSize_eq]
    exact Nat.mul_le_mul_right _ ((pow_one L).symm.le.trans
      (Nat.pow_le_pow_right (NeZero.pos L) (by omega)))
  have hcorner : ∀ c,
      layerCorner L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c = c →
      0 < layer k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L ((n₀ + 2) * N) K)) ι,
      torusDist p.site c ≤ r₀ *
        layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c →
      ‖((φ (plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k (fun j ↦ univ.filter (torusReduce ι hK · ∈ Ω j)) c ^ 2 := by
    intro c hc hj p hp
    have hc' : layerCorner L k Ω (torusReduce ι hK c) = torusReduce ι hK c := by
      rw [← torusReduce_layerCorner hK hgeom.pow_dvd, hc]
    have hdist : torusDist (torusReduce ι hK p.site) (torusReduce ι hK c) ≤
        torusDist p.site c := by
      simpa only [torusDist_eq_dist] using
        (show ((SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N K))).dist
          (torusReduce ι hK p.site) (torusReduce ι hK c) : ℝ) ≤
          (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L ((n₀ + 2) * N) K))).dist p.site c by
            exact_mod_cast dist_torusReduce_le hK p.site c)
    rw [plaquetteHolonomy_comp_map (torusReduce ι hK) (torusReduce_single hK) U p]
    simp only [layerScale, layer_filter_torusReduce] at hp hj ⊢
    exact hU _ hc' hj _ (hdist.trans hp)
  obtain ⟨hM, hQ⟩ := hcell ((n₀ + 2) * N) K k _ hgeom' hkK hN hN2 o ho ho' F hF
    (fun l ↦ U ⟨torusReduce ι hK l.site, l.dir⟩) ε hε hε₁ hcorner
  rw [gaugeAverageKernelOfTower_filter_torusReduce hNP hP5 φ F hkK hM₀' Ω U ρ] at hM hQ
  exact ⟨hM.of_filter_torusReduce hK hgeom, hQ.of_filter_torusReduce hK hgeom⟩

/-- **Cell coercivity of the kernel of a tower on every periodic volume, from a global plaquette
bound** (the generic form of
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map`; the
tower hypotheses of
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette`): there are
`γ, ε₁ > 0` and `ϱ` (chosen after every hypothesis; the proof's `ϱ` is `2 r₀ L`) such that on every
torus with `M₀ ≤ L N`, for every depth, multiscale geometry separated by `ϱ`, choice of contours and
field whose plaquettes `p` are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `0 ≤ ε ≤ ε₁`, the
kernel of the tower is an averaging kernel within `Cρ d (2 d + c₁) L² ε` of the axial cell sum and
an averaging of the cells with lower bound `γ`. Proof: the local form at `L² ε` (`ε₁` is the local
form's smallness divided by `L²`); a plaquette within `r₀ ℓ(c)` of a corner `c` of a geometry
separated by `2 r₀ L` has scale at least `ℓ(c) / L` (`div_layerScale_sq_le_of_torusDist_le`). -/
theorem TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ M₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯)
    (hP5 : TowerTorusReduce L M₀ 𝒯) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l)))
          (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ)
          (Cρ * (Fintype.card ι * (2 * Fintype.card ι + c₁)) * (L ^ 2 * ε)) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ))
          a γ := by
  obtain ⟨γ, ε₀, hγ, hε₀, hcell⟩ :=
    hP2.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette φ hP3 hP5 hc₀ hc₁ hr₀ ρ
      hCρ hρ hL ha
  have hr0 : 0 ≤ r₀ := (Nat.cast_nonneg _).trans hr₀
  refine ⟨γ, ε₀ / (L : ℝ) ^ 2, 2 * r₀ * L, hγ, by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₁ hU ↦ ?_⟩
  refine hcell N K k Ω hgeom hkK hM₀ o ho ho' F hF U (L ^ 2 * ε)
    (by positivity) (by rwa [le_div_iff₀ (by positivity), mul_comm] at hε₁)
    (fun c _ _ p hp ↦ ?_)
  refine (hU p).trans ?_
  rw [torusDist_comm] at hp
  exact div_layerScale_sq_le_of_torusDist_le (by omega) hgeom.nested hsep hr0 le_rfl hp hε

/-- **The cell lower bound of the kernel of a tower on every periodic volume, from a global
plaquette bound** (the generic form of
`Multiscale.exists_isCellAverage_gaugeAverageKernel_of_plaquette_map`: the second conjunct of
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette`, at the same tower
hypotheses and the same order of constants). -/
theorem TowerNearIdentity.exists_isCellAverage_of_plaquette
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ M₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯)
    (hP5 : TowerTorusReduce L M₀ 𝒯) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω
          (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ))
        a γ := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
    hP2.exists_isAveragingKernel_and_isCellAverage_of_plaquette φ hP3 hP5 hc₀ hc₁ hr₀ ρ hCρ hρ
      hL ha
  exact ⟨γ, ε₁, ϱ, hγ, hε₁, fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₁' hU ↦
    (H N K k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₁' hU).2⟩

/-- **The frames of a tower are uniformly averaging** (`IsUniformAveragingFrame` at the frame
family `contourFrameOfTower` of the tower read through `φ`, the kernel
`gaugeAverageKernelOfTower`): under the tower hypotheses of
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette` there are `γ, ε₁ > 0`
and `ϱ` at which the family is uniformly averaging at `(M₀, a, γ, ε₁, ϱ, Cρ d (2 d + c₁) L²)`. -/
theorem TowerNearIdentity.isUniformAveragingFrame
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ M₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯)
    (hP5 : TowerTorusReduce L M₀ 𝒯) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ
        (Cρ * (Fintype.card ι * (2 * Fintype.card ι + c₁)) * L ^ 2)
        (fun N K F U j x ↦ contourFrameOfTower _ L N K F (fun j l ↦ φ (𝒯 N K U j l)) j x ρ) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
    hP2.exists_isAveragingKernel_and_isCellAverage_of_plaquette φ hP3 hP5 hc₀ hc₁ hr₀ ρ hCρ hρ
      hL ha
  refine ⟨γ, ε₁, ϱ, hγ, hε₁, fun N K _ k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₁' hU ↦ ?_⟩
  have h := H N K k Ω hgeom hkK hM₀ hsep o ho ho' F hF U ε hε hε₁' hU
  rw [mul_assoc _ ((L : ℝ) ^ 2) ε]
  exact h

open scoped ComplexOrder in
open Matrix in
/-- **Coarse-inverse entry decay for the kernel of a tower on every periodic volume and every union
of cells, from a global plaquette bound** (the generic form of
`Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map`; the tower
hypotheses of `TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette`): there
are `B₀ ≥ 0`, `β > 0`, `ϱ₀` and `ε₁ > 0` (chosen after every hypothesis) such that on every torus
with `M₀ ≤ L N`, for every depth, multiscale geometry separated by `ϱ₀`, choice of contours, field
whose plaquettes `p` are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `0 ≤ ε ≤ ε₁`, and every
union `S` of cells, the coarse operator `cornerGreenSq` of the cell kernel `Q` of the tower (at the
field `ρ ∘ φ ∘ U`) is invertible and
`‖(cornerGreenSq …)⁻¹ i j‖ √(ℓ(i)^{d+4}) √(ℓ(j)^{d+4}) ≤ B₀ e^{-β ρ_L(i, j)}` (`ρ_L` the layer
distance). Proof: `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` at the frames
of the tower (`TowerNearIdentity.isUniformAveragingFrame`). -/
theorem TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ M₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯)
    (hP5 : TowerTorusReduce L M₀ 𝒯) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ β ϱ₀ ε₁ : ℝ, 0 ≤ B₀ ∧ 0 < β ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))),
      (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      let Q := cellKernelMatrix L k Ω
        (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ)
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a) ∧
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l))) Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ :=
    hP2.isUniformAveragingFrame φ hP3 hP5 hc₀ hc₁ hr₀ ρ hCρ hρ hL ha
  exact hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ (by positivity) hCρ hρ hL ha

/-! ### The carrier's statement on `levelFieldN` as an instance -/

section Instances

/-- The carrier's
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_local_plaquette_map`
from `TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette` at the tower
`levelFieldN B L` (`towerNearIdentity_levelFieldN`, `towerCovariant_levelFieldN`,
`towerTorusReduce_levelFieldN 0`; the guard `0 ≤ L N` holds on every torus). -/
example (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε) ∧
        IsCellAverage L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a γ := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨γ, ε₁, hγ, hε₁, H⟩ :=
    TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette
      (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
      (towerTorusReduce_levelFieldN 0) (by positivity) (by positivity) hr₀ ρ hCρ hρ hL ha
  refine ⟨γ, ε₁, hγ, hε₁, fun N K _ k Ω hgeom hkK o ho ho' F hF U ε hε hε₁' hU ↦ ?_⟩
  have hk : (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (levelFieldN B L N K U) c x ρ :=
    funext fun c ↦ funext fun x ↦ gaugeAverageKernel_eq_gaugeAverageKernelOfTower F k Ω U c x ρ
  have hc : Cρ * gaugeAverageConst (Fintype.card ι) =
      Cρ * (Fintype.card ι * (2 * Fintype.card ι +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2))) := by
    simp only [gaugeAverageConst]
    ring
  rw [hk, hc]
  exact H N K k Ω hgeom hkK (Nat.zero_le _) o ho ho' F hF U ε hε hε₁' hU


/-- The carrier's
`Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map` (its
statement verbatim, by `type_of%`) from
`TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette` at the tower
`levelFieldN B L` (the guard `0 ≤ L N` holds on every torus). -/
example : type_of%
    @Multiscale.exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_plaquette_map := by
  intro ι κ _ _ _ _ B _ ρ Cρ hCρ hρ _ L _ hL a ha
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
    TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette
      (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
      (towerTorusReduce_levelFieldN 0) (by positivity) (by positivity) hr₀ ρ hCρ hρ hL ha
  refine ⟨γ, ε₁, ϱ, hγ, hε₁, fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU ↦ ?_⟩
  have hk : (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (levelFieldN B L N K U) c x ρ :=
    funext fun c ↦ funext fun x ↦ gaugeAverageKernel_eq_gaugeAverageKernelOfTower F k Ω U c x ρ
  have hc : Cρ * gaugeAverageConst (Fintype.card ι) =
      Cρ * (Fintype.card ι * (2 * Fintype.card ι +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2))) := by
    simp only [gaugeAverageConst]
    ring
  rw [hk, hc]
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hsep o ho ho' F hF U ε hε hε₁' hU

/-- The carrier's `Multiscale.exists_isCellAverage_gaugeAverageKernel_of_plaquette_map` (its
statement verbatim, by `type_of%`) from `TowerNearIdentity.exists_isCellAverage_of_plaquette` at
the tower `levelFieldN B L`. -/
example : type_of% @Multiscale.exists_isCellAverage_gaugeAverageKernel_of_plaquette_map := by
  intro ι κ _ _ _ _ B _ ρ Cρ hCρ hρ _ L _ hL a ha
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ :=
    TowerNearIdentity.exists_isCellAverage_of_plaquette
      (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
      (towerTorusReduce_levelFieldN 0) (by positivity) (by positivity) hr₀ ρ hCρ hρ hL ha
  refine ⟨γ, ε₁, ϱ, hγ, hε₁, fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU ↦ ?_⟩
  have hk : (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (levelFieldN B L N K U) c x ρ :=
    funext fun c ↦ funext fun x ↦ gaugeAverageKernel_eq_gaugeAverageKernelOfTower F k Ω U c x ρ
  rw [hk]
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hsep o ho ho' F hF U ε hε hε₁' hU

/-- The carrier's
`Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map` (its
statement verbatim, by `type_of%`) from
`TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette` at the tower
`levelFieldN A L`. -/
example : type_of%
    @Multiscale.exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map := by
  intro ι κ _ _ _ _ A _ ρ Cρ hCρ hρ _ L _ hL a ha
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨B₀, β, ϱ₀, ε₁, hB, hβ, hε₁, H⟩ :=
    TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette
      (MonoidHom.id (unitary A)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
      (towerTorusReduce_levelFieldN 0) (by positivity) (by positivity) hr₀ ρ hCρ hρ hL ha
  refine ⟨B₀, β, ϱ₀, ε₁, hB, hβ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU S hS ↦ ?_⟩
  have hk : (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (levelFieldN A L N K U) c x ρ :=
    funext fun c ↦ funext fun x ↦ gaugeAverageKernel_eq_gaugeAverageKernelOfTower F k Ω U c x ρ
  rw [hk]
  exact H N K k Ω hgeom hkK (Nat.zero_le _) hsep o ho ho' F hF U ε hε hε₁' hU S hS

end Instances

end LatticeGauge

/-- info:
'LatticeGauge.TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_local_plaquette

/-- info:
'LatticeGauge.TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity.exists_isAveragingKernel_and_isCellAverage_of_plaquette

/-- info:
'LatticeGauge.TowerNearIdentity.exists_isCellAverage_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity.exists_isCellAverage_of_plaquette

/-- info:
'LatticeGauge.TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity.exists_isUnit_and_norm_inv_cornerGreenSq_of_plaquette

/-- info:
'LatticeGauge.TowerNearIdentity.isUniformAveragingFrame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.TowerNearIdentity.isUniformAveragingFrame
