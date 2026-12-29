/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerMap
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernelOfTower

/-!
# The kernel of the average of gauge transformations on a tower map

The estimates of the kernel `Multiscale.gaugeAverageKernel` (T. Bałaban, CMP 98 (1985), 17,
(78)–(80); CMP 99 (1985), 389, (3.19)) that read its background tower, restated for the kernel
`Multiscale.gaugeAverageKernelOfTower` on the levels `j ↦ φ ∘ 𝒯 N K U j` of a `G`-valued tower map
`𝒯 : TowerMap ι G L`, read in a C*-algebra `B` through `φ : G →* unitary B`. Each statement
assumes only the properties of `𝒯` it reads (`TowerMap.lean`), with one surplus: `TowerCovariant`
also asks the covariance of the level `0`, which no statement reads (see below):

* gauge covariance (`TowerCovariant`): `averageStepOfTower_gaugeTransform`,
  `contourStepOfTower_gaugeTransform_map`, `contourFrameOfTower_gaugeTransform_map`;
* near-identity along the levels (`TowerNearIdentity`):
  `norm_contourFrameOfTower_sub_one_le_of_near_map`;
* both: `Multiscale.exists_norm_gaugeAverageKernelOfTower_sub_le_map` (the kernel is the axial
  transport up to one unitary and `Cρ d (2 d + c₁) ε₀`) and
  `Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer` (uniform cell
  coercivity from plaquette control near the positive-layer corners);
* descent from a covering torus on the levels of side at least `M₀` (`TowerTorusReduce`):
  `contourStepOfTower_comp_torusReduce`, `contourFrameOfTower_comp_torusReduce`,
  `Multiscale.gaugeAverageKernelOfTower_filter_torusReduce`.

The tower read is never its level `0`: a step from level `i` reads the level `i + 1`, and a frame
of depth `m ≤ K` reads the levels `K - m + 1, …, K`.

Each statement is the generic form of the carrier's statement on the averaged fields
`levelFieldN` named in its docstring; the tower `levelFieldN A L` has the three properties
(`towerNearIdentity_levelFieldN`, `towerCovariant_levelFieldN`, `towerTorusReduce_levelFieldN`).

The section `Instances` at the end derives each of the nine carrier statements from its generic
form at that tower (as `example`s).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι G A B : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra A]
  [CStarAlgebra B] {L N K : ℕ}

section Covariance

variable [NeZero L] [NeZero N] (o : List ι)

omit [Fintype ι] in
/-- **Covariance of one step on a tower** (assumes only `TowerCovariant L 𝒯`; the generic form of
`averageStep_gaugeTransform`): under a gauge transformation `u` of the finest field the step from
level `i` transforms by `φ ∘ u` at the embedded sites (`levelEmbedN`) of the sites of levels `i`
and `i + 1` of `x`. -/
theorem averageStepOfTower_gaugeTransform [Finite ι] {𝒯 : TowerMap ι G L}
    (h𝒯 : TowerCovariant L 𝒯) (φ : G →* unitary B) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (towerSize L N K)) → G)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    averageStepOfTower B L N K o (fun j l ↦ φ (𝒯 N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j l)) i x =
      φ (u (levelEmbedN L N K i (towerIndex L N K i x))) *
        averageStepOfTower B L N K o (fun j l ↦ φ (𝒯 N K U j l)) i x *
          (φ (u (levelEmbedN L N K (i + 1) (towerIndex L N K (i + 1) x))))⁻¹ := by
  have hV : (fun l ↦ φ (𝒯 N K (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u U) (i + 1) l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ φ (u (levelEmbedN L N K (i + 1) y))) (fun l ↦ φ (𝒯 N K U (i + 1) l)) := by
    rw [h𝒯 N K u U (i + 1) hi]
    exact map_gaugeTransform _ _ φ _ _
  have h := pathHolonomy_gaugeTransform
    (e := fun μ ↦ Pi.single μ (1 : ZMod (towerSize L N (i + 1))))
    (U := fun l ↦ φ (𝒯 N K U (i + 1) l)) (fun y ↦ φ (u (levelEmbedN L N K (i + 1) y)))
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))
  rw [pathEnd_averageStep o ho ho' hi x] at h
  have hc : φ (u (levelEmbedN L N K (i + 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)))) =
      φ (u (levelEmbedN L N K i (towerIndex L N K i x))) := by
    have e1 := levelGaugeN_succ (A := B) (L := L) (N := N) (K := K) (fun y ↦ φ (u y))
      (show i < K by omega) (towerIndex L N K i x)
    have e2 := levelGaugeN_eq (A := B) (fun y ↦ φ (u y)) (show i ≤ K by omega)
      (towerIndex L N K i x)
    have e3 := levelGaugeN_eq (A := B) (fun y ↦ φ (u y)) (show i + 1 ≤ K by omega)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    exact (e3.symm.trans e1.symm).trans e2
  simp only [averageStepOfTower]
  rw [hV, h]
  simp only [hc]

end Covariance

section ContourCovariance

variable [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **Covariance of one averaged step on a tower** (assumes only `TowerCovariant L 𝒯` and a
choice of contours; the generic form of `contourStep_gaugeTransform_map`): all the contours of a
choice join the same sites, so the represented averaged step transforms by `ρ ∘ φ ∘ u` at the
embedded sites of levels `i` and `i + 1` of `x`. -/
theorem contourStepOfTower_gaugeTransform_map {𝒯 : TowerMap ι G L} (h𝒯 : TowerCovariant L 𝒯)
    (φ : G →* unitary B) (hF : IsContourChoice F) (u : (ι → ZMod (towerSize L N K)) → G)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B →* unitary A) :
    contourStepOfTower A L N K F (fun j l ↦ φ (𝒯 N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j l)) i x ρ =
      (ρ (φ (u (levelEmbedN L N K i (towerIndex L N K i x)))) : A) *
        contourStepOfTower A L N K F (fun j l ↦ φ (𝒯 N K U j l)) i x ρ *
          (ρ ((φ (u (levelEmbedN L N K (i + 1) (towerIndex L N K (i + 1) x))))⁻¹) : A) := by
  simp only [contourStepOfTower, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  congr 1
  refine sum_congr rfl fun Γ hΓ ↦ ?_
  obtain ⟨o', ho, ho', rfl⟩ := mem_contourFamily.1 ((hF _).2 hΓ)
  have h := averageStepOfTower_gaugeTransform o' h𝒯 φ ho ho' u U hi x
  simp only [averageStepOfTower] at h
  rw [h, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul]

/-- **Covariance of the represented averaged contour variable on a tower** (assumes only
`TowerCovariant L 𝒯` and a choice of contours; the generic form of
`contourFrame_gaugeTransform_map`): the gauge at the embedded site of level `K - m` of `x` acts on
the left and the finest gauge at `x` on the right. -/
theorem contourFrameOfTower_gaugeTransform_map {𝒯 : TowerMap ι G L} (h𝒯 : TowerCovariant L 𝒯)
    (φ : G →* unitary B) (hF : IsContourChoice F) (u : (ι → ZMod (towerSize L N K)) → G)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {m : ℕ} (hm : m ≤ K)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B →* unitary A) :
    contourFrameOfTower A L N K F (fun j l ↦ φ (𝒯 N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j l)) m x ρ =
      (ρ (φ (u (levelEmbedN L N K (K - m) (towerIndex L N K (K - m) x)))) : A) *
        contourFrameOfTower A L N K F (fun j l ↦ φ (𝒯 N K U j l)) m x ρ *
          (ρ ((φ (u x))⁻¹) : A) := by
  induction m with
  | zero =>
    have e := congrFun (levelGaugeN_self (A := B) (L := L) (N := N) (K := K)
      (fun y ↦ φ (u y))) x
    have e' := levelGaugeN_eq (A := B) (fun y ↦ φ (u y)) (le_refl K) x
    have e'' : φ (u (levelEmbedN L N K K x)) = φ (u x) := e'.symm.trans e
    rw [contourFrameOfTower_zero, contourFrameOfTower_zero, Nat.sub_zero, towerIndex_self, e'',
      map_inv, mul_one, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  | succ m ih =>
    rw [contourFrameOfTower_succ, contourFrameOfTower_succ, ih (by omega),
      contourStepOfTower_gaugeTransform_map h𝒯 φ hF u U (by omega) x ρ]
    have e : K - (m + 1) + 1 = K - m := by omega
    rw [e, map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (((ρ (φ (u (levelEmbedN L N K (K - m)
      (towerIndex L N K (K - m) x)))))⁻¹ : unitary A) : A), ← Submonoid.coe_mul,
      inv_mul_cancel, OneMemClass.coe_one, one_mul]

end ContourCovariance

section Near

variable [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **The averaged contour variable on a tower near a small block** (assumes
`TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀` with `c₁ ≥ 0`, a choice of contours, `L ≥ 2` and
`n₀ ≤ L N`; the generic form of `norm_contourFrame_sub_one_le_of_near_map`): under the hypotheses
of the near-identity bound at `c`, `j ≤ K`, `a`, for `x` in the block of level `K - j` of `c` and
`m ≤ j`, the represented averaged contour variable of depth `m` is within
`Cρ (2 d² L^j a L^m + d c₁ L^{2m} a)` of `1`. -/
theorem norm_contourFrameOfTower_sub_one_le_of_near_map {𝒯 : TowerMap ι G L}
    (φ : G →* unitary B) {n₀ : ℕ} {c₀ c₁ r₀ : ℝ} (h𝒯 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀)
    (hc₁ : 0 ≤ c₁) (ρ : unitary B → unitary A) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : A) - 1‖ ≤ Cρ * ‖(u : B) - 1‖)
    (hF : IsContourChoice F) (hL : 2 ≤ L) (hN : n₀ ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {a : ℝ} (ha : 0 ≤ a) (hC : c₀ * ((L : ℝ) ^ (2 * j) * a) ≤ 1)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ r₀ * (L : ℝ) ^ j →
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤ a)
    (hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((φ (U l) : unitary B) : B) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * a)
    (x : ι → ZMod (towerSize L N K))
    (hx : towerIndex L N K (K - j) x = towerIndex L N K (K - j) c) {m : ℕ} (hm : m ≤ j) :
    ‖contourFrameOfTower A L N K F (fun i l ↦ φ (𝒯 N K U i l)) m x ρ - 1‖ ≤
      Cρ * (2 * Fintype.card ι ^ 2 * ((L : ℝ) ^ j * a) * (L : ℝ) ^ m +
        Fintype.card ι * c₁ * ((L : ℝ) ^ (2 * m) * a)) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  induction m with
  | zero =>
    rw [contourFrameOfTower_zero, sub_self, norm_zero]
    positivity
  | succ m ih =>
    rw [contourFrameOfTower_succ]
    refine (norm_mul_sub_one_le_of_norm_le_one
      (norm_contourStepOfTower_le_one F (fun i l ↦ φ (𝒯 N K U i l)) _ x ρ)).trans ?_
    have hstep := norm_contourStepOfTower_sub_one_le_map ρ hCρ hρ hF
      (fun i l ↦ φ (𝒯 N K U i l)) (t := K - j) (i := K - (m + 1))
      (by omega) (by omega) x (by positivity) fun l h1 h2 ↦
        h𝒯 N K hN U c j hjK a ha hC hp hfine _ (by omega) (by omega) l (h1.trans hx)
          (h2.trans hx)
    rw [show K - (K - (m + 1) + 1) = m by omega] at hstep
    have h2 := ih (by omega)
    refine (add_le_add hstep h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hCρ
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * m) * a := by positivity
    have hY0 : 0 ≤ (L : ℝ) ^ j * a := by positivity
    have f1 : 2 * (L : ℝ) ^ m ≤ (L : ℝ) ^ m * L := by
      have := pow_nonneg hL0 m
      nlinarith
    have f2 : 1 + (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have g1 := mul_le_mul_of_nonneg_left f1
      (by positivity : (0 : ℝ) ≤ Fintype.card ι ^ 2 * ((L : ℝ) ^ j * a))
    have g2 := mul_le_mul_of_nonneg_left f2
      (mul_nonneg (mul_nonneg hd0 hc₁) hX0 : (0 : ℝ) ≤ Fintype.card ι * c₁ *
        ((L : ℝ) ^ (2 * m) * a))
    rw [pow_succ (L : ℝ) m, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add (L : ℝ) (2 * m) 2]
    nlinarith

end Near

section TorusReduce

open Abelian

variable {P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)

omit [Fintype ι] in
/-- **The averaged steps on a tower commute with the reduction of the tori** (assumes only
`TowerTorusReduce L M₀ 𝒯` and that the level `i + 1` it reads has side at least `M₀`; the
generic form of `contourStep_comp_torusReduce`). -/
theorem contourStepOfTower_comp_torusReduce {M₀ : ℕ} {𝒯 : TowerMap ι G L}
    (h𝒯 : TowerTorusReduce L M₀ 𝒯) (φ : G →* unitary B) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {i : ℕ} (hi : i + 1 ≤ K)
    (hM₀ : M₀ ≤ towerSize L N (i + 1))
    (x : ι → ZMod (towerSize L P K)) (ρ : unitary B → unitary A) :
    contourStepOfTower A L P K F (fun j l ↦ φ (𝒯 P K
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) j l)) i x ρ =
      contourStepOfTower A L N K F (fun j l ↦ φ (𝒯 N K U j l)) i
        (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  have hoff : torusBlockOffset L (towerSize L P i) (towerIndex L P K (i + 1) x) =
      torusBlockOffset L (towerSize L N i)
        (towerIndex L N K (i + 1) (torusReduce ι (towerSize_dvd_towerSize h K) x)) := by
    rw [← torusReduce_towerIndex h hi]
    exact (torusBlockOffset_torusReduce (towerSize_dvd_towerSize h i) _).symm
  have hctr : torusReduce ι (towerSize_dvd_towerSize h (i + 1))
      (torusBlockCenter L (towerSize L P i) (towerIndex L P K i x)) =
      torusBlockCenter L (towerSize L N i)
        (towerIndex L N K i (torusReduce ι (towerSize_dvd_towerSize h K) x)) := by
    rw [← torusReduce_towerIndex h (by omega)]
    exact torusReduce_torusBlockCenter (towerSize_dvd_towerSize h i) _
  have hV := h𝒯 N P h K U (i + 1) hi hM₀
  simp only [contourStepOfTower]
  rw [hoff, hV]
  congr 1
  refine sum_congr rfl fun Γ _ ↦ ?_
  have hp := pathHolonomy_comp_map (torusReduce ι (towerSize_dvd_towerSize h (i + 1)))
    (torusReduce_single _) (fun l ↦ φ (𝒯 N K U (i + 1) l))
    (torusBlockCenter L (towerSize L P i) (towerIndex L P K i x)) Γ
  rw [hctr] at hp
  exact congrArg (fun u ↦ (ρ u : A)) hp

omit [Fintype ι] in
/-- **The averaged contour variables on a tower commute with the reduction of the tori** (assumes
only `TowerTorusReduce L M₀ 𝒯` and that the lowest level `K - j + 1` read by the depth `j` has
side at least `M₀`; the generic form of `contourFrame_comp_torusReduce`). -/
theorem contourFrameOfTower_comp_torusReduce {M₀ : ℕ} {𝒯 : TowerMap ι G L}
    (h𝒯 : TowerTorusReduce L M₀ 𝒯) (φ : G →* unitary B) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) {j : ℕ} (hj : j ≤ K)
    (hM₀ : M₀ ≤ towerSize L N (K - j + 1))
    (x : ι → ZMod (towerSize L P K)) (ρ : unitary B → unitary A) :
    contourFrameOfTower A L P K F (fun i l ↦ φ (𝒯 P K
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) i l)) j x ρ =
      contourFrameOfTower A L N K F (fun i l ↦ φ (𝒯 N K U i l)) j
        (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hmono : towerSize L N (K - (j + 1) + 1) ≤ towerSize L N (K - j + 1) := by
      rw [towerSize_eq, towerSize_eq]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L) (by omega))
    rw [contourFrameOfTower_succ, contourFrameOfTower_succ, ih (by omega) (hM₀.trans hmono),
      contourStepOfTower_comp_torusReduce h h𝒯 φ F U (by omega) hM₀ x ρ]

end TorusReduce

namespace Multiscale

section Kernel

variable {κ : Type*} [Fintype κ] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The kernel on a tower is the axial transport up to one unitary and `C ε₀`** (assumes
`TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀` and `TowerCovariant L 𝒯` with `c₁ ≥ 0` and `d ≤ r₀`, a
choice of contours, `L ≥ 2`, `n₀ ≤ L N`, `N ≥ 2` and `c₀ ε₀ ≤ 1`; the generic form of
`Multiscale.exists_norm_gaugeAverageKernel_sub_le_map`), `C = Cρ d (2 d + c₁)`: if the plaquettes
within `r₀ ℓ(c)` of the corner `c` of a cell are within `ε₀ ℓ(c)^{-2}` of `1` (read through `φ`),
there is one unitary `W` with `‖M c x - W T(x)‖ ≤ C ε₀` on the cell, `M` the kernel and `T` the
axial transport of `ρ ∘ φ ∘ U` from the corner. Proof: the axial gauge of the box of the cell in
`G` (`exists_cornerBoxAxialGauge`), the near-identity bound in that gauge
(`norm_contourFrameOfTower_sub_one_le_of_near_map`) and covariance
(`contourFrameOfTower_gaugeTransform_map`); `W` is the inverse of the represented gauge at the
embedded site of the block of the cell. -/
theorem exists_norm_gaugeAverageKernelOfTower_sub_le_map {𝒯 : TowerMap ι G L}
    (φ : G →* unitary B) {n₀ : ℕ} {c₀ c₁ r₀ : ℝ} (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀)
    (hP3 : TowerCovariant L 𝒯) (hc₁ : 0 ≤ c₁) (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [NeZero L] [NeZero N] {o : List ι}
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L) (hN : n₀ ≤ L * N)
    (hN2 : 2 ≤ N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : c₀ * ε₀ ≤ 1) {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ r₀ * layerScale L k Ω c →
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2) :
    ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ), ∀ x, layerCorner L k Ω x = c →
      ‖gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
            ((layerTransport o L k Ω (fun l ↦ ρ (φ (U l))) x : unitary _) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤
        Cρ * (Fintype.card ι * (2 * Fintype.card ι + c₁) * ε₀) := by
  obtain ⟨hL1, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := by omega
  have hjK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hscale : layerScale L k Ω c = (L : ℝ) ^ layer k Ω c := rfl
  have hℓR : (0 : ℝ) < (L : ℝ) ^ layer k Ω c := pow_pos (by exact_mod_cast hL0) _
  have hℓn : L ^ layer k Ω c < towerSize L N K := by
    refine lt_of_lt_of_eq ?_ (towerSize_eq (L := L) (N := N) K).symm
    calc L ^ layer k Ω c ≤ L ^ K := Nat.pow_le_pow_right hL0 hjK
      _ < L ^ K * N := by
          have := pow_pos hL0 K
          nlinarith
  -- the cell is the block of level `K - j`
  have hcell : ∀ x, layerCorner L k Ω x = c ↔
      towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c := by
    intro x
    rw [layerCorner_eq_iff hL0 hΩ hblock hc, towerIndex_eq_iff (by omega),
      show K - (K - layer k Ω c) = layer k Ω c by omega]
  -- the axial gauge of the box of the cell, in `G`
  obtain ⟨u, hu₁, hu⟩ := exists_cornerBoxAxialGauge ho ho' hℓn.le c U
  have hT : ∀ x, layerCorner L k Ω x = c → layerTransport o L k Ω U x = u x := fun x hx ↦ by
    have hTu : ∀ i : ι → Fin (L ^ layer k Ω c),
        cornerBoxTransport o U c i = u (cornerBoxSite c i) := fun i ↦ by
      have h := hu i
      rw [cornerBoxTransport_gaugeTransform ho ho', hu₁, one_mul, mul_inv_eq_one] at h
      exact h
    have hx' := cornerBoxSite_cellOffset hL0 hΩ hblock hc hx
    rw [← hx', layerTransport_cornerBoxSite U hL0 hLn hΩ hblock hc, hTu]
  -- the represented plaquettes
  have hmap : ∀ (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → G)
      (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (X l)) p =
        φ (plaquetteHolonomy (Pi.single · 1) X p) := fun X p ↦ by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy _ φ _ _).symm
  have hVp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p) :
            unitary B) : B) - 1‖ =
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ := fun p ↦ by
    rw [plaquetteHolonomy_gaugeTransform, map_mul, map_mul, map_inv]
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (φ (u p.site))⁻¹
      (φ (plaquetteHolonomy (Pi.single · 1) U p))
    rwa [inv_inv] at h
  have hbox : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U l)) p : unitary B) : B) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2 := fun p hp ↦ by
    rw [hmap, hVp]
    refine hU p ((torusDist_site_le_of_inCornerBox hp).trans ?_)
    rw [hscale]
    push_cast
    exact mul_le_mul_of_nonneg_right hr₀ (by positivity)
  have hu' : ∀ i : ι → Fin (L ^ layer k Ω c), cornerBoxTransport o (fun l ↦ φ
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l)) c i = 1 :=
    fun i ↦ by
      rw [← map_one φ, ← hu i]
      exact (map_pathHolonomy _ φ _ _).symm
  -- the fine links inside the cell in the axial gauge
  have hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - layer k Ω c) l.site = towerIndex L N K (K - layer k Ω c) c →
      towerIndex L N K (K - layer k Ω c) (l.site + Pi.single l.dir 1) =
        towerIndex L N K (K - layer k Ω c) c →
      ‖((φ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) :
          unitary B) : B) - 1‖ ≤
        Fintype.card ι * (L : ℝ) ^ layer k Ω c * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) := by
    intro l h1 h2
    have hs1 := cornerBoxSite_cellOffset hL0 hΩ hblock hc ((hcell l.site).2 h1)
    have hs2 := cornerBoxSite_cellOffset hL0 hΩ hblock hc ((hcell _).2 h2)
    have hlt : (cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 < L ^ layer k Ω c := by
      have e := congrFun hs2 l.dir
      have e1 := congrFun hs1 l.dir
      simp only [cornerBoxSite, Pi.add_apply, Pi.single_eq_same] at e e1
      have e' : (((cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir : ℕ)) :
          ZMod (towerSize L N K)) =
          (((cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 : ℕ) : ZMod (towerSize L N K)) := by
        push_cast
        linear_combination e - e1
      have h2lt : (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir : ℕ) <
          towerSize L N K := (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir).2.trans hℓn
      have h1lt : (cellOffset hL0 k Ω c l.site l.dir : ℕ) + 1 < towerSize L N K :=
        lt_of_le_of_lt (cellOffset hL0 k Ω c l.site l.dir).2 hℓn
      have e'' := congrArg ZMod.val e'
      rw [ZMod.val_natCast_of_lt h2lt, ZMod.val_natCast_of_lt h1lt] at e''
      have h3 := (cellOffset hL0 k Ω c (l.site + Pi.single l.dir 1) l.dir).2
      omega
    have hl : l = ⟨cornerBoxSite c (cellOffset hL0 k Ω c l.site), l.dir⟩ := by rw [hs1]
    rw [hl]
    have hδ : 0 ≤ ε₀ / layerScale L k Ω c ^ 2 := by rw [hscale]; positivity
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hbox hδ hu' _ hlt
    rw [hscale] at h
    exact_mod_cast h
  -- the contour variable in the axial gauge, and covariance
  have hLa : (L : ℝ) ^ (2 * layer k Ω c) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) = ε₀ := by
    rw [pow_mul']
    field_simp
  refine ⟨(ρ (φ (u (levelEmbedN L N K (K - layer k Ω c)
    (towerIndex L N K (K - layer k Ω c) c)))))⁻¹, fun x hx ↦ ?_⟩
  have hxt := (hcell x).1 hx
  have hframe := norm_contourFrameOfTower_sub_one_le_of_near_map
    (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (F := F) φ hP2 hc₁ ρ hCρ hρ hF hL hN
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c hjK
    (by positivity) (by rw [hLa]; exact hC) (fun p hp ↦ by
      rw [hVp]
      have h := hU p (by rw [hscale]; exact hp)
      rwa [hscale] at h) hfine x hxt le_rfl
  have hcov := contourFrameOfTower_gaugeTransform_map
    (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) hP3 φ hF u U hjK x ρ
  rw [hxt] at hcov
  simp only [map_inv] at hcov
  set g₀ := ρ (φ (u (levelEmbedN L N K (K - layer k Ω c)
    (towerIndex L N K (K - layer k Ω c) c)))) with hg₀
  set fu := contourFrameOfTower _ L N K F (fun j l ↦ φ (𝒯 N K
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) j l))
      (layer k Ω c) x ρ with hfu
  have hM : contourFrameOfTower _ L N K F (fun j l ↦ φ (𝒯 N K U j l)) (layer k Ω c) x ρ =
      (g₀⁻¹ : unitary _) * fu * (ρ (φ (u x)) : unitary _) := by
    rw [hcov]
    simp only [mul_assoc]
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one, ← mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  have hTρ : layerTransport o L k Ω (fun l ↦ ρ (φ (U l))) x = ρ (φ (u x)) := by
    exact (map_pathHolonomy U (ρ.comp φ) _ _).symm.trans (congrArg (ρ.comp φ) (hT x hx))
  rw [gaugeAverageKernelOfTower, hTρ, hM]
  have e : (g₀⁻¹ : unitary _) * fu * (ρ (φ (u x)) : unitary _) -
      ((g₀⁻¹ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        (ρ (φ (u x)) : unitary _) =
      (g₀⁻¹ : unitary _) * (fu - 1) * (ρ (φ (u x)) : unitary _) := by
    rw [mul_sub, mul_one, sub_mul]
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  refine hframe.trans (le_of_eq ?_)
  refine congrArg (Cρ * ·) ?_
  have hℓ0 : ((L : ℝ) ^ layer k Ω c) ≠ 0 := hℓR.ne'
  rw [pow_mul']
  field_simp

end Kernel

section KernelReduce

open Abelian

variable {κ : Type*} [Fintype κ] {P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)

/-- **The kernel on the tower of a pulled-back field is the kernel read at the images** (assumes
only `TowerTorusReduce L M₀ 𝒯` and that the level `K - k + 1`, the lowest read by a geometry of
depth `k`, has side at least `M₀`; the generic form of
`Multiscale.gaugeAverageKernel_filter_torusReduce`). -/
theorem gaugeAverageKernelOfTower_filter_torusReduce {M₀ : ℕ} {𝒯 : TowerMap ι G L}
    (h𝒯 : TowerTorusReduce L M₀ 𝒯) (φ : G →* unitary B) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {k : ℕ} (hkK : k ≤ K) (hM₀ : M₀ ≤ towerSize L N (K - k + 1))
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    (fun c x ↦ gaugeAverageKernelOfTower L P K F k
        (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j))
        (fun j l ↦ φ (𝒯 P K (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site,
          l.dir⟩) j l)) c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l))
        (torusReduce ι (towerSize_dvd_towerSize h K) c)
        (torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  funext c x
  have hmono : towerSize L N (K - k + 1) ≤
      towerSize L N (K - layer k Ω (torusReduce ι (towerSize_dvd_towerSize h K) c) + 1) := by
    rw [towerSize_eq, towerSize_eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L)
      (by have := layer_le k Ω (torusReduce ι (towerSize_dvd_towerSize h K) c); omega))
  simp only [gaugeAverageKernelOfTower]
  rw [layer_filter_torusReduce,
    contourFrameOfTower_comp_torusReduce h h𝒯 φ F U ((layer_le k Ω _).trans hkK)
      (hM₀.trans hmono) _ ρ]

end KernelReduce

section CellAverage

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Uniform cell coercivity of the kernel on a tower** (assumes `TowerNearIdentity L φ 𝒯 n₀ c₀ c₁
r₀` and `TowerCovariant L 𝒯` with `c₀, c₁ ≥ 0` and `d ≤ r₀`, `L ≥ 2`; on the tori with
`n₀ ≤ L N` and `N ≥ 2`; the generic form of
`Multiscale.exists_isCellAverage_gaugeAverageKernel_map_of_pos_layer`): there are `γ₁, ε₁ > 0`,
chosen before the torus, depth, geometry, contours and field (the statement chooses them after
every hypothesis and does not export their independence of `𝒯`, `φ`, `n₀`, `r₀`, `ρ`, `L`; the
proof's choice reads `d`, `a`, `Cρ`, `c₀`, `c₁`), such that for every torus, depth, multiscale
geometry, choice of contours and field whose plaquettes within `r₀ ℓ(c)` of each positive-layer
corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`, `ε₀ ≤ ε₁`, the kernel is an averaging kernel within
`Cρ d (2 d + c₁) ε₀` of the axial cell sum and an averaging of the cells with lower bound `γ₁`. -/
theorem exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer
    {𝒯 : TowerMap ι G L} (φ : G →* unitary B) {n₀ : ℕ} {c₀ c₁ r₀ : ℝ}
    (hP2 : TowerNearIdentity L φ 𝒯 n₀ c₀ c₁ r₀) (hP3 : TowerCovariant L 𝒯) (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hr₀ : (Fintype.card ι : ℝ) ≤ r₀)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → n₀ ≤ L * N → 2 ≤ N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ r₀ * layerScale L k Ω c →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l)))
          (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ)
          (Cρ * (Fintype.card ι * (2 * Fintype.card ι + c₁)) * ε₀) ∧
        IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ))
          a γ₁ := by
  set d := Fintype.card ι
  set mm := min (2 / (d : ℝ)) a
  have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hmm : 0 < mm := lt_min (by positivity) ha
  set γ₁ := cellBound d (1 / 2) a 0 / 4
  have hγ₁ : 0 < γ₁ := div_pos (cellBound_one_pos ha) (by norm_num)
  set Cd := Cρ * (d * (2 * d + c₁))
  have hCd : 0 ≤ Cd := by positivity
  set ε₁ := min (min 1 (mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)))) (1 / (c₀ + 1))
  have hε₁ : 0 < ε₁ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨γ₁, ε₁, hγ₁, hε₁, fun N K _ k Ω hgeom hkK hN hN2 o ho ho' F hF U ε₀ hε₀ hε₀1 hU ↦ ?_⟩
  have hε1 : ε₀ ≤ 1 := hε₀1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε₀ ≤ mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)) :=
    hε₀1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε₀ ≤ 1 / (c₀ + 1) := hε₀1.trans (min_le_right _ _)
  have hC : c₀ * ε₀ ≤ 1 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < c₀ + 1)] at hε3
    nlinarith
  have hM : IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (fun j l ↦ φ (𝒯 N K U j l)) c x ρ)
      (Cd * ε₀) := by
    refine ⟨fun c x ↦ norm_gaugeAverageKernelOfTower_le_one F k Ω _ c x ρ, fun c hc ↦ ?_⟩
    by_cases h0 : layer k Ω c = 0
    · refine ⟨1, fun x hx ↦ ?_⟩
      have hlx : layer k Ω x = 0 := by
        rw [← layer_layerCorner hgeom.one_le hgeom.nested hgeom.block x, hx, h0]
      have hxx : layerCorner L k Ω x = x := by
        ext μ
        simp [layerCorner, hlx, blockCorner]
      have hxc : x = c := hxx.symm.trans hx
      subst x
      have ht : layerTransport o L k Ω (fun l ↦ ρ (φ (U l))) c = 1 := by
        have he : (fun μ ↦ (((c μ - layerCorner L k Ω c μ).val : ℕ) : ℤ)) = 0 := by
          funext μ
          simp [hc]
        rw [layerTransport, he, axialWord_zero, pathHolonomy_nil]
      rw [gaugeAverageKernelOfTower, h0, contourFrameOfTower_zero, ht]
      simp only [OneMemClass.coe_one, one_mul, sub_self, norm_zero]
      exact mul_nonneg hCd hε₀
    · simpa only [Cd, mul_assoc] using
        exists_norm_gaugeAverageKernelOfTower_sub_le_map φ hP2 hP3 hc₁ hr₀ ρ hCρ hρ hF hgeom
          hkK hL hN hN2 ho ho' hε₀ hC hc (hU c hc (Nat.pos_of_ne_zero h0))
  have hQU : ∀ c, layerCorner L k Ω c = c → ∀ p,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε₀ / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    by_cases h0 : layer k Ω c = 0
    · obtain ⟨j, -, hj, -⟩ := hp
      simp only [h0, pow_zero] at hj
      omega
    · have hp' : torusDist p.site c ≤ r₀ * layerScale L k Ω c := by
        refine (torusDist_site_le_of_inCornerBox hp).trans ?_
        rw [layerScale]
        push_cast
        exact mul_le_mul_of_nonneg_right hr₀ (by positivity)
      have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
          ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
        rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
        exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
      rw [he]
      exact (hρ _).trans ((mul_le_mul_of_nonneg_left
        (hU c hc (Nat.pos_of_ne_zero h0) p hp') hCρ).trans_eq (by ring))
  have hQ := hM.isCellAverage hgeom ho ho' (mul_nonneg hCρ hε₀) hQU
    (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
  have hγ : γ₁ ≤ cellBound d (1 / 2) a (Cρ * ε₀) / 2 - a * (Cd * ε₀) ^ 2 := by
    have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    have h2 : ε₀ ^ 2 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1) ≤ mm / 8 := by
      have := mul_le_mul_of_nonneg_right (hsq.trans hε2) (by positivity :
        (0 : ℝ) ≤ 8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have h4 : 0 ≤ (d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 := by positivity
    have h5 : 0 ≤ ε₀ ^ 2 := sq_nonneg _
    have key : (d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2 ≤ mm / 8 := by
      rw [mul_pow]
      nlinarith
    calc γ₁ = mm / 8 := by simp only [γ₁, cellBound, mm]; ring
      _ ≤ mm / 4 - ((d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2) := by linarith
      _ = cellBound d (1 / 2) a (Cρ * ε₀) / 2 - a * (Cd * ε₀) ^ 2 := by
          simp only [cellBound, mm]; ring
  exact ⟨hM, hQ.mono hγ⟩

end CellAverage

end Multiscale

/-! ### The carrier's statements on `levelFieldN` as instances

Each statement of the carrier on the averaged fields `levelFieldN` that this file restates
follows from its generic form at the tower `levelFieldN A L`, read through `MonoidHom.id`, with
`towerNearIdentity_levelFieldN`, `towerCovariant_levelFieldN` and `towerTorusReduce_levelFieldN`
at the guard `0`. The examples compile the nine derivations; each restates the carrier's
statement. -/

section Instances

/-- `averageStep_gaugeTransform` from `averageStepOfTower_gaugeTransform`. -/
example [NeZero L] [NeZero N] (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    averageStep A L N K o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i x =
      levelGaugeN A L N K u i (towerIndex L N K i x) * averageStep A L N K o U i x *
        (levelGaugeN A L N K u (i + 1) (towerIndex L N K (i + 1) x))⁻¹ := by
  rw [levelGaugeN_eq u (show i ≤ K by omega), levelGaugeN_eq u hi]
  exact averageStepOfTower_gaugeTransform o (towerCovariant_levelFieldN (A := A))
    (MonoidHom.id _) ho ho' u U hi x

/-- `contourStep_gaugeTransform_map` from `contourStepOfTower_gaugeTransform_map`. -/
example [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (u : (ι → ZMod (towerSize L N K)) → unitary B)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B →* unitary A) :
    contourStep A L N K F
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i x ρ =
      (ρ (levelGaugeN B L N K u i (towerIndex L N K i x)) : A) *
        contourStep A L N K F U i x ρ *
          (ρ ((levelGaugeN B L N K u (i + 1) (towerIndex L N K (i + 1) x))⁻¹) : A) := by
  rw [levelGaugeN_eq u (show i ≤ K by omega), levelGaugeN_eq u hi]
  exact contourStepOfTower_gaugeTransform_map (towerCovariant_levelFieldN (A := B))
    (MonoidHom.id _) hF u U hi x ρ

/-- `contourFrame_gaugeTransform_map` from `contourFrameOfTower_gaugeTransform_map`. -/
example [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (u : (ι → ZMod (towerSize L N K)) → unitary B)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {m : ℕ} (hm : m ≤ K)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B →* unitary A) :
    contourFrame A L N K F
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) m x ρ =
      (ρ (levelGaugeN B L N K u (K - m) (towerIndex L N K (K - m) x)) : A) *
        contourFrame A L N K F U m x ρ * (ρ ((u x)⁻¹) : A) := by
  rw [levelGaugeN_eq u (show K - m ≤ K by omega), contourFrame_eq_contourFrameOfTower,
    contourFrame_eq_contourFrameOfTower]
  exact contourFrameOfTower_gaugeTransform_map (towerCovariant_levelFieldN (A := B))
    (MonoidHom.id _) hF u U hm x ρ

/-- `norm_contourFrame_sub_one_le_of_near_map` from
`norm_contourFrameOfTower_sub_one_le_of_near_map`. -/
example [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (ρ : unitary B → unitary A) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : A) - 1‖ ≤ Cρ * ‖(u : B) - 1‖)
    (hF : IsContourChoice F) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary B) : B) - 1‖ ≤ a)
    (hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((V l : unitary B) : B) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * a)
    (x : ι → ZMod (towerSize L N K))
    (hx : towerIndex L N K (K - j) x = towerIndex L N K (K - j) c) {m : ℕ} (hm : m ≤ j) :
    ‖contourFrame A L N K F V m x ρ - 1‖ ≤
      Cρ * (2 * Fintype.card ι ^ 2 * ((L : ℝ) ^ j * a) * (L : ℝ) ^ m +
        2 * Fintype.card ι * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * m) * a)) := by
  have h := norm_contourFrameOfTower_sub_one_le_of_near_map (A := A) (F := F)
    (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) (by positivity) ρ hCρ hρ hF hL
    hN V c hjK ha (by rw [hLa]; linarith) hp hfine x hx hm
  rw [contourFrame_eq_contourFrameOfTower]
  refine h.trans (le_of_eq ?_)
  ring

/-- `contourStep_comp_torusReduce` from `contourStepOfTower_comp_torusReduce`. -/
example {P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {i : ℕ} (hi : i + 1 ≤ K)
    (x : ι → ZMod (towerSize L P K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    contourStep A L P K F
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) i x ρ =
      contourStep A L N K F U i (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  rw [contourStep_eq_contourStepOfTower, contourStep_eq_contourStepOfTower]
  exact contourStepOfTower_comp_torusReduce h (towerTorusReduce_levelFieldN 0) (MonoidHom.id _)
    F U hi (Nat.zero_le _) x ρ

/-- `contourFrame_comp_torusReduce` from `contourFrameOfTower_comp_torusReduce`. -/
example {P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {K : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) {j : ℕ} (hj : j ≤ K)
    (x : ι → ZMod (towerSize L P K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    contourFrame A L P K F
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) j x ρ =
      contourFrame A L N K F U j (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  rw [contourFrame_eq_contourFrameOfTower, contourFrame_eq_contourFrameOfTower]
  exact contourFrameOfTower_comp_torusReduce h (towerTorusReduce_levelFieldN 0) (MonoidHom.id _)
    F U hj (Nat.zero_le _) x ρ

end Instances

namespace Multiscale

section Instances

/-- `Multiscale.exists_norm_gaugeAverageKernel_sub_le_map` from
`Multiscale.exists_norm_gaugeAverageKernelOfTower_sub_le_map`. -/
example {κ : Type*} [Fintype κ] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [NeZero L] [NeZero N] {o : List ι}
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2) :
    ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ), ∀ x, layerCorner L k Ω x = c →
      ‖gaugeAverageKernel L N K F k Ω U c x ρ -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
            ((layerTransport o L k Ω (ρ ∘ U) x : unitary _) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤
        Cρ * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) := by
  have hN2 : 2 ≤ N := by
    have hL0 : 0 < L := by omega
    have h1 : L * 1 < L * N := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨W, hW⟩ := exists_norm_gaugeAverageKernelOfTower_sub_le_map
    (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
    (by positivity) hr₀ ρ hCρ hρ hF hgeom hkK hL hN hN2 ho ho' hε₀ (by linarith) hc hU
  refine ⟨W, fun x hx ↦ ?_⟩
  rw [gaugeAverageKernel_eq_gaugeAverageKernelOfTower]
  refine (hW x hx).trans_eq ?_
  ring

/-- `Multiscale.gaugeAverageKernel_filter_torusReduce` from
`Multiscale.gaugeAverageKernelOfTower_filter_torusReduce`. -/
example {κ : Type*} [Fintype κ] {P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {K k : ℕ} (hkK : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      by exact fun u ↦ u) :
    (fun c x ↦ gaugeAverageKernel L P K F k
        (fun j ↦ univ.filter (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) · ∈ Ω j))
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) c x ρ) =
      fun c x ↦ gaugeAverageKernel L N K F k Ω U
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) c)
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x) ρ := by
  simp only [gaugeAverageKernel_eq_gaugeAverageKernelOfTower]
  exact gaugeAverageKernelOfTower_filter_torusReduce h (towerTorusReduce_levelFieldN 0)
    (MonoidHom.id _) F hkK (Nat.zero_le _) Ω U ρ

/-- `Multiscale.exists_isCellAverage_gaugeAverageKernel_map_of_pos_layer` from
`Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer`. -/
example (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε₀) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a
          γ₁ := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hr₀ : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  obtain ⟨γ₁, ε₁, hγ₁, hε₁, H⟩ := exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer
    (MonoidHom.id (unitary B)) (towerNearIdentity_levelFieldN hL) towerCovariant_levelFieldN
    (by positivity) (by positivity) hr₀ ρ hCρ hρ hL ha
  refine ⟨γ₁, ε₁, hγ₁, hε₁, fun N K _ k Ω hgeom hkK hN o ho ho' F hF U ε₀ hε₀ hε₀1 hU ↦ ?_⟩
  have hN2 : 2 ≤ N := by
    have hL0 : 0 < L := by omega
    have h1 : L * 1 < L * N := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hk : (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) =
      fun c x ↦ gaugeAverageKernelOfTower L N K F k Ω (levelFieldN B L N K U) c x ρ :=
    funext fun c ↦ funext fun x ↦ gaugeAverageKernel_eq_gaugeAverageKernelOfTower F k Ω U c x ρ
  have hc : Cρ * gaugeAverageConst (Fintype.card ι) =
      Cρ * (Fintype.card ι * (2 * Fintype.card ι +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2))) := by
    simp only [gaugeAverageConst]
    ring
  rw [hk, hc]
  exact H N K k Ω hgeom hkK hN hN2 o ho ho' F hF U ε₀ hε₀ hε₀1 hU

end Instances

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.averageStepOfTower_gaugeTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageStepOfTower_gaugeTransform

/-- info:
'LatticeGauge.contourStepOfTower_gaugeTransform_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourStepOfTower_gaugeTransform_map

/-- info:
'LatticeGauge.contourFrameOfTower_gaugeTransform_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_gaugeTransform_map

/-- info:
'LatticeGauge.norm_contourFrameOfTower_sub_one_le_of_near_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_contourFrameOfTower_sub_one_le_of_near_map

/-- info:
'LatticeGauge.contourStepOfTower_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourStepOfTower_comp_torusReduce

/-- info:
'LatticeGauge.contourFrameOfTower_comp_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_comp_torusReduce

/-- info:
'LatticeGauge.Multiscale.exists_norm_gaugeAverageKernelOfTower_sub_le_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_gaugeAverageKernelOfTower_sub_le_map

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernelOfTower_filter_torusReduce'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernelOfTower_filter_torusReduce

/-- info:
'LatticeGauge.Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isCellAverage_gaugeAverageKernelOfTower_map_of_pos_layer
