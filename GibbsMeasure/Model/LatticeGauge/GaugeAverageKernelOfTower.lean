/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel

/-!
# The average of gauge transformations on a given background tower

The contour variables of T. Bałaban, CMP 98 (1985), 17, (52)–(53) and CMP 99 (1985), 389, (3.19)
transport along the contours by the averaged fields `Ū^j` of the levels. `averageStep`,
`averageFrame`, `contourStep`, `contourFrame` and `Multiscale.gaugeAverageKernel` read them from
`levelFieldN`, the tower of the double-contour average (0.4) of CMP 109 (1987), 249. Here the
background tower `V j` of the levels is an argument:

* `averageStepOfTower`, `averageFrameOfTower`: the step and the contour variable along one axial
  word, transported by `V`;
* `contourStepOfTower`, `contourFrameOfTower`, `Multiscale.gaugeAverageKernelOfTower`: the means
  over a choice of contours, each transport represented by `ρ` before the mean;
* the objects on `levelFieldN` are the instances at `V = levelFieldN B L N K U`
  (`averageStep_eq_averageStepOfTower`, `averageFrame_eq_averageFrameOfTower`,
  `contourStep_eq_contourStepOfTower`, `contourFrame_eq_contourFrameOfTower`,
  `Multiscale.gaugeAverageKernel_eq_gaugeAverageKernelOfTower`);
* the statements whose proofs read only the links of `V`: the recursion of the frames, the
  axial-word identities (`contourStepOfTower_axialWord`, `contourFrameOfTower_axialWord_map`,
  `gaugeAverageKernelOfTower_axialWord_map`), the contraction bounds
  (`norm_contourFrameOfTower_le_one`, `norm_gaugeAverageKernelOfTower_le_one`) and the step bound
  from links within `η` of `1` in a block (`norm_averageStepOfTower_sub_one_le`,
  `norm_contourStepOfTower_sub_one_le_map`).

Gauge covariance, the near-identity bound along the levels and the descent from a covering torus
read properties of the tower itself (at `levelFieldN`: `levelFieldN_gaugeTransform`,
`norm_levelFieldN_sub_one_le_of_near`, `levelFieldN_comp_torusReduce`). The statements that read
them are in `GaugeAverageKernelTowerMap.lean`, on a generic tower map `𝒯 : TowerMap ι G L` with
the properties `TowerCovariant`, `TowerNearIdentity` and `TowerTorusReduce` (`TowerMap.lean`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

section Axial

variable (o : List ι)

variable (A L N K) in
/-- **One step of the contour variable on a background tower** `V`: the transport by the field
`V (i + 1)` of level `i + 1` from the centre of the block of level `i` of `x` to the site of
level `i + 1` of `x`, along the axial word of the order `o` (T. Bałaban, CMP 98 (1985), 17,
(52)–(53), with `Ū^{K-i-1}` replaced by `V (i + 1)`). -/
noncomputable def averageStepOfTower
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A)
    (i : ℕ) (x : ι → ZMod (towerSize L N K)) : unitary A :=
  pathHolonomy (Pi.single · 1) (V (i + 1))
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))

/-- `averageStep` is the step on the tower `levelFieldN` of the field. -/
theorem averageStep_eq_averageStepOfTower
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    averageStep A L N K o U i x = averageStepOfTower A L N K o (levelFieldN A L N K U) i x :=
  rfl

variable (A L N K) in
/-- **The contour variable of depth `m` on a background tower** `V` (CMP 98 (52)–(53),
CMP 99 (3.19)): the product of the steps `averageStepOfTower` from level `K - m` down to the finest
level `K`. -/
noncomputable def averageFrameOfTower
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) :
    ℕ → (ι → ZMod (towerSize L N K)) → unitary A
  | 0 => fun _ ↦ 1
  | m + 1 => fun x ↦ averageStepOfTower A L N K o V (K - (m + 1)) x * averageFrameOfTower V m x

omit [Fintype ι] in
@[simp]
theorem averageFrameOfTower_zero
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A)
    (x : ι → ZMod (towerSize L N K)) : averageFrameOfTower A L N K o V 0 x = 1 :=
  rfl

omit [Fintype ι] in
theorem averageFrameOfTower_succ
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    averageFrameOfTower A L N K o V (m + 1) x =
      averageStepOfTower A L N K o V (K - (m + 1)) x * averageFrameOfTower A L N K o V m x :=
  rfl

/-- `averageFrame` is the contour variable on the tower `levelFieldN` of the field. -/
theorem averageFrame_eq_averageFrameOfTower
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    averageFrame A L N K o U m x = averageFrameOfTower A L N K o (levelFieldN A L N K U) m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [averageFrame_succ, averageFrameOfTower_succ, ih]; rfl

end Axial

section Inside

variable [NeZero L] [NeZero N] {o : List ι}

/-- **A step along small links of the tower is small**: if the links of level `i + 1` of `V` with
both ends in the block of level `t ≤ i` of `x` are within `η` of `1`, the step from level `i` of
`x` is within `d L η` of `1`. -/
theorem norm_averageStepOfTower_sub_one_le (ho : o.Nodup)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) {t i : ℕ}
    (hti : t ≤ i) (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      towerIndex L N (i + 1) t l.site = towerIndex L N K t x →
      towerIndex L N (i + 1) t (l.site + Pi.single l.dir 1) = towerIndex L N K t x →
      ‖((V (i + 1) l : unitary A) : A) - 1‖ ≤ η) :
    ‖((averageStepOfTower A L N K o V i x : unitary A) : A) - 1‖ ≤ Fintype.card ι * L * η := by
  rw [averageStepOfTower]
  refine (norm_pathHolonomy_sub_one_le (η := η) fun l hl ↦ ?_).trans ?_
  · obtain ⟨h1, h2⟩ := towerIndex_of_mem_pathLinks_averageStep ho hti hi x hl
    exact h l h1 h2
  · have hlen := length_axialWord_le ho (L := L)
      (fun ν ↦ natAbs_torusBlockOffset_le (towerIndex L N K (i + 1) x) ν)
    have h' : ((axialWord o (torusBlockOffset L (towerSize L N i)
        (towerIndex L N K (i + 1) x))).length : ℝ) ≤ Fintype.card ι * L := by
      exact_mod_cast hlen
    exact mul_le_mul_of_nonneg_right h' hη

end Inside

section ContourFrame

variable (F : (ι → ℤ) → Finset (List (ι × Bool)))

variable (A L N K) in
/-- **One step of the contour variable on a background tower, averaged over a choice of
contours** (T. Bałaban, CMP 99 (1985), 389, (3.19); CMP 109 (1987), 249, (0.4), (0.11)): the
mean over the contours `Γ ∈ F_n` from the centre of the block of level `i` of `x` to the site of
level `i + 1` of `x`, `n` its offset, of the transports by the field `V (i + 1)` of level `i + 1`,
represented by `ρ` before taking the mean. -/
noncomputable def contourStepOfTower {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (i : ℕ) (x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) : A :=
  ((#(F (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) : ℝ))⁻¹ •
    ∑ Γ ∈ F (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)),
      ((ρ (pathHolonomy (Pi.single · 1) (V (i + 1))
        (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)) Γ) : unitary A) : A)

/-- `contourStep` is the averaged step on the tower `levelFieldN` of the field. -/
theorem contourStep_eq_contourStepOfTower {B : Type*} [CStarAlgebra B]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (i : ℕ)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B → unitary A) :
    contourStep A L N K F U i x ρ = contourStepOfTower A L N K F (levelFieldN B L N K U) i x ρ :=
  rfl

variable (A L N K) in
/-- **The contour variable of depth `m` on a background tower, averaged over a choice of
contours**: the product of the averaged steps `contourStepOfTower` from level `K - m` down to the
finest level `K`. Each transport is represented before averaging. -/
noncomputable def contourFrameOfTower {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (m : ℕ) (x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) : A :=
  match m with
  | 0 => 1
  | m + 1 => contourStepOfTower A L N K F V (K - (m + 1)) x ρ * contourFrameOfTower V m x ρ

omit [Fintype ι] in
@[simp]
theorem contourFrameOfTower_zero {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (x : ι → ZMod (towerSize L N K)) {ρ : unitary B → unitary A} :
    contourFrameOfTower A L N K F V 0 x ρ = 1 :=
  rfl

omit [Fintype ι] in
theorem contourFrameOfTower_succ {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) {ρ : unitary B → unitary A} :
    contourFrameOfTower A L N K F V (m + 1) x ρ =
      contourStepOfTower A L N K F V (K - (m + 1)) x ρ * contourFrameOfTower A L N K F V m x ρ :=
  rfl

/-- `contourFrame` is the averaged contour variable on the tower `levelFieldN` of the field. -/
theorem contourFrame_eq_contourFrameOfTower {B : Type*} [CStarAlgebra B]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B → unitary A) :
    contourFrame A L N K F U m x ρ =
      contourFrameOfTower A L N K F (levelFieldN B L N K U) m x ρ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [contourFrame_succ, contourFrameOfTower_succ, ih, contourStep_eq_contourStepOfTower]

omit [Fintype ι] in
/-- **For one axial word the averaged step on a tower is the step on that tower.** -/
theorem contourStepOfTower_axialWord {B : Type*} [CStarAlgebra B] (o : List ι)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B) (i : ℕ)
    (x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    contourStepOfTower A L N K (fun n ↦ {axialWord o n}) V i x ρ =
      (ρ (averageStepOfTower B L N K o V i x) : A) := by
  simp [contourStepOfTower, averageStepOfTower]

omit [Fintype ι] in
/-- **For one axial word the represented frame on a tower is the represented contour variable on
that tower.** -/
theorem contourFrameOfTower_axialWord_map {B : Type*} [CStarAlgebra B] (o : List ι)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) (ρ : unitary B →* unitary A) :
    contourFrameOfTower A L N K (fun n ↦ {axialWord o n}) V m x ρ =
      (ρ (averageFrameOfTower B L N K o V m x) : A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [contourFrameOfTower_succ, averageFrameOfTower_succ, ih,
      contourStepOfTower_axialWord o V _ x ρ, map_mul, Submonoid.coe_mul]

omit [Fintype ι] in
/-- For one axial word the identity-map frame on a tower is the contour variable on that tower. -/
theorem contourFrameOfTower_axialWord (o : List ι)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) :
    contourFrameOfTower A L N K (fun n ↦ {axialWord o n}) V m x =
      averageFrameOfTower A L N K o V m x := by
  have h := contourFrameOfTower_axialWord_map o V m x (MonoidHom.id (unitary A))
  simp only [MonoidHom.coe_id, MonoidHom.id_apply] at h
  delta _root_.id at h
  exact h

omit [Fintype ι] in
/-- An averaged step on a tower has norm at most `1`. -/
theorem norm_contourStepOfTower_le_one {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (i : ℕ) (x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    ‖contourStepOfTower A L N K F V i x ρ‖ ≤ 1 :=
  norm_inv_card_smul_sum_le zero_le_one fun _ _ ↦ norm_coe_unitary_le_one _

omit [Fintype ι] in
/-- An averaged contour variable on a tower has norm at most `1` for every unitary-valued
transport map. -/
theorem norm_contourFrameOfTower_le_one {B : Type*} [CStarAlgebra B]
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (m : ℕ) (x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary A := by exact fun u ↦ u) :
    ‖contourFrameOfTower A L N K F V m x ρ‖ ≤ 1 := by
  induction m with
  | zero => simpa using norm_coe_unitary_le_one (1 : unitary A)
  | succ m ih =>
    rw [contourFrameOfTower_succ]
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_contourStepOfTower_le_one F V _ x ρ) ih
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

variable [NeZero L] [NeZero N] {F}

/-- A transport map with nearness factor `Cρ` multiplies the step estimate on a tower by `Cρ`:
if the links of level `i + 1` of `V` with both ends in the block of level `t ≤ i` of `x` are within
`η` of `1`, the averaged step from level `i` of `x` is within `Cρ d L η` of `1`. -/
theorem norm_contourStepOfTower_sub_one_le_map {B : Type*} [CStarAlgebra B]
    (ρ : unitary B → unitary A) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : A) - 1‖ ≤ Cρ * ‖(u : B) - 1‖) (hF : IsContourChoice F)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B) {t i : ℕ}
    (hti : t ≤ i) (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      towerIndex L N (i + 1) t l.site = towerIndex L N K t x →
      towerIndex L N (i + 1) t (l.site + Pi.single l.dir 1) = towerIndex L N K t x →
      ‖((V (i + 1) l : unitary B) : B) - 1‖ ≤ η) :
    ‖contourStepOfTower A L N K F V i x ρ - 1‖ ≤ Cρ * (Fintype.card ι * L * η) := by
  rw [contourStepOfTower, ← inv_card_smul_sum_sub (hF _).1]
  refine norm_inv_card_smul_sum_le (by positivity) fun Γ hΓ ↦ ?_
  obtain ⟨o', ho, ho', rfl⟩ := mem_contourFamily.1 ((hF _).2 hΓ)
  exact (hρ _).trans (mul_le_mul_of_nonneg_left
    (norm_averageStepOfTower_sub_one_le ho V hti hi x hη h) hCρ)

/-- **An averaged step along small links of a tower is small**: if the links of level `i + 1` of
`V` with both ends in the block of level `t ≤ i` of `x` are within `η` of `1`, the averaged step
from level `i` of `x` is within `d L η` of `1`. -/
theorem norm_contourStepOfTower_sub_one_le (hF : IsContourChoice F)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary A) {t i : ℕ}
    (hti : t ≤ i) (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K)) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      towerIndex L N (i + 1) t l.site = towerIndex L N K t x →
      towerIndex L N (i + 1) t (l.site + Pi.single l.dir 1) = towerIndex L N K t x →
      ‖((V (i + 1) l : unitary A) : A) - 1‖ ≤ η) :
    ‖contourStepOfTower A L N K F V i x - 1‖ ≤ Fintype.card ι * L * η := by
  simpa only [one_mul] using norm_contourStepOfTower_sub_one_le_map (fun u : unitary A ↦ u)
    zero_le_one (fun _ ↦ (one_mul _).ge) hF V hti hi x hη h

end ContourFrame

/-! ### The kernel of the average of gauge transformations on a background tower -/

namespace Multiscale

variable {κ : Type*} [Fintype κ]

variable (L N K) in
/-- **The kernel of the average of gauge transformations on a background tower** (T. Bałaban,
CMP 98 (1985), 17, (78)–(80); CMP 99 (1985), 389, (3.19), in the normalisation of the cell sum),
for a choice of contours `F`: on the cell of `c`, of layer `j`, the represented contour frame of
depth `j` on the tower `V` from level `K - j` to `x`. The unitary-valued map `ρ` acts on each
transport before averaging; its default is the identity. -/
noncomputable def gaugeAverageKernelOfTower {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (c x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      by exact fun u ↦ u) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  contourFrameOfTower _ L N K F V (layer k Ω c) x ρ

/-- `gaugeAverageKernel` is the kernel on the tower `levelFieldN` of the field. -/
theorem gaugeAverageKernel_eq_gaugeAverageKernelOfTower {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (c x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    gaugeAverageKernel L N K F k Ω U c x ρ =
      gaugeAverageKernelOfTower L N K F k Ω (levelFieldN B L N K U) c x ρ :=
  contourFrame_eq_contourFrameOfTower F U _ x ρ

/-- **For Bałaban's single axial contour the kernel on a tower is the contour variable on that
tower.** -/
theorem gaugeAverageKernelOfTower_axialWord_map {B : Type*} [CStarAlgebra B] (o : List ι)
    (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (c x : ι → ZMod (towerSize L N K))
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    gaugeAverageKernelOfTower L N K (fun n ↦ {axialWord o n}) k Ω V c x ρ =
      (ρ (averageFrameOfTower B L N K o V (layer k Ω c) x) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
  contourFrameOfTower_axialWord_map o V _ x ρ

/-- For one axial contour the identity-map kernel on a tower is the contour variable on that
tower. -/
theorem gaugeAverageKernelOfTower_axialWord (o : List ι) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c x : ι → ZMod (towerSize L N K)) :
    gaugeAverageKernelOfTower L N K (fun n ↦ {axialWord o n}) k Ω V c x =
      averageFrameOfTower _ L N K o V (layer k Ω c) x :=
  contourFrameOfTower_axialWord o V _ x

/-- Every represented gauge-average coefficient on a tower is a contraction. -/
theorem norm_gaugeAverageKernelOfTower_le_one {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → unitary B)
    (c x : ι → ZMod (towerSize L N K))
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      by exact fun u ↦ u) :
    ‖gaugeAverageKernelOfTower L N K F k Ω V c x ρ‖ ≤ 1 :=
  norm_contourFrameOfTower_le_one F V _ x ρ

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.averageStepOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageStepOfTower

/-- info:
'LatticeGauge.averageStep_eq_averageStepOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageStep_eq_averageStepOfTower

/-- info:
'LatticeGauge.averageFrameOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageFrameOfTower

/-- info:
'LatticeGauge.averageFrameOfTower_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageFrameOfTower_zero

/-- info:
'LatticeGauge.averageFrameOfTower_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageFrameOfTower_succ

/-- info:
'LatticeGauge.averageFrame_eq_averageFrameOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.averageFrame_eq_averageFrameOfTower

/-- info:
'LatticeGauge.norm_averageStepOfTower_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_averageStepOfTower_sub_one_le

/-- info:
'LatticeGauge.contourStepOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourStepOfTower

/-- info:
'LatticeGauge.contourStep_eq_contourStepOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourStep_eq_contourStepOfTower

/-- info:
'LatticeGauge.contourFrameOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower

/-- info:
'LatticeGauge.contourFrameOfTower_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_zero

/-- info:
'LatticeGauge.contourFrameOfTower_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_succ

/-- info:
'LatticeGauge.contourFrame_eq_contourFrameOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrame_eq_contourFrameOfTower

/-- info:
'LatticeGauge.contourStepOfTower_axialWord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourStepOfTower_axialWord

/-- info:
'LatticeGauge.contourFrameOfTower_axialWord_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_axialWord_map

/-- info:
'LatticeGauge.contourFrameOfTower_axialWord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFrameOfTower_axialWord

/-- info:
'LatticeGauge.norm_contourStepOfTower_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_contourStepOfTower_le_one

/-- info:
'LatticeGauge.norm_contourFrameOfTower_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_contourFrameOfTower_le_one

/-- info:
'LatticeGauge.norm_contourStepOfTower_sub_one_le_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_contourStepOfTower_sub_one_le_map

/-- info:
'LatticeGauge.norm_contourStepOfTower_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_contourStepOfTower_sub_one_le

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernelOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernelOfTower

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernel_eq_gaugeAverageKernelOfTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernel_eq_gaugeAverageKernelOfTower

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernelOfTower_axialWord_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernelOfTower_axialWord_map

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernelOfTower_axialWord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernelOfTower_axialWord

/-- info:
'LatticeGauge.Multiscale.norm_gaugeAverageKernelOfTower_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_gaugeAverageKernelOfTower_le_one
