/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# Locality of represented contour averages

The nonlinear background tower and every represented contour mean read only their
block-average dependency sets. Equality on a read-closed family of links identifies
all scalar mean columns whose contour steps lie in that family. The roots and
contour choices are those of `contourFrame` and `gaugeAverageKernel` themselves.
The read cone of every admissible contour stays in its original block, including
the nonlinear tower. Common analytic gauges remain a separate REG-X obligation.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

/-- The nonlinear tower reads only a family closed under `blockAverageReadLinks`. -/
theorem levelFieldN_apply_congr
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, U l = U' l) {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, levelFieldN A L N K U i c = levelFieldN A L N K U' i c := by
  induction hi using Nat.decreasingInduction with
  | self => simpa only [levelFieldN_self] using h
  | of_succ i hiK ih =>
    intro c hc
    rw [levelFieldN_succ U hiK, levelFieldN_succ U' hiK]
    exact torusBlockAverageMap_apply_congr fun l hl ↦ ih l (hS i hiK c hc l hl)

/-- Represented means over arbitrary contour families read the same nonlinear tower.
No admissibility, smallness or multiplicativity of the representation is required. -/
theorem contourFrame_apply_congr {B : Type*} [CStarAlgebra B]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (ρ : unitary B → unitary A)
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (h : ∀ l ∈ S K, U l = U' l) {m : ℕ} (hm : m ≤ K)
    {x : ι → ZMod (towerSize L N K)}
    (hx : ∀ i, K - m ≤ i → i < K →
      ∀ Γ ∈ F (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)),
      ∀ l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)) Γ,
        l ∈ S (i + 1)) :
    contourFrame A L N K F U m x ρ = contourFrame A L N K F U' m x ρ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [contourFrame_succ, contourFrame_succ,
      ih (by omega) fun i hi hiK ↦ hx i (by omega) hiK]
    congr 1
    unfold contourStep
    congr 1
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    apply congrArg (fun V : unitary B ↦ (ρ V : A))
    apply pathHolonomy_congr
    intro l hl
    exact levelFieldN_apply_congr (i := K - (m + 1) + 1) hS h (by omega) l
      (hx _ le_rfl (by omega) Γ hΓ l hl)

/-- An admissible contour mean reads the original fine field only inside its block.
The nonlinear double-contour tower preserves the two endpoint blocks at every step. -/
theorem contourFrame_apply_congr_of_towerIndex [NeZero L] [NeZero N]
    {B : Type*} [CStarAlgebra B]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (ρ : unitary B → unitary A)
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    {m : ℕ} (hm : m ≤ K) (x : ι → ZMod (towerSize L N K))
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - m) l.site = towerIndex L N K (K - m) x →
      towerIndex L N K (K - m) (l.site + Pi.single l.dir 1) =
        towerIndex L N K (K - m) x → U l = U' l) :
    contourFrame A L N K F U m x ρ = contourFrame A L N K F U' m x ρ := by
  let T := fun j ↦ {l : LatticeLink (ι → ZMod (towerSize L N j)) ι |
    K - m ≤ j ∧
      towerIndex L N j (K - m) l.site = towerIndex L N K (K - m) x ∧
      towerIndex L N j (K - m) (l.site + Pi.single l.dir 1) =
        towerIndex L N K (K - m) x}
  have hT : ∀ j < K, ∀ c ∈ T j,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ T (j + 1) := by
    intro j _ c hc l hl
    obtain ⟨htj, hcs, hct⟩ := hc
    have hidx := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    refine ⟨htj.trans (Nat.le_succ j), ?_, ?_⟩
    · refine (towerIndex_succ_eq_towerIndex_torusBlockIndex htj l.site).trans ?_
      rcases hidx.1 with hs | hs
      · exact (congrArg (towerIndex L N j (K - m)) hs).trans hcs
      · exact (congrArg (towerIndex L N j (K - m)) hs).trans hct
    · refine (towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) htj
        (l.site + (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N j)))).trans ?_
      rcases hidx.2 with hs | hs
      · exact (congrArg (towerIndex L N j (K - m)) hs).trans hcs
      · exact (congrArg (towerIndex L N j (K - m)) hs).trans hct
  refine contourFrame_apply_congr F ρ hT (fun l hl ↦ h l hl.2.1 hl.2.2) hm ?_
  intro i hi hiK Γ hΓ l hl
  obtain ⟨o, ho, _, rfl⟩ := mem_contourFamily.1 ((hF _).2 hΓ)
  exact ⟨hi.trans (Nat.le_succ i),
    towerIndex_of_mem_pathLinks_averageStep ho hi (by omega) x hl⟩

namespace Multiscale

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- Agreement on the nonlinear read sets identifies every actual mean column on `S`.
Only the contour steps of the column's own cell are required. For admissible
contours the intrinsic cell version below derives this coverage geometrically. -/
theorem cellKernelMatrix_gaugeAverageKernel_congr
    {B : Type*} [CStarAlgebra B] (hkK : k ≤ K)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (S : Set (ι → ZMod (towerSize L N K)))
    {T : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hT : ∀ j < K, ∀ c ∈ T j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ T (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (h : ∀ l ∈ T K, U l = U' l)
    (hread : ∀ c x, x ∈ S → layerCorner L k Ω x = c →
      ∀ i, K - layer k Ω c ≤ i → i < K →
      ∀ Γ ∈ F (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)),
      ∀ l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)) Γ,
        l ∈ T (i + 1)) :
    ∀ r y, y.1 ∈ S →
      cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) r y =
      cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U' c x ρ) r y := by
  intro r y hy
  simp only [cellKernelMatrix, Matrix.of_apply]
  split_ifs with hcell
  · have hf := contourFrame_apply_congr F ρ hT h ((layer_le k Ω r.1).trans hkK)
      (hread r.1 y.1 hy hcell)
    exact congrArg (fun M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦
      M (EuclideanSpace.single y.2 1) r.2) hf
  · rfl

/-- Actual mean columns on `S` read only links based in cells meeting `S`.
The containment follows for every depth and every admissible contour family;
there is no separate nonlinear read-closure or enlarged-neighborhood premise. -/
theorem cellKernelMatrix_gaugeAverageKernel_congr_of_cell [NeZero L] [NeZero N]
    {B : Type*} [CStarAlgebra B] (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (S : Set (ι → ZMod (towerSize L N K)))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∀ x ∈ S, layerCorner L k Ω l.site = layerCorner L k Ω x → U l = U' l) :
    ∀ r y, y.1 ∈ S →
      cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) r y =
      cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U' c x ρ) r y := by
  intro r y hy
  simp only [cellKernelMatrix, Matrix.of_apply]
  split_ifs with hcell
  · have hm := (layer_le k Ω r.1).trans hkK
    have hc : layerCorner L k Ω r.1 = r.1 := by
      rw [← hcell]
      exact layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block y.1
    have hf := contourFrame_apply_congr_of_towerIndex (U := U) (U' := U')
      hF ρ hm y.1 (fun l hs _ ↦ ?_)
    · exact congrArg (fun M : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ ↦
        M (EuclideanSpace.single y.2 1) r.2) hf
    · apply h l y.1 hy
      have hb := (towerIndex_eq_iff (Nat.sub_le K (layer k Ω r.1))).1 hs
      rw [show K - (K - layer k Ω r.1) = layer k Ω r.1 by omega] at hb
      rw [hcell]
      exact (layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc).2
        (hb.trans ((layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc).1 hcell))
  · rfl

end Multiscale

end LatticeGauge
