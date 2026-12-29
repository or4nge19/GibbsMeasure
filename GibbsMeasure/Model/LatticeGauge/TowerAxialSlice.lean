/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerRegulated
public import GibbsMeasure.Model.LatticeGauge.TowerMapLinearization
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj

/-!
# The axial slices of the Gaussian tower and their Faddeev–Popov determinant

The slices `σ₀`, `σ_j` of `Matrix.towerLogNormaliser_eq_regulated` for the tower of a background
`U` are the **axial gauges of the levels** (CMP95 (1.17)): the slice of depth `d` fixes, at every
site `x` of depth `d` (a root of depth `d` that is not a root of depth `d + 1`), the coordinates of
the field of level `K - d` on the link `l_x` joining the site `z` of level `K - d` of `x` to its
parent in the axial tree of its block (`levelAxialLink`, from `torusAxialLink`).

* `exists_towerAverageDeriv_gaugeDirection`: **linearised gauge covariance of the averages**,
  `Q_i(U) D(U) ω = D(Ū^i(U)) (ω ∘ levelEmbedN i)` at a background whose loops are near `1`;
* `exists_levelAxialLink`: every site of depth `d < K` has an axial link `l_x`, joining `z` to a
  site `p` with a shorter axial contour;
* `levelAxialSlice ι κ L N K o k d`: **the axial slice of depth `d`**, the `0/1` matrix selecting
  the coordinates `(l_x, a)` of the field of level `K - d`;
* `exists_abs_det_towerSlice_mul_towerGaugeMatrix`: **the Faddeev–Popov determinant of the axial
  slices is `± 1`** (`hσD` of `Matrix.towerLogNormaliser_eq_regulated`):
  `|det (σ_tot D)| = 1` at every background whose loops of every level are near `1`.

The matrix `σ_tot D` is block triangular (`blockTriangular_of_forall_row`) for the order of the
sites by depth (deeper first), then by axial length, then by an enumeration of the sites: the row
`(x, a)` only meets the columns at the two ends of `l_x`, i.e. at `x` and at its parent, which is
deeper or has a shorter axial contour. Its diagonal block at `x` is `1` or `-Ad(Ū^{K-d}(U)(l_x))`
in the basis `b`, whose determinant is `± 1` (`selfAdjoint.abs_det_toMatrix_unitaryConjLinear`).

## References

* T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, Comm. Math.
  Phys. 109 (1987), (1.17).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### Linearised gauge covariance of the averages -/

omit [Fintype ι] [LinearOrder ι] in
/-- The gauge direction on a link is the generator at its start minus the conjugated generator at
its end. -/
theorem gaugeDirection_apply_eq_sub {X : Type*} [AddGroup X] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (ω : X → selfAdjoint A) (l : LatticeLink X ι) :
    gaugeDirection e W ω l = ω l.site - selfAdjoint.unitaryConjLinear (W l) (ω (l.target e)) := by
  refine Subtype.ext ?_
  rw [coe_gaugeDirection_apply, AddSubgroupClass.coe_sub,
    selfAdjoint.coe_unitaryConjLinear_apply]

/-- **Linearised gauge covariance of the averages**: there is `r > 0` such that on every tower, at
every background `U` whose loops of every level are within `r` of `1`, the linearised average of
every level `i ≤ K` maps the gauge direction `D(U) ω` to the gauge direction of the averaged field
of level `i` along the generator restricted to the sites of level `i`, `Q_i(U) D(U) ω = D(Ū^i(U)) (ω
∘ levelEmbedN i)`. -/
theorem exists_towerAverageDeriv_gaugeDirection : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {i : ℕ}, i ≤ K → ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        towerAverageDeriv U i (gaugeDirection (Pi.single · 1) U ω) =
          gaugeDirection (Pi.single · 1) (levelFieldN A L N K U i)
            (ω ∘ levelEmbedN L N K i) := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨r, hr, fun N K _ U hU i hi ω ↦ ?_⟩
  exact towerAverageDerivOfTower_gaugeDirection_of_differentiable
    towerCovariant_levelFieldN U hi
    (analyticAt_levelCoord U hr (fun hf h₀ ↦ harg hf h₀) hU hi).differentiableAt ω

/-! ### The depths of the sites -/

/-- The roots of depth `j` are the sites of level `n = K - j`. -/
theorem mem_towerRoots_iff {j n : ℕ} (h : K - j = n) {x : ι → ZMod (towerSize L N K)} :
    x ∈ towerRoots L N K j ↔ ∃ w : ι → ZMod (towerSize L N n), levelEmbedN L N K n w = x := by
  subst h
  simp [towerRoots]

omit [Fintype ι] [LinearOrder ι] in
/-- The block indices invert the embedding of the sites of level `n ≤ K`. -/
theorem towerIndex_levelEmbedN {n : ℕ} (hn : n ≤ K) (z : ι → ZMod (towerSize L N n)) :
    towerIndex L N K n (levelEmbedN L N K n z) = z := by
  rw [levelEmbedN, dite_eq_left (by omega : n < K + 1)]
  exact towerIndex_levelEmbed K ⟨n, by omega⟩ z

omit [Fintype ι] [LinearOrder ι] in
theorem levelEmbedN_injective {n : ℕ} (hn : n ≤ K) :
    Function.Injective (levelEmbedN (ι := ι) L N K n) :=
  Function.LeftInverse.injective (towerIndex_levelEmbedN hn)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The centre of a block of level `n + 1` is the site of level `n` of the block. -/
theorem levelEmbedN_succ_torusBlockCenter {n : ℕ} (hn : n < K)
    (w : ι → ZMod (towerSize L N n)) :
    levelEmbedN L N K (n + 1) (torusBlockCenter L (towerSize L N n) w) =
      levelEmbedN L N K n w := by
  unfold levelEmbedN
  rw [dite_eq_left (by omega), dite_eq_left (by omega),
    levelEmbed_comp (L := L) (N := N) K ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (by simp) w]
  congr 1
  exact ((levelEmbed_castSucc_apply (L := L) (N := N) n (Fin.last n) w).trans
    (congrArg _ (levelEmbed_last_apply n w))).symm

omit [LinearOrder ι] in
/-- A generator at a site of level `n` restricts to the generator at its site of level `n`. -/
theorem single_comp_levelEmbedN {n : ℕ} (hn : n ≤ K) (z : ι → ZMod (towerSize L N n))
    (v : selfAdjoint A) :
    (Pi.single (levelEmbedN L N K n z) v : (ι → ZMod (towerSize L N K)) → selfAdjoint A) ∘
      levelEmbedN L N K n = Pi.single z v := by
  funext w
  by_cases hw : w = z
  · subst hw
    simp
  · simp [(levelEmbedN_injective hn).ne hw, hw]

/-- **The depth of a site is unique.** -/
theorem towerDepth_unique {x : ι → ZMod (towerSize L N K)} {d d' : ℕ} (hd : d ≤ K)
    (hd' : d' ≤ K) (h₁ : x ∈ towerRoots L N K d) (h₂ : x ∉ towerRoots L N K (d + 1))
    (h₁' : x ∈ towerRoots L N K d') (h₂' : x ∉ towerRoots L N K (d' + 1)) : d = d' := by
  rcases lt_trichotomy d d' with h | h | h
  · exact absurd (towerRoots_subset (show d + 1 ≤ d' from h) hd' h₁') h₂
  · exact h
  · exact absurd (towerRoots_subset (show d' + 1 ≤ d from h) hd h₁) h₂'

/-! ### The columns of `D` by depth -/

/-- The depth of a column of `D`. -/
def towerGaugeIndex.depth {k : ℕ} :
    (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) → ℕ
  | .inl _ => 0
  | .inr g => g.1 + 1

/-- The column with the site of `g` and the basis index `a`. -/
def towerGaugeIndex.withBasis {k : ℕ} :
    (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) → κ →
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
  | .inl g, a => .inl (g.1, a)
  | .inr g, a => .inr ⟨g.1, (g.2.1, a)⟩

namespace towerGaugeIndex

variable {k : ℕ}
  (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))

omit [Fintype κ] [DecidableEq κ] in
@[simp]
theorem site_withBasis (a : κ) : site (withBasis g a) = site g := by
  rcases g with g | g <;> rfl

omit [Fintype κ] [DecidableEq κ] in
@[simp]
theorem basisIndex_withBasis (a : κ) : basisIndex (withBasis g a) = a := by
  rcases g with g | g <;> rfl

omit [Fintype κ] [DecidableEq κ] in
@[simp]
theorem depth_withBasis (a : κ) : depth (withBasis g a) = depth g := by
  rcases g with g | g <;> rfl

omit [Fintype κ] [DecidableEq κ] in
@[simp]
theorem withBasis_basisIndex : withBasis g (basisIndex g) = g := by
  rcases g with g | g <;> rfl

omit [Fintype κ] [DecidableEq κ] in
theorem depth_lt : depth g < k := by
  rcases g with g | ⟨j, g⟩
  · exact g.1.2.2.2
  · exact g.1.2.2.2

omit [Fintype κ] [DecidableEq κ] in
theorem site_mem : site g ∈ towerRoots L N K (depth g) := by
  rcases g with g | ⟨j, g⟩
  · exact g.1.2.1
  · exact g.1.2.1

omit [Fintype κ] [DecidableEq κ] in
theorem site_notMem_succ : site g ∉ towerRoots L N K (depth g + 1) := by
  rcases g with g | ⟨j, g⟩
  · exact g.1.2.2.1
  · exact g.1.2.2.1

omit [Fintype κ] [DecidableEq κ] in
/-- **A column is its site and its basis index.** -/
theorem eq_of_site_eq (hk : k ≤ K)
    {g g' : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)}
    (hs : site g = site g') (ha : basisIndex g = basisIndex g') : g = g' := by
  have hd := towerDepth_unique ((depth_lt g).le.trans hk) ((depth_lt g').le.trans hk)
    (site_mem g) (site_notMem_succ g) (hs ▸ site_mem g') (hs ▸ site_notMem_succ g')
  rcases g with g | ⟨j, g⟩ <;> rcases g' with g' | ⟨j', g'⟩
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext hs) ha)
  · exact absurd hd (by simp [depth])
  · exact absurd hd (by simp [depth])
  · obtain rfl : j = j' := Fin.ext (by simpa [depth] using hd)
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hs) ha)))

end towerGaugeIndex

/-! ### The axial trees of the levels -/

variable (L N) in
/-- **The axial link of a site of level `n`**: the link joining it to its parent in the axial tree,
in the order `o`, of its block of side `L` (`torusAxialLink`); `none` at the centres and at
level `0`. -/
def levelAxialLink (o : List ι) : (n : ℕ) → (ι → ZMod (towerSize L N n)) →
    Option (LatticeLink (ι → ZMod (towerSize L N n)) ι)
  | 0, _ => none
  | n + 1, z => torusAxialLink (L := L) (N := towerSize L N n) o z

variable (L N) in
/-- **The axial length of a site of level `n`**: the length of the axial contour, in the order
`o`, from the centre of its block to it (`0` at level `0`). -/
def levelAxialLength (o : List ι) : (n : ℕ) → (ι → ZMod (towerSize L N n)) → ℕ
  | 0, _ => 0
  | n + 1, z => (axialWord o (torusBlockOffset L (towerSize L N n) z)).length

omit [Fintype ι] in
/-- **The axial link of a site that is not a centre**: a site `z` of level `m = n + 1` that is not
a site of level `n` has an axial link, joining it to a site `p` of level `m` with a shorter axial
contour. -/
theorem exists_levelAxialLink {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {m n : ℕ} (hm : m = n + 1) (hmK : m ≤ K) (z : ι → ZMod (towerSize L N m))
    (hz : ∀ w, levelEmbedN L N K n w ≠ levelEmbedN L N K m z) :
    ∃ l, levelAxialLink L N o m z = some l ∧ ∃ p,
      (l.site = p ∧ l.target (Pi.single · 1) = z ∨ l.site = z ∧ l.target (Pi.single · 1) = p) ∧
        levelAxialLength L N o m p < levelAxialLength L N o m z := by
  subst hm
  have hc : ∀ w, torusBlockCenter L (towerSize L N n) w ≠ z := fun w hw ↦
    hz w (by rw [← hw, levelEmbedN_succ_torusBlockCenter (by omega)])
  obtain ⟨l, hl⟩ := exists_torusAxialLink_eq_some (L := L) (N := towerSize L N n) ho' hc
  obtain ⟨h₁, h₂⟩ := torusAxialLink_spec (L := L) (N := towerSize L N n) ho z l hl
  exact ⟨l, hl, torusAxialParent o z, h₁, h₂⟩

/-- **The axial tree at depth `d`**: a site `x` of depth `d < K` is the embedding of its site
`z = towerIndex (K - d) x` of level `K - d`, which has an axial link joining it to a site `p` of
level `K - d` with a shorter axial contour. -/
theorem exists_levelAxialLink_of_depth {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {d : ℕ}
    (hd : d < K) {x : ι → ZMod (towerSize L N K)} (hx : x ∈ towerRoots L N K d)
    (hx' : x ∉ towerRoots L N K (d + 1)) :
    levelEmbedN L N K (K - d) (towerIndex L N K (K - d) x) = x ∧
      ∃ l, levelAxialLink L N o (K - d) (towerIndex L N K (K - d) x) = some l ∧ ∃ p,
        (l.site = p ∧ l.target (Pi.single · 1) = towerIndex L N K (K - d) x ∨
          l.site = towerIndex L N K (K - d) x ∧ l.target (Pi.single · 1) = p) ∧
        levelAxialLength L N o (K - d) p <
          levelAxialLength L N o (K - d) (towerIndex L N K (K - d) x) := by
  obtain ⟨z, rfl⟩ := (mem_towerRoots_iff rfl).1 hx
  rw [towerIndex_levelEmbedN (Nat.sub_le K d)]
  refine ⟨rfl, exists_levelAxialLink ho ho' (n := K - (d + 1)) (by omega) (Nat.sub_le K d) z
    fun w hw ↦ hx' ((mem_towerRoots_iff rfl).2 ⟨w, hw⟩)⟩

/-! ### The axial slices -/

variable (ι κ L N K) in
/-- **The axial slice of depth `d`** (CMP95 (1.17)): the row `(x, a)` of a site `x` of depth `d`
selects the coordinate `(l_x, a)` of the fields of level `K - d`, `l_x` the axial link of the
site of level `K - d` of `x`. -/
noncomputable def levelAxialSlice (o : List ι) (k d : ℕ) :
    Matrix (towerGaugeIndex ι κ L N K k d) (levelCoordIndex ι κ L N (K - d)) ℝ :=
  Matrix.of fun g c ↦
    if levelAxialLink L N o (K - d) (towerIndex L N K (K - d) g.1.1) = some c.1 ∧ g.2 = c.2
    then 1 else 0

/-- The axial slice picks the row `(l_x, a)`. -/
theorem levelAxialSlice_mul_apply {o : List ι} {k d : ℕ} {β : Type*}
    (F : Matrix (levelCoordIndex ι κ L N (K - d)) β ℝ) (g : towerGaugeIndex ι κ L N K k d)
    {l : LatticeLink (ι → ZMod (towerSize L N (K - d))) ι}
    (hl : levelAxialLink L N o (K - d) (towerIndex L N K (K - d) g.1.1) = some l) (c : β) :
    (levelAxialSlice ι κ L N K o k d * F) g c = F (l, g.2) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (l, g.2)]
  · simp [levelAxialSlice, hl]
  · rintro ⟨l', a'⟩ - hne
    simp only [levelAxialSlice, of_apply, hl, Option.some.injEq]
    rw [ite_eq_right, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · simp

/-! ### The entries of `σ_tot D` -/

omit [Fintype κ] [DecidableEq κ] in
theorem levelBasis_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {i : ℕ}
    (Y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (c : levelCoordIndex ι κ L N i) : (levelBasis b i).repr Y c = b.repr (Y c.1) c.2 := by
  simp [levelBasis]

variable (b : Module.Basis κ ℝ (selfAdjoint A))

/-- **The columns of `Q_d D`**: at a background whose loops are near `1`, the column of
`Q_d D` of a generator `δ_y b_a` is the gauge direction of the averaged field of level `K - d`
along the generator restricted to the sites of level `K - d`. -/
theorem exists_towerConstraint_mul_towerGaugeMatrix_apply : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k d : ℕ}, d ≤ K → ∀ (y : levelCoordIndex ι κ L N (K - d))
        (c : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)),
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) d * towerGaugeMatrix b U k) y c =
          b.repr (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - d))
            (Pi.single (towerGaugeIndex.site c) (b (towerGaugeIndex.basisIndex c)) ∘
              levelEmbedN L N K (K - d)) y.1) y.2 := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (L := L) b
  obtain ⟨r₂, hr₂, H₂⟩ := exists_towerAverageDeriv_gaugeDirection (ι := ι) (A := A) (L := L)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N K _ U hU k d hd y c ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b (K - d))
    (towerAverageDeriv U (K - d)).toLinearMap (gaugeDirection (Pi.single · 1) U
      (Pi.single (towerGaugeIndex.site c) (b (towerGaugeIndex.basisIndex c))))) y
  rw [ContinuousLinearMap.coe_coe, H₂ N K U hU₂ (Nat.sub_le K d), levelBasis_repr_apply] at h
  rw [H₁ N K U hU₁ d hd, ← h]
  simp only [Matrix.mul_apply, mulVec, dotProduct, towerGaugeMatrix, of_apply]

/-- **`Q_k D = 0` uniformly in the volume** (`hQD`): the gauge directions of the columns, which
vanish at the roots of depth `k`, restrict to `0` on the level `K - k`. -/
theorem exists_towerConstraint_mul_towerGaugeMatrix_uniform : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ k ≤ K, Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k * towerGaugeMatrix b U k = 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_mul_towerGaugeMatrix_apply (ι := ι) (L := L) b
  refine ⟨r, hr, fun N K _ U hU k hk ↦ ?_⟩
  ext y c
  rw [H N K U hU hk y c]
  have h0 : (Pi.single (towerGaugeIndex.site c) (b (towerGaugeIndex.basisIndex c)) ∘
      levelEmbedN L N K (K - k) : _ → selfAdjoint A) = 0 := by
    funext z
    refine Pi.single_eq_of_ne (fun h ↦ towerGaugeIndex.site_notMem hk c ?_) _
    rw [← h]
    exact (mem_towerRoots_iff rfl).2 ⟨z, rfl⟩
  rw [h0, map_zero]
  simp

/-! ### The Faddeev–Popov determinant of the axial slices -/

section Determinant

open towerGaugeIndex

variable {k : ℕ}

variable (o : List ι) in
/-- **The order key of a site of depth `d`**: deeper sites first, then by axial length, then by an
enumeration of the sites. -/
noncomputable def towerAxialKey (d : ℕ) (x : ι → ZMod (towerSize L N K)) :
    Lex (Lex (ℕᵒᵈ × ℕ) × Fin (Fintype.card (ι → ZMod (towerSize L N K)))) :=
  toLex (toLex (OrderDual.toDual d,
      levelAxialLength L N o (K - d) (towerIndex L N K (K - d) x)),
    Fintype.equivFin _ x)

theorem towerAxialKey_lt_of_lt (o : List ι) {d d' : ℕ} (h : d < d')
    (x y : ι → ZMod (towerSize L N K)) : towerAxialKey o d' y < towerAxialKey o d x :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (Prod.Lex.toLex_lt_toLex.2
    (Or.inl (OrderDual.toDual_lt_toDual.2 h))))

theorem towerAxialKey_lt_of_length_lt (o : List ι) {d : ℕ} {x y : ι → ZMod (towerSize L N K)}
    (h : levelAxialLength L N o (K - d) (towerIndex L N K (K - d) y) <
      levelAxialLength L N o (K - d) (towerIndex L N K (K - d) x)) :
    towerAxialKey o d y < towerAxialKey o d x :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)))

theorem eq_of_towerAxialKey_eq (o : List ι) {d d' : ℕ} {x y : ι → ZMod (towerSize L N K)}
    (h : towerAxialKey o d x = towerAxialKey o d' y) : x = y :=
  (Fintype.equivFin _).injective (congrArg (fun t ↦ (ofLex t).2) h)

/-- The row of `σ_tot D` at a column `g`: its axial link `l` and the entries of the rows
`withBasis g a`, the coordinate `a` of the gauge direction of the field of level `K - d` on `l`. -/
def IsAxialRow (o : List ι) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (M : Matrix (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ)
    (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) :
    Prop :=
  ∃ l, levelAxialLink L N o (K - depth g) (towerIndex L N K (K - depth g) (site g)) = some l ∧
    ∀ a c, M (withBasis g a) c = b.repr (gaugeDirection (Pi.single · 1)
      (levelFieldN A L N K U (K - depth g))
      (Pi.single (site c) (b (basisIndex c)) ∘ levelEmbedN L N K (K - depth g)) l) a

/-- **The rows of `σ_tot D` are axial rows** at a background whose loops are near `1`. -/
theorem exists_isAxialRow_towerSlice_mul_towerGaugeMatrix {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K → ∀ g, IsAxialRow b o U
        (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * towerGaugeMatrix b U k) g := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_mul_towerGaugeMatrix_apply (ι := ι) (L := L) b
  refine ⟨r, hr, fun N K _ U hU k hk g ↦ ?_⟩
  have hdK : (depth g) < K := (towerGaugeIndex.depth_lt g).trans_le hk
  obtain ⟨-, l, hl, -⟩ := exists_levelAxialLink_of_depth ho ho' hdK
    (towerGaugeIndex.site_mem g) (towerGaugeIndex.site_notMem_succ g)
  refine ⟨l, hl, fun a c ↦ ?_⟩
  rcases g with g | ⟨j, g⟩
  · have e : levelAxialSlice ι κ L N K o k 0 * towerGaugeMatrix b U k =
        levelAxialSlice ι κ L N K o k 0 * (Matrix.towerConstraint
          (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U) 0 *
            towerGaugeMatrix b U k) := by
      rw [Matrix.towerConstraint_zero, Matrix.one_mul]
    rw [show withBasis (Sum.inl g) a = Sum.inl (g.1, a) from rfl, Matrix.towerSlice,
      fromRows_mul, fromRows_apply_inl, e, levelAxialSlice_mul_apply _ (g.1, a) hl,
      H N K U hU (Nat.zero_le K)]
    rfl
  · have e : (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * towerGaugeMatrix b U k)
          (Sum.inr ⟨j, (g.1, a)⟩) c =
        (levelAxialSlice ι κ L N K o k (j + 1) * (Matrix.towerConstraint
          (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U) (j + 1) *
            towerGaugeMatrix b U k)) (g.1, a) c := by
      rw [Matrix.towerSlice, fromRows_mul, fromRows_apply_inr, ← Matrix.mul_assoc]
      simp only [Matrix.mul_apply, of_apply]
    rw [show withBasis (Sum.inr ⟨j, g⟩) a = Sum.inr ⟨j, (g.1, a)⟩ from rfl, e,
      levelAxialSlice_mul_apply _ (g.1, a) hl, H N K U hU (by omega)]
    rfl

omit [Fintype κ] [DecidableEq κ] in
/-- An entry of an axial row vanishes unless the site of the column is at an end of `l`. -/
theorem site_eq_of_axialRow_ne_zero {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {M : Matrix (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    {g c : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)}
    {l : LatticeLink (ι → ZMod (towerSize L N (K - depth g))) ι}
    (hl : ∀ a c, M (withBasis g a) c = b.repr (gaugeDirection (Pi.single · 1)
      (levelFieldN A L N K U (K - depth g))
      (Pi.single (site c) (b (basisIndex c)) ∘ levelEmbedN L N K (K - depth g)) l) a)
    (hM : M g c ≠ 0) :
    (site c) = levelEmbedN L N K (K - depth g) l.site ∨
      (site c) = levelEmbedN L N K (K - depth g) (l.target (Pi.single · 1)) := by
  by_contra hne
  push Not at hne
  apply hM
  rw [← towerGaugeIndex.withBasis_basisIndex g, hl, gaugeDirection_apply_eq_sub]
  simp [Ne.symm hne.1, Ne.symm hne.2]

omit [Fintype κ] [DecidableEq κ] in
/-- **`σ_tot D` is block triangular** for the order of the sites by `towerAxialKey`: the row of a
site `x` only meets the columns at `x` and at the parent of `x`, which is deeper or has a shorter
axial contour. -/
theorem blockTriangular_of_forall_isAxialRow {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hk : k ≤ K) {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {M : Matrix (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    (hM : ∀ g, IsAxialRow b o U M g) :
    M.BlockTriangular fun g ↦ OrderDual.toDual (towerAxialKey o (depth g) (site g)) := by
  intro g c hgc
  rw [OrderDual.toDual_lt_toDual] at hgc
  by_contra hne
  refine absurd hgc (not_lt.2 ?_)
  have hdK : (depth g) < K := (towerGaugeIndex.depth_lt g).trans_le hk
  have hcK : (depth c) ≤ K := (towerGaugeIndex.depth_lt c).le.trans hk
  obtain ⟨hz, l, hl, p, hlp, hlen⟩ := exists_levelAxialLink_of_depth ho ho' hdK
    (towerGaugeIndex.site_mem g) (towerGaugeIndex.site_notMem_succ g)
  obtain ⟨l', hl', hrow⟩ := hM g
  rw [hl] at hl'
  cases Option.some.inj hl'
  have hsite := site_eq_of_axialRow_ne_zero b hrow hne
  -- the ends of `l` are `x` and `p`
  have hends : (site c) = (site g) ∨ (site c) = levelEmbedN L N K (K - depth g) p := by
    rcases hlp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, hz] at hsite <;> tauto
  rcases hends with hc | hc
  · -- the column is at `x`: same depth, same key
    have hd := towerDepth_unique hcK (hdK.le) (towerGaugeIndex.site_mem c)
      (towerGaugeIndex.site_notMem_succ c) (hc ▸ towerGaugeIndex.site_mem g)
      (hc ▸ towerGaugeIndex.site_notMem_succ g)
    rw [hd, hc]
  · -- the column is at the parent: deeper, or as deep with a shorter contour
    have hpd : (site c) ∈ towerRoots L N K (depth g) := (mem_towerRoots_iff rfl).2 ⟨p, hc.symm⟩
    have hle : (depth g) ≤ (depth c) := by
      by_contra h
      exact towerGaugeIndex.site_notMem_succ c
        (towerRoots_subset (show (depth c) + 1 ≤ (depth g) by omega) hdK.le hpd)
    rcases hle.lt_or_eq with h | h
    · exact (towerAxialKey_lt_of_lt o h _ _).le
    · rw [← h]
      refine (towerAxialKey_lt_of_length_lt o ?_).le
      rw [hc, towerIndex_levelEmbedN (Nat.sub_le K _)]
      exact hlen

/-- **The diagonal blocks of `σ_tot D` have determinant `± 1`**: the block of the site `x` is `1`
or `-Ad(Ū^{K-d}(U)(l_x))` in the basis `b`. -/
theorem abs_det_toSquareBlock_of_forall_isAxialRow {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hk : k ≤ K) {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {M : Matrix (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1))
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ}
    (hM : ∀ g, IsAxialRow b o U M g)
    (g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) :
    |(M.toSquareBlock (fun g ↦ OrderDual.toDual (towerAxialKey o (depth g) (site g)))
      (OrderDual.toDual (towerAxialKey o (depth g) (site g)))).det| = 1 := by
  set β := fun g : towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k,
    towerGaugeIndex ι κ L N K k (j + 1) ↦ OrderDual.toDual (towerAxialKey o (depth g) (site g))
  have hβ (a : κ) : β (withBasis g a) = β g := by
    simp only [β, towerGaugeIndex.depth_withBasis, towerGaugeIndex.site_withBasis]
  let e : κ ≃ {c // β c = β g} :=
    { toFun := fun a ↦ ⟨withBasis g a, hβ a⟩
      invFun := fun c ↦ basisIndex c.1
      left_inv := fun a ↦ towerGaugeIndex.basisIndex_withBasis g a
      right_inv := fun c ↦ Subtype.ext (towerGaugeIndex.eq_of_site_eq hk
        (by rw [towerGaugeIndex.site_withBasis]
            exact (eq_of_towerAxialKey_eq o (OrderDual.toDual.injective c.2)).symm)
        (towerGaugeIndex.basisIndex_withBasis g _)) }
  rw [← det_submatrix_equiv_self e]
  have hdK : (depth g) < K := (towerGaugeIndex.depth_lt g).trans_le hk
  obtain ⟨hz, l, hl, p, hlp, hlen⟩ := exists_levelAxialLink_of_depth ho ho' hdK
    (towerGaugeIndex.site_mem g) (towerGaugeIndex.site_notMem_succ g)
  obtain ⟨l', hl', hrow⟩ := hM g
  rw [hl] at hl'
  cases Option.some.inj hl'
  have hpz : p ≠ towerIndex L N K (K - depth g) (site g) := fun h ↦ by rw [h] at hlen; omega
  have hgen (a' : κ) : (Pi.single (site (withBasis g a')) (b (basisIndex (withBasis g a'))) ∘
      levelEmbedN L N K (K - depth g) : _ → selfAdjoint A) =
        Pi.single (towerIndex L N K (K - depth g) (site g)) (b a') := by
    rw [towerGaugeIndex.site_withBasis, towerGaugeIndex.basisIndex_withBasis]
    conv_lhs => rw [← hz]
    exact single_comp_levelEmbedN (Nat.sub_le K _) _ _
  have hent (a a' : κ) : (M.toSquareBlock β (β g)).submatrix e e a a' =
      b.repr (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - depth g))
        (Pi.single (towerIndex L N K (K - depth g) (site g)) (b a')) l) a := by
    rw [submatrix_apply, toSquareBlock_def, of_apply]
    change M (withBasis g a) (withBasis g a') = _
    rw [hrow, hgen]
  rcases hlp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · -- `l` ends at `z`: the block is `-Ad(Ū(l))`
    have hB : (M.toSquareBlock β (β g)).submatrix e e =
        -LinearMap.toMatrix b b (selfAdjoint.unitaryConjLinear
          (levelFieldN A L N K U (K - depth g) l)) := by
      ext a a'
      rw [hent, gaugeDirection_apply_eq_sub, h₁, h₂]
      simp [hpz, LinearMap.toMatrix_apply]
    rw [hB, det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact selfAdjoint.abs_det_toMatrix_unitaryConjLinear b _
  · -- `l` starts at `z`: the block is `1`
    have hB : (M.toSquareBlock β (β g)).submatrix e e = 1 := by
      ext a a'
      rw [hent, gaugeDirection_apply_eq_sub, h₁, h₂]
      simp [Ne.symm hpz, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [hB, det_one, abs_one]

/-- **The Faddeev–Popov determinant of the axial slices is `± 1`** (`hσD` of
`Matrix.towerLogNormaliser_eq_regulated`): there is `r > 0` such that on every tower, at every
background `U` whose loops of every level are within `r` of `1`, for every `k ≤ K` and every
ordering `o` of the directions, the composed axial slice `σ_tot` of the tower of `k` steps and the
gauge-direction matrix `D` satisfy `|det (σ_tot D)| = 1`. -/
theorem exists_abs_det_towerSlice_mul_towerGaugeMatrix {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ k ≤ K, |(Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * towerGaugeMatrix b U k).det| = 1 := by
  obtain ⟨r, hr, H⟩ := exists_isAxialRow_towerSlice_mul_towerGaugeMatrix (L := L) b ho ho'
  refine ⟨r, hr, fun N K _ U hU k hk ↦ ?_⟩
  have hM := H N K U hU hk
  rw [(blockTriangular_of_forall_isAxialRow b ho ho' hk hM).det, Finset.abs_prod]
  refine Finset.prod_eq_one fun v hv ↦ ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hv
  exact abs_det_toSquareBlock_of_forall_isAxialRow b ho ho' hk hM g

end Determinant

end LatticeGauge
