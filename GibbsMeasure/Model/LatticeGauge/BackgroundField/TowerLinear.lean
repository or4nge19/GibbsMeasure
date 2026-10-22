/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Tower
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Bordered
public import GibbsMeasure.Mathlib.Analysis.Matrix.SaddlePoint

/-!
# The linearised `k`-step background field, uniformly in the volume

The linearisation at the flat field of the background-field problem for the `(K + 1)`-fold block
average `M^{K+1}` on the tower of tori `(ℤ/n_{K+1})^ι → ⋯ → (ℤ/n_0)^ι`, `n_0 = N`,
`n_{j+1} = L n_j` (T. Bałaban, CMP 102 (1985), the bounds (189)–(190) of the inverse of the
linearised problem, for `M^k`), as a saddle-point problem in axial coordinates whose inverse
decays exponentially with constants independent of `N`.

**The constraint.** The real linearised `S`-step average `Q^S` (`towerAverage`, one step
`towerStep`) and the gauge conditions of the tower (`towerGauge`): the values of the averages on
the axial trees of the intermediate levels (`towerTreeRows`, `towerTree`). The constraint of
`K + 1` steps on all fields of the finest level is `Q^{K+1}` on the coarse links and the gauge
conditions on the gauge rows (`towerRowMap`, rows `towerRows`); with the axial gauge of the
finest blocks as coordinate condition it is the linearisation of the tower axial gauge of
`BackgroundField/Tower.lean`. In axial coordinates: `towerConstraintMatrix`, with the curl
`axialCurlMatrix` of the finest level.

**Geometry.** Rows sit at the block centres of their links lifted to the finest torus
(`towerCenter`, `towerTreePos`, `towerRowPos`); block centres are at most `L` times as far apart
as their blocks (`torusDist_torusBlockCenter_le`), and the sums over rows and links at their
positions are at most `(K + 1) d` times the sums over the sites (`sum_towerRowPos_le`,
`sum_towerCenter_le`, `sum_towerTreePos_le`).

**Estimates, uniform in `N`** (constants depending on `d`, `L`, `K`):
* Decay of the constraint: `|towerRowMatrix r l| ≤ a e^{-α d}`
  (`exists_abs_towerRowMatrix_apply_le`, by induction on `K` from the entries of one block
  average, `abs_torusBlockAverage_single_le_exp`); the rate is divided by `2 L` per level.
* The curl of a block average is controlled by the curl near the block centre
  (`abs_curl_torusBlockAverage_le`, from the closed-word bounds of `Abelian/AxialCoercive.lean`),
  hence `‖curl (Q A)‖² ≤ C_Q ‖curl A‖²` (`sum_sq_curl_torusBlockAverage_le`); `‖curl t‖² ≤
  16 d² ‖t‖²` (`sum_sq_curl_le`); `ℓ²` bound of the constraint (`exists_sum_sq_towerRowMap_le`).
* **Coercivity of the tower** (`exists_sum_sq_le_towerRowMap`): a field vanishing on the axial
  trees of the finest blocks has `‖A‖² ≤ c_K (‖curl A‖² + ‖rows of A‖²)`, by induction on `K`
  from the one-step coercivity `Abelian.sum_sq_le_of_axial`; `c_{K+1} = C₁ + 2 L^d (2 + 4 c_K
  (1 + C_Q + 16 d² + q_K))`: the constants grow at most geometrically in `K`.
* A right inverse of the constraint, bounded in `ℓ²`, with values in the axial fields
  (`towerRightInv`, `towerRightInv_spec`, `exists_sum_sq_towerRightInv_le`): the face fields of
  the levels, corrected on the intermediate trees.
* In coordinates: the saddle form is coercive and bounded
  (`exists_mul_dotProduct_le_towerSaddleForm`, `exists_dotProduct_towerSaddleForm_le`) and the
  constraint has a bounded right inverse (`towerConstraintMatrix_mul_towerRightInvMatrix`,
  `exists_dotProduct_towerRightInvMatrix_le`).

**Theorem** (`exists_abs_towerSaddle_apply_le`). The minimiser, the Green's function and the
multipliers of the linearised `(K + 1)`-step problem (`saddleMinimizer`, `saddleGreen`,
`saddleMultiplier`, `saddleGreenMultiplier` of `Mathlib/Analysis/Matrix/SaddlePoint.lean`) have
kernels at most `C e^{-ε d}` with `C`, `ε` depending on `d`, `L` and `K` only, by
`Matrix.exists_abs_saddle_apply_le`.

**Dependence on `K`.** The constants are produced by an induction over the levels and degrade
with `K` (the coercivity constant at most geometrically, the decay rate by `2 L` per level, in
the unscaled distance of the finest torus). Uniformity in `K` in Bałaban's scaled norms
(distances in units of `L^K`) is not proved here: it needs the multiscale propagator bounds of
CMP 95–96 for the composed contour averages, whose paths have length `(2 d + 2)^K L^K`, so that the
closed-word estimate used here loses a factor exponential in `K`.
-/

@[expose] public section

open Finset Matrix

universe u

namespace LatticeGauge

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-! ### Block centres on the torus -/

section Geometry

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem torusBlockCenter_sub_apply (z z' : ι → ZMod N) (ν : ι) :
    torusBlockCenter L N z ν - torusBlockCenter L N z' ν =
      (((L : ℤ) * ((z ν).val - (z' ν).val : ℤ) : ℤ) : ZMod (L * N)) := by
  simp only [torusBlockCenter]
  push_cast
  ring

omit [LinearOrder ι] in
/-- **Block centres are at most `L` times as far apart as their blocks.** -/
theorem torusDist_torusBlockCenter_le (z z' : ι → ZMod N) :
    torusDist (torusBlockCenter L N z) (torusBlockCenter L N z') ≤ L * torusDist z z' := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  rw [torusDist, torusDist, mul_sum]
  refine sum_le_sum fun ν _ ↦ ?_
  set m := (z ν - z' ν).valMinAbs
  have hm : (((z ν).val - (z' ν).val : ℤ) : ZMod N) = (m : ZMod N) := by
    rw [ZMod.coe_valMinAbs]
    push_cast
    simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hm.symm
  have hcast : (((L : ℤ) * ((z ν).val - (z' ν).val : ℤ) : ℤ) : ZMod (L * N)) =
      (((L : ℤ) * m : ℤ) : ZMod (L * N)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination (-(L : ℤ)) * hk
  have h := natAbs_valMinAbs_le_of_intCast_eq (M := L * N)
    (a := torusBlockCenter L N z ν - torusBlockCenter L N z' ν) (k := (L : ℤ) * m)
    (by rw [torusBlockCenter_sub_apply, hcast])
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact_mod_cast h

end Geometry

/-! ### The tower operators -/

section Operators

variable (L N : ℕ)

/-- **One linearised block average of the tower**, from `(ℤ/n_{S+1})^ι` to `(ℤ/n_S)^ι`
(`Abelian.torusBlockAverage`). -/
noncomputable def towerStep (S : ℕ) :
    (LatticeLink (ι → ZMod (towerSize L N (S + 1))) ι → ℝ) →ₗ[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N S)) ι → ℝ) :=
  Abelian.torusBlockAverage L (towerSize L N S)

/-- **The `S`-step linearised block average** `Q^S` of real fields, from `(ℤ/n_S)^ι` to
`(ℤ/N)^ι`: the abelian block averages of the tower composed. -/
noncomputable def towerAverage : (S : ℕ) →
    (LatticeLink (ι → ZMod (towerSize L N S)) ι → ℝ) →ₗ[ℝ] (LatticeLink (ι → ZMod N) ι → ℝ)
  | 0 => LinearMap.id
  | S + 1 => towerAverage S ∘ₗ towerStep L N S

theorem towerAverage_succ_apply (S : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N (S + 1))) ι → ℝ) :
    towerAverage L N (S + 1) A = towerAverage L N S (towerStep L N S A) :=
  rfl

variable [NeZero L] [NeZero N] (o : List ι)

/-- The links of the axial trees of the blocks of `(ℤ/n_{K+1})^ι`. -/
abbrev towerTree (K : ℕ) : Type u :=
  {l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι //
    l ∈ Abelian.treeLinks L (towerSize L N K) o}

/-- **The gauge rows of the tower**: for `K + 1` averaging steps, the links of the axial trees of
the intermediate levels `1, …, K`. -/
noncomputable def towerTreeRows : ℕ → Type u
  | 0 => PEmpty
  | K + 1 => towerTreeRows K ⊕ towerTree L N o K

/-- The gauge rows form a finite type. -/
noncomputable instance instFintypeTowerTreeRows : (K : ℕ) → Fintype (towerTreeRows L N o K)
  | 0 => inferInstanceAs (Fintype PEmpty)
  | K + 1 => @instFintypeSum _ _ (instFintypeTowerTreeRows K) inferInstance

/-- The gauge rows have decidable equality. -/
instance instDecidableEqTowerTreeRows : (K : ℕ) → DecidableEq (towerTreeRows L N o K)
  | 0 => inferInstanceAs (DecidableEq PEmpty)
  | K + 1 => @instDecidableEqSum _ _ (instDecidableEqTowerTreeRows K) inferInstance

/-- **The gauge conditions of the tower**: the values of the linearised averages on the axial trees
of the intermediate levels. -/
noncomputable def towerGauge : (K : ℕ) →
    (LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ) →ₗ[ℝ] (towerTreeRows L N o K → ℝ)
  | 0 => 0
  | K + 1 =>
    { toFun := fun A ↦ Sum.elim (towerGauge K (towerStep L N (K + 1) A))
        (fun t : towerTree L N o K ↦ towerStep L N (K + 1) A t.1)
      map_add' := fun A B ↦ by
        funext r
        rcases r with r | t
        · change towerGauge K (towerStep L N (K + 1) (A + B)) r =
            towerGauge K (towerStep L N (K + 1) A) r + towerGauge K (towerStep L N (K + 1) B) r
          rw [map_add, map_add, Pi.add_apply]
        · change towerStep L N (K + 1) (A + B) t.1 =
            towerStep L N (K + 1) A t.1 + towerStep L N (K + 1) B t.1
          rw [map_add]
          rfl
      map_smul' := fun c A ↦ by
        funext r
        rcases r with r | t
        · change towerGauge K (towerStep L N (K + 1) (c • A)) r =
            c • towerGauge K (towerStep L N (K + 1) A) r
          rw [map_smul, map_smul, Pi.smul_apply]
        · change towerStep L N (K + 1) (c • A) t.1 = c • towerStep L N (K + 1) A t.1
          rw [map_smul]
          rfl }

theorem towerGauge_succ_inl (K : ℕ) (A : LatticeLink (ι → ZMod (towerSize L N (K + 2))) ι → ℝ)
    (r : towerTreeRows L N o K) :
    towerGauge L N o (K + 1) A (Sum.inl r) = towerGauge L N o K (towerStep L N (K + 1) A) r :=
  rfl

theorem towerGauge_succ_inr (K : ℕ) (A : LatticeLink (ι → ZMod (towerSize L N (K + 2))) ι → ℝ)
    (t : towerTree L N o K) :
    towerGauge L N o (K + 1) A (Sum.inr t) = towerStep L N (K + 1) A t.1 :=
  rfl

/-- The rows of the constraint of `K + 1` averaging steps: the coarse links and the gauge rows. -/
abbrev towerRows (K : ℕ) : Type u :=
  LatticeLink (ι → ZMod N) ι ⊕ towerTreeRows L N o K

/-- **The linearised constraint of the tower** on all fields of `(ℤ/n_{K+1})^ι`: `Q^{K+1}` on the
coarse links and the gauge conditions on the gauge rows. -/
noncomputable def towerRowMap (K : ℕ) :
    (LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ) →ₗ[ℝ] (towerRows L N o K → ℝ) where
  toFun A := Sum.elim (towerAverage L N (K + 1) A) (towerGauge L N o K A)
  map_add' A B := by
    funext r
    rcases r with c | r
    · exact congrFun (map_add (towerAverage L N (K + 1)) A B) c
    · exact congrFun (map_add (towerGauge L N o K) A B) r
  map_smul' c A := by
    funext r
    rcases r with c' | r
    · exact congrFun (map_smul (towerAverage L N (K + 1)) c A) c'
    · exact congrFun (map_smul (towerGauge L N o K) c A) r

/-- The block centres of the coarse sites at the finest level `K + 1`. -/
def towerCenter : (K : ℕ) → (ι → ZMod N) → (ι → ZMod (towerSize L N (K + 1)))
  | 0 => torusBlockCenter L N
  | K + 1 => fun z ↦ torusBlockCenter L (towerSize L N (K + 1)) (towerCenter K z)

/-- The positions of the gauge rows at the finest level `K + 1`: the sites of their links, lifted
by the block centres. -/
def towerTreePos : (K : ℕ) → towerTreeRows L N o K → (ι → ZMod (towerSize L N (K + 1)))
  | 0 => PEmpty.elim
  | K + 1 => Sum.elim (fun r ↦ torusBlockCenter L (towerSize L N (K + 1)) (towerTreePos K r))
      (fun t ↦ torusBlockCenter L (towerSize L N (K + 1)) t.1.site)

/-- The positions of the rows at the finest level `K + 1`. -/
def towerRowPos (K : ℕ) : towerRows L N o K → (ι → ZMod (towerSize L N (K + 1))) :=
  Sum.elim (fun c ↦ towerCenter L N K c.site) (towerTreePos L N o K)

end Operators

/-! ### Counting at the finest level -/

section Counting

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- Sums over the lifted coarse sites are at most the sums over all sites of the finest level. -/
theorem sum_towerCenter_le (K : ℕ) (f : (ι → ZMod (towerSize L N (K + 1))) → ℝ)
    (hf : ∀ y, 0 ≤ f y) : ∑ z, f (towerCenter L N K z) ≤ ∑ y, f y := by
  induction K with
  | zero => exact Abelian.sum_torusBlockCenter_le (L := L) (N := N) f hf
  | succ K ih =>
    exact (ih (fun y ↦ f (torusBlockCenter L (towerSize L N (K + 1)) y)) fun y ↦ hf _).trans
      (Abelian.sum_torusBlockCenter_le (L := L) (N := towerSize L N (K + 1)) f hf)

/-- Sums over the sites of the links of a lattice: `d` sums over the sites. -/
theorem sum_latticeLink_site_eq {M : ℕ} [NeZero M] (f : (ι → ZMod M) → ℝ) :
    ∑ l : LatticeLink (ι → ZMod M) ι, f l.site = Fintype.card ι * ∑ y, f y := by
  rw [Abelian.sum_latticeLink_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]

/-- Sums over the lifted gauge rows are at most `K d` times the sums over all sites. -/
theorem sum_towerTreePos_le (K : ℕ) (f : (ι → ZMod (towerSize L N (K + 1))) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ r, f (towerTreePos L N o K r) ≤ (K * Fintype.card ι) * ∑ y, f y := by
  induction K with
  | zero =>
    have : IsEmpty (towerTreeRows L N o 0) := inferInstanceAs (IsEmpty PEmpty)
    simp
  | succ K ih =>
    set g : (ι → ZMod (towerSize L N (K + 1))) → ℝ :=
      fun y ↦ f (torusBlockCenter L (towerSize L N (K + 1)) y)
    have hg : ∀ y, 0 ≤ g y := fun y ↦ hf _
    have hc := Abelian.sum_torusBlockCenter_le (L := L) (N := towerSize L N (K + 1)) f hf
    have h₁ : ∑ r, f (towerTreePos L N o (K + 1) (Sum.inl r)) ≤
        (K * Fintype.card ι) * ∑ y, f y :=
      (ih g hg).trans (mul_le_mul_of_nonneg_left hc (by positivity))
    have h₂ : ∑ t : towerTree L N o K, f (towerTreePos L N o (K + 1) (Sum.inr t)) ≤
        Fintype.card ι * ∑ y, f y := by
      calc ∑ t : towerTree L N o K, f (towerTreePos L N o (K + 1) (Sum.inr t))
          = ∑ l ∈ Abelian.treeLinks L (towerSize L N K) o,
              g l.site :=
            Finset.sum_coe_sort (Abelian.treeLinks L (towerSize L N K) o) (fun l ↦ g l.site)
        _ ≤ ∑ l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι, g l.site :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ ↦ hg _
        _ = Fintype.card ι * ∑ y, g y := sum_latticeLink_site_eq g
        _ ≤ Fintype.card ι * ∑ y, f y := mul_le_mul_of_nonneg_left hc (by positivity)
    change ∑ r : towerTreeRows L N o K ⊕ towerTree L N o K,
      f (towerTreePos L N o (K + 1) r) ≤ _
    rw [Fintype.sum_sum_type]
    push_cast
    nlinarith [sum_nonneg fun y (_ : y ∈ univ) ↦ hf y]

/-- Sums over the rows at their positions are at most `(K + 1) d` times the sums over all sites. -/
theorem sum_towerRowPos_le (K : ℕ) (f : (ι → ZMod (towerSize L N (K + 1))) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ r, f (towerRowPos L N o K r) ≤ ((K + 1) * Fintype.card ι) * ∑ y, f y := by
  rw [Fintype.sum_sum_type]
  have h₁ : ∑ c : LatticeLink (ι → ZMod N) ι, f (towerRowPos L N o K (Sum.inl c)) ≤
      Fintype.card ι * ∑ y, f y := by
    change ∑ c : LatticeLink (ι → ZMod N) ι, f (towerCenter L N K c.site) ≤ _
    rw [sum_latticeLink_site_eq (fun z ↦ f (towerCenter L N K z))]
    exact mul_le_mul_of_nonneg_left (sum_towerCenter_le K f hf) (by positivity)
  have h₂ := sum_towerTreePos_le (o := o) K f hf
  have h0 := sum_nonneg fun y (_ : y ∈ univ) ↦ hf y
  change _ + ∑ r, f (towerTreePos L N o K r) ≤ _
  nlinarith

/-- The exponential sums of the torus. -/
theorem sum_exp_neg_mul_torusDist_le' {M : ℕ} [NeZero M] (s : ι → ZMod M) {t : ℝ} (ht : 0 < t) :
    ∑ y, Real.exp (-(t * torusDist s y)) ≤ (2 / (1 - Real.exp (-t))) ^ Fintype.card ι :=
  sum_exp_neg_mul_torusDist_le s ht

end Counting

/-! ### The entries of the block average -/

section Entries

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero M] in
/-- **The entries of the block average are bounded**, by `2 d L + 3 L`. -/
theorem abs_torusBlockAverage_single_le (ℓ : LatticeLink (ι → ZMod (L * M)) ι)
    (c : LatticeLink (ι → ZMod M) ι) :
    |Abelian.torusBlockAverage L M (Pi.single ℓ 1) c| ≤ 2 * Fintype.card ι * L + 3 * L := by
  have h := Abelian.abs_torusBlockAverage_sub_pathSum_le (Pi.single ℓ 1) c
    (K := 2 * Fintype.card ι * L + 2 * L) fun m hm Γ hΓ Γ' hΓ' ↦
      (Abelian.abs_pathSum_single_le _ _ _).trans
        (by exact_mod_cast Abelian.length_blockLoopWord_le hm hΓ hΓ' _)
  have h2 := Abelian.abs_pathSum_single_le ℓ (torusBlockCenter L M c.site)
    (List.replicate L (c.dir, true))
  rw [List.length_replicate] at h2
  have h3 := abs_sub_abs_le_abs_sub (Abelian.torusBlockAverage L M (Pi.single ℓ 1) c)
    (Abelian.pathSum (Pi.single · 1) (Pi.single ℓ 1) (torusBlockCenter L M c.site)
      (List.replicate L (c.dir, true)))
  linarith

/-- **The block average has finite range**: its entries vanish unless the link is within
`2 d L + 2 L` of the centre of the block. -/
theorem torusDist_le_of_torusBlockAverage_single_ne_zero {ℓ : LatticeLink (ι → ZMod (L * M)) ι}
    {c : LatticeLink (ι → ZMod M) ι} (h : Abelian.torusBlockAverage L M (Pi.single ℓ 1) c ≠ 0) :
    torusDist ℓ.site (torusBlockCenter L M c.site) ≤ 2 * Fintype.card ι * L + 2 * L := by
  by_contra hfar
  push Not at hfar
  apply h
  have hzero : ∀ w : List (ι × Bool), (w.length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L →
      Abelian.pathSum (Pi.single · 1) (Pi.single ℓ 1) (torusBlockCenter L M c.site) w = 0 :=
    fun w hw ↦ by
      by_contra hne
      have := Abelian.torusDist_le_of_pathSum_single_ne_zero hne
      linarith
  have h := Abelian.abs_torusBlockAverage_sub_pathSum_le (Pi.single ℓ 1) c (K := 0)
    fun m hm Γ hΓ Γ' hΓ' ↦ by
      rw [hzero _ (by exact_mod_cast Abelian.length_blockLoopWord_le hm hΓ hΓ' _), abs_zero]
  have hs := hzero (List.replicate L (c.dir, true)) (by
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith)
  rw [hs, sub_zero] at h
  exact abs_nonpos_iff.1 h

/-- **The entries of the block average decay at every rate.** -/
theorem abs_torusBlockAverage_single_le_exp (ℓ : LatticeLink (ι → ZMod (L * M)) ι)
    (c : LatticeLink (ι → ZMod M) ι) {β : ℝ} (hβ : 0 ≤ β) :
    |Abelian.torusBlockAverage L M (Pi.single ℓ 1) c| ≤
      (2 * Fintype.card ι * L + 3 * L) * Real.exp (β * (2 * Fintype.card ι * L + 2 * L)) *
        Real.exp (-(β * torusDist (torusBlockCenter L M c.site) ℓ.site)) := by
  by_cases h : Abelian.torusBlockAverage L M (Pi.single ℓ 1) c = 0
  · rw [h, abs_zero]
    positivity
  · have hd := torusDist_le_of_torusBlockAverage_single_ne_zero h
    rw [torusDist_comm] at hd
    rw [mul_assoc, ← Real.exp_add]
    have : 0 ≤ β * (2 * Fintype.card ι * L + 2 * L) +
        -(β * torusDist (torusBlockCenter L M c.site) ℓ.site) := by
      have := mul_le_mul_of_nonneg_left hd hβ
      linarith
    calc _ ≤ (2 * Fintype.card ι * L + 3 * L : ℝ) := abs_torusBlockAverage_single_le ℓ c
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp this)

end Entries

/-! ### The kernels of the tower decay, uniformly in the volume -/

section Decay

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L N o) in
/-- The matrix of the linearised constraint of the tower on all fields. -/
noncomputable def towerRowMatrix (K : ℕ) :
    Matrix (towerRows L N o K) (LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι) ℝ :=
  LinearMap.toMatrix' (towerRowMap L N o K)

variable (L N) in
/-- The matrix of one block average of the tower. -/
noncomputable def towerStepMatrix (S : ℕ) :
    Matrix (LatticeLink (ι → ZMod (towerSize L N S)) ι)
      (LatticeLink (ι → ZMod (towerSize L N (S + 1))) ι) ℝ :=
  LinearMap.toMatrix' (towerStep L N S)

theorem towerRowMatrix_apply (K : ℕ) (r : towerRows L N o K)
    (l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι) :
    towerRowMatrix L N o K r l = towerRowMap L N o K (Pi.single l 1) r :=
  LinearMap.toMatrix'_apply _ _ _

theorem towerStepMatrix_apply (S : ℕ) (l' : LatticeLink (ι → ZMod (towerSize L N S)) ι)
    (l : LatticeLink (ι → ZMod (towerSize L N (S + 1))) ι) :
    towerStepMatrix L N S l' l = towerStep L N S (Pi.single l 1) l' :=
  LinearMap.toMatrix'_apply _ _ _

theorem towerRowMap_apply_eq_sum (K : ℕ) (A : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ)
    (r : towerRows L N o K) :
    towerRowMap L N o K A r = ∑ l, towerRowMatrix L N o K r l * A l := by
  rw [← LinearMap.toMatrix'_mulVec (towerRowMap L N o K) A]
  rfl

variable (o) in
/-- The rows of `K` steps among the rows of `K + 1` steps. -/
def towerRowSucc (K : ℕ) : towerRows L N o K → towerRows L N o (K + 1) :=
  Sum.elim Sum.inl (fun r ↦ Sum.inr (show towerTreeRows L N o (K + 1) from Sum.inl r))

variable (o) in
/-- The new gauge rows of `K + 1` steps: the axial trees of the level `K + 1`. -/
def towerRowNew (K : ℕ) (t : towerTree L N o K) : towerRows L N o (K + 1) :=
  Sum.inr (show towerTreeRows L N o (K + 1) from Sum.inr t)

/-- Every row of `K + 1` steps is a row of `K` steps or a new gauge row. -/
theorem towerRows_succ_cases (K : ℕ) (r : towerRows L N o (K + 1)) :
    (∃ r₀, r = towerRowSucc o K r₀) ∨ ∃ t, r = towerRowNew o K t := by
  rcases r with c | r
  · exact Or.inl ⟨Sum.inl c, rfl⟩
  · have : ∀ x : towerTreeRows L N o K ⊕ towerTree L N o K,
        (∃ r₀, (Sum.inr x : towerRows L N o (K + 1)) = towerRowSucc o K r₀) ∨
          ∃ t, (Sum.inr x : towerRows L N o (K + 1)) = towerRowNew o K t := by
      rintro (x | t)
      · exact Or.inl ⟨Sum.inr x, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    exact this r

theorem towerRowPos_towerRowSucc (K : ℕ) (r : towerRows L N o K) :
    towerRowPos L N o (K + 1) (towerRowSucc o K r) =
      torusBlockCenter L (towerSize L N (K + 1)) (towerRowPos L N o K r) := by
  rcases r with c | r <;> rfl

theorem towerRowPos_towerRowNew (K : ℕ) (t : towerTree L N o K) :
    towerRowPos L N o (K + 1) (towerRowNew o K t) =
      torusBlockCenter L (towerSize L N (K + 1)) t.1.site :=
  rfl

/-- **The constraint of `K + 1` steps on the rows of `K` steps** is that of `K` steps after one
block average. -/
theorem towerRowMatrix_succ_towerRowSucc (K : ℕ) (r : towerRows L N o K)
    (l : LatticeLink (ι → ZMod (towerSize L N (K + 1 + 1))) ι) :
    towerRowMatrix L N o (K + 1) (towerRowSucc o K r) l =
      ∑ l', towerRowMatrix L N o K r l' * towerStepMatrix L N (K + 1) l' l := by
  rw [towerRowMatrix_apply]
  have h : towerRowMap L N o (K + 1) (Pi.single l 1) (towerRowSucc o K r) =
      towerRowMap L N o K (towerStep L N (K + 1) (Pi.single l 1)) r := by
    rcases r with c | r <;> rfl
  rw [h, towerRowMap_apply_eq_sum]
  exact sum_congr rfl fun l' _ ↦ by rw [towerStepMatrix_apply]

theorem towerRowMatrix_towerRowNew (K : ℕ) (t : towerTree L N o K)
    (l : LatticeLink (ι → ZMod (towerSize L N (K + 1 + 1))) ι) :
    towerRowMatrix L N o (K + 1) (towerRowNew o K t) l = towerStepMatrix L N (K + 1) t.1 l := by
  rw [towerRowMatrix_apply]
  exact (towerStepMatrix_apply (K + 1) t.1 l).symm

omit [LinearOrder ι] in
theorem exp_neg_mul_torusDist_le_center {M : ℕ} [NeZero M] {α : ℝ} (hα : 0 ≤ α)
    (x y : ι → ZMod M) :
    Real.exp (-(α * torusDist x y)) ≤
      Real.exp (-(α / L * torusDist (torusBlockCenter L M x) (torusBlockCenter L M y))) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h := torusDist_torusBlockCenter_le (L := L) x y
  rw [Real.exp_le_exp, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hL]
  calc α * torusDist (torusBlockCenter L M x) (torusBlockCenter L M y) ≤ α * (L * torusDist x y) :=
        mul_le_mul_of_nonneg_left h hα
    _ = α * torusDist x y * L := by ring

theorem two_div_one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < 2 / (1 - Real.exp (-t)) := by
  have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 < 1 - Real.exp (-t) := by linarith
  positivity

/-- The exponential sums over the links of a level, at the block centres of their sites. -/
theorem sum_exp_neg_mul_torusDist_center_link_le {M : ℕ} [NeZero M] (s : ι → ZMod (L * M))
    {t : ℝ} (ht : 0 < t) :
    ∑ l' : LatticeLink (ι → ZMod M) ι,
        Real.exp (-(t * torusDist s (torusBlockCenter L M l'.site))) ≤
      Fintype.card ι * (2 / (1 - Real.exp (-t))) ^ Fintype.card ι := by
  rw [sum_latticeLink_site_eq (fun x ↦ Real.exp (-(t * torusDist s (torusBlockCenter L M x))))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Abelian.sum_torusBlockCenter_le (L := L) (N := M) _ fun _ ↦ (Real.exp_pos _).le).trans
    (sum_exp_neg_mul_torusDist_le _ ht)

variable (L o) in
/-- **The kernels of the linearised constraint of the tower decay exponentially, uniformly in the
volume**, at the positions `towerRowPos` of the rows in the finest torus. -/
theorem exists_abs_towerRowMatrix_apply_le (K : ℕ) : ∃ a α : ℝ, 0 ≤ a ∧ 0 < α ∧
    ∀ (N : ℕ) [NeZero N] (r : towerRows L N o K)
      (l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι),
      |towerRowMatrix L N o K r l| ≤
        a * Real.exp (-(α * torusDist (towerRowPos L N o K r) l.site)) := by
  set d := Fintype.card ι
  set RT : ℝ := 2 * d * L + 3 * L
  set ρT : ℝ := 2 * d * L + 2 * L
  induction K with
  | zero =>
    refine ⟨RT * Real.exp (1 * ρT), 1, by positivity, one_pos, fun N _ r l ↦ ?_⟩
    rcases r with c | r
    · rw [towerRowMatrix_apply]
      exact abs_torusBlockAverage_single_le_exp (L := L) (M := N) l c zero_le_one
    · exact r.elim
  | succ K ih =>
    obtain ⟨a, α, ha, hα, h⟩ := ih
    set β := α / L
    have hβ : 0 < β := by
      have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    have hβ2 : 0 < min β β / 2 := by simp [hβ]
    set κ : ℝ := d * (2 / (1 - Real.exp (-(min β β / 2)))) ^ d
    have hκ : 0 ≤ κ := by
      have := two_div_one_sub_exp_pos hβ2
      positivity
    set cT : ℝ := RT * Real.exp (β * ρT)
    have hcT : 0 ≤ cT := by positivity
    have hmin : min β β / 2 ≤ β := by simp only [min_self]; linarith
    refine ⟨a * cT * κ + cT, min β β / 2, by positivity, hβ2, fun N _ r l ↦ ?_⟩
    have hS : ∀ (l' : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι)
        (l : LatticeLink (ι → ZMod (towerSize L N (K + 1 + 1))) ι),
        |towerStepMatrix L N (K + 1) l' l| ≤ cT * Real.exp (-(β *
          torusDist (torusBlockCenter L (towerSize L N (K + 1)) l'.site) l.site)) := fun l' l ↦ by
      rw [towerStepMatrix_apply]
      exact abs_torusBlockAverage_single_le_exp (L := L) (M := towerSize L N (K + 1)) l l' hβ.le
    rcases towerRows_succ_cases K r with ⟨r₀, rfl⟩ | ⟨t, rfl⟩
    · rw [towerRowMatrix_succ_towerRowSucc, towerRowPos_towerRowSucc]
      let _ : PseudoMetricSpace (ι → ZMod (L * towerSize L N (K + 1))) :=
        torusPseudoMetricSpace (L * towerSize L N (K + 1))
      have hc := abs_mul_apply_le_of_exp
        (F := towerRowMatrix L N o K) (G := towerStepMatrix L N (K + 1))
        (fun r₀ ↦ torusBlockCenter L (towerSize L N (K + 1)) (towerRowPos L N o K r₀))
        (fun l' : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι ↦
          torusBlockCenter L (towerSize L N (K + 1)) l'.site)
        (fun l : LatticeLink (ι → ZMod (towerSize L N (K + 1 + 1))) ι ↦ l.site) ha hcT hβ.le
        hβ.le
        (fun r₀ l' ↦ (h N r₀ l').trans (mul_le_mul_of_nonneg_left
          (exp_neg_mul_torusDist_le_center hα.le _ _) ha))
        (fun l' l ↦ hS l' l)
        (fun r₀ ↦ sum_exp_neg_mul_torusDist_center_link_le _ hβ2) r₀ l
      rw [Matrix.mul_apply] at hc
      refine hc.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    · rw [towerRowMatrix_towerRowNew, towerRowPos_towerRowNew]
      refine (hS t.1 l).trans ?_
      have hd := torusDist_nonneg' (ι := ι)
        (torusBlockCenter L (towerSize L N (K + 1)) t.1.site) l.site
      refine (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le hmin hd) hcT).trans ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha hcT]) (Real.exp_pos _).le

end Decay

/-! ### The curl of the block average -/

section CurlAverage

variable {L M : ℕ} [NeZero L] [NeZero M]

theorem torusDist_torusBlockCenter_add_single_le (z : ι → ZMod M) (μ : ι) :
    torusDist (torusBlockCenter L M (z + Pi.single μ 1)) (torusBlockCenter L M z) ≤ L := by
  classical
  rw [torusBlockCenter_add_single]
  have h := Abelian.torusDist_add_intCast_le (torusBlockCenter L M z)
    ((L : ℤ) • (Pi.single μ 1 : ι → ℤ))
  have e : torusBlockCenter L M z + L • (Pi.single μ 1 : ι → ZMod (L * M)) =
      torusBlockCenter L M z + fun ν ↦ ((((L : ℤ) • (Pi.single μ 1 : ι → ℤ)) ν : ℤ) :
        ZMod (L * M)) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν; simp
    · simp [Pi.single_eq_of_ne hν]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [sum_eq_single μ (fun ν _ hν ↦ by simp [Pi.single_eq_of_ne hν]) (by simp)]
  simp

/-- **The block average is the straight path up to the curl near the centre**:
`|Q A (c) - A(straight path of c)| ≤ ℓ² curlMass A (centre) (ℓ + 2)`, `ℓ = 2 d L + 2 L`. -/
theorem abs_torusBlockAverage_sub_straight_le (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ)
    (c : LatticeLink (ι → ZMod M) ι) :
    |Abelian.torusBlockAverage L M A c - Abelian.pathSum (Pi.single · 1) A
        (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))| ≤
      (2 * Fintype.card ι * L + 2 * L : ℝ) ^ 2 * Abelian.curlMass (L * M) A
        (torusBlockCenter L M c.site) ((2 * Fintype.card ι * L + 2 * L : ℝ) + 2) := by
  refine Abelian.abs_torusBlockAverage_sub_pathSum_le A c fun m hm Γ hΓ Γ' hΓ' ↦ ?_
  have hlen := Abelian.length_blockLoopWord_le hm hΓ hΓ' c.dir (L := L)
  have hlen' : ((blockLoopWord L c.dir Γ Γ').length : ℝ) ≤
      2 * Fintype.card ι * L + 2 * L := by exact_mod_cast hlen
  refine (Abelian.abs_pathSum_le_of_pathEnd_eq_zero A _ (pathEnd_blockLoopWord hΓ hΓ' 0)).trans ?_
  refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen' 2)
    (Abelian.curlMass_mono A (a := 0) (by rw [torusDist_self]) (by linarith))
    (Abelian.curlMass_nonneg _ _ _) (by positivity)

/-- **The curl of the block average is controlled by the curl near the block centre.** -/
theorem abs_curl_torusBlockAverage_le (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ)
    (P : LatticePlaquette (ι → ZMod M) ι) :
    |Abelian.curl (Pi.single · 1) (Abelian.torusBlockAverage L M A) P| ≤
      (4 * (2 * Fintype.card ι * L + 2 * L : ℝ) ^ 2 + 4 * L ^ 2) *
        Abelian.curlMass (L * M) A (torusBlockCenter L M P.site)
          ((2 * Fintype.card ι * L + 2 * L : ℝ) + 2 + L) := by
  set ℓ : ℝ := 2 * Fintype.card ι * L + 2 * L
  set R : ℝ := ℓ + 2 + L
  set x := torusBlockCenter L M P.site
  set m := Abelian.curlMass (L * M) A x R
  have hm0 : 0 ≤ m := Abelian.curlMass_nonneg _ _ _
  have hℓ : 0 ≤ ℓ := by positivity
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  -- the errors at the four coarse links of the plaquette
  have herr : ∀ c : LatticeLink (ι → ZMod M) ι,
      torusDist (torusBlockCenter L M c.site) x ≤ L →
      |Abelian.torusBlockAverage L M A c - Abelian.pathSum (Pi.single · 1) A
        (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))| ≤ ℓ ^ 2 * m := by
    intro c hc
    refine (abs_torusBlockAverage_sub_straight_le A c).trans ?_
    exact mul_le_mul_of_nonneg_left (Abelian.curlMass_mono A hc (by simp only [R]; linarith))
      (by positivity)
  have h₁ := herr ⟨P.site, P.dir1⟩ (by rw [torusDist_self]; exact hL0)
  have h₂ := herr ⟨P.site + Pi.single P.dir1 1, P.dir2⟩
    (torusDist_torusBlockCenter_add_single_le P.site P.dir1)
  have h₃ := herr ⟨P.site + Pi.single P.dir2 1, P.dir1⟩
    (torusDist_torusBlockCenter_add_single_le P.site P.dir2)
  have h₄ := herr ⟨P.site, P.dir2⟩ (by rw [torusDist_self]; exact hL0)
  -- the straight paths around the coarse plaquette
  have hperm := List.perm_append_comm (l₁ := List.replicate L (P.dir1, true))
    (l₂ := List.replicate L (P.dir2, true))
  have hs := Abelian.abs_pathSum_sub_le_of_perm A hperm x
  rw [Abelian.pathSum_append, Abelian.pathSum_append, pathEnd_replicate, pathEnd_replicate,
    List.length_append, List.length_replicate, List.length_replicate] at hs
  have hs' : |Abelian.pathSum (Pi.single · 1) A x (List.replicate L (P.dir1, true)) +
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir1 1)
          (List.replicate L (P.dir2, true)) -
      (Abelian.pathSum (Pi.single · 1) A x (List.replicate L (P.dir2, true)) +
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir2 1)
          (List.replicate L (P.dir1, true)))| ≤ 4 * L ^ 2 * m := by
    refine hs.trans ?_
    push_cast
    have := Abelian.curlMass_mono A (x := x) (x' := x) (a := 0) (r := (L + L : ℝ) + 2) (r' := R)
      (by rw [torusDist_self]) (by simp only [R, ℓ]; nlinarith)
    nlinarith [sq_nonneg (L : ℝ)]
  rw [Abelian.curl_apply]
  simp only [torusBlockCenter_add_single] at h₂ h₃
  have e : Abelian.torusBlockAverage L M A ⟨P.site, P.dir1⟩ +
      Abelian.torusBlockAverage L M A ⟨P.site + Pi.single P.dir1 1, P.dir2⟩ -
      Abelian.torusBlockAverage L M A ⟨P.site + Pi.single P.dir2 1, P.dir1⟩ -
      Abelian.torusBlockAverage L M A ⟨P.site, P.dir2⟩ =
    (Abelian.torusBlockAverage L M A ⟨P.site, P.dir1⟩ - Abelian.pathSum (Pi.single · 1) A x
        (List.replicate L (P.dir1, true))) +
      (Abelian.torusBlockAverage L M A ⟨P.site + Pi.single P.dir1 1, P.dir2⟩ -
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir1 1)
          (List.replicate L (P.dir2, true))) -
      (Abelian.torusBlockAverage L M A ⟨P.site + Pi.single P.dir2 1, P.dir1⟩ -
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir2 1)
          (List.replicate L (P.dir1, true))) -
      (Abelian.torusBlockAverage L M A ⟨P.site, P.dir2⟩ - Abelian.pathSum (Pi.single · 1) A x
        (List.replicate L (P.dir2, true))) +
      ((Abelian.pathSum (Pi.single · 1) A x (List.replicate L (P.dir1, true)) +
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir1 1)
          (List.replicate L (P.dir2, true))) -
      (Abelian.pathSum (Pi.single · 1) A x (List.replicate L (P.dir2, true)) +
        Abelian.pathSum (Pi.single · 1) A (x + L • Pi.single P.dir2 1)
          (List.replicate L (P.dir1, true)))) := by ring
  rw [e]
  have := abs_add_le (Abelian.torusBlockAverage L M A ⟨P.site, P.dir1⟩ - Abelian.pathSum
    (Pi.single · 1) A x (List.replicate L (P.dir1, true))) (0 : ℝ)
  calc _ ≤ ℓ ^ 2 * m + ℓ ^ 2 * m + ℓ ^ 2 * m + ℓ ^ 2 * m + 4 * L ^ 2 * m := by
        refine (abs_add_le _ _).trans (add_le_add ?_ hs')
        refine (abs_sub _ _).trans (add_le_add ?_ h₄)
        refine (abs_sub _ _).trans (add_le_add ?_ h₃)
        exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

end CurlAverage

/-! ### `ℓ²` bounds -/

section L2

theorem card_pairs_le : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have := Fintype.card_subtype_le (fun q : ι × ι ↦ q.1 < q.2)
  rw [Fintype.card_prod] at this
  rw [sq]
  exact_mod_cast this

/-- **The curl is bounded in `ℓ²`**: `‖curl t‖² ≤ 16 d² ‖t‖²`. -/
theorem sum_sq_curl_le {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)
    (t : LatticeLink X ι → ℝ) :
    ∑ p, Abelian.curl e t p ^ 2 ≤ 16 * (Fintype.card ι : ℝ) ^ 2 * ∑ l, t l ^ 2 := by
  have hsite : ∀ (a : X) (μ : ι), ∑ x : X, t ⟨x + a, μ⟩ ^ 2 = ∑ x : X, t ⟨x, μ⟩ ^ 2 :=
    fun a μ ↦ Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl
  have hdir : ∀ μ : ι, ∑ x : X, t ⟨x, μ⟩ ^ 2 ≤ ∑ l, t l ^ 2 := fun μ ↦ by
    rw [Abelian.sum_latticeLink_eq (fun l ↦ t l ^ 2)]
    exact single_le_sum (f := fun μ ↦ ∑ x : X, t ⟨x, μ⟩ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ)
  have h0 := sum_nonneg fun l (_ : l ∈ univ) ↦ sq_nonneg (t l)
  calc ∑ p, Abelian.curl e t p ^ 2 ≤ ∑ p : LatticePlaquette X ι,
        4 * (t ⟨p.site, p.dir1⟩ ^ 2 + t ⟨p.site + e p.dir1, p.dir2⟩ ^ 2 +
          t ⟨p.site + e p.dir2, p.dir1⟩ ^ 2 + t ⟨p.site, p.dir2⟩ ^ 2) := by
        refine sum_le_sum fun p _ ↦ ?_
        rw [Abelian.curl_apply]
        nlinarith [sq_nonneg (t ⟨p.site, p.dir1⟩ - t ⟨p.site + e p.dir1, p.dir2⟩),
          sq_nonneg (t ⟨p.site, p.dir1⟩ + t ⟨p.site + e p.dir2, p.dir1⟩),
          sq_nonneg (t ⟨p.site, p.dir1⟩ + t ⟨p.site, p.dir2⟩),
          sq_nonneg (t ⟨p.site + e p.dir1, p.dir2⟩ + t ⟨p.site + e p.dir2, p.dir1⟩),
          sq_nonneg (t ⟨p.site + e p.dir1, p.dir2⟩ + t ⟨p.site, p.dir2⟩),
          sq_nonneg (t ⟨p.site + e p.dir2, p.dir1⟩ - t ⟨p.site, p.dir2⟩)]
    _ = ∑ q : {q : ι × ι // q.1 < q.2}, 4 * (∑ x : X, t ⟨x, q.1.1⟩ ^ 2 +
          ∑ x : X, t ⟨x, q.1.2⟩ ^ 2 + ∑ x : X, t ⟨x, q.1.1⟩ ^ 2 + ∑ x : X, t ⟨x, q.1.2⟩ ^ 2) := by
        rw [Abelian.sum_latticePlaquette_eq]
        refine sum_congr rfl fun q _ ↦ ?_
        dsimp only
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, hsite, hsite]
    _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2}, 16 * ∑ l, t l ^ 2 := by
        refine sum_le_sum fun q _ ↦ ?_
        nlinarith [hdir q.1.1, hdir q.1.2]
    _ = (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) * (16 * ∑ l, t l ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * (16 * ∑ l, t l ^ 2) :=
        mul_le_mul_of_nonneg_right card_pairs_le (by positivity)
    _ = _ := by ring

variable {L M : ℕ} [NeZero L] [NeZero M]

variable (L) in
/-- The constant of the curl of the block average. -/
noncomputable def curlAverageConstant (d : ℕ) : ℝ :=
  (4 * (2 * d * L + 2 * L : ℝ) ^ 2 + 4 * L ^ 2) ^ 2 *
    ((d : ℝ) ^ 2 * (Real.exp ((2 * d * L + 2 * L : ℝ) + 2 + L) * (2 / (1 - Real.exp (-1))) ^ d))
      ^ 2

/-- **The curl of the block average is bounded by the curl in `ℓ²`**, uniformly in the volume:
`‖curl (Q A)‖² ≤ C ‖curl A‖²`. -/
theorem sum_sq_curl_torusBlockAverage_le (A : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    ∑ P, Abelian.curl (Pi.single · 1) (Abelian.torusBlockAverage L M A) P ^ 2 ≤
      curlAverageConstant L (Fintype.card ι) * ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 := by
  set d := Fintype.card ι
  set R : ℝ := (2 * d * L + 2 * L : ℝ) + 2 + L
  set Kc : ℝ := 4 * (2 * d * L + 2 * L : ℝ) ^ 2 + 4 * L ^ 2
  set V : ℝ := Real.exp R * (2 / (1 - Real.exp (-1))) ^ d
  have hV0 : 0 ≤ V := by
    have := two_div_one_sub_exp_pos (show (0 : ℝ) < 1 by norm_num)
    positivity
  set Pn : (ι → ZMod (L * M)) → Finset (LatticePlaquette (ι → ZMod (L * M)) ι) :=
    fun x ↦ univ.filter fun p ↦ torusDist p.site x ≤ R
  have hPn : ∀ x, (#(Pn x) : ℝ) ≤ (d : ℝ) ^ 2 * V := fun x ↦
    Abelian.card_filter_torusDist_plaquette_le (L := L) (N := M) x R
  have hpt : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      Abelian.curl (Pi.single · 1) (Abelian.torusBlockAverage L M A) P ^ 2 ≤
        Kc ^ 2 * ((d : ℝ) ^ 2 * V) * ∑ p ∈ Pn (torusBlockCenter L M P.site),
          Abelian.curl (Pi.single · 1) A p ^ 2 := fun P ↦ by
    have h := abs_curl_torusBlockAverage_le A P
    have hcs := sq_sum_le_card_mul_sum_sq (s := Pn (torusBlockCenter L M P.site))
      (f := fun p ↦ |Abelian.curl (Pi.single · 1) A p|)
    simp only [sq_abs] at hcs
    have hm := Abelian.curlMass_nonneg (M := L * M) A (torusBlockCenter L M P.site) R
    have hs0 : 0 ≤ ∑ p ∈ Pn (torusBlockCenter L M P.site), Abelian.curl (Pi.single · 1) A p ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have hKc : 0 ≤ Kc := by positivity
    calc _ = |Abelian.curl (Pi.single · 1) (Abelian.torusBlockAverage L M A) P| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (Kc * Abelian.curlMass (L * M) A (torusBlockCenter L M P.site) R) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Kc ^ 2 * Abelian.curlMass (L * M) A (torusBlockCenter L M P.site) R ^ 2 := by ring
      _ ≤ Kc ^ 2 * (#(Pn (torusBlockCenter L M P.site)) *
            ∑ p ∈ Pn (torusBlockCenter L M P.site), Abelian.curl (Pi.single · 1) A p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ Kc ^ 2 * ((d : ℝ) ^ 2 * V *
            ∑ p ∈ Pn (torusBlockCenter L M P.site), Abelian.curl (Pi.single · 1) A p ^ 2) := by
          gcongr
          exact hPn _
      _ = _ := by ring
  -- the number of coarse plaquettes whose centre is near a site
  have hcount : ∀ y : ι → ZMod (L * M),
      (#(univ.filter fun P : LatticePlaquette (ι → ZMod M) ι ↦
        torusDist y (torusBlockCenter L M P.site) ≤ R) : ℝ) ≤ (d : ℝ) ^ 2 * V := fun y ↦ by
    rw [Finset.natCast_card_filter, Abelian.sum_latticePlaquette_eq]
    calc ∑ _q : {q : ι × ι // q.1 < q.2}, ∑ z : ι → ZMod M,
          (if torusDist y (torusBlockCenter L M z) ≤ R then (1 : ℝ) else 0)
        ≤ ∑ _q : {q : ι × ι // q.1 < q.2}, ∑ y' : ι → ZMod (L * M),
          (if torusDist y y' ≤ R then (1 : ℝ) else 0) :=
          sum_le_sum fun _ _ ↦ Abelian.sum_torusBlockCenter_le (L := L) (N := M)
            (fun y' ↦ if torusDist y y' ≤ R then (1 : ℝ) else 0)
            fun _ ↦ by split_ifs <;> norm_num
      _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2}, V := sum_le_sum fun _ _ ↦ by
          rw [← Finset.natCast_card_filter]
          exact card_filter_torusDist_le y R
      _ = Fintype.card {q : ι × ι // q.1 < q.2} * V := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right card_pairs_le hV0
  have hsum : ∑ P : LatticePlaquette (ι → ZMod M) ι, ∑ p ∈ Pn (torusBlockCenter L M P.site),
      Abelian.curl (Pi.single · 1) A p ^ 2 ≤
        (d : ℝ) ^ 2 * V * ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 := by
    calc ∑ P : LatticePlaquette (ι → ZMod M) ι, ∑ p ∈ Pn (torusBlockCenter L M P.site),
          Abelian.curl (Pi.single · 1) A p ^ 2
        = ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 *
            #(univ.filter fun P : LatticePlaquette (ι → ZMod M) ι ↦
              torusDist p.site (torusBlockCenter L M P.site) ≤ R) := by
          simp only [Pn, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [← sum_boole, mul_sum]
          refine sum_congr rfl fun P _ ↦ ?_
          split_ifs <;> simp
      _ ≤ ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 * ((d : ℝ) ^ 2 * V) :=
          sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hcount p.site) (sq_nonneg _)
      _ = _ := by rw [← sum_mul, mul_comm]
  calc _ ≤ ∑ P : LatticePlaquette (ι → ZMod M) ι, Kc ^ 2 * ((d : ℝ) ^ 2 * V) *
        ∑ p ∈ Pn (torusBlockCenter L M P.site), Abelian.curl (Pi.single · 1) A p ^ 2 :=
        sum_le_sum fun P _ ↦ hpt P
    _ = Kc ^ 2 * ((d : ℝ) ^ 2 * V) * ∑ P : LatticePlaquette (ι → ZMod M) ι,
        ∑ p ∈ Pn (torusBlockCenter L M P.site), Abelian.curl (Pi.single · 1) A p ^ 2 := by
        rw [mul_sum]
    _ ≤ Kc ^ 2 * ((d : ℝ) ^ 2 * V) * ((d : ℝ) ^ 2 * V *
        ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp only [curlAverageConstant, Kc, V, R, d]; ring

end L2

/-! ### Coercivity of the tower, uniformly in the volume -/

section Coercive

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

theorem sum_towerTreeRows_succ (K : ℕ) (f : towerTreeRows L N o (K + 1) → ℝ) :
    ∑ r, f r =
      ∑ r : towerTreeRows L N o K, f (Sum.inl r) + ∑ t : towerTree L N o K, f (Sum.inr t) :=
  Fintype.sum_sum_type f

theorem sum_towerRows_succ (K : ℕ) (f : towerRows L N o (K + 1) → ℝ) :
    ∑ r, f r = ∑ r₀, f (towerRowSucc o K r₀) + ∑ t, f (towerRowNew o K t) := by
  rw [Fintype.sum_sum_type, sum_towerTreeRows_succ, Fintype.sum_sum_type, ← add_assoc]
  rfl

variable (L o) in
/-- **The linearised constraint of the tower is bounded in `ℓ²`**, uniformly in the volume. -/
theorem exists_sum_sq_towerRowMap_le (K : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ ∀ (N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ),
    ∑ r, towerRowMap L N o K A r ^ 2 ≤ q * ∑ l, A l ^ 2 := by
  obtain ⟨a, α, ha, hα, h⟩ := exists_abs_towerRowMatrix_apply_le L o K
  set d := Fintype.card ι
  set κ : ℝ := (2 / (1 - Real.exp (-α))) ^ d
  have hκ : 0 ≤ κ := by have := two_div_one_sub_exp_pos hα; positivity
  refine ⟨a ^ 2 * (d * κ) * ((K + 1) * d * κ), by positivity, fun N _ A ↦ ?_⟩
  let _ : PseudoMetricSpace (ι → ZMod (towerSize L N (K + 1))) :=
    torusPseudoMetricSpace (towerSize L N (K + 1))
  have hA : towerRowMap L N o K A = towerRowMatrix L N o K *ᵥ A :=
    (LinearMap.toMatrix'_mulVec _ A).symm
  rw [hA]
  refine sum_sq_mulVec_le_of_abs_apply_le_exp (towerRowPos L N o K)
    (fun l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι ↦ l.site) ha (h N)
    (fun r ↦ ?_) (fun l ↦ ?_) (by positivity) A
  · change ∑ l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι,
      Real.exp (-(α * torusDist (towerRowPos L N o K r) l.site)) ≤ _
    rw [sum_latticeLink_site_eq (fun y ↦ Real.exp (-(α * torusDist (towerRowPos L N o K r) y)))]
    exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le _ hα) (by positivity)
  · change ∑ r, Real.exp (-(α * torusDist (towerRowPos L N o K r) l.site)) ≤ _
    refine (sum_towerRowPos_le K (fun y ↦ Real.exp (-(α * torusDist y l.site)))
      fun _ ↦ (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_
        (sum_exp_neg_mul_torusDist_le l.site hα)) (by positivity))
    exact sum_congr rfl fun y _ ↦ by rw [torusDist_comm]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sum_sq_sub_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    ∑ x, (f x - g x) ^ 2 ≤ 2 * ∑ x, f x ^ 2 + 2 * ∑ x, g x ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (f x + g x)]

/-- The values of a field on the axial trees of a level, `0` elsewhere. -/
theorem sum_sq_ite_treeLinks (K : ℕ) (g : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → ℝ) :
    ∑ l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι,
        (if l ∈ Abelian.treeLinks L (towerSize L N K) o then g l else 0) ^ 2 =
      ∑ t : towerTree L N o K, g t.1 ^ 2 := by
  rw [Finset.sum_coe_sort (Abelian.treeLinks L (towerSize L N K) o) (fun l ↦ g l ^ 2)]
  rw [← sum_filter_add_sum_filter_not univ
    (fun l ↦ l ∈ Abelian.treeLinks L (towerSize L N K) o)]
  rw [sum_eq_zero (s := univ.filter fun l ↦ l ∉ _) fun l hl ↦ by
    rw [ite_eq_right (mem_filter.1 hl).2]; ring, add_zero]
  rw [filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun l hl ↦ by rw [ite_eq_left hl]

variable (L o) in
/-- **Coercivity of the tower, uniformly in the volume**: a field `A` of `(ℤ/n_{K+1})^ι`
vanishing on the axial trees of its blocks has
`‖A‖² ≤ c_K (‖curl A‖² + ‖Q^{K+1} A‖² + ‖gauge rows of A‖²)`. The constant grows at most
geometrically in `K`: `c_{K+1} = C₁ + 2 L^d (2 + 4 c_K (1 + C_Q + 16 d² + q_K))` with the
one-step constants `C₁` (`Abelian.axialCurlConstant`), `C_Q` (`curlAverageConstant`) and `q_K`
the `ℓ²` bound of the constraint of `K + 1` steps. -/
theorem exists_sum_sq_le_towerRowMap (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (N : ℕ) [NeZero N]
      (A : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ),
      (∀ x l, torusAxialLink o x = some l → A l = 0) →
      ∑ l, A l ^ 2 ≤ c * (∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 +
        ∑ r, towerRowMap L N o K A r ^ 2) := by
  set d := Fintype.card ι
  set C₁ := Abelian.axialCurlConstant L d
  have hC₁ : 0 ≤ C₁ := Abelian.axialCurlConstant_nonneg d
  set P : ℝ := 2 * (L : ℝ) ^ d
  have hP : 0 ≤ P := by positivity
  set CQ := curlAverageConstant L d
  have hCQ : 0 ≤ CQ := by
    have := two_div_one_sub_exp_pos (show (0 : ℝ) < 1 by norm_num)
    unfold CQ curlAverageConstant
    positivity
  induction K with
  | zero =>
    refine ⟨C₁ + P, by positivity, fun N _ A hA ↦ ?_⟩
    have h : ∑ l, A l ^ 2 ≤ C₁ * ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 +
        P * ∑ c, towerRowMap L N o 0 A (Sum.inl c) ^ 2 :=
      Abelian.sum_sq_le_of_axial (L := L) (N := N) ho ho' (A := A) hA
    have hrows : ∑ r, towerRowMap L N o 0 A r ^ 2 =
        ∑ c, towerRowMap L N o 0 A (Sum.inl c) ^ 2 := by
      rw [Fintype.sum_sum_type, add_eq_left]
      exact Fintype.sum_eq_zero _ fun r ↦ PEmpty.elim r
    rw [hrows]
    have h1 := sum_nonneg fun p (_ : p ∈ univ) ↦ sq_nonneg
      (Abelian.curl (Pi.single · 1) A p)
    have h2 := sum_nonneg fun c (_ : c ∈ univ) ↦ sq_nonneg (towerRowMap L N o 0 A (Sum.inl c))
    refine h.trans ?_
    nlinarith
  | succ K ih =>
    classical
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨q, hq, hqK⟩ := exists_sum_sq_towerRowMap_le L o K
    set cc : ℝ := 16 * (d : ℝ) ^ 2
    have hcc : 0 ≤ cc := by positivity
    refine ⟨C₁ + P * (2 + 4 * c * (1 + CQ + cc + q)), by positivity, fun N _ A hA ↦ ?_⟩
    set g := towerStep L N (K + 1) A
    set t : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ :=
      (fun l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι ↦
        if l ∈ Abelian.treeLinks L (towerSize L N K) o then g l else 0 :
          LatticeLink (ι → ZMod (L * towerSize L N K)) ι → ℝ)
    set g' : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ := g - t
    have hg' : ∀ x l, torusAxialLink o x = some l → g' l = 0 := fun x l hl ↦ by
      have hmem : l ∈ Abelian.treeLinks L (towerSize L N K) o := Abelian.mem_treeLinks.2 ⟨x, hl⟩
      change g l - (if l ∈ Abelian.treeLinks L (towerSize L N K) o then g l else 0) = 0
      rw [ite_eq_left hmem, sub_self]
    have h₀ : ∑ l, A l ^ 2 ≤ C₁ * ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2 +
        P * ∑ c, towerStep L N (K + 1) A c ^ 2 :=
      Abelian.sum_sq_le_of_axial (L := L) (N := towerSize L N (K + 1)) ho ho' (A := A) hA
    have h₁ := h N g' hg'
    set X := ∑ p, Abelian.curl (Pi.single · 1) A p ^ 2
    set Y := ∑ r, towerRowMap L N o K g r ^ 2
    set T := ∑ tt : towerTree L N o K, g tt.1 ^ 2
    have hT : ∑ l, t l ^ 2 = T := sum_sq_ite_treeLinks K g
    have hX0 : 0 ≤ X := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hY0 : 0 ≤ Y := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ sq_nonneg _
    -- the pieces
    have hg : ∑ l, g l ^ 2 ≤ 2 * ∑ l, g' l ^ 2 + 2 * T := by
      have := sum_sq_sub_le g' (fun l ↦ -t l)
      simp only [sub_neg_eq_add, neg_sq] at this
      rw [hT] at this
      refine le_trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_)) this
      simp only [g', Pi.sub_apply, sub_add_cancel]
    have hcurl : ∑ p, Abelian.curl (Pi.single · 1) g' p ^ 2 ≤ 2 * CQ * X + 2 * cc * T := by
      have e : ∀ p, Abelian.curl (Pi.single · 1) g' p =
          Abelian.curl (Pi.single · 1) g p - Abelian.curl (Pi.single · 1) t p := fun p ↦ by
        simp only [g', map_sub, Pi.sub_apply]
      simp only [e]
      refine (sum_sq_sub_le _ _).trans ?_
      have h₃ : ∑ P, Abelian.curl (Pi.single · 1) g P ^ 2 ≤ CQ * X :=
        sum_sq_curl_torusBlockAverage_le (L := L) (M := towerSize L N (K + 1)) A
      have h₄ := sum_sq_curl_le (Pi.single · (1 : ZMod (towerSize L N (K + 1)))) t
      rw [hT] at h₄
      nlinarith
    have hrow : ∑ r, towerRowMap L N o K g' r ^ 2 ≤ 2 * Y + 2 * q * T := by
      have e : ∀ r, towerRowMap L N o K g' r = towerRowMap L N o K g r - towerRowMap L N o K t r :=
        fun r ↦ by simp only [g', map_sub, Pi.sub_apply]
      simp only [e]
      refine (sum_sq_sub_le _ _).trans ?_
      have := hqK N t
      rw [hT] at this
      nlinarith
    have hrows : ∑ r, towerRowMap L N o (K + 1) A r ^ 2 = Y + T := by
      rw [sum_towerRows_succ]
      congr 1
      · exact sum_congr rfl fun r₀ _ ↦ by rcases r₀ with c | r₀ <;> rfl
    rw [hrows]
    change ∑ l, A l ^ 2 ≤ _ * (X + (Y + T))
    have hg'' : ∑ l, g' l ^ 2 ≤ c * (2 * CQ * X + 2 * cc * T + (2 * Y + 2 * q * T)) :=
      h₁.trans (mul_le_mul_of_nonneg_left (add_le_add hcurl hrow) hc)
    have hfin : ∑ l, A l ^ 2 ≤ C₁ * X + P * (2 * (c * (2 * CQ * X + 2 * cc * T +
        (2 * Y + 2 * q * T))) + 2 * T) :=
      by
        have h₅ : ∑ l, g l ^ 2 ≤ 2 * (c * (2 * CQ * X + 2 * cc * T + (2 * Y + 2 * q * T))) +
            2 * T := by linarith [hg'', hg]
        have h₆ := mul_le_mul_of_nonneg_left h₅ hP
        change ∑ l, A l ^ 2 ≤ C₁ * X + P * ∑ l, g l ^ 2 at h₀
        linarith
    refine hfin.trans ?_
    have hcX : 0 ≤ c * X := mul_nonneg hc hX0
    have hcY : 0 ≤ c * Y := mul_nonneg hc hY0
    have hcT : 0 ≤ c * T := mul_nonneg hc hT0
    nlinarith [mul_nonneg hP hcX, mul_nonneg hP hcY, mul_nonneg hP hcT, mul_nonneg hP hT0,
      mul_nonneg (mul_nonneg hP hCQ) hcX, mul_nonneg (mul_nonneg hP hcc) hcT,
      mul_nonneg (mul_nonneg hP hq) hcT, mul_nonneg hC₁ hY0, mul_nonneg hC₁ hT0,
      mul_nonneg (mul_nonneg hP hCQ) hcY, mul_nonneg (mul_nonneg hP hCQ) hcT,
      mul_nonneg (mul_nonneg hP hcc) hcX, mul_nonneg (mul_nonneg hP hcc) hcY,
      mul_nonneg (mul_nonneg hP hq) hcX, mul_nonneg (mul_nonneg hP hq) hcY]

end Coercive

/-! ### A right inverse of the constraint, bounded in `ℓ²` -/

section RightInverse

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L N o) in
/-- The field equal to `v` on the axial trees of the blocks of `(ℤ/n_{K+1})^ι` and `0` elsewhere. -/
noncomputable def towerTreeExtend (K : ℕ) :
    (towerTree L N o K → ℝ) →ₗ[ℝ] (LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ) where
  toFun v := (fun l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι ↦
    if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then v ⟨l, h⟩ else 0 :
      LatticeLink (ι → ZMod (L * towerSize L N K)) ι → ℝ)
  map_add' v w := by
    funext l
    change (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then (v + w) ⟨l, h⟩ else 0) =
      (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then v ⟨l, h⟩ else 0) +
        (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then w ⟨l, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c v := by
    funext l
    change (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then (c • v) ⟨l, h⟩ else 0) =
      c * (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then v ⟨l, h⟩ else 0)
    split_ifs <;> simp

theorem towerTreeExtend_apply_val (K : ℕ) (v : towerTree L N o K → ℝ) (t : towerTree L N o K) :
    towerTreeExtend L N o K v t.1 = v t := by
  change (if h : t.1 ∈ Abelian.treeLinks L (towerSize L N K) o then v ⟨t.1, h⟩ else 0) = v t
  rw [dite_eq_left t.2]

theorem sum_sq_towerTreeExtend (K : ℕ) (v : towerTree L N o K → ℝ) :
    ∑ l, towerTreeExtend L N o K v l ^ 2 = ∑ t, v t ^ 2 := by
  change ∑ l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι,
    (if h : l ∈ Abelian.treeLinks L (towerSize L N K) o then v ⟨l, h⟩ else 0) ^ 2 = _
  rw [← sum_filter_add_sum_filter_not univ
    (fun l ↦ l ∈ Abelian.treeLinks L (towerSize L N K) o)]
  rw [sum_eq_zero (s := univ.filter fun l ↦ l ∉ _) fun l hl ↦ by
    rw [dite_eq_right (mem_filter.1 hl).2]; ring, add_zero]
  rw [filter_mem_eq_inter, univ_inter, ← Finset.sum_coe_sort]
  exact sum_congr rfl fun t _ ↦ by rw [dite_eq_left t.2]

variable (L N o) in
/-- **A right inverse of the linearised constraint of the tower**, with values in the fields
vanishing on the axial trees of the finest blocks: the face field of the coarse data at every
level, corrected on the trees of the intermediate levels. -/
noncomputable def towerRightInv : (K : ℕ) →
    (towerRows L N o K → ℝ) →ₗ[ℝ] (LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ)
  | 0 => Abelian.faceField L N ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl
  | K + 1 => Abelian.faceField L (towerSize L N (K + 1)) ∘ₗ
      (towerRightInv K ∘ₗ LinearMap.funLeft ℝ ℝ (towerRowSucc o K) +
        (LinearMap.id - towerRightInv K ∘ₗ towerRowMap L N o K) ∘ₗ towerTreeExtend L N o K ∘ₗ
          LinearMap.funLeft ℝ ℝ (towerRowNew o K))

omit [Fintype ι] in
theorem faceField_axial {M : ℕ} [NeZero M] (B : LatticeLink (ι → ZMod M) ι → ℝ)
    {x : ι → ZMod (L * M)} {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hx : torusAxialLink o x = some l) : Abelian.faceField L M B l = 0 := by
  have := Abelian.torusBlockOffset_site_add_one_lt hx
  exact Abelian.faceField_eq_zero B (by omega)

/-- **The right inverse vanishes on the axial trees and solves the constraint.** -/
theorem towerRightInv_spec (K : ℕ) (w : towerRows L N o K → ℝ) :
    (∀ x l, torusAxialLink o x = some l → towerRightInv L N o K w l = 0) ∧
      towerRowMap L N o K (towerRightInv L N o K w) = w := by
  induction K with
  | zero =>
    refine ⟨fun x l hl ↦ faceField_axial (L := L) (M := N) _ hl, ?_⟩
    funext r
    rcases r with c | r
    · exact congrFun (Abelian.torusBlockAverage_faceField (L := L) (N := N) _) c
    · exact r.elim
  | succ K ih =>
    set u : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ :=
      towerRightInv L N o K (w ∘ towerRowSucc o K) +
        (towerTreeExtend L N o K (w ∘ towerRowNew o K) - towerRightInv L N o K
          (towerRowMap L N o K (towerTreeExtend L N o K (w ∘ towerRowNew o K))))
    have hu : towerRightInv L N o (K + 1) w = Abelian.faceField L (towerSize L N (K + 1)) u := rfl
    have hQ : towerStep L N (K + 1) (towerRightInv L N o (K + 1) w) = u := by
      rw [hu]
      exact Abelian.torusBlockAverage_faceField (L := L) (N := towerSize L N (K + 1)) u
    refine ⟨fun x l hl ↦ by rw [hu]; exact faceField_axial _ hl, ?_⟩
    funext r
    rcases towerRows_succ_cases K r with ⟨r₀, rfl⟩ | ⟨t, rfl⟩
    · have e : towerRowMap L N o (K + 1) (towerRightInv L N o (K + 1) w) (towerRowSucc o K r₀) =
          towerRowMap L N o K (towerStep L N (K + 1) (towerRightInv L N o (K + 1) w)) r₀ := by
        rcases r₀ with c | r₀ <;> rfl
      rw [e, hQ]
      simp only [u, map_add, map_sub, (ih _).2, sub_self, Pi.add_apply, Pi.zero_apply, add_zero]
      rfl
    · have e : towerRowMap L N o (K + 1) (towerRightInv L N o (K + 1) w) (towerRowNew o K t) =
          towerStep L N (K + 1) (towerRightInv L N o (K + 1) w) t.1 := rfl
      rw [e, hQ]
      have h₁ := (ih (w ∘ towerRowSucc o K)).1
      have h₂ := (ih (towerRowMap L N o K (towerTreeExtend L N o K (w ∘ towerRowNew o K)))).1
      obtain ⟨x, hx⟩ := Abelian.mem_treeLinks.1 t.2
      have a1 : towerRightInv L N o K (w ∘ towerRowSucc o K) t.1 = 0 := h₁ x t.1 hx
      have a2 : towerRightInv L N o K (towerRowMap L N o K
          (towerTreeExtend L N o K (w ∘ towerRowNew o K))) t.1 = 0 := h₂ x t.1 hx
      have a3 : towerTreeExtend L N o K (w ∘ towerRowNew o K) t.1 = (w ∘ towerRowNew o K) t :=
        towerTreeExtend_apply_val K _ t
      change towerRightInv L N o K (w ∘ towerRowSucc o K) t.1 +
        (towerTreeExtend L N o K (w ∘ towerRowNew o K) t.1 - towerRightInv L N o K
          (towerRowMap L N o K (towerTreeExtend L N o K (w ∘ towerRowNew o K))) t.1) = _
      rw [a1, a2, a3, zero_add, sub_zero]
      rfl

variable (L o) in
/-- **The right inverse is bounded in `ℓ²`**, uniformly in the volume. -/
theorem exists_sum_sq_towerRightInv_le (K : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ ∀ (N : ℕ) [NeZero N]
    (w : towerRows L N o K → ℝ),
    ∑ l, towerRightInv L N o K w l ^ 2 ≤ r * ∑ i, w i ^ 2 := by
  set d := Fintype.card ι
  have hLd : (0 : ℝ) ≤ (L : ℝ) ^ d := by positivity
  induction K with
  | zero =>
    refine ⟨(L : ℝ) ^ d, hLd, fun N _ w ↦ ?_⟩
    have h := Abelian.sum_sq_faceField_le (L := L) (N := N) (w ∘ Sum.inl)
    have h' : ∑ c, (w ∘ Sum.inl) c ^ 2 ≤ ∑ i, w i ^ 2 := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left h' hLd)
  | succ K ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨q, hq, hqK⟩ := exists_sum_sq_towerRowMap_le L o K
    refine ⟨(L : ℝ) ^ d * (3 * (r + 1 + r * q)), by positivity, fun N _ w ↦ ?_⟩
    set w₀ := w ∘ towerRowSucc o K
    set h₀ := w ∘ towerRowNew o K
    set u : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ :=
      towerRightInv L N o K w₀ + (towerTreeExtend L N o K h₀ - towerRightInv L N o K
        (towerRowMap L N o K (towerTreeExtend L N o K h₀)))
    have hu : towerRightInv L N o (K + 1) w = Abelian.faceField L (towerSize L N (K + 1)) u := rfl
    have hF : ∑ l, towerRightInv L N o (K + 1) w l ^ 2 ≤ (L : ℝ) ^ d * ∑ l, u l ^ 2 := by
      rw [hu]
      exact Abelian.sum_sq_faceField_le (L := L) (N := towerSize L N (K + 1)) u
    have hw : ∑ i, w i ^ 2 = ∑ i, w₀ i ^ 2 + ∑ t, h₀ t ^ 2 := sum_towerRows_succ K _
    set a := ∑ l, towerRightInv L N o K w₀ l ^ 2
    set b := ∑ l, towerTreeExtend L N o K h₀ l ^ 2
    set c := ∑ l, towerRightInv L N o K
      (towerRowMap L N o K (towerTreeExtend L N o K h₀)) l ^ 2
    have hu3 : ∑ l, u l ^ 2 ≤ 3 * (a + b + c) := by
      simp only [a, b, c, mul_add, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ ↦ ?_
      simp only [u, Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (towerRightInv L N o K w₀ l - towerTreeExtend L N o K h₀ l),
        sq_nonneg (towerRightInv L N o K w₀ l + towerRightInv L N o K
          (towerRowMap L N o K (towerTreeExtend L N o K h₀)) l),
        sq_nonneg (towerTreeExtend L N o K h₀ l + towerRightInv L N o K
          (towerRowMap L N o K (towerTreeExtend L N o K h₀)) l)]
    have ha : a ≤ r * ∑ i, w₀ i ^ 2 := h N w₀
    have hb : b = ∑ t, h₀ t ^ 2 := sum_sq_towerTreeExtend K h₀
    have hc : c ≤ r * (q * ∑ t, h₀ t ^ 2) := by
      refine (h N _).trans (mul_le_mul_of_nonneg_left ?_ hr)
      rw [← hb]
      exact hqK N _
    have hw₀ := sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (w₀ i)
    have hh₀ := sum_nonneg fun t (_ : t ∈ univ) ↦ sq_nonneg (h₀ t)
    rw [hw]
    refine hF.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hu3.trans ?_) hLd
    nlinarith [mul_nonneg hr hw₀, mul_nonneg hr hh₀, mul_nonneg (mul_nonneg hr hq) hh₀,
      mul_nonneg hq hh₀]

end RightInverse

/-! ### The linearised problem in coordinates -/

section Coordinates

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L N o) in
/-- **The linearised constraint of the tower in axial coordinates**: the constraint of the
fields vanishing on the axial trees of the finest blocks, in their values off the trees. -/
noncomputable def towerConstraintMatrix (K : ℕ) :
    Matrix (towerRows L N o K) (Abelian.AxialLink L (towerSize L N K) o) ℝ :=
  fun r a ↦ towerRowMatrix L N o K r a.1

/-- A sum over the links of a field vanishing on the trees is a sum over the axial links. -/
theorem sum_axialExtend_eq (K : ℕ) (f : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → ℝ → ℝ)
    (hf : ∀ l, f l 0 = 0) (y : Abelian.AxialLink L (towerSize L N K) o → ℝ) :
    ∑ l, f l (Abelian.axialExtend L (towerSize L N K) o y l) = ∑ a, f a.1 (y a) := by
  calc ∑ l, f l (Abelian.axialExtend L (towerSize L N K) o y l)
      = ∑ l ∈ univ.filter fun l ↦ l ∉ Abelian.treeLinks L (towerSize L N K) o,
          f l (Abelian.axialExtend L (towerSize L N K) o y l) := by
        refine (sum_filter_of_ne fun l _ hl ↦ ?_).symm
        by_contra h
        exact hl (by simp [Abelian.axialExtend, h, hf])
    _ = ∑ a : Abelian.AxialLink L (towerSize L N K) o,
          f a.1 (Abelian.axialExtend L (towerSize L N K) o y a.1) :=
        sum_subtype _ (by simp) (fun l ↦ f l (Abelian.axialExtend L (towerSize L N K) o y l))
    _ = _ := sum_congr rfl fun a _ ↦ by rw [Abelian.axialExtend_apply_val]

theorem towerConstraintMatrix_mulVec (K : ℕ) (y : Abelian.AxialLink L (towerSize L N K) o → ℝ) :
    towerConstraintMatrix L N o K *ᵥ y =
      towerRowMap L N o K (Abelian.axialExtend L (towerSize L N K) o y) := by
  funext r
  refine (sum_axialExtend_eq K (fun l v ↦ towerRowMatrix L N o K r l * v) (fun _ ↦ mul_zero _)
    y).symm.trans ?_
  exact (towerRowMap_apply_eq_sum K _ r).symm

theorem axialCurlMatrix_mulVec (K : ℕ) (y : Abelian.AxialLink L (towerSize L N K) o → ℝ) :
    axialCurlMatrix L (towerSize L N K) o *ᵥ y =
      Abelian.curl (Pi.single · 1) (Abelian.axialExtend L (towerSize L N K) o y) := by
  rw [Abelian.mul_axialExtendMatrix_mulVec, Abelian.curlMatrix_mulVec]

theorem dotProduct_self_eq_sum_axialExtend (K : ℕ)
    (y : Abelian.AxialLink L (towerSize L N K) o → ℝ) :
    y ⬝ᵥ y = ∑ l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι,
      Abelian.axialExtend L (towerSize L N K) o y l ^ 2 := by
  have h := sum_axialExtend_eq K (fun _ v ↦ v ^ 2) (fun _ ↦ by ring) y
  rw [dotProduct]
  refine (sum_congr rfl fun a _ ↦ by ring).trans (h.symm.trans ?_)
  rfl

theorem dotProduct_saddleForm_mulVec (K : ℕ) (y : Abelian.AxialLink L (towerSize L N K) o → ℝ) :
    y ⬝ᵥ (saddleForm ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
        axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) *ᵥ y) =
      ∑ p : LatticePlaquette (ι → ZMod (towerSize L N (K + 1))) ι,
        Abelian.curl (Pi.single · 1) (Abelian.axialExtend L (towerSize L N K) o y) p ^ 2 +
        ∑ r, towerRowMap L N o K (Abelian.axialExtend L (towerSize L N K) o y) r ^ 2 := by
  have hq : ∀ {κ : Type u} [Fintype κ]
      (F : Matrix κ (Abelian.AxialLink L (towerSize L N K) o) ℝ),
      y ⬝ᵥ ((Fᵀ * F) *ᵥ y) = (F *ᵥ y) ⬝ᵥ (F *ᵥ y) := fun F ↦ by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [saddleForm, add_mulVec, dotProduct_add, hq, hq, axialCurlMatrix_mulVec,
    towerConstraintMatrix_mulVec]
  simp only [dotProduct, sq]
  rfl

variable (L o) in
/-- **The saddle form of the tower is coercive, uniformly in the volume.** -/
theorem exists_mul_dotProduct_le_towerSaddleForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N] (y : Abelian.AxialLink L (towerSize L N K) o → ℝ),
      γ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (saddleForm ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
        axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) *ᵥ y) := by
  obtain ⟨c, hc, h⟩ := exists_sum_sq_le_towerRowMap L o ho ho' K
  refine ⟨(c + 1)⁻¹, by positivity, fun N _ y ↦ ?_⟩
  rw [dotProduct_saddleForm_mulVec, dotProduct_self_eq_sum_axialExtend, inv_mul_le_iff₀
    (by positivity)]
  have hA : ∑ l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι,
      Abelian.axialExtend L (towerSize L N K) o y l ^ 2 ≤
        c * (∑ p : LatticePlaquette (ι → ZMod (towerSize L N (K + 1))) ι,
          Abelian.curl (Pi.single · 1) (Abelian.axialExtend L (towerSize L N K) o y) p ^ 2 +
          ∑ r, towerRowMap L N o K (Abelian.axialExtend L (towerSize L N K) o y) r ^ 2) :=
    h N (Abelian.axialExtend L (towerSize L N K) o y) fun x l hl ↦
      Abelian.axialExtend_of_torusAxialLink y hl
  have h0 : 0 ≤ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N (K + 1))) ι,
      Abelian.curl (Pi.single · 1) (Abelian.axialExtend L (towerSize L N K) o y) p ^ 2 +
        ∑ r, towerRowMap L N o K (Abelian.axialExtend L (towerSize L N K) o y) r ^ 2 := by
    positivity
  nlinarith

variable (L o) in
/-- **The saddle form of the tower is bounded**, uniformly in the volume. -/
theorem exists_dotProduct_towerSaddleForm_le (K : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (N : ℕ) [NeZero N] (y : Abelian.AxialLink L (towerSize L N K) o → ℝ),
      y ⬝ᵥ (saddleForm ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
        axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) *ᵥ y) ≤
        m * (y ⬝ᵥ y) := by
  obtain ⟨q, hq, h⟩ := exists_sum_sq_towerRowMap_le L o K
  refine ⟨16 * (Fintype.card ι : ℝ) ^ 2 + q + 1, by positivity, fun N _ y ↦ ?_⟩
  rw [dotProduct_saddleForm_mulVec, dotProduct_self_eq_sum_axialExtend]
  have h1 : ∑ p : LatticePlaquette (ι → ZMod (towerSize L N (K + 1))) ι,
      Abelian.curl (Pi.single · 1) (Abelian.axialExtend L (towerSize L N K) o y) p ^ 2 ≤
        16 * (Fintype.card ι : ℝ) ^ 2 * ∑ l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι,
          Abelian.axialExtend L (towerSize L N K) o y l ^ 2 :=
    sum_sq_curl_le (Pi.single · (1 : ZMod (L * towerSize L N K)))
      (Abelian.axialExtend L (towerSize L N K) o y)
  have h2 := h N (Abelian.axialExtend L (towerSize L N K) o y)
  have h3 := sum_nonneg fun (l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι)
    (_ : l ∈ univ) ↦ sq_nonneg (Abelian.axialExtend L (towerSize L N K) o y l)
  nlinarith

variable (L N o) in
/-- The right inverse of the constraint in axial coordinates. -/
noncomputable def towerRightInvMatrix (K : ℕ) :
    Matrix (Abelian.AxialLink L (towerSize L N K) o) (towerRows L N o K) ℝ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℝ ℝ (fun a : Abelian.AxialLink L (towerSize L N K) o ↦
    (a.1 : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι)) ∘ₗ towerRightInv L N o K)

theorem towerRightInvMatrix_mulVec (K : ℕ) (w : towerRows L N o K → ℝ)
    (a : Abelian.AxialLink L (towerSize L N K) o) :
    (towerRightInvMatrix L N o K *ᵥ w) a = towerRightInv L N o K w a.1 := by
  rw [towerRightInvMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem axialExtend_towerRightInvMatrix_mulVec (K : ℕ) (w : towerRows L N o K → ℝ) :
    Abelian.axialExtend L (towerSize L N K) o (towerRightInvMatrix L N o K *ᵥ w) =
      towerRightInv L N o K w := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L (towerSize L N K) o
  · obtain ⟨x, hx⟩ := Abelian.mem_treeLinks.1 h
    rw [Abelian.axialExtend_of_torusAxialLink _ hx, (towerRightInv_spec K w).1 x l hx]
  · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L (towerSize L N K) o).1 from rfl,
      Abelian.axialExtend_apply_val, towerRightInvMatrix_mulVec]

theorem towerConstraintMatrix_mul_towerRightInvMatrix (K : ℕ) :
    towerConstraintMatrix L N o K * towerRightInvMatrix L N o K = 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply, ← mulVec_mulVec,
    towerConstraintMatrix_mulVec, axialExtend_towerRightInvMatrix_mulVec,
    (towerRightInv_spec K w).2]

variable (L o) in
theorem exists_dotProduct_towerRightInvMatrix_le (K : ℕ) : ∃ r : ℝ, 0 < r ∧
    ∀ (N : ℕ) [NeZero N] (w : towerRows L N o K → ℝ),
      (towerRightInvMatrix L N o K *ᵥ w) ⬝ᵥ (towerRightInvMatrix L N o K *ᵥ w) ≤ r * (w ⬝ᵥ w) := by
  obtain ⟨r, hr, h⟩ := exists_sum_sq_towerRightInv_le L o K
  refine ⟨r + 1, by positivity, fun N _ w ↦ ?_⟩
  rw [dotProduct_self_eq_sum_axialExtend, axialExtend_towerRightInvMatrix_mulVec]
  have h1 := h N w
  have h2 : w ⬝ᵥ w = ∑ i, w i ^ 2 := by simp only [dotProduct, sq]
  rw [h2]
  have h3 := sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (w i)
  nlinarith

end Coordinates

/-! ### The inverse of the linearised `k`-step problem decays, uniformly in the volume -/

section Inverse

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- Sums over the plaquettes at their sites: at most `d²` sums over the sites. -/
theorem sum_latticePlaquette_site_le {M : ℕ} [NeZero M] (f : (ι → ZMod M) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ p : LatticePlaquette (ι → ZMod M) ι, f p.site ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ y, f y := by
  rw [Abelian.sum_latticePlaquette_eq]
  dsimp only
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right card_pairs_le (sum_nonneg fun y _ ↦ hf y)

/-- The exponential sums of the torus, as a function of the rate. -/
noncomputable def torusExpSum (d : ℕ) (t : ℝ) : ℝ :=
  |2 / (1 - Real.exp (-t))| ^ d

theorem torusExpSum_nonneg (d : ℕ) (t : ℝ) : 0 ≤ torusExpSum d t :=
  pow_nonneg (abs_nonneg _) _

theorem sum_exp_le_torusExpSum {M : ℕ} [NeZero M] (s : ι → ZMod M) {t : ℝ} (ht : 0 < t) :
    ∑ y, Real.exp (-(t * torusDist s y)) ≤ torusExpSum (Fintype.card ι) t := by
  rw [torusExpSum, abs_of_pos (two_div_one_sub_exp_pos ht)]
  exact sum_exp_neg_mul_torusDist_le s ht

variable (L o) in
/-- **The inverse of the linearised `(K + 1)`-step problem decays exponentially, uniformly in the
volume**: the minimiser, the Green's function and the multipliers of the saddle-point problem of
the tower (`towerConstraintMatrix`, the curl `axialCurlMatrix` of the finest level) have kernels
at most `C e^{-ε d}` at the positions of the axial links and of the rows in the finest torus,
with `C`, `ε` depending on `d`, `L` and `K` only. -/
theorem exists_abs_towerSaddle_apply_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃ Kc ε : ℝ, 0 ≤ Kc ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N],
      (∀ (a : Abelian.AxialLink L (towerSize L N K) o) (r : towerRows L N o K),
        |saddleMinimizer ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
          axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) a r| ≤
        Kc * Real.exp (-(ε * torusDist (a.1.site : ι → ZMod (towerSize L N (K + 1)))
          (towerRowPos L N o K r)))) ∧
      (∀ a b : Abelian.AxialLink L (towerSize L N K) o,
        |saddleGreen ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
          axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) a b| ≤
        Kc * Real.exp (-(ε * torusDist a.1.site b.1.site))) ∧
      (∀ r r' : towerRows L N o K,
        |saddleMultiplier ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
          axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) r r'| ≤
        Kc * Real.exp (-(ε * torusDist (towerRowPos L N o K r) (towerRowPos L N o K r')))) ∧
      (∀ (r : towerRows L N o K) (a : Abelian.AxialLink L (towerSize L N K) o),
        |saddleGreenMultiplier ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
          axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K) r a| ≤
        Kc * Real.exp (-(ε * torusDist (towerRowPos L N o K r)
          (a.1.site : ι → ZMod (towerSize L N (K + 1)))))) := by
  set d := Fintype.card ι
  obtain ⟨γ, hγ, hcoer⟩ := exists_mul_dotProduct_le_towerSaddleForm L o ho ho' K
  obtain ⟨m, hm, hmM⟩ := exists_dotProduct_towerSaddleForm_le L o K
  obtain ⟨rr, hrr, hR⟩ := exists_dotProduct_towerRightInvMatrix_le L o K
  obtain ⟨aR, αR, haR, hαR, hRow⟩ := exists_abs_towerRowMatrix_apply_le L o K
  set κX : ℝ → ℝ := fun t ↦ d * torusExpSum d t
  set κY : ℝ → ℝ := fun t ↦ (K + 1) * d * torusExpSum d t
  set κP : ℝ → ℝ := fun t ↦ (d : ℝ) ^ 2 * torusExpSum d t
  have hκX0 : ∀ t, 0 ≤ κX t := fun t ↦ by have := torusExpSum_nonneg d t; positivity
  have hκY0 : ∀ t, 0 ≤ κY t := fun t ↦ by have := torusExpSum_nonneg d t; positivity
  -- the kernel of the curl and of its square
  set cD : ℝ := 4 * Real.exp (αR * 1)
  have hcD : 0 ≤ cD := by positivity
  set c₁ : ℝ := cD * cD * κP (min αR αR / 2)
  set c₂ : ℝ := aR * aR * κY (min αR αR / 2)
  set δM : ℝ := min (min αR αR / 2) (min αR αR / 2)
  have hδM : 0 < δM := by simp [δM, hαR]
  set cM : ℝ := c₁ + c₂ + aR
  have hcM : 0 ≤ cM := by
    have := torusExpSum_nonneg d (min αR αR / 2)
    positivity
  set σ : ℝ := (m * rr)⁻¹
  have hσ : 0 < σ := by positivity
  obtain ⟨Kc, ε, hKc, hε, hsaddle⟩ := exists_abs_saddle_apply_le.{u} γ σ cM δM κX κY hγ hσ
    hcM hδM hκX0 hκY0
  refine ⟨Kc, ε, hKc, hε, fun N _ ↦ ?_⟩
  let _ : PseudoMetricSpace (ι → ZMod (towerSize L N (K + 1))) :=
    torusPseudoMetricSpace (towerSize L N (K + 1))
  set E := (axialCurlMatrix L (towerSize L N K) o)ᵀ * axialCurlMatrix L (towerSize L N K) o
  set C := towerConstraintMatrix L N o K
  set pX : Abelian.AxialLink L (towerSize L N K) o → (ι → ZMod (towerSize L N (K + 1))) :=
    fun a ↦ a.1.site
  have hκX : ∀ (s : ι → ZMod (towerSize L N (K + 1))) (t : ℝ), 0 < t →
      ∑ a, Real.exp (-(t * dist s (pX a))) ≤ κX t := fun s t ht ↦ by
    set g : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → ℝ :=
      fun l ↦ Real.exp (-(t * torusDist s l.site))
    change ∑ a : Abelian.AxialLink L (towerSize L N K) o, g a.1 ≤ _
    rw [← sum_subtype (univ.filter fun l ↦ l ∉ Abelian.treeLinks L (towerSize L N K) o)
      (by simp) g]
    calc ∑ l ∈ univ.filter fun l ↦ l ∉ Abelian.treeLinks L (towerSize L N K) o, g l
        ≤ ∑ l, g l := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ (Real.exp_pos _).le
      _ = d * ∑ y, Real.exp (-(t * torusDist s y)) :=
          sum_latticeLink_site_eq (M := towerSize L N (K + 1))
            (fun y ↦ Real.exp (-(t * torusDist s y)))
      _ ≤ κX t := mul_le_mul_of_nonneg_left (sum_exp_le_torusExpSum s ht) (by positivity)
  have hκY : ∀ (s : ι → ZMod (towerSize L N (K + 1))) (t : ℝ), 0 < t →
      ∑ r, Real.exp (-(t * dist s (towerRowPos L N o K r))) ≤ κY t := fun s t ht ↦ by
    refine (sum_towerRowPos_le K (fun y ↦ Real.exp (-(t * torusDist s y)))
      fun _ ↦ (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_exp_le_torusExpSum s ht) (by positivity)
  have hCd : ∀ r a, |C r a| ≤ aR * Real.exp (-(αR * dist (towerRowPos L N o K r) (pX a))) :=
    fun r a ↦ hRow N r a.1
  have hCt : ∀ a r, |Cᵀ a r| ≤ aR * Real.exp (-(αR * dist (pX a) (towerRowPos L N o K r))) :=
    fun a r ↦ by rw [transpose_apply, dist_comm]; exact hCd r a
  -- the curl in coordinates
  set pP : LatticePlaquette (ι → ZMod (L * towerSize L N K)) ι →
      (ι → ZMod (towerSize L N (K + 1))) := fun p ↦ p.site
  have hD : ∀ p a, |axialCurlMatrix L (towerSize L N K) o p a| ≤
      cD * Real.exp (-(αR * dist (pP p) (pX a))) := fun p a ↦ by
    have h := norm_apply_le_exp_of_finiteRange (𝕜 := ℝ) pP pX
      (F := axialCurlMatrix L (towerSize L N K) o) (a := 4) (ρ := 1) (δ := αR) (by norm_num)
      hαR.le (fun p a ↦ by
        rw [Real.norm_eq_abs, axialCurlMatrix, Abelian.curlMatrix_mul_axialExtendMatrix_apply]
        exact Abelian.abs_curl_single_le _ _)
      (fun p a hpa ↦ by
        rw [axialCurlMatrix, Abelian.curlMatrix_mul_axialExtendMatrix_apply] at hpa
        have := Abelian.torusDist_le_of_curl_single_ne_zero hpa
        change torusDist p.site a.1.site ≤ 1
        rw [torusDist_comm]
        exact this) p a
    rwa [Real.norm_eq_abs] at h
  have hDt : ∀ a p, |(axialCurlMatrix L (towerSize L N K) o)ᵀ a p| ≤
      cD * Real.exp (-(αR * dist (pX a) (pP p))) := fun a p ↦ by
    rw [transpose_apply, dist_comm]; exact hD p a
  have hκP : ∀ a, ∑ p, Real.exp (-(min αR αR / 2 * dist (pX a) (pP p))) ≤
      κP (min αR αR / 2) :=
    fun a ↦ (sum_latticePlaquette_site_le (M := towerSize L N (K + 1))
      (fun y ↦ Real.exp (-(min αR αR / 2 * torusDist (pX a) y)))
        fun _ ↦ (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (sum_exp_le_torusExpSum _ (by simp [hαR])) (by positivity))
  have h₁ := abs_mul_apply_le_of_exp pX pP pX hcD hcD hαR.le hαR.le hDt hD hκP
  have h₂ := abs_mul_apply_le_of_exp pX (towerRowPos L N o K) pX haR haR hαR.le hαR.le hCt hCd
    (fun a ↦ hκY (pX a) _ (by simp [hαR]))
  have hc₁ : 0 ≤ c₁ := by
    have := torusExpSum_nonneg d (min αR αR / 2)
    simp only [c₁, κP]
    positivity
  have hc₂ : 0 ≤ c₂ := by
    have := torusExpSum_nonneg d (min αR αR / 2)
    simp only [c₂, κY]
    positivity
  have hMd : ∀ a b, |saddleForm E C a b| ≤ cM * Real.exp (-(δM * dist (pX a) (pX b))) := by
    intro a b
    rw [saddleForm, Matrix.add_apply]
    have hd := dist_nonneg (x := pX a) (y := pX b)
    refine (abs_add_le _ _).trans ?_
    have e1 := (h₁ a b).trans (mul_le_mul_of_nonneg_left
      (exp_neg_mul_dist_le_of_le (min_le_left _ (min αR αR / 2) : δM ≤ min αR αR / 2) hd) hc₁)
    have e2 := (h₂ a b).trans (mul_le_mul_of_nonneg_left
      (exp_neg_mul_dist_le_of_le (min_le_right (min αR αR / 2) _ : δM ≤ min αR αR / 2) hd) hc₂)
    have : 0 ≤ aR * Real.exp (-(δM * dist (pX a) (pX b))) := by positivity
    nlinarith
  have hCd' : ∀ r a, |C r a| ≤ cM * Real.exp (-(δM * dist (towerRowPos L N o K r) (pX a))) :=
    fun r a ↦ by
      have hd := dist_nonneg (x := towerRowPos L N o K r) (y := pX a)
      refine (hCd r a).trans (mul_le_mul (by simp only [cM]; linarith)
        (exp_neg_mul_dist_le_of_le ((min_le_right _ _).trans (by simp only [min_self]; linarith))
          hd)
        (Real.exp_pos _).le hcM)
  have hσS : ∀ w, σ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (saddlePropagator E C *ᵥ w) :=
    inv_mul_dotProduct_le_dotProduct_saddlePropagator_mulVec
      (towerConstraintMatrix_mul_towerRightInvMatrix K) (by rw [transpose_mul, transpose_transpose])
      hγ (hcoer N) (hmM N) (hR N) (by positivity)
  exact hsaddle pX (towerRowPos L N o K) E C hκX hκY (hcoer N) hσS hMd hCd'

end Inverse

end LatticeGauge
