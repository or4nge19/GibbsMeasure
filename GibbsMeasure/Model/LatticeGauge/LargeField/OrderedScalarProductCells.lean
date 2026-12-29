/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystemGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# The ordered scalar products vanish on the blocks whose cells they kill

The ordered scalar product `Q'_k(U)` of the one-step scalar means (T. Bałaban, CMP 99 (1985), 389,
(3.19), at the averaged contour variables) with its coarsest step outermost
(`orderedScalarProduct_succ_left`) vanishes below a level at which it vanishes
(`orderedScalarProduct_cast_eq_zero_of_le`); it reads the block of a site
(`orderedScalarProduct_apply_eq_zero_of_eq_zero`). On a multiscale geometry the product of a
block of layers at most `j` vanishes when the products of all its cells vanish
(`orderedScalarProduct_cast_apply_eq_zero_of_layer_le`), the argument of
`Multiscale.towerGaugeAverage_apply_eq_zero_of_layer_le` for the contour frame.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- The one-step scalar mean is `HEq`-congruent along an equality of levels. -/
theorem heq_scalarMeanStep {a a' : ℕ} (h : a = a')
    {U : LatticeLink (ι → ZMod (L * towerSize L N a)) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (L * towerSize L N a')) ι → (Matrix n n ℂ)ˣ}
    {lam : (ι → ZMod (L * towerSize L N a)) → tracelessSubmodule n}
    {lam' : (ι → ZMod (L * towerSize L N a')) → tracelessSubmodule n} (hU : HEq U U')
    (hl : HEq lam lam') :
    HEq (scalarMeanStep L (towerSize L N a) U lam)
      (scalarMeanStep L (towerSize L N a') U' lam') := by
  subst h
  rw [eq_of_heq hU, eq_of_heq hl]

variable (L N) in
/-- **The ordered scalar product with its coarsest step outermost**:
`Q'_{k+1}(U) = 𝗊_{𝓜^k U} ∘ Q'_k(U)` from the level `m + 1` (the field of level `m + (k + 1)` read
at level `m + 1 + k`). -/
theorem orderedScalarProduct_succ_left (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (U' : LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (towerSize L N (m + (k + 1)))) → tracelessSubmodule n)
    (lam' : (ι → ZMod (towerSize L N (m + 1 + k))) → tracelessSubmodule n),
    HEq U U' → HEq lam lam' →
    orderedScalarProduct L N m (k + 1) U lam =
      scalarMeanStep L (towerSize L N m) (complexLevelAverage L N (m + 1) k U')
        (orderedScalarProduct L N (m + 1) k U' lam')
  | 0, U, U', lam, lam', hU, hl => by
    obtain rfl : U = U' := eq_of_heq hU
    obtain rfl : lam = lam' := eq_of_heq hl
    rfl
  | k + 1, U, U', lam, lam', hU, hl =>
    orderedScalarProduct_succ_left m k _ _ _ _ (heq_complexBlockAverage L N (by omega) hU)
      (heq_scalarMeanStep L N (by omega) hU hl)

variable (L N) in
/-- The ordered scalar product is congruent along an equality of depths. -/
theorem orderedScalarProduct_congr_heq (m : ℕ) {k k' : ℕ} (hk : k = k')
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (towerSize L N (m + k'))) ι → (Matrix n n ℂ)ˣ}
    {lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n}
    {lam' : (ι → ZMod (towerSize L N (m + k'))) → tracelessSubmodule n} (hU : HEq U U')
    (hl : HEq lam lam') :
    orderedScalarProduct L N m k U lam = orderedScalarProduct L N m k' U' lam' := by
  subst hk
  rw [eq_of_heq hU, eq_of_heq hl]

variable (L N) in
/-- **The ordered scalar product reads the block**: if `λ` vanishes on the block `B^k(y)`, then
`Q'_k(U) λ` vanishes at `y`. -/
theorem orderedScalarProduct_apply_eq_zero_of_eq_zero (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (lam : (ι → ZMod (towerSize L N (m + k))) → tracelessSubmodule n)
    (y : ι → ZMod (towerSize L N m)) (h : ∀ x, towerIndex L N (m + k) m x = y → lam x = 0) :
    orderedScalarProduct L N m k U lam y = 0 := by
  rw [orderedScalarProduct_apply]
  refine (congrArg _ (Finset.sum_eq_zero fun x hx ↦ ?_)).trans (smul_zero _)
  rw [h x (Finset.mem_filter.1 hx).2, map_zero]

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] in
/-- The site fields of the levels `K` and `i + (K - i)` agree for `i ≤ K`. -/
theorem levelSiteField_cast_eq (L N : ℕ) {i K : ℕ} (h : i ≤ K) :
    ((ι → ZMod (towerSize L N K)) → tracelessSubmodule n) =
      ((ι → ZMod (towerSize L N (i + (K - i)))) → tracelessSubmodule n) := by
  rw [Nat.add_sub_cancel' h]

variable (L N) in
/-- **The ordered scalar products vanish below a level at which they vanish**: for a field `W` and
a site field `Λ` of the finest level `K` and levels `t ≤ t' ≤ K`, if the ordered scalar product of
`Λ` from the level `K` to the level `t'` vanishes, so does the one to the level `t`. -/
theorem orderedScalarProduct_cast_eq_zero_of_le {K t' : ℕ} (ht' : t' ≤ K)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n)
    (h : orderedScalarProduct L N t' (K - t') (cast (levelFieldUnits_cast_eq L N ht') W)
      (cast (levelSiteField_cast_eq L N ht') Λ) = 0) (t : ℕ) (ht : t ≤ t') :
    orderedScalarProduct L N t (K - t) (cast (levelFieldUnits_cast_eq L N (ht.trans ht')) W)
      (cast (levelSiteField_cast_eq L N (ht.trans ht')) Λ) = 0 := by
  induction ht using Nat.decreasingInduction with
  | self => exact h
  | of_succ t hlt ih =>
    have htK : t + 1 ≤ K := by omega
    have hk : K - t = K - (t + 1) + 1 := by omega
    have hK : K = t + (K - (t + 1) + 1) := by omega
    have e1 : orderedScalarProduct L N t (K - t)
        (cast (levelFieldUnits_cast_eq L N (by omega : t ≤ K)) W)
        (cast (levelSiteField_cast_eq L N (by omega : t ≤ K)) Λ) =
        orderedScalarProduct L N t (K - (t + 1) + 1)
          (cast (congrArg (fun s ↦ LatticeLink (ι → ZMod (towerSize L N s)) ι →
            (Matrix n n ℂ)ˣ) hK) W)
          (cast (congrArg (fun s ↦ (ι → ZMod (towerSize L N s)) → tracelessSubmodule n) hK)
            Λ) :=
      orderedScalarProduct_congr_heq L N t hk ((cast_heq _ _).trans (cast_heq _ _).symm)
        ((cast_heq _ _).trans (cast_heq _ _).symm)
    rw [e1, orderedScalarProduct_succ_left L N t (K - (t + 1))
      (cast (congrArg (fun s ↦ LatticeLink (ι → ZMod (towerSize L N s)) ι →
        (Matrix n n ℂ)ˣ) hK) W)
      (cast (levelFieldUnits_cast_eq L N htK) W)
      (cast (congrArg (fun s ↦ (ι → ZMod (towerSize L N s)) → tracelessSubmodule n) hK) Λ)
      (cast (levelSiteField_cast_eq L N htK) Λ)
      ((cast_heq _ _).trans (cast_heq _ _).symm) ((cast_heq _ _).trans (cast_heq _ _).symm), ih]
    exact map_zero _

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- The level-`i` site of a fine site of the level `i + (K - i)` is the one of its cast to `K`. -/
theorem towerIndex_castSite_add_sub {i K : ℕ} (h : i ≤ K)
    (x : ι → ZMod (towerSize L N (i + (K - i)))) :
    towerIndex L N K i (castSite ι (towerSize L N (i + (K - i))) (towerSize L N K) x) =
      towerIndex L N (i + (K - i)) i x := by
  funext μ
  have hlt : (x μ).val < towerSize L N K :=
    (ZMod.val_lt (x μ)).trans_eq (by rw [Nat.add_sub_cancel' h])
  simp only [towerIndex, castSite]
  rw [ZMod.val_cast_eq_val_of_lt hlt, Nat.add_sub_cancel_left]

open Multiscale in
variable (L N) in
/-- **The ordered scalar product of a block vanishes when it vanishes on its cells** (the argument
of `Multiscale.towerGaugeAverage_apply_eq_zero_of_layer_le` for the ordered scalar products): on a
multiscale geometry of depth `k ≤ K`, if at every cell corner `c` the ordered scalar product of `Λ`
to the level `K - layer c` vanishes at the site of `c`, then the one to the level `K - j` vanishes
at every site `ct` whose block has layers at most `j`. -/
theorem orderedScalarProduct_cast_apply_eq_zero_of_layer_le {K : ℕ}
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (Λ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n) {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (hkK : k ≤ K) {j : ℕ} (hj : j ≤ K) {ct : ι → ZMod (towerSize L N (K - j))}
    (hz : ∀ x, towerIndex L N K (K - j) x = ct → layer k Ω x ≤ j)
    (hcell : ∀ c, layerCorner L k Ω c = c → towerIndex L N K (K - j) c = ct →
      orderedScalarProduct L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) W)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K _)) Λ)
        (towerIndex L N K (K - layer k Ω c) c) = 0) :
    orderedScalarProduct L N (K - j) (K - (K - j))
      (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) W)
      (cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) Λ) ct = 0 := by
  classical
  have hread (t : ℕ) (ht : t ≤ K) (Λ' : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n)
      (x : ι → ZMod (towerSize L N (t + (K - t)))) :
      cast (levelSiteField_cast_eq L N ht) Λ' x =
        Λ' (castSite ι (towerSize L N (t + (K - t))) (towerSize L N K) x) :=
    cast_siteFun_apply (by rw [Nat.add_sub_cancel' ht]) Λ' x
  have hblock (t : ℕ) (ht : t ≤ K) (Λ' : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n)
      (y : ι → ZMod (towerSize L N t)) (hy : ∀ x, towerIndex L N K t x = y → Λ' x = 0) :
      orderedScalarProduct L N t (K - t) (cast (levelFieldUnits_cast_eq L N ht) W)
        (cast (levelSiteField_cast_eq L N ht) Λ') y = 0 := by
    refine orderedScalarProduct_apply_eq_zero_of_eq_zero L N t (K - t) _ _ y fun x hx ↦ ?_
    rw [hread t ht Λ' x]
    exact hy _ ((towerIndex_castSite_add_sub ht x).trans hx)
  have hsub (t : ℕ) (ht : t ≤ K) (Λ₁ Λ₂ : (ι → ZMod (towerSize L N K)) → tracelessSubmodule n) :
      cast (levelSiteField_cast_eq L N ht) (Λ₁ - Λ₂) =
        cast (levelSiteField_cast_eq L N ht) Λ₁ - cast (levelSiteField_cast_eq L N ht) Λ₂ := by
    funext x
    rw [Pi.sub_apply, hread t ht, hread t ht, hread t ht, Pi.sub_apply]
  have hsum (t : ℕ) (ht : t ≤ K) (s : Finset (ι → ZMod (towerSize L N K)))
      (f : (ι → ZMod (towerSize L N K)) → (ι → ZMod (towerSize L N K)) → tracelessSubmodule n) :
      cast (levelSiteField_cast_eq L N ht) (∑ c ∈ s, f c) =
        ∑ c ∈ s, cast (levelSiteField_cast_eq L N ht) (f c) := by
    funext x
    rw [Finset.sum_apply, hread t ht, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ ↦ (hread t ht (f c) x).symm
  have hcellIff : ∀ c, layerCorner L k Ω c = c → ∀ x, (layerCorner L k Ω x = c ↔
      towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c) := by
    intro c hc x
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self ((layer_le k Ω c).trans hkK)]
  obtain ⟨Λc, hΛc⟩ : ∃ Λc : (ι → ZMod (towerSize L N K)) → (ι → ZMod (towerSize L N K)) →
      tracelessSubmodule n, Λc = fun c x ↦ if layerCorner L k Ω x = c then Λ x else 0 :=
    ⟨_, rfl⟩
  have hpart : ∀ c, layerCorner L k Ω c = c → towerIndex L N K (K - j) c = ct →
      orderedScalarProduct L N (K - j) (K - (K - j))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) W)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K j)) (Λc c)) = 0 := by
    intro c hc hct
    have hcj : layer k Ω c ≤ j := hz c hct
    have hzero : orderedScalarProduct L N (K - layer k Ω c) (K - (K - layer k Ω c))
        (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K _)) W)
        (cast (levelSiteField_cast_eq L N (Nat.sub_le K _)) (Λc c)) = 0 := by
      funext s
      rw [Pi.zero_apply]
      by_cases hs : s = towerIndex L N K (K - layer k Ω c) c
      · have h0 := hblock (K - layer k Ω c) (Nat.sub_le K _) (Λ - Λc c) s fun x hx ↦ by
          have hxc : layerCorner L k Ω x = c := (hcellIff c hc x).2 (hx.trans hs)
          simp [hΛc, hxc]
        rw [hsub _ (Nat.sub_le K _), map_sub, Pi.sub_apply, sub_eq_zero] at h0
        rw [← h0, hs]
        exact hcell c hc hct
      · exact hblock (K - layer k Ω c) (Nat.sub_le K _) (Λc c) s fun x hx ↦ by
          have hxc : layerCorner L k Ω x ≠ c := fun h ↦
            hs (hx.symm.trans ((hcellIff c hc x).1 h))
          simp [hΛc, hxc]
    exact orderedScalarProduct_cast_eq_zero_of_le L N (Nat.sub_le K (layer k Ω c)) W (Λc c)
      hzero (K - j) (by omega)
  obtain ⟨C, hC⟩ : ∃ C : Finset (ι → ZMod (towerSize L N K)),
      C = univ.filter fun c ↦ layerCorner L k Ω c = c ∧ towerIndex L N K (K - j) c = ct :=
    ⟨_, rfl⟩
  have hrest := hblock (K - j) (Nat.sub_le K j) (Λ - ∑ c ∈ C, Λc c) ct fun x hx ↦ by
    have hmem : layerCorner L k Ω x ∈ C := by
      rw [hC]
      refine mem_filter.2 ⟨mem_univ _,
        layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x, ?_⟩
      rw [← hx, towerIndex_eq_iff (Nat.sub_le K j), Nat.sub_sub_self hj]
      exact blockCorner_eq_of_le hgeom.one_le (hz x hx)
        (blockCorner_blockCorner hgeom.one_le _ x)
    rw [Pi.sub_apply, Finset.sum_apply]
    simp only [hΛc]
    rw [Finset.sum_ite_eq, ite_eq_left hmem, sub_self]
  rw [hsub _ (Nat.sub_le K j), map_sub, Pi.sub_apply, sub_eq_zero, hsum _ (Nat.sub_le K j),
    map_sum, Finset.sum_apply] at hrest
  rw [hrest]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [hC] at hc
  obtain ⟨-, hcc, hct⟩ := mem_filter.1 hc
  rw [hpart c hcc hct, Pi.zero_apply]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.heq_scalarMeanStep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.heq_scalarMeanStep

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_succ_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_succ_left

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_congr_heq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_congr_heq

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_apply_eq_zero_of_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_apply_eq_zero_of_eq_zero

/-- info:
'LatticeGauge.LargeField.levelSiteField_cast_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.levelSiteField_cast_eq

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_cast_eq_zero_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_cast_eq_zero_of_le

/-- info:
'LatticeGauge.LargeField.towerIndex_castSite_add_sub'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.towerIndex_castSite_add_sub

/-- info:
'LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_zero_of_layer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.orderedScalarProduct_cast_apply_eq_zero_of_layer_le
