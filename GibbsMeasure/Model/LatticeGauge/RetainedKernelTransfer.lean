/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.IterKernelTransfer
public import GibbsMeasure.Model.LatticeGauge.Abelian.CentreBumpInterp
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification
public import GibbsMeasure.Model.LatticeGauge.Abelian.RootAverageLoop
public import GibbsMeasure.Model.LatticeGauge.TowerHat

/-!
# The kernel of the line averages into the kernel of the root averages on every retained row

On a domain sequence `Ω₀ ⊇ ⋯ ⊇ Ω_K` of the finest torus `(ℤ/n_K)^ι` (T. Bałaban, CMP 99 (1985), 75,
(1.3)–(1.6), (1.12)–(1.13); `IsDomainSequence`, `levelSites`, `retainedBonds`), the level `i ≤ K`
carries the root average of `K - i` steps (CMP 109 (1987), (0.4), iterated; `iterBlockAverage`) on
its retained bonds, read on the tower of depth `K - i` over `(ℤ/n_i)^ι`
(`towerSize_eq_towerSize_towerSize_sub`, through `linkTransport`). Its straight-line counterpart is
`iterLineAverage` of `K - i` steps.

**The gauge function** (`retainedKernelGauge`): on the finest torus, the sum over the levels of the
`C¹` centre interpolation (`centreBumpInterp`) of side `L^{K-i}`, read on `(ℤ/L^{K-i} n_i)^ι`, of
the contour potential on `Λ_{K-i}`; in coordinates (`retainedKernelGauge_eq_sum_ite`)

  `χ(x) = ∑_i [⌊x⌋_i ∈ Λ_{K-i}] P_i X (⌊x⌋_i) ∏_ν β_i(o_ν(x))`,

`P_i` the contour potential of `K - i` steps over the level `i`, `⌊x⌋_i = towerIndex` the block of
level `i` of `x`, `β_i` the `C¹` profile of side `L^{K-i}` (`centreBumpFactor`), `o(x)` the offset
of `x` from the centre of that block. By definition it vanishes off the blocks of the `Λ`, which are
disjoint across the levels (`eq_of_towerIndex_mem_levelSites`).

* `retainedKernelGauge_siteCast_iterCentre`: at the fine centre of a site `z` of `Λ_{K-i}`,
  `χ = P_i X (z)` (only the term of the level `i` is nonzero there, and the profile is `1`).
* `retainedKernelGauge_siteCast_iterCentre_of_forall`: at an end point `z` of a retained bond of a
  level `i < K` whose sub-blocks all lie in `Λ_{K-i-1}` (an entering block), `χ = P_i X (z)` as
  well, provided the line averages of the level `i + 1` vanish on its retained bonds: the value at
  the central sub-block (previous item) is the value at `z`
  (`Abelian.apply_iterCentre_succ_eq_of_block`).
* `iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero` (**the multi-level kernel
  transfer**): for odd `L`, a domain sequence separated by `ϱ ≥ 2 d L`, and a field `X` whose
  straight-line averages vanish on every retained bond of every level, the root averages of
  `X + ∇χ` vanish on every retained bond of every level. The end points of the retained bonds are
  sites of the `Λ` or entering (`mem_levelSites_or_forall_of_mem_retainedBonds`); at the finest
  level `χ` vanishes at them (no `Λ` block of a coarser level contains an end point there).
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}

/-! ### The levels as towers -/

/-- **The finest torus of the tower is the torus of depth `K - i` over the level `i`.** -/
theorem towerSize_eq_towerSize_towerSize_sub (L N : ℕ) {K i : ℕ} (hi : i ≤ K) :
    towerSize L N K = towerSize L (towerSize L N i) (K - i) := by
  rw [towerSize_eq, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

/-- info:
'LatticeGauge.towerSize_eq_towerSize_towerSize_sub'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms towerSize_eq_towerSize_towerSize_sub

section Congr

variable [NeZero L]

omit [NeZero L] in
/-- The contour potential read through equal depths. -/
theorem iterContourPotential_linkTransport_congr {M N' m m' : ℕ} [NeZero N'] (h : m = m')
    (e : M = towerSize L N' m) (e' : M = towerSize L N' m') (X : LatticeLink (ι → ZMod M) ι → ℝ) :
    iterContourPotential L N' m (linkTransport e X) =
      iterContourPotential L N' m' (linkTransport e' X) := by
  subst h
  rfl

/-- info:
'LatticeGauge.iterContourPotential_linkTransport_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_linkTransport_congr

omit [NeZero L] in
/-- The straight-line averages read through equal depths. -/
theorem iterLineAverage_linkTransport_congr {M N' m m' : ℕ} [NeZero N'] (h : m = m')
    (e : M = towerSize L N' m) (e' : M = towerSize L N' m') (X : LatticeLink (ι → ZMod M) ι → ℝ) :
    iterLineAverage L N' m (linkTransport e X) = iterLineAverage L N' m' (linkTransport e' X) := by
  subst h
  rfl

/-- info:
'LatticeGauge.iterLineAverage_linkTransport_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterLineAverage_linkTransport_congr

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- The iterated centres read through equal depths. -/
theorem siteCast_iterCentre_congr {M N' m m' : ℕ} (h : m = m') (e : M = towerSize L N' m)
    (e' : M = towerSize L N' m') (z : ι → ZMod N') :
    siteCast e.symm (iterCentre L N' m z) = siteCast e'.symm (iterCentre L N' m' z) := by
  subst h
  rfl

/-- info:
'LatticeGauge.siteCast_iterCentre_congr'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siteCast_iterCentre_congr

end Congr

/-! ### The gauge function -/

section Gauge

variable [NeZero L] [NeZero N]

variable (L N K) in
/-- **The gauge function of the multi-level kernel transfer**: on the finest torus, the sum over
the levels `i ≤ K` of the `C¹` centre interpolation of side `L^{K-i}` (`centreBumpInterp`), read on
`(ℤ/L^{K-i} n_i)^ι` (`towerSize_eq_pow_mul`), of the contour potential `P_i X` of `K - i` steps over
the level `i` on the sites of `Λ_{K-i}` (`levelSites`) and `0` off them. In coordinates
(`retainedKernelGauge_eq_sum_ite`): `χ(x) = ∑_i [⌊x⌋_i ∈ Λ_{K-i}] P_i X(⌊x⌋_i) ∏_ν β_i(o_ν(x))`. -/
noncomputable def retainedKernelGauge (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) (x : ι → ZMod (towerSize L N K)) : ℝ :=
  ∑ i : Fin (K + 1), centreBumpInterp (L ^ (K - i)) (towerSize L N i)
    (fun z ↦ if z ∈ levelSites L N K Ω i then
      iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2)) X) z
      else 0)
    (siteCast (towerSize_eq_pow_mul (L := L) (N := N) (Nat.le_of_lt_succ i.2)) x)

/-- info:
'LatticeGauge.retainedKernelGauge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge

/-- **The term of the level `i` of the gauge function is the `C¹` centre interpolation of side
`L^{K-i}`** of the contour potential on `Λ_{K-i}` (and `0` off it), read on
`(ℤ/L^{K-i} n_i)^ι`. -/
theorem retainedKernelGauge_term_eq (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {i : ℕ} (hi : i ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    (if towerIndex L N K i x ∈ levelSites L N K Ω i then
      iterContourPotential L (towerSize L N i) (K - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) (towerIndex L N K i x) *
        ∏ ν, centreBumpFactor (L ^ (K - i))
          ((((x ν).val % L ^ (K - i) : ℕ) : ℤ) - ((L ^ (K - i) / 2 : ℕ) : ℤ) : ℤ)
      else 0) =
      centreBumpInterp (L ^ (K - i)) (towerSize L N i)
        (fun z ↦ if z ∈ levelSites L N K Ω i then
          iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0)
        (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) x) := by
  have hidx : torusBlockIndex (L ^ (K - i)) (towerSize L N i)
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) x) = towerIndex L N K i x := by
    funext ν
    apply ZMod.val_injective
    rw [val_torusBlockIndex, val_siteCast, val_towerIndex hi]
  have hoff : ∀ ν, torusBlockOffset (L ^ (K - i)) (towerSize L N i)
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) x) ν =
        (((x ν).val % L ^ (K - i) : ℕ) : ℤ) - ((L ^ (K - i) / 2 : ℕ) : ℤ) := fun ν ↦ by
    simp only [torusBlockOffset, val_siteCast]
  rw [centreBumpInterp_apply, centreBump, hidx]
  simp only [hoff]
  split_ifs <;> simp

/-- info:
'LatticeGauge.retainedKernelGauge_term_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_term_eq

/-- **The gauge function in coordinates**: the sum over the levels `i ≤ K` of
`[⌊x⌋_i ∈ Λ_{K-i}] P_i X(⌊x⌋_i) ∏_ν β_i(o_ν(x))`, `o(x)` the offset of `x` from the centre of its
block of side `L^{K-i}`. -/
theorem retainedKernelGauge_eq_sum_ite (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) (x : ι → ZMod (towerSize L N K)) :
    retainedKernelGauge L N K Ω X x =
      ∑ i : Fin (K + 1), if towerIndex L N K i x ∈ levelSites L N K Ω i then
        iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2)) X)
            (towerIndex L N K i x) *
          ∏ ν, centreBumpFactor (L ^ (K - i))
            ((((x ν).val % L ^ (K - i) : ℕ) : ℤ) - ((L ^ (K - i) / 2 : ℕ) : ℤ) : ℤ)
        else 0 := by
  rw [retainedKernelGauge]
  exact sum_congr rfl fun i _ ↦ (retainedKernelGauge_term_eq Ω X (Nat.le_of_lt_succ i.2) x).symm

/-- info:
'LatticeGauge.retainedKernelGauge_eq_sum_ite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_eq_sum_ite

omit [Fintype ι] [LinearOrder ι] in
theorem val_siteCast_iterCentre (hLo : Odd L) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) (ν : ι) :
    (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
        (iterCentre L (towerSize L N i) (K - i) z) ν).val =
      L ^ (K - i) * (z ν).val + L ^ (K - i) / 2 := by
  rw [val_siteCast, val_iterCentre hLo]

/-- info:
'LatticeGauge.val_siteCast_iterCentre'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms val_siteCast_iterCentre

omit [Fintype ι] [LinearOrder ι] in
/-- **The fine centre of a site of level `i` lies over it.** -/
theorem towerIndex_siteCast_iterCentre (hLo : Odd L) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) :
    towerIndex L N K i (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
      (iterCentre L (towerSize L N i) (K - i) z)) = z := by
  funext ν
  apply ZMod.val_injective
  have hp : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  rw [val_towerIndex hi, val_siteCast_iterCentre hLo hi, Nat.mul_add_div hp,
    Nat.div_eq_of_lt (Nat.div_lt_self hp one_lt_two), add_zero]

/-- info:
'LatticeGauge.towerIndex_siteCast_iterCentre'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms towerIndex_siteCast_iterCentre

omit [Fintype ι] [LinearOrder ι] in
/-- **The fine centre of a site of level `i` is at the centre of its block** of side `L^{K-i}`. -/
theorem val_siteCast_iterCentre_mod (hLo : Odd L) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) (ν : ι) :
    (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
        (iterCentre L (towerSize L N i) (K - i) z) ν).val % L ^ (K - i) = L ^ (K - i) / 2 := by
  have hp : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  rw [val_siteCast_iterCentre hLo hi, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (Nat.div_lt_self hp one_lt_two)]

/-- info:
'LatticeGauge.val_siteCast_iterCentre_mod'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms val_siteCast_iterCentre_mod

/-- **The gauge function takes the contour potential at the centres of the blocks of the `Λ`**:
for a domain sequence, odd `L` and a site `z` of `Λ_{K-i}` (`levelSites`), `χ` at the fine centre
of `z` is `P_i X (z)`. -/
theorem retainedKernelGauge_siteCast_iterCentre (hLo : Odd L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {i : ℕ} (hi : i ≤ K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K Ω i) :
    retainedKernelGauge L N K Ω X (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
        (iterCentre L (towerSize L N i) (K - i) z)) =
      iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z := by
  have hxi := towerIndex_siteCast_iterCentre (K := K) hLo hi z
  have hmod := val_siteCast_iterCentre_mod (K := K) hLo hi z
  have hz' : towerIndex L N K i (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
      (iterCentre L (towerSize L N i) (K - i) z)) ∈ levelSites L N K Ω i := by
    rw [hxi]
    exact hz
  rw [retainedKernelGauge_eq_sum_ite]
  refine (Finset.sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (K + 1)) (fun j _ hj ↦ ?_)
    (fun h ↦ absurd (mem_univ _) h)).trans ?_
  · rw [ite_eq_right]
    intro hmem
    exact hj (Fin.ext (eq_of_towerIndex_mem_levelSites hΩ (Nat.le_of_lt_succ j.2) hi hmem hz'))
  · dsimp only
    rw [ite_eq_left hz', hxi]
    simp only [hmod, sub_self, Int.cast_zero, centreBumpFactor_zero, prod_const_one, mul_one]

/-- info:
'LatticeGauge.retainedKernelGauge_siteCast_iterCentre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_siteCast_iterCentre

/-- **The root average of a gauge transform on a level, read on the finest torus**:
`Q_W^{(i)} (X + ∇χ) (b) = Q_line^{(i)} X (b) + ψ (b₊) - ψ (b₋)`, `ψ(z) = χ(c_i z) - P_i X (z)`,
`c_i z` the fine centre of `z` (the iterated centre read through
`towerSize_eq_towerSize_towerSize_sub`). -/
theorem iterBlockAverage_linkTransport_add_gradient_apply {i : ℕ} (hi : i ≤ K)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) (χ : (ι → ZMod (towerSize L N K)) → ℝ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    iterBlockAverage L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi)
          (X + gradient (Pi.single · 1) χ)) c =
      iterLineAverage L (towerSize L N i) (K - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) c +
        ((χ (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
              (iterCentre L (towerSize L N i) (K - i) (c.target (Pi.single · 1)))) -
            iterContourPotential L (towerSize L N i) (K - i)
              (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X)
              (c.target (Pi.single · 1))) -
          (χ (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
              (iterCentre L (towerSize L N i) (K - i) c.site)) -
            iterContourPotential L (towerSize L N i) (K - i)
              (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) c.site)) := by
  rw [map_add, ← gradient_siteTransport, iterBlockAverage_add_gradient_apply, siteTransport_apply,
    siteTransport_apply]
  rfl

/-- info:
'LatticeGauge.iterBlockAverage_linkTransport_add_gradient_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_linkTransport_add_gradient_apply

/-- **An entering block takes the prescribed value**: at an end point `z` of level `i < K` whose
sub-blocks of level `i + 1` all lie in `Λ_{K-i-1}`, if the straight-line averages of the level
`i + 1` vanish on its retained bonds, then `χ` at the fine centre of `z` is `P_i X (z)` (from the
value at the central sub-block, `retainedKernelGauge_siteCast_iterCentre`, and
`Abelian.apply_iterCentre_succ_eq_of_block`). -/
theorem retainedKernelGauge_siteCast_iterCentre_of_forall (hLo : Odd L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {i : ℕ} (hiK : i < K)
    {z : ι → ZMod (towerSize L N i)}
    (hsub : ∀ x : ι → ZMod (towerSize L N (i + 1)), towerIndex L N (i + 1) i x = z →
      x ∈ levelSites L N K Ω (i + 1))
    (hX : ∀ b ∈ retainedBonds L N K Ω ⟨i + 1, Nat.succ_lt_succ hiK⟩,
      iterLineAverage L (towerSize L N (i + 1)) (K - (i + 1))
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.succ_le_of_lt hiK)) X) b =
          0) :
    retainedKernelGauge L N K Ω X
        (siteCast (towerSize_eq_towerSize_towerSize_sub L N hiK.le).symm
          (iterCentre L (towerSize L N i) (K - i) z)) =
      iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hiK.le) X) z := by
  obtain ⟨k, hk⟩ : ∃ k, K - i = k + 1 := ⟨K - i - 1, by omega⟩
  have hk' : K - (i + 1) = k := by omega
  have e₁ : towerSize L N K = towerSize L (towerSize L N i) (k + 1) :=
    (towerSize_eq_towerSize_towerSize_sub L N hiK.le).trans (by rw [hk])
  rw [siteCast_iterCentre_congr hk (towerSize_eq_towerSize_towerSize_sub L N hiK.le) e₁,
    iterContourPotential_linkTransport_congr hk
      (towerSize_eq_towerSize_towerSize_sub L N hiK.le) e₁]
  have hz₀ : torusBlockCenter L (towerSize L N i) z ∈ levelSites L N K Ω (i + 1) :=
    hsub _ ((towerIndex_succ_self_eq_torusBlockIndex i _).trans
      (torusBlockIndex_torusBlockCenter z))
  have h₂ := retainedKernelGauge_siteCast_iterCentre hLo hΩ X (Nat.succ_le_of_lt hiK) hz₀
  have hX' : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N i)) ι,
      torusBlockIndex L (towerSize L N i) l.site = z →
      torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z →
        iterLineAverage L (L * towerSize L N i) k
          (linkTransport (towerSize_succ' k) (linkTransport e₁ X)) l = 0 := by
    intro l hl₁ hl₂
    have h₁ : l.site ∈ levelSites L N K Ω (i + 1) :=
      hsub _ ((towerIndex_succ_self_eq_torusBlockIndex i _).trans hl₁)
    have h₁' : l.target (Pi.single · 1) ∈ levelSites L N K Ω (i + 1) :=
      hsub _ ((towerIndex_succ_self_eq_torusBlockIndex i _).trans hl₂)
    have hmem : l ∈ retainedBonds L N K Ω ⟨i + 1, Nat.succ_lt_succ hiK⟩ :=
      mem_retainedBonds.2 ⟨Or.inl h₁,
        notMem_levelInnerSites_of_mem_levelSites hΩ (Nat.succ_le_of_lt hiK) h₁,
        notMem_levelInnerSites_of_mem_levelSites hΩ (Nat.succ_le_of_lt hiK) h₁'⟩
    have h3 := iterLineAverage_linkTransport_congr (N' := towerSize L N (i + 1)) hk'
      (towerSize_eq_towerSize_towerSize_sub L N (Nat.succ_le_of_lt hiK))
      (e₁.trans (towerSize_succ' k)) X
    rw [linkTransport_linkTransport]
    exact (congrFun h3 l).symm.trans (hX l hmem)
  have hχ' : siteTransport (towerSize_succ' k) (siteTransport e₁ (retainedKernelGauge L N K Ω X))
        (iterCentre L (L * towerSize L N i) k (torusBlockCenter L (towerSize L N i) z)) =
      iterContourPotential L (L * towerSize L N i) k
        (linkTransport (towerSize_succ' k) (linkTransport e₁ X))
        (torusBlockCenter L (towerSize L N i) z) := by
    have h3 := iterContourPotential_linkTransport_congr (N' := towerSize L N (i + 1)) hk'
      (towerSize_eq_towerSize_towerSize_sub L N (Nat.succ_le_of_lt hiK))
      (e₁.trans (towerSize_succ' k)) X
    have h4 := siteCast_iterCentre_congr (N' := towerSize L N (i + 1)) hk'
      (towerSize_eq_towerSize_towerSize_sub L N (Nat.succ_le_of_lt hiK))
      (e₁.trans (towerSize_succ' k)) (torusBlockCenter L (towerSize L N i) z)
    rw [siteTransport_siteTransport, linkTransport_linkTransport, siteTransport_apply]
    exact (congrArg (retainedKernelGauge L N K Ω X) h4.symm).trans (h₂.trans (congrFun h3 _))
  have key := apply_iterCentre_succ_eq_of_block k (linkTransport e₁ X)
    (siteTransport e₁ (retainedKernelGauge L N K Ω X)) z hX' hχ'
  rw [siteTransport_apply] at key
  exact key

/-- info:
'LatticeGauge.retainedKernelGauge_siteCast_iterCentre_of_forall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_siteCast_iterCentre_of_forall

/-- **The gauge function vanishes at the sites of the finest level outside its `Λ₀` and its inner
sites** (no block of a `Λ` of a coarser level contains them). -/
theorem retainedKernelGauge_eq_zero_of_notMem {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {x : ι → ZMod (towerSize L N K)}
    (hx : x ∉ levelSites L N K Ω K) (hxin : x ∉ levelInnerSites L N K Ω K) :
    retainedKernelGauge L N K Ω X x = 0 := by
  rw [retainedKernelGauge_eq_sum_ite]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ite_eq_right]
  intro hmem
  have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  obtain ⟨hx0, hlay⟩ := (mem_levelSites_towerIndex_iff hΩ hj x).1 hmem
  rcases Nat.eq_or_lt_of_le hj with hjK | hjK
  · apply hx
    have h := (mem_levelSites_towerIndex_iff hΩ le_rfl x).2 ⟨hx0, by omega⟩
    rwa [towerIndex_self] at h
  · apply hxin
    have h := (mem_levelInnerSites_towerIndex_iff hΩ le_rfl x).2 ⟨hx0, by omega⟩
    rwa [towerIndex_self] at h

/-- info:
'LatticeGauge.retainedKernelGauge_eq_zero_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_eq_zero_of_notMem

/-- **At the finest level the gauge function takes the prescribed value `0`** at the end points of
the retained bonds (the contour potential of `0` steps is `0`). -/
theorem retainedKernelGauge_siteCast_iterCentre_of_eq {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {i : ℕ} (hi : i ≤ K) (hiK : i = K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∉ levelSites L N K Ω i)
    (hzin : z ∉ levelInnerSites L N K Ω i) :
    retainedKernelGauge L N K Ω X (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
        (iterCentre L (towerSize L N i) (K - i) z)) =
      iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z := by
  subst hiK
  rw [siteCast_iterCentre_congr (Nat.sub_self i) (towerSize_eq_towerSize_towerSize_sub L N hi) rfl,
    iterContourPotential_linkTransport_congr (Nat.sub_self i)
      (towerSize_eq_towerSize_towerSize_sub L N hi) rfl]
  exact (congrArg (retainedKernelGauge L N i Ω X) (siteCast_rfl z)).trans
    (retainedKernelGauge_eq_zero_of_notMem hΩ X hz hzin)

/-- info:
'LatticeGauge.retainedKernelGauge_siteCast_iterCentre_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_siteCast_iterCentre_of_eq

/-- **The multi-level kernel transfer**: for odd `L`, a domain sequence separated by
`ϱ ≥ 2 d L` and a field `X` whose straight-line averages of `K - i` steps vanish on every retained
bond of every level `i`, the root averages (CMP 109 (0.4), iterated) of `X + ∇χ`,
`χ = retainedKernelGauge`, vanish on every retained bond of every level. The separation
`ϱ ≥ 2 d L` is the regime-dependent premise (CMP 99 takes the separation `ϱ = R M₁` large): the
compiled witnesses satisfy it with the separation vacuous (every domain but the last the torus),
not in a separated regime. -/
theorem iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero (hLo : Odd L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ) (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    (hX : ∀ (i : Fin (K + 1)), ∀ b ∈ retainedBonds L N K Ω i,
      iterLineAverage L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2)) X) b =
          0)
    (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hb : b ∈ retainedBonds L N K Ω i) :
    iterBlockAverage L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N (Nat.le_of_lt_succ i.2))
          (X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X))) b = 0 := by
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have key : ∀ z, (z = b.site ∨ z = b.target (Pi.single · 1)) →
      retainedKernelGauge L N K Ω X (siteCast (towerSize_eq_towerSize_towerSize_sub L N hi).symm
          (iterCentre L (towerSize L N i) (K - i) z)) =
        iterContourPotential L (towerSize L N i) (K - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z := by
    intro z hz
    by_cases hzΛ : z ∈ levelSites L N K Ω i
    · exact retainedKernelGauge_siteCast_iterCentre hLo hΩ X hi hzΛ
    rcases Nat.lt_or_ge (i : ℕ) K with hiK | hiK
    · rcases mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hiK hb z hz with h | hsub
      · exact absurd h hzΛ
      · exact retainedKernelGauge_siteCast_iterCentre_of_forall hLo hΩ X hiK hsub
          (hX ⟨(i : ℕ) + 1, Nat.succ_lt_succ hiK⟩)
    · have hin := (mem_retainedBonds.1 hb).2
      refine retainedKernelGauge_siteCast_iterCentre_of_eq hΩ X hi (le_antisymm hi hiK) hzΛ ?_
      rcases hz with rfl | rfl
      · exact hin.1
      · exact hin.2
  simp only [iterBlockAverage_linkTransport_add_gradient_apply hi, hX i b hb, key _ (Or.inl rfl),
    key _ (Or.inr rfl), sub_self, add_zero]

/-- info:
'LatticeGauge.iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero

/-! ### Witness: the premises jointly, with a nonzero root average before the transfer -/

/-- **Witness of the kernel transfer at one level** (`K = 1`, every domain the torus): on the whole
torus (`d = 2`, `L = 5`, `N = 2`, cube side `1`, `ϱ = 20`), the unit plaquette loop `a` of
`Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage` satisfies the
hypothesis on every retained bond (its straight-line averages vanish on all coarse bonds, and no
bond of the finest level is retained), its root average is `1/10 ≠ 0` on the coarse link
`(0, e₀)`, and that of `a + ∇χ` is `0` there. It covers ONE level only: `Λ₀` is empty, no bond of
the finest level is retained, no end point is entering, and the separation is vacuous. An entering
end block occurs in `Abelian.iterBlockAverage_succ_add_gradient_apply_eq_zero_witness` (one level,
the finer line kernel vanishing everywhere) and in
`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel` (two levels).

Exercises: (i)+(iii): the premises hold jointly, and the root average `1/10 ≠ 0` before the
transfer is a conjunct of this example; degenerate aspects as listed (one level, `Λ₀ = ∅`, no
entering end point, separation vacuous). -/
theorem iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness
    (a : LatticeLink (Fin 2 → ZMod (towerSize 5 2 1)) (Fin 2) → ℝ)
    (ha : a = fun l ↦ (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = 4 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 3 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = 3 ∧ l.site 1 = 2 ∧ l.dir = 1 then 1 else 0)) :
    (∀ (i : Fin (1 + 1)), ∀ b ∈ retainedBonds 5 2 1
        (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))) i,
      iterLineAverage 5 (towerSize 5 2 i) (1 - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub 5 2 (Nat.le_of_lt_succ i.2)) a) b =
          0) ∧
      iterBlockAverage 5 (towerSize 5 2 (0 : Fin (1 + 1))) (1 - (0 : Fin (1 + 1)))
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 5 2
            (Nat.le_of_lt_succ (0 : Fin (1 + 1)).2)) a) ⟨0, 0⟩ = 1 / 10 ∧
      iterBlockAverage 5 (towerSize 5 2 (0 : Fin (1 + 1))) (1 - (0 : Fin (1 + 1)))
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 5 2
            (Nat.le_of_lt_succ (0 : Fin (1 + 1)).2))
            (a + gradient (Pi.single · 1) (retainedKernelGauge 5 2 1
              (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))) a))) ⟨0, 0⟩ = 0 := by
  have hloop := Abelian.unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage a ha
  have hΩ : IsDomainSequence 5 2 1 1 20
      fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hϱ : 2 * (Fintype.card (Fin 2) : ℝ) * 5 ≤ 20 := by norm_num
  have C1 : ∀ (i : Fin (1 + 1)), ∀ b ∈ retainedBonds 5 2 1
      (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1)))) i,
      iterLineAverage 5 (towerSize 5 2 i) (1 - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub 5 2 (Nat.le_of_lt_succ i.2)) a) b =
          0 := by
    intro i b hb
    rw [retainedBonds_univ] at hb
    fin_cases i
    · exact congrFun hloop.2.1 b
    · simp at hb
  have hb0 : (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod (towerSize 5 2 (0 : Fin (1 + 1)))) (Fin 2)) ∈
      retainedBonds 5 2 1 (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 5 2 1))))
        (0 : Fin (1 + 1)) := by
    rw [retainedBonds_univ]
    exact mem_univ _
  exact ⟨C1, hloop.2.2.2 0, iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero
    ⟨2, rfl⟩ hΩ hϱ a C1 0 ⟨0, 0⟩ hb0⟩

/-- info:
'LatticeGauge.iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness


end Gauge

end LatticeGauge
