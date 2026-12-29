/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RetainedConeBranch
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConeAnalytic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryChart

/-!
# The mixed data are analytic in the exponential chart on the small-field profile

For the double-contour average (0.4) of CMP 109 on a domain sequence of separation `ϱ ≥ 2 d L`,
at a finest field whose plaquettes are within `e L^{-2λ}` of `1` (`λ` the layer) with `e` below a
threshold depending on `d`, `n`, `L` only, the mixed data of the chart
`x ↦ (exp (i x l) U(l))_l` are analytic at `0`: the rows of the cone of every retained bond have
their loops near `1`, and the averages on a cone are analytic there.

* `exists_analyticAt_mixedData_expTracelessPart_mul`;
* `exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul`: the strict derivative at `0`.
-/

@[expose] public section

open Complex Filter

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The links over the end points of a bond are closed under reading**: if both end points of a
link `c` of level `ℓ ≥ i` lie over the end points of a bond `b` of level `i`, so do both end points
of every link read by the block average on `c`
(`torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem towerIndex_mem_pair_of_mem_blockAverageReadLinks {N : ℕ} [NeZero N] {i ℓ : ℕ}
    (hiℓ : i ≤ ℓ) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    {c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι}
    (hc1 : towerIndex L N ℓ i c.site = b.site ∨
      towerIndex L N ℓ i c.site = b.site + Pi.single b.dir 1)
    (hc2 : towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site ∨
      towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1)
    {l : LatticeLink (ι → ZMod (L * towerSize L N ℓ)) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N ℓ) c) :
    (towerIndex L N (ℓ + 1) i l.site = b.site ∨
      towerIndex L N (ℓ + 1) i l.site = b.site + Pi.single b.dir 1) ∧
    (towerIndex L N (ℓ + 1) i (l.site + Pi.single l.dir 1) = b.site ∨
      towerIndex L N (ℓ + 1) i (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) := by
  have hblk := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  have e1 := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hiℓ l.site
  have e2 := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hiℓ
    (l.site + Pi.single l.dir 1)
  have hpair : ∀ z : ι → ZMod (towerSize L N ℓ), (z = c.site ∨ z = c.site + Pi.single c.dir 1) →
      (towerIndex L N ℓ i z = b.site ∨ towerIndex L N ℓ i z = b.site + Pi.single b.dir 1) := by
    rintro z (rfl | rfl)
    exacts [hc1, hc2]
  exact ⟨(hpair _ hblk.1).imp e1.trans e1.trans, (hpair _ hblk.2).imp e2.trans e2.trans⟩

open scoped Matrix.Norms.L2Operator in
/-- **The average on a bond in the exponential chart is analytic at `0`** if the loops of every
row over the end points of the bond are within the radius `r` of `harg`. -/
theorem analyticAt_finestAverage_expTracelessPart_mul_of_cone {r : ℝ} {N K : ℕ} [NeZero N]
    (harg : ∀ {f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →
        unitary (Matrix n n ℂ)} {p₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          Matrix.tracelessSelfAdjoint n},
      AnalyticAt ℝ (fun p ↦ (f p : Matrix n n ℂ)) p₀ → ‖(f p₀ : Matrix n n ℂ) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : Matrix n n ℂ)) p₀)
    (U : LevelField ι n L N K) {i : ℕ} (hiK : i ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hloops : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι,
      (towerIndex L N ℓ i c.site = b.site ∨
        towerIndex L N ℓ i c.site = b.site + Pi.single b.dir 1) →
      (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site ∨
        towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1) →
      ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (toUnitaryField (L := L) (N := towerSize L N ℓ)
            fun l ↦ finestAverage L N (ℓ + 1) U l)
          (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r) :
    AnalyticAt ℝ (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix.tracelessSelfAdjoint n ↦
      (finestAverage L N i (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
        (Matrix.tracelessToSelfAdjoint n (x l)) * U l) b : Matrix n n ℂ)) 0 := by
  have hF0 : (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (Matrix.tracelessToSelfAdjoint n
      ((0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) l)) *
        U l) = U := by
    funext l
    simp only [Pi.zero_apply, map_zero, Matrix.specialUnitaryGroup.expTracelessPart_zero,
      one_mul]
  refine analyticAt_coe_finestAverage_of_cone (L := L) (N := N) (K := K) harg
    (F := fun x l ↦ Matrix.specialUnitaryGroup.expTracelessPart
      (Matrix.tracelessToSelfAdjoint n (x l)) * U l) (p₀ := 0) hiK
    (fun ℓ ↦ {c | (towerIndex L N ℓ i c.site = b.site ∨
        towerIndex L N ℓ i c.site = b.site + Pi.single b.dir 1) ∧
      (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site ∨
        towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1)})
    (fun ℓ hiℓ _ c hc l hl ↦ by
      obtain ⟨hc1, hc2⟩ := hc
      exact towerIndex_mem_pair_of_mem_blockAverageReadLinks hiℓ hc1 hc2 hl)
    (fun l _ ↦ Matrix.specialUnitaryGroup.analyticAt_coe_expTracelessPart_mul_apply U l 0)
    (fun ℓ hiℓ hℓK c hc t ht ↦ by
      obtain ⟨hc1, hc2⟩ := hc
      rw [hF0]
      exact hloops ℓ hiℓ hℓK c hc1 hc2 t ht) b ?_
  change (_ ∨ _) ∧ (_ ∨ _)
  exact ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩

open scoped Matrix.Norms.L2Operator in
/-- **The mixed data are analytic in the exponential chart on the small-field profile** (the
analyticity half of the submersion theorem for the double-contour average; manuscript
target.tex:43–44, "`M` is real analytic near `W`"): there is `e₀ > 0` depending on `d`, `n`, `L`
only such that on every domain sequence of separation `ϱ ≥ 2 d L`, at
every field `U` whose plaquettes are within `e L^{-2λ}` of `1`, `0 ≤ e ≤ e₀`, the mixed data of
the chart `x ↦ (exp (i x l) U(l))_l` are analytic at `0`. -/
theorem exists_analyticAt_mixedData_expTracelessPart_mul (hL : 2 ≤ L) :
    ∃ e₀ > 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      AnalyticAt ℝ (fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          Matrix.tracelessSelfAdjoint n) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
        (mixedData Ω (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
          (Matrix.tracelessToSelfAdjoint n (x l)) * U l) i b : Matrix n n ℂ)) 0 := by
  obtain ⟨r, hr, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := Matrix n n ℂ)
  obtain ⟨e₀, he₀, H⟩ :=
    exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds
      (ι := ι) (n := n) hL hr
  refine ⟨e₀, he₀, fun N _ K M ϱ Ω hΩ hϱ U e he he' hU ↦ ?_⟩
  refine analyticAt_pi_iff.2 fun i ↦ analyticAt_pi_iff.2 fun b ↦ ?_
  exact analyticAt_finestAverage_expTracelessPart_mul_of_cone harg U i.is_le b.1
    (H N K M ϱ Ω hΩ hϱ U e he he' hU i b)

open scoped Matrix.Norms.L2Operator in
/-- **The strict derivative of the mixed data in the exponential chart** on the small-field
profile: the first half of the premise `hsurj` of
`LargeField.isCriticalConfiguration_comp_torusReduce`, on every torus. -/
theorem exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul (hL : 2 ≤ L) :
    ∃ e₀ > 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∃ D₀ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
          ((i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix n n ℂ),
        HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            Matrix.tracelessSelfAdjoint n) (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
          (mixedData Ω (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
            (Matrix.tracelessToSelfAdjoint n (x l)) * U l) i b : Matrix n n ℂ)) D₀ 0 := by
  obtain ⟨e₀, he₀, H⟩ := exists_analyticAt_mixedData_expTracelessPart_mul (ι := ι) (n := n) hL
  exact ⟨e₀, he₀, fun N _ K M ϱ Ω hΩ hϱ U e he he' hU ↦
    ⟨_, (H N K M ϱ Ω hΩ hϱ U e he he' hU).hasStrictFDerivAt⟩⟩

end LatticeGauge


/-! ### Axiom guards -/

/-- info:
'LatticeGauge.towerIndex_mem_pair_of_mem_blockAverageReadLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_mem_pair_of_mem_blockAverageReadLinks

/-- info:
'LatticeGauge.analyticAt_finestAverage_expTracelessPart_mul_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_finestAverage_expTracelessPart_mul_of_cone

/-- info:
'LatticeGauge.exists_analyticAt_mixedData_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticAt_mixedData_expTracelessPart_mul

/-- info:
'LatticeGauge.exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul
