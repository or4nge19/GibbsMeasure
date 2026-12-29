/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedFieldCurrentSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerOuterRetained
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationCounterexample
public import GibbsMeasure.Model.LatticeGauge.LargeField.VariationalProblemTorus
public import GibbsMeasure.Model.LatticeGauge.NewAverageSecondJetFlat

/-!
# Witness of the variational problem at data with curvature

A real field with curvature whose double-contour block average is zero is added to a field on one
link of the outer layer. The two fields exponentiated along a traceless generator have the same
averages and different actions, and no field with these averages is flat. So at this background
the minimum of `exists_minimal_and_unique_critical_of_background` is neither the background nor
flat. The curvature of the data is that of frozen links off `Ω₁`: the averages inside `Ω₁` are flat.

* `Abelian.exists_torusBlockAverage_eq_zero`: the field with zero averages;
* `LargeField.mixedData_eq_of_lineField`: equality of the averages of two such exponentials;
* `LargeField.exists_mixedData_eq_and_action_lt`: the background;
* `LargeField.exists_minimal_and_unique_critical_curved_witness`.
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace LatticeGauge

section Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

omit [Fintype ι] in
/-- The sites `0` and `e_ν` are in the block `0`, `L ≥ 2`. -/
theorem torusBlockIndex_zero_and_single (hL : 2 ≤ L) (ν : ι) :
    torusBlockIndex L M (0 : ι → ZMod (L * M)) = 0 ∧
      torusBlockIndex L M (Pi.single ν 1 : ι → ZMod (L * M)) = 0 := by
  have h0 : torusBlockSite L M (0 : ι → ZMod M) 0 = 0 := by
    funext κ
    simp [torusBlockSite]
  have h1 := torusBlockIndex_torusBlockSite_zero_add_single hL (0 : ι → ZMod M) ν
  rw [h0, zero_add] at h1
  exact ⟨by rw [← h0, torusBlockIndex_torusBlockSite], h1⟩

/-- **The straight-line averages of two opposite values on parallel links of one block vanish.** -/
theorem Abelian.torusLineAverage_single_sub_single (hL : 2 ≤ L) {μ ν : ι} (hμν : μ ≠ ν) :
    Abelian.torusLineAverage L M (Pi.single ⟨0, μ⟩ 1 - Pi.single ⟨Pi.single ν 1, μ⟩ 1 :
      LatticeLink (ι → ZMod (L * M)) ι → ℝ) = 0 := by
  have hLM : 1 < L * M := lt_of_lt_of_le hL (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  funext c
  rw [Abelian.torusLineAverage_apply, ← mul_sum, Pi.zero_apply]
  simp only [Abelian.pathSum_replicate]
  rw [sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ ↦ ?_)
  by_cases hc : c.dir = μ
  swap
  · refine sum_eq_zero fun n _ ↦ ?_
    rw [Pi.sub_apply, Pi.single_eq_of_ne fun h ↦ hc (congrArg LatticeLink.dir h),
      Pi.single_eq_of_ne fun h ↦ hc (congrArg LatticeLink.dir h), sub_zero]
  have h1 (z x : ι → ZMod (L * M)) :
      (Pi.single ⟨z, μ⟩ 1 : LatticeLink (ι → ZMod (L * M)) ι → ℝ)
        ⟨x + t • Pi.single c.dir 1, c.dir⟩ =
          (Pi.single (z - t • Pi.single μ 1) 1 : (ι → ZMod (L * M)) → ℝ) x := by
    rw [hc]
    by_cases hx : x = z - t • (Pi.single μ 1 : ι → ZMod (L * M))
    · rw [hx, sub_add_cancel, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne fun h ↦ hx (eq_sub_of_add_eq
        (congrArg LatticeLink.site h))]
  have h2 (a : ι → ZMod (L * M)) : ∑ n ∈ blockOffsets L, (Pi.single a 1 : (ι → ZMod (L * M)) → ℝ)
      (torusBlockCenter L M c.site + ∑ κ, n κ • Pi.single κ 1) =
        if torusBlockIndex L M a = c.site then 1 else 0 := by
    have h := sum_blockOffsets_pi_single_torusBlockSite (L := L) (M := M) c.site
      (torusBlockIndex L M a) (torusBlockPos L M a) (1 : ℝ)
    rwa [torusBlockSite_torusBlockIndex_torusBlockPos] at h
  have h3 : torusBlockIndex L M ((Pi.single ν 1 : ι → ZMod (L * M)) - t • Pi.single μ 1) =
      torusBlockIndex L M (0 - t • (Pi.single μ 1 : ι → ZMod (L * M))) := by
    funext κ
    simp only [torusBlockIndex]
    by_cases hκ : κ = ν
    · subst hκ
      have : Fact (1 < L * M) := ⟨hLM⟩
      have h4 : (t • (Pi.single μ 1 : ι → ZMod (L * M))) κ = 0 := by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hμν.symm, smul_zero]
      rw [Pi.sub_apply, Pi.sub_apply, h4, Pi.single_eq_same, Pi.zero_apply, sub_zero, sub_zero,
        ZMod.val_one, ZMod.val_zero, Nat.div_eq_of_lt (by omega : 1 < L), Nat.zero_div]
    · rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_of_ne hκ, Pi.zero_apply]
  simp only [Pi.sub_apply, h1, sum_sub_distrib, h2]
  rw [h3, sub_self]

/-- The contour potential of a block reads only the links with initial point in the block. -/
theorem Abelian.contourPotential_eq_zero {h : LatticeLink (ι → ZMod (L * M)) ι → ℝ}
    {z : ι → ZMod M} (hh : ∀ l, torusBlockIndex L M l.site = z → h l = 0) :
    Abelian.contourPotential L M h z = 0 := by
  refine sum_eq_zero fun n hn ↦ mul_eq_zero_of_right _ (sum_eq_zero fun Γ hΓ ↦
    mul_eq_zero_of_right _ ((Abelian.pathSum_congr (B := 0) fun l hl ↦ ?_).trans
      (Abelian.pathSum_zero _ _)))
  obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
  exact hh l (torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl).1

omit [NeZero L] in
/-- A plaquette with nonzero curl has a corner at most one step away where the field is not zero. -/
theorem Abelian.exists_torusDist_le_one_of_curl_ne_zero {S : Set (ι → ZMod M)}
    {A : LatticeLink (ι → ZMod M) ι → ℝ} (hA : ∀ l, A l ≠ 0 → l.site ∈ S)
    {p : LatticePlaquette (ι → ZMod M) ι} (hp : Abelian.curl (Pi.single · 1) A p ≠ 0) :
    ∃ y ∈ S, torusDist p.site y ≤ 1 := by
  by_contra! hcon
  have h0 (y) (hy : torusDist p.site y ≤ 1) (μ) : A ⟨y, μ⟩ = 0 := by
    by_contra h
    exact absurd hy (not_le.2 (hcon y (hA _ h)))
  refine hp ?_
  rw [Abelian.curl_apply, h0 _ ((torusDist_self _).trans_le zero_le_one),
    h0 _ (torusDist_add_single_le _ _), h0 _ (torusDist_add_single_le _ _),
    h0 _ ((torusDist_self _).trans_le zero_le_one)]
  norm_num

/-- **A real field with curvature and zero double-contour averages**, `L ≥ 2`: the values `1`, `-1`
on two parallel links of the block `0`, corrected by the gradient of their contour potential. It is
zero on every link with no end in the block `0`, and its curl is the curl of the two links, so it is
zero on the plaquettes with no corner near this block. -/
theorem Abelian.exists_torusBlockAverage_eq_zero (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν) :
    ∃ f : LatticeLink (ι → ZMod (L * M)) ι → ℝ, Abelian.torusBlockAverage L M f = 0 ∧
      (∀ l, torusBlockIndex L M l.site ≠ 0 →
        torusBlockIndex L M (l.target (Pi.single · 1)) ≠ 0 → f l = 0) ∧
      (∀ p, Abelian.curl (Pi.single · 1) f p ≠ 0 →
        ∃ y, torusBlockIndex L M y = 0 ∧ torusDist p.site y ≤ 1) ∧
      ∃ p, Abelian.curl (Pi.single · 1) f p ≠ 0 := by
  have hb := torusBlockIndex_zero_and_single (M := M) hL ν
  have hLM : 1 < L * M := lt_of_lt_of_le hL (Nat.le_mul_of_pos_right _ (NeZero.pos M))
  obtain ⟨h, hh, hh0, hhp⟩ : ∃ h : LatticeLink (ι → ZMod (L * M)) ι → ℝ,
      Abelian.torusLineAverage L M h = 0 ∧ (∀ l, torusBlockIndex L M l.site ≠ 0 → h l = 0) ∧
      ∃ p, Abelian.curl (Pi.single · 1) h p ≠ 0 := by
    have h0 := Abelian.torusLineAverage_single_sub_single (M := M) hL hμν.ne
    refine ⟨_, h0, fun l hl ↦ ?_, ?_⟩
    · rw [Pi.sub_apply, Pi.single_eq_of_ne fun h ↦ hl (by rw [h]; exact hb.1),
        Pi.single_eq_of_ne fun h ↦ hl (by rw [h]; exact hb.2), sub_zero]
    · by_contra! h
      exact (Multiscale.sum_sq_curl_single_sub_single_pos hLM hμν).ne' (sum_eq_zero fun p _ ↦ by
        rw [h p, zero_pow two_ne_zero])
  have hχ (z : ι → ZMod M) (hz : z ≠ 0) : Abelian.contourPotential L M h z = 0 :=
    Abelian.contourPotential_eq_zero fun l hl ↦ hh0 l (hl ▸ hz)
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod (L * M)) → ℝ, ∀ x,
    g x = Abelian.contourPotential L M h (torusBlockIndex L M x) := ⟨_, fun _ ↦ rfl⟩
  have hc : Abelian.curl (Pi.single · 1) (h + Abelian.gradient (Pi.single · 1) g) =
      Abelian.curl (Pi.single · 1) h := by
    rw [map_add, Abelian.curl_gradient, add_zero]
  refine ⟨h + Abelian.gradient (Pi.single · 1) g, ?_, fun l h1 h2 ↦ ?_, fun p hp ↦ ?_, ?_⟩
  · have h1 : g ∘ torusBlockCenter L M = Abelian.contourPotential L M h := funext fun z ↦ by
      rw [Function.comp_apply, hg, torusBlockIndex_torusBlockCenter]
    have h2 := Abelian.torusBlockAverage_eq_torusLineAverage_sub_gradient (L := L) (N := M) h
    have h3 := Abelian.torusBlockAverage_gradient (L := L) (N := M) g
    rw [hh, zero_sub] at h2
    rw [h1] at h3
    rw [map_add, h2, h3, neg_add_cancel]
  · rw [Pi.add_apply, hh0 l h1, Abelian.gradient_apply, hg, hg, hχ _ h1, hχ _ h2, sub_zero,
      add_zero]
  · rw [hc] at hp
    exact Abelian.exists_torusDist_le_one_of_curl_ne_zero
      (S := {y | torusBlockIndex L M y = 0}) (fun l hl ↦ not_not.1 fun h ↦ hl (hh0 l h)) hp
  · rwa [hc]

end Abelian

namespace LargeField

open Multiscale
open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

/-- **Two exponentials along a traceless generator with the same averages**: if the block average
of the real field `f` is zero and `f = 0` on the retained bonds of the finest level, then the fields
`exp(i (f + B) t₀)` and `exp(i B t₀)`, with loops within `π`, have the same averages on the retained
bonds of every level. -/
theorem mixedData_eq_of_lineField {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (K + 1)))} {t₀ : selfAdjoint 𝔸}
    (ht₀ : (t₀ : 𝔸).trace = 0) {f B : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → ℝ}
    (hf : Abelian.torusBlockAverage L (towerSize L N K) f = 0)
    (hfΩ : ∀ b ∈ retainedBonds L N (K + 1) Ω (Fin.last (K + 1)), f b = 0)
    {U V : LevelField ι n L N (K + 1)} (hU : toUnitaryLevelField U = lineField t₀ (f + B))
    (hV : toUnitaryLevelField V = lineField t₀ B)
    (hsU : ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι, ∀ t ∈ loopIndex (ι := ι) L,
      ‖Abelian.pathSum (Pi.single · 1) (f + B) (torusBlockCenter L (towerSize L N K) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) • t₀‖ < Real.pi)
    (hsV : ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι, ∀ t ∈ loopIndex (ι := ι) L,
      ‖Abelian.pathSum (Pi.single · 1) B (torusBlockCenter L (towerSize L N K) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) • t₀‖ < Real.pi) :
    mixedData Ω U = mixedData Ω V := by
  have h0 : Abelian.torusBlockAverage L (towerSize L N K) (f + B) =
      Abelian.torusBlockAverage L (towerSize L N K) B := by
    have h := (Abelian.torusBlockAverage L (towerSize L N K)).map_add f B
    rw [hf, zero_add] at h
    exact h
  have h1 : torusSpecialUnitaryBlockAverageMap L (towerSize L N K) U =
      torusSpecialUnitaryBlockAverageMap L (towerSize L N K) V := funext fun c ↦ by
    apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
    rw [toUnitary_torusSpecialUnitaryBlockAverageMap_lineField U ht₀ hU c (hsU c),
      toUnitary_torusSpecialUnitaryBlockAverageMap_lineField V ht₀ hV c (hsV c)]
    exact congrArg (fun z : ℝ ↦ selfAdjoint.expUnitary (z • t₀)) (congrFun h0 c)
  have h2 (i : ℕ) (hi : i ≤ K) :
      (fun b ↦ finestAverage L N i U b) = fun b ↦ finestAverage L N i V b := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [finestAverage_succ le_rfl, finestAverage_succ le_rfl]
      have h3 (W : LevelField ι n L N (K + 1)) : (fun b ↦ finestAverage L N (K + 1) W b) = W :=
        funext (finestAverage_self_apply W)
      rw [h3, h3]
      exact h1
    | of_succ i hi ih =>
      exact (finestAverage_succ (by omega) U).trans ((congrArg (fun W : LevelField ι n L N (i + 1) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N i) W) ih).trans
          (finestAverage_succ (by omega) V).symm)
  funext i b
  by_cases hi : (i : ℕ) ≤ K
  · exact congrFun (h2 i hi) b.1
  · obtain rfl : i = Fin.last (K + 1) := Fin.ext (by
      have := i.2
      simp only [Fin.val_last]
      omega)
    change finestAverage L N (K + 1) U b.1 = finestAverage L N (K + 1) V b.1
    rw [finestAverage_self_apply, finestAverage_self_apply]
    apply Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
    refine (congrFun hU b.1).trans (Eq.trans ?_ (congrFun hV b.1).symm)
    rw [lineField, lineField, Pi.add_apply, hfΩ b.1 b.2, zero_add]

/-- The energy of `exp(i x t₀)` is positive for `0 < ‖x t₀‖ < π`. -/
theorem normalizedWilsonEnergy_expUnitary_smul_pos {t₀ : selfAdjoint 𝔸} {x : ℝ} (hx : x • t₀ ≠ 0)
    (h : ‖x • t₀‖ < Real.pi) :
    0 < normalizedWilsonEnergy n (selfAdjoint.expUnitary (x • t₀)) := by
  refine (normalizedWilsonEnergy_nonneg _).lt_of_ne fun h0 ↦ hx ?_
  have h2 := argSelfAdjoint_expUnitary h
  rw [eq_one_of_normalizedWilsonEnergy_eq_zero h0.symm, Unitary.argSelfAdjoint_one] at h2
  exact h2.symm

omit [Fintype ι] in
/-- The domains `Ω_j`, `j ≥ 1`, are unions of blocks of side `L`. -/
theorem IsDomainSequence.mem_of_torusBlockIndex_eq {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N (K + 1)))} (hΩ : IsDomainSequence L N (K + 1) Mc ϱ Ω)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ K + 1) {x y : ι → ZMod (towerSize L N (K + 1))}
    (h : torusBlockIndex L (towerSize L N K) x = torusBlockIndex L (towerSize L N K) y)
    (hx : x ∈ Ω j) : y ∈ Ω j := by
  refine hΩ.mem_of_blockCorner_eq (NeZero.pos L) hj2
    ((Multiscale.blockCorner_eq_iff (NeZero.pos L)).2 fun μ ↦ ?_) hx
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h' : (x μ).val / L = (y μ).val / L :=
    (val_torusBlockIndex (L := L) (N := towerSize L N K) x μ).symm.trans
      ((congrArg ZMod.val (congrFun h μ)).trans
        (val_torusBlockIndex (L := L) (N := towerSize L N K) y μ))
  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h']

/-- The curl of a field off `Ω₁` is zero at the plaquettes within one step of `Ω₂`, `L ≥ 2`. -/
theorem curl_eq_zero_of_torusDist_le {N Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 2))} (hΩ : IsDomainSequence L N 2 Mc ϱ Ω)
    (hL : 2 ≤ L) (hϱ : 1 ≤ ϱ) {h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ}
    (hh : ∀ l, h l ≠ 0 → l.site ∉ Ω 1) {p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι}
    {y : ι → ZMod (towerSize L N 2)} (hy : y ∈ Ω 2) (hd : torusDist p.site y ≤ 1) :
    Abelian.curl (Pi.single · 1) h p = 0 := by
  by_contra hp
  obtain ⟨y₂, hy₂, hd₂⟩ := Abelian.exists_torusDist_le_one_of_curl_ne_zero
    (S := {x | x ∉ Ω 1}) hh hp
  refine hy₂ (hΩ.mem_of_torusDist_le (j := 1) one_lt_two hy ?_)
  have h1 := torusDist_triangle y₂ p.site y
  rw [torusDist_comm y₂ p.site] at h1
  have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rw [pow_one]
  nlinarith

/-- The curl of the field `1` on the link `(x, μ)` at the plaquette `(x, μ, ν)`, on a torus of side
at least two. -/
theorem curl_single_site {M : ℕ} [Fact (1 < M)] {μ ν : ι} (hμν : μ < ν) (x : ι → ZMod M) :
    Abelian.curl (Pi.single · 1) (Pi.single ⟨x, μ⟩ 1 : LatticeLink (ι → ZMod M) ι → ℝ)
      ⟨x, μ, ν, hμν⟩ = 1 := by
  have hne : x + Pi.single ν 1 ≠ x := fun h ↦ by
    have h1 := congrFun (add_eq_left.1 h) ν
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  rw [Abelian.curl_apply]
  simp only
  rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h),
    Pi.single_eq_of_ne fun h ↦ hne (congrArg LatticeLink.site h),
    Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)]
  norm_num

omit [Fintype ι] in
/-- The corners of the plaquette at the corner of a block are in the block, `L ≥ 2`. -/
theorem torusBlockIndex_corners {M : ℕ} [NeZero M] (hL : 2 ≤ L) (z : ι → ZMod M) {μ ν : ι}
    (hμν : μ ≠ ν) :
    torusBlockIndex L M (torusBlockSite L M z 0 + Pi.single μ 1) = z ∧
      torusBlockIndex L M (torusBlockSite L M z 0 + Pi.single μ 1 + Pi.single ν 1) = z := by
  have h1 := torusBlockSite_add_single z (0 : ι → Fin L) (μ := μ) (by simp; omega)
  refine ⟨by rw [h1, torusBlockIndex_torusBlockSite], ?_⟩
  rw [h1, torusBlockSite_add_single z _ (μ := ν) (by
    simp [Function.update_of_ne hμν.symm]
    omega), torusBlockIndex_torusBlockSite]

/-- **A real field in `Ω₂` with zero averages and curvature**, on a domain sequence of depth two
with `Ω₀` the torus and `0 ∈ Ω₂`, `L ≥ 2`: its block averages are zero, it is zero on the retained
bonds of the finest level, and no plaquette reads its curvature and that of a field with links off
`Ω₁`. -/
theorem exists_realField_torusBlockAverage_eq_zero {N Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 2))} (hΩ : IsDomainSequence L N 2 Mc ϱ Ω)
    (hΩ0 : Ω 0 = univ) (h02 : 0 ∈ Ω 2) (hL : 2 ≤ L) (hϱ : 1 ≤ ϱ) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ f : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ,
      Abelian.torusBlockAverage L (towerSize L N 1) f = 0 ∧
      (∀ b ∈ retainedBonds L N 2 Ω (Fin.last 2), f b = 0) ∧
      (∀ h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ, (∀ l, h l ≠ 0 → l.site ∉ Ω 1) →
        ∀ p, Abelian.curl (Pi.single · 1) f p = 0 ∨ Abelian.curl (Pi.single · 1) h p = 0) ∧
      ∃ p, Abelian.curl (Pi.single · 1) f p ≠ 0 := by
  obtain ⟨f, hfQ, hf0, hfp, hfc⟩ :=
    Abelian.exists_torusBlockAverage_eq_zero (L := L) (M := towerSize L N 1) hL hμν
  have hb0 : torusBlockIndex L (towerSize L N 1) (0 : ι → ZMod (towerSize L N 2)) = 0 :=
    (torusBlockIndex_zero_and_single (M := towerSize L N 1) hL ν₀).1
  have h2 {x : ι → ZMod (towerSize L N 2)} (hx : torusBlockIndex L (towerSize L N 1) x = 0) :
      x ∈ Ω 2 :=
    IsDomainSequence.mem_of_torusBlockIndex_eq hΩ one_le_two le_rfl (hb0.trans hx.symm) h02
  have hin {x : ι → ZMod (towerSize L N 2)} (hx : torusBlockIndex L (towerSize L N 1) x = 0) :
      x ∈ Ω 0 ∧ 2 - 2 < layer 2 Ω x := by
    have h0 : x ∈ Ω 0 := by
      rw [hΩ0]
      exact mem_univ x
    exact ⟨h0, (hΩ.mem_iff_le_layer (j := 1) one_le_two h0).1
      (hΩ.antitone 1 one_lt_two (h2 hx))⟩
  refine ⟨f, hfQ, fun b hbr ↦ hf0 b (fun h ↦ ?_) fun h ↦ ?_, fun h hh p ↦ ?_, hfc⟩
  · exact (towerIndex_ne_of_mem_retainedBonds hΩ hbr (hin h).1 (hin h).2).1 (towerIndex_self _)
  · exact (towerIndex_ne_of_mem_retainedBonds hΩ hbr (hin h).1 (hin h).2).2 (towerIndex_self _)
  · refine or_iff_not_imp_left.2 fun hp ↦ ?_
    obtain ⟨y, hy, hd⟩ := hfp p hp
    exact curl_eq_zero_of_torusDist_le hΩ hL hϱ hh (h2 hy) hd

/-- **A plaquette off `Ω₁`**, `L ≥ 2`: if `Ω₁` is proper it has no corner in `Ω₁`, and the field `1`
on its first link has curl `1` there. -/
theorem exists_plaquette_forall_notMem {N Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 2))} (hΩ : IsDomainSequence L N 2 Mc ϱ Ω)
    (hL : 2 ≤ L) {x₁ : ι → ZMod (towerSize L N 2)} (hx₁ : x₁ ∉ Ω 1) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      Abelian.curl (Pi.single · 1) (Pi.single ⟨p.site, p.dir1⟩ 1 :
        LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ) p = 1 ∧ p.site ∉ Ω 1 ∧
      p.site + Pi.single p.dir1 1 ∉ Ω 1 ∧ p.site + Pi.single p.dir2 1 ∉ Ω 1 ∧
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∉ Ω 1 := by
  have hout {y : ι → ZMod (towerSize L N 2)} (hy : torusBlockIndex L (towerSize L N 1) y =
      torusBlockIndex L (towerSize L N 1) x₁) : y ∉ Ω 1 :=
    fun h ↦ hx₁ (IsDomainSequence.mem_of_torusBlockIndex_eq hΩ le_rfl one_le_two hy h)
  have hcor {μ ν : ι} (h : μ ≠ ν) := torusBlockIndex_corners (L := L) (M := towerSize L N 1) hL
    (torusBlockIndex L (towerSize L N 1) x₁) h
  have : Fact (1 < towerSize L N 2) := ⟨lt_of_lt_of_le (by omega : 1 < L)
    (Nat.le_mul_of_pos_right L (towerSize_pos (L := L) (N := N) 1))⟩
  exact ⟨⟨torusBlockSite L (towerSize L N 1) (torusBlockIndex L (towerSize L N 1) x₁) 0, μ₀, ν₀,
    hμν⟩, curl_single_site hμν _, hout (torusBlockIndex_torusBlockSite _ _),
    hout (hcor hμν.ne).1, hout (hcor hμν.ne').1, hout (hcor hμν.ne).2⟩

/-- **A background with curvature in its data and an action which is not minimal**, `SU(n)`,
`n ≥ 2`, `L ≥ 2`: for `ϱ_*` and `ν_*` there is a domain sequence of depth two as above such that for
every `α_* > 0` there are two fields `U₀`, `V` of the class (2) of T. Bałaban, CMP 102 (1985), 277,
p. 278, of threshold `0 < α ≤ α_*`, with the same averages, the action of `V` less than that of
`U₀`, and every field with these averages has positive action. -/
theorem exists_mixedData_eq_and_action_lt [Nontrivial n] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2))),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧ (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      ∀ αs : ℝ, 0 < αs → ∃ (α : ℝ) (U₀ V : LevelField ι n L N 2),
      let reg := domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) (truncatedDomains Ω 2) 2 Set.univ
      let data := mixedData (n := n) (truncatedDomains Ω 2)
      0 < α ∧ α ≤ αs ∧ toUnitaryLevelField U₀ ∈ reg ∧ toUnitaryLevelField V ∈ reg ∧
      data U₀ = data V ∧ domainWilsonAction Set.univ V < domainWilsonAction Set.univ U₀ ∧
      ∀ W, data W = data U₀ → 0 < domainWilsonAction Set.univ W := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ : ℝ, ϱ = max ϱs 1 := ⟨_, rfl⟩
  obtain ⟨N, hN0, Ω', -, -, hN, hΩ', ⟨x₁, hx₁⟩, h02, -⟩ :=
    exists_isDomainSequence_two_current_ne_zero (L := L) hμν one_pos ϱ νs
  obtain ⟨Ω, hΩe⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)),
    Ω = fun j ↦ if j = 0 then univ else Ω' j := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N 2 1 ϱ Ω := hΩe ▸ hΩ'.ite_zero_univ
  have hΩ0 : Ω 0 = univ := by rw [hΩe]; rfl
  replace hx₁ : x₁ ∉ Ω 1 := by rw [hΩe]; exact hx₁
  replace h02 : 0 ∈ Ω 2 := by rw [hΩe]; exact h02
  refine ⟨N, hN0, ϱ, Ω, hN, hϱ ▸ le_max_left _ _, hΩ, hΩ0, ⟨x₁, hx₁⟩, h02, fun αs hαs ↦ ?_⟩
  have hΩt := isDomainSequence_truncatedDomains hΩ 2
  have hΩt0 : truncatedDomains Ω 2 0 = univ := (truncatedDomains_of_le (Nat.zero_le 2)).trans hΩ0
  have hΩt1 : truncatedDomains Ω 2 1 = Ω 1 := truncatedDomains_of_le one_le_two
  obtain ⟨f, hfQ, hfΩ, hdisj, p₀, hp₀⟩ := exists_realField_torusBlockAverage_eq_zero hΩt hΩt0
    (by rwa [truncatedDomains_of_le le_rfl]) hL (hϱ ▸ le_max_right _ _) hμν
  obtain ⟨p₃, hc₃, hb₁, hb₂, hb₃, hb₄⟩ := exists_plaquette_forall_notMem hΩ hL hx₁ hμν
  obtain ⟨h', hh'⟩ : ∃ h' : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ,
    h' = Pi.single ⟨p₃.site, p₃.dir1⟩ 1 := ⟨_, rfl⟩
  rw [← hh'] at hc₃
  replace hdisj := hdisj h' fun l hl ↦ by
    have h1 : l = ⟨p₃.site, p₃.dir1⟩ := by
      by_contra h
      exact hl (by rw [hh', Pi.single_eq_of_ne h])
    rw [h1, hΩt1]
    exact hb₁
  have hf₃ : Abelian.curl (Pi.single · 1) f p₃ = 0 :=
    (hdisj p₃).resolve_right (by rw [hc₃]; exact one_ne_zero)
  -- the traceless generator
  obtain ⟨T, hTtr, hT0⟩ : ∃ T : selfAdjoint 𝔸, (T : 𝔸).trace = 0 ∧ T ≠ 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne n
    refine ⟨⟨Matrix.single i j 1 + Matrix.single j i 1, ?_⟩, ?_, fun h ↦ ?_⟩
    · rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
        Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one, add_comm]
    · rw [Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ hij,
        Matrix.trace_single_eq_of_ne _ _ _ hij.symm, add_zero]
    · have h1 := congrFun (congrFun (congrArg Subtype.val h) i) j
      simp [Matrix.add_apply, hij.symm] at h1
  -- the size of the fields
  have hline (B : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ) (s : ℝ) :
      lineField T (s • B) = fun l ↦ selfAdjoint.expUnitary (s • (B l • T)) := funext fun l ↦ by
    rw [lineField, Pi.smul_apply, smul_smul, smul_eq_mul]
  obtain ⟨C₁, hC₁, HC₁⟩ := exists_forall_expUnitary_smul_mem_domainRegularSet (L := L) (K := 2)
    (truncatedDomains Ω 2) fun l ↦ (f + h') l • T
  obtain ⟨C₂, hC₂, HC₂⟩ := exists_forall_expUnitary_smul_mem_domainRegularSet (L := L) (K := 2)
    (truncatedDomains Ω 2) fun l ↦ h' l • T
  have ev (x : ℝ) : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(s * x) • T‖ < Real.pi := by
    have h : Continuous fun s : ℝ ↦ ‖(s * x) • T‖ := by fun_prop
    exact (h.tendsto 0).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  have evl (B : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ) : ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ c : LatticeLink (ι → ZMod (towerSize L N 1)) ι, ∀ t ∈ loopIndex (ι := ι) L,
      ‖Abelian.pathSum (Pi.single · 1) (s • B) (torusBlockCenter L (towerSize L N 1) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) • T‖ < Real.pi :=
    eventually_all.2 fun c ↦ (eventually_all_finset _).2 fun t _ ↦
      (ev (Abelian.pathSum (Pi.single · 1) B (torusBlockCenter L (towerSize L N 1) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2))).mono fun s hs ↦
          (congrArg (fun z : ℝ ↦ ‖z • T‖) (Abelian.pathSum_smul s B _ _)).trans_lt hs
  have evα : ∀ᶠ s in 𝓝 (0 : ℝ), (C₁ + C₂) * s < αs := by
    have h : Continuous fun s : ℝ ↦ (C₁ + C₂) * s := by fun_prop
    exact (h.tendsto 0).eventually (gt_mem_nhds (by simpa using hαs))
  obtain ⟨s, ⟨hsα, hs1, hs2, hs3, hs4⟩, hs0⟩ := (((evα.and ((evl (f + h')).and ((evl h').and
    ((ev (Abelian.curl (Pi.single · 1) f p₀)).and (ev 1))))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  replace hs0 : 0 < s := hs0
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (C₁ + C₂) * s := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ mul_pos (add_pos hC₁ hC₂) hs0
  rw [← hα] at hsα
  -- the two fields of the group
  have hSU (B : LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ) :
      ∃ U : LevelField ι n L N 2, toUnitaryLevelField U = lineField T B :=
    ⟨fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart (B l • T),
      toUnitaryField_expTracelessPart_smul (L := L) (N := towerSize L N 1) hTtr B⟩
  obtain ⟨U₀, hU₀⟩ := hSU (s • (f + h'))
  obtain ⟨V, hV⟩ := hSU (s • h')
  have hcls {C : ℝ} (hC : C * s ≤ α) := domainRegularSet_mono
    (S := plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) (L := L) (Ω := truncatedDomains Ω 2)
      (k := 2) (e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 2)))
        (fun _ : ℕ ↦ hC) (fun _ : ℕ ↦ hC) Set.univ
  have hdat : mixedData (truncatedDomains Ω 2) U₀ = mixedData (truncatedDomains Ω 2) V :=
    mixedData_eq_of_lineField (K := 1) (f := s • f) (B := s • h') hTtr
      (by
        have h := (Abelian.torusBlockAverage L (towerSize L N 1)).map_smul s f
        rw [hfQ, smul_zero] at h
        exact h)
      (fun b hb ↦ by rw [Pi.smul_apply, hfΩ b hb, smul_zero]) (by rw [hU₀, smul_add]) hV
      (by rw [← smul_add]; exact hs1) hs2
  -- the actions
  have hact (W : LevelField ι n L N 2) : domainWilsonAction Set.univ W =
      ∑ p, normalizedWilsonEnergy n (plaquetteHolonomy (Pi.single · 1)
        (toUnitaryLevelField W) p) := by
    rw [domainWilsonAction_univ]
    rfl
  have hhol₀ (p) : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U₀) p =
      selfAdjoint.expUnitary ((s * (Abelian.curl (Pi.single · 1) f p +
        Abelian.curl (Pi.single · 1) h' p)) • T) := by
    rw [hU₀, plaquetteHolonomy_lineField, map_smul, map_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
  have hholV (p) : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p =
      selfAdjoint.expUnitary ((s * Abelian.curl (Pi.single · 1) h' p) • T) := by
    rw [hV, plaquetteHolonomy_lineField, map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨α, U₀, V, hα0, hsα.le, hcls (C := C₁) (by rw [hα]; nlinarith) (by
    rw [hU₀, hline]
    exact HC₁ s hs0), hcls (C := C₂) (by rw [hα]; nlinarith) (by
    rw [hV, hline]
    exact HC₂ s hs0), hdat, ?_, fun W hW ↦ ?_⟩
  · rw [hact, hact]
    refine sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, mem_univ _, ?_⟩
    · rw [hhol₀, hholV]
      rcases hdisj p with h | h
      · rw [h, zero_add]
      · rw [h, mul_zero, zero_smul, selfAdjoint.expUnitary_zero, normalizedWilsonEnergy_one]
        exact normalizedWilsonEnergy_nonneg _
    · rw [hhol₀, hholV, (hdisj p₀).resolve_left hp₀, mul_zero, zero_smul,
        selfAdjoint.expUnitary_zero, normalizedWilsonEnergy_one, add_zero]
      exact normalizedWilsonEnergy_expUnitary_smul_pos
        (smul_ne_zero (mul_ne_zero hs0.ne' hp₀) hT0) hs3
  · rw [hact]
    refine sum_pos' (fun p _ ↦ normalizedWilsonEnergy_nonneg _) ⟨p₃, mem_univ _, ?_⟩
    have hWU (l : LatticeLink (ι → ZMod (towerSize L N 2)) ι) (h : l.site ∉ Ω 1)
        (h' : l.target (Pi.single · 1) ∉ Ω 1) :
        toUnitaryLevelField W l = toUnitaryLevelField U₀ l :=
      congrArg _ (apply_eq_of_mixedData_eq hΩt hΩt0 hW (hΩt1 ▸ h) (hΩt1 ▸ h'))
    have h4 : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p₃ =
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U₀) p₃ := by
      simp only [plaquetteHolonomy, squareHolonomy]
      rw [hWU ⟨p₃.site, p₃.dir1⟩ hb₁ hb₂, hWU ⟨p₃.site + Pi.single p₃.dir1 1, p₃.dir2⟩ hb₂ hb₄,
        hWU ⟨p₃.site + Pi.single p₃.dir2 1, p₃.dir1⟩ hb₃ (by
          rw [LatticeLink.target_mk, add_right_comm]
          exact hb₄), hWU ⟨p₃.site, p₃.dir2⟩ hb₁ hb₃]
    rw [h4, hhol₀, hf₃, hc₃, zero_add]
    exact normalizedWilsonEnergy_expUnitary_smul_pos
      (smul_ne_zero (mul_ne_zero hs0.ne' one_ne_zero) hT0) hs4

/-- **A site of `Ω₂` which is not the lift of a retained site**, `L ≥ 2`, at depth two. -/
theorem exists_forall_towerLift_ne {N : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 2))} (hL : 2 ≤ L) (hΩ : IsDomainSequence L N 2 1 ϱ Ω)
    (h02 : 0 ∈ Ω 2) (μ₀ : ι) :
    ∃ x₀ : ι → ZMod (towerSize L N 2), x₀ + Pi.single μ₀ 1 ≠ x₀ ∧
      ∀ i ≤ 2, ∀ z ∈ levelSites L N 2 Ω i, towerLift L N 2 i z ≠ x₀ := by
  have hn1 : 1 < towerSize L N 2 := lt_of_lt_of_le (by omega : 1 < L)
    (Nat.le_mul_of_pos_right L (towerSize_pos (L := L) (N := N) 1))
  have : Fact (1 < towerSize L N 2) := ⟨hn1⟩
  have hne (x : ι → ZMod (towerSize L N 2)) : x + Pi.single μ₀ 1 ≠ x := fun h ↦ by
    have h1 := congrFun (add_eq_left.1 h) μ₀
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hv (κ : ι) : ((Pi.single μ₀ 1 : ι → ZMod (towerSize L N 2)) κ).val ≤ 1 := by
    by_cases hκ : κ = μ₀
    · subst hκ
      rw [Pi.single_eq_same, ZMod.val_one]
    · rw [Pi.single_eq_of_ne hκ, ZMod.val_zero]
      exact zero_le_one
  have hL2 : 1 < L ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
  have hidx : towerIndex L N 2 0 (Pi.single μ₀ 1) = towerIndex L N 2 0 0 := by
    rw [towerIndex_eq_iff (Nat.zero_le 2), Multiscale.blockCorner_eq_iff (NeZero.pos L)]
    intro κ
    rw [Pi.zero_apply, ZMod.val_zero, Nat.zero_div]
    exact Nat.div_eq_of_lt ((hv κ).trans_lt hL2)
  have hmem : (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 2)) ∈ Ω 2 :=
    hΩ.mem_of_blockCorner_eq (NeZero.pos L) le_rfl
      ((towerIndex_eq_iff (Nat.zero_le 2)).1 hidx).symm h02
  obtain ⟨x₀, hx₀2, hx₀i, hx₀⟩ : ∃ x₀ ∈ Ω 2, towerIndex L N 2 0 x₀ = towerIndex L N 2 0 0 ∧
      x₀ ≠ towerLift L N 2 0 (towerIndex L N 2 0 0) := by
    by_cases h : (0 : ι → ZMod (towerSize L N 2)) = towerLift L N 2 0 (towerIndex L N 2 0 0)
    · refine ⟨Pi.single μ₀ 1, hmem, hidx, ?_⟩
      rw [← h]
      intro h1
      exact hne 0 (by rw [zero_add, h1])
    · exact ⟨0, h02, rfl, h⟩
  refine ⟨x₀, hne x₀, fun i hi z hz h ↦ ?_⟩
  have h1 : towerIndex L N 2 i x₀ = z := by rw [← h, towerIndex_towerLift hi]
  rw [← h1] at hz
  have h2 := (mem_levelSites_towerIndex_iff hΩ hi x₀).1 hz
  have h3 := (hΩ.mem_iff_le_layer le_rfl h2.1).1 hx₀2
  obtain rfl : i = 0 := by omega
  exact hx₀ (by rw [← h, ← h1, hx₀i])

/-- **Witness of the variational problem at data with curvature, for all values of the
thresholds**, `SU(n)`, `n ≥ 2`, `L ≥ 2`, `μ₀ < ν₀` two directions. There is `E ≥ 1` such that for
`a₀ > 0`, `ϱ_*` and `ν_*` there are a volume `N ≥ ν_*`, a domain sequence of depth two with `Ω₀` the
torus, `Ω₁` proper and `0 ∈ Ω₂`, `ϱ ≥ ϱ_*`, a background `U₀` of the class (2) of T. Bałaban,
CMP 102 (1985), 277, p. 278, of threshold `α > 0`, `E α ≤ a₀`, and configurations `U`, `U'` with the
averages of `U₀` such that
* `U` is a minimum of the action on the class of threshold `E α`, and its action is less than that
  of `U₀`, so `U` is not in the orbit of `U₀`;
* every field with these averages has positive action, so neither `U` nor the data are flat; this
  curvature is that of links off `Ω₁`, which the data prescribe;
* `U` and `U'` are critical in this class and `U' ≠ U`.

So the premises of the two clauses of Proposition 7 hold together, and the uniqueness is not that
of a configuration. Not shown: the links of `U₀` commute; the depth is two; there is no lower bound
of the distance from `U₀` to `U`. -/
theorem exists_minimal_and_unique_critical_curved_witness [Nontrivial n] (hL : 2 ≤ L) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ (ϱs : ℝ) (νs : ℕ),
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (U₀ U U' : LevelField ι n L N 2),
      let cls := fun ε : ℝ ↦ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε)
          (truncatedDomains Ω 2) 2 (Ω 0 : Set (ι → ZMod (towerSize L N 2)))).preimage
            (toUnitaryLevelField (n := n))
      let act := domainWilsonAction (n := n) (Ω 0 : Set (ι → ZMod (towerSize L N 2)))
      let data := mixedData (n := n) (truncatedDomains Ω 2)
      let crit := IsCriticalConfiguration (fun (V : LevelField ι n L N 2) l ↦ (V l : 𝔸)) act data
        (cls (E * α)) (data U₀)
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ E * α ≤ a₀ ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ Ω 0 = univ ∧
      (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧ U₀ ∈ cls α ∧
      IsMinimalConfiguration act data (cls (E * α)) (data U₀) U ∧ act U < act U₀ ∧
      (∀ V, data V = data U₀ → 0 < act V) ∧ crit U ∧ crit U' ∧ U' ≠ U := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨E, hE, a₁, ha₁, ϱ₁, ν₁, H⟩ :=
    exists_minimal_and_unique_critical_of_background (ι := ι) (n := n) hL
  refine ⟨E, hE, fun a₀ ha₀ ϱs νs ↦ ?_⟩
  have hE0 : 0 < E := one_pos.trans_le hE
  obtain ⟨N, hN0, ϱ, Ω, hN, hϱ, hΩ, hΩ0, hout, h02, HΩ⟩ :=
    exists_mixedData_eq_and_action_lt (ι := ι) (n := n) hL hμν (max ϱs ϱ₁) (max νs ν₁)
  obtain ⟨α, U₀, V, hα0, hαs, hU₀, hV, hdat, hlt, hpos⟩ :=
    HΩ (min a₀ a₁ / E) (div_pos (lt_min ha₀ ha₁) hE0)
  have hEa : E * α ≤ min a₀ a₁ := by
    have h := (le_div_iff₀ hE0).1 hαs
    linarith
  have hEα : α ≤ E * α := le_mul_of_one_le_left hα0.le hE
  have hcoe : ((Ω 0 : Finset (ι → ZMod (towerSize L N 2))) : Set (ι → ZMod (towerSize L N 2))) =
      Set.univ := by rw [hΩ0, coe_univ]
  rw [← hcoe] at hU₀ hV hlt
  obtain ⟨U, hUm, hUc⟩ := H ((le_max_right _ _).trans hN) ((le_max_right _ _).trans hϱ) hΩ hΩ0 2
    le_rfl α (hEa.trans (min_le_right _ _)) U₀ hU₀
  have hUV := hUm.2.2 V (domainRegularSet_mono (fun _ ↦ hEα) (fun _ ↦ hEα) _ hV) hdat.symm
  obtain ⟨g, hg⟩ : ∃ g : SU, g ≠ 1 := by
    by_contra! h
    have h1 : U₀ = V := funext fun l ↦ (h _).trans (h _).symm
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x₀, hne, hx₀⟩ := exists_forall_towerLift_ne hL (isDomainSequence_truncatedDomains hΩ 2)
    (by rwa [truncatedDomains_of_le le_rfl]) μ₀
  refine ⟨N, hN0, ϱ, α, Ω, U₀, U, gaugeTransform LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) (Pi.mulSingle x₀ g) U, (le_max_left _ _).trans hN,
    (le_max_left _ _).trans hϱ, hα0, hEa.trans (min_le_left _ _), hΩ, hΩ0, hout, h02, hU₀, hUm,
    hUV.trans_lt hlt, fun W hW ↦ ?_,
    (hUc (E * α) le_rfl (hEa.trans (min_le_right _ _)) U).2
      ⟨1, fun _ _ _ _ ↦ rfl, (gaugeTransform_one _ _ U).symm⟩,
    (hUc (E * α) le_rfl (hEa.trans (min_le_right _ _)) _).2
      ⟨_, fun i hi z hz ↦ Pi.mulSingle_eq_of_ne (M := fun _ ↦ SU) (hx₀ i hi z hz) g, rfl⟩,
    fun h ↦ hg ?_⟩
  · rw [hcoe]
    exact hpos W hW
  have h1 := congrFun h ⟨x₀, μ₀⟩
  rw [gaugeTransform_apply, Pi.mulSingle_eq_same, LatticeLink.target_mk,
    Pi.mulSingle_eq_of_ne hne, inv_one, mul_one] at h1
  exact mul_eq_right.1 h1

end LargeField

end LatticeGauge
