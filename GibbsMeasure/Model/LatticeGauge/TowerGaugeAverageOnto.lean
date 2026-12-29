/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.DotProductReal

/-!
# The average of gauge functions is onto from the functions vanishing at the roots

At a background whose loops are near `1`, the average of gauge functions `Q'_i(U)`
(`towerGaugeAverage`, T. Bałaban, CMP 99 (1985), 389, (3.19)) maps the gauge functions vanishing
at the sites of level `i` (`ω ∘ ρ_i = 0`, `ρ_i = levelEmbedN i`) onto all gauge functions of level
`i`: the hypothesis `hQ'` of `LinearMap.forall_exists_sub_le_of_eq_sub_comp` (the transfer of
coercivity modulo gauge from the block-sum average to the root average).

* `exists_sum_smul_unitaryConj_eq`: a positive average of conjugations by unitaries within `1/2`
  of one unitary `g` is onto the self-adjoint elements, with a self-adjoint preimage (Neumann
  series for the average conjugated by `g⋆`);
* `norm_coe_pathHolonomy_sub_le_of_mem_contourFamily`: the transports along two contours with the
  same offset differ by at most the distances to `1` of two loops of the double-contour average;
* `exists_stepGaugeAverage_eq`: **one step**: `Q'(V)` is onto from the gauge functions vanishing
  at the block centres, if the loops of the double-contour average at the centres are within `1/4`
  of `1`. The preimage lives on one non-centre site `c(z) + n₀` of each block, where the
  coefficient is the average of `Ad(V(Γ))` over the chosen contours `Γ` with offset `n₀`;
* `exists_towerGaugeAverage_eq`: **along the tower**, at every background with
  `TowerLoopsNear A L N K r U`, `r ≤ 1/4`, for every level `i < K`. The hypothesis is on the loops,
  not on the links: it holds uniformly in the volume at backgrounds with flux
  (`exists_towerLoopsNear_curvatureBackground`), where no gauge has all links near `1`.

**The average is a contraction** at every background (rs21 (3.7)), in the coordinates of a basis
`b` orthonormal for a cyclic `τ`: `L^{d(K-i)} ∑_z |Q'_i(U) ω (z)|² ≤ ∑_x |ω (x)|²`
(`sum_dotProduct_equivFun_towerGaugeAverage_le`), i.e. `‖m^{d/2} Q'_i(U)‖ ≤ 1`, `m = L^{K-i}`.
One step (`sum_dotProduct_equivFun_stepGaugeAverage_le`) is Jensen for the convex weights of the
contours, with `Ad(u)` an isometry (`dotProduct_equivFun_unitaryConjLinear`).

**On a cell near the flat field** (rs21 (3.6), last line): at `1` the average is the block mean
(`towerGaugeAverage_one_apply`; one step `stepGaugeAverage_one_apply`, the blocks of a level
splitting into those of the next, `sum_filter_towerIndex_eq_sum_torusBlockSite`), and if the links
of the levels `i > t` inside a cell of level `t` are within `b i` of `1`,
`‖Q'_i(V) ω (z) - Q'_i(1) ω (z)‖ ≤ (∑_{i ≤ j < K} 2 d L b (j + 1))` times the block mean of `‖ω‖`
(`norm_towerGaugeAverage_sub_one_le_of_cell`). The average is gauge covariant,
`Q'_i(u · U)(Ad(u) ω) = Ad(u_i) Q'_i(U) ω` (`towerGaugeAverage_gaugeTransform`), so bounds in a
frame transfer to the physical fibres.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- Conjugation by a unitary commutes with the star. -/
theorem unitaryConj_star (u : unitary A) (a : A) :
    unitaryConj u (star a) = star (unitaryConj u a) := by
  simp only [unitaryConj_apply, star_mul, star_star, mul_assoc]

/-- **A positive average of conjugations by unitaries near one unitary is onto the self-adjoint
elements**: for weights `w_k > 0` on a nonempty `s` with `∑ w_k = 1` and unitaries with
`‖u_k - g‖ < 1/2`, every self-adjoint `b` is `∑ w_k u_k a u_k⋆` for a self-adjoint `a`. The
average conjugated by `g⋆` is within `∑ w_k 2 ‖u_k - g‖ < 1` of the identity. -/
theorem exists_sum_smul_unitaryConj_eq {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {w : κ → ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (hw1 : ∑ k ∈ s, w k = 1) (u : κ → unitary A) (g : unitary A)
    (hu : ∀ k ∈ s, ‖(u k : A) - g‖ < 1 / 2) {b : A} (hb : IsSelfAdjoint b) :
    ∃ a : A, IsSelfAdjoint a ∧ ∑ k ∈ s, w k • unitaryConj (u k) a = b := by
  set S : A →L[ℝ] A := ∑ k ∈ s, w k • unitaryConj (g⁻¹ * u k) with hS
  have hg : ((g⁻¹ : unitary A) : A) * g = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  have hv (k : κ) : ‖((g⁻¹ * u k : unitary A) : A) - 1‖ = ‖(u k : A) - g‖ := by
    rw [Submonoid.coe_mul, ← hg, ← mul_sub, CStarRing.norm_coe_unitary_mul]
  have hc : ∑ k ∈ s, w k * (2 * ‖(u k : A) - g‖) < 1 := by
    rw [← hw1]
    refine sum_lt_sum_of_nonempty hs fun k hk ↦ ?_
    have h₁ := hu k hk
    have h₂ := hw k hk
    nlinarith
  have hS1 : ‖1 - S‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
      (sum_nonneg fun k hk ↦ mul_nonneg (hw k hk).le (by positivity)) fun a ↦ ?_) hc
    have e : (1 - S) a = ∑ k ∈ s, w k • (a - unitaryConj (g⁻¹ * u k) a) := by
      simp only [hS, _root_.sub_apply, one_apply_eq_self,
        _root_.sum_apply, _root_.smul_apply, smul_sub, sum_sub_distrib,
        ← sum_smul, hw1, one_smul]
    rw [e, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw k hk).le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw k hk).le
    rw [norm_sub_rev, ← hv k]
    exact norm_unitaryConj_sub_le _ a
  set V := Units.oneSub (1 - S) hS1
  have hV : (V : A →L[ℝ] A) = S := by rw [Units.val_oneSub, sub_sub_cancel]
  have hSV (x : A) : S ((↑V⁻¹ : A →L[ℝ] A) x) = x := by
    rw [← hV, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have hinj : Function.Injective S := fun x y h ↦ by
    have h' := congrArg (↑V⁻¹ : A →L[ℝ] A) h
    rwa [← hV, ← mul_apply_eq_comp, ← mul_apply_eq_comp, Units.inv_mul,
      one_apply_eq_self, one_apply_eq_self] at h'
  have hstar (x : A) : S (star x) = star (S x) := by
    simp only [hS, _root_.sum_apply, _root_.smul_apply, star_sum,
      star_smul, star_trivial, unitaryConj_star]
  set a := (↑V⁻¹ : A →L[ℝ] A) (unitaryConj g⁻¹ b)
  have hSa : S a = unitaryConj g⁻¹ b := hSV _
  refine ⟨a, hinj ?_, ?_⟩
  · rw [hstar, hSa, ← unitaryConj_star, hb.star_eq]
  · have e (k : κ) : unitaryConj (u k) a = unitaryConj g (unitaryConj (g⁻¹ * u k) a) := by
      rw [← unitaryConj_mul_apply, mul_inv_cancel_left]
    calc ∑ k ∈ s, w k • unitaryConj (u k) a = unitaryConj g (S a) := by
          simp only [hS, _root_.sum_apply, _root_.smul_apply, map_sum,
            map_smul, e]
      _ = b := by
          rw [hSa, ← unitaryConj_mul_apply, mul_inv_cancel, unitaryConj_apply]
          simp

/-- **Two contours with the same offset**: the transports along `Γ, Γ₀ ∈ 𝐆(n)` from `y` differ by
at most the distances to `1` of the loops `blockLoopWord L μ Γ Γ₀` and `blockLoopWord L μ Γ₀ Γ₀`
of the double-contour average (they share the part after `Γ`, `Γ₀`). -/
theorem norm_coe_pathHolonomy_sub_le_of_mem_contourFamily {X : Type*} [AddCommGroup X]
    [Fintype ι] [DecidableEq ι] {e : ι → X} (V : LatticeLink X ι → unitary A) (y : X) (L : ℕ)
    (μ : ι) {n : ι → ℤ} {Γ Γ₀ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n)
    (hΓ₀ : Γ₀ ∈ contourFamily n) :
    ‖((pathHolonomy e V y Γ : unitary A) : A) - (pathHolonomy e V y Γ₀ : unitary A)‖ ≤
      ‖((pathHolonomy e V y (blockLoopWord L μ Γ Γ₀) : unitary A) : A) - 1‖ +
        ‖((pathHolonomy e V y (blockLoopWord L μ Γ₀ Γ₀) : unitary A) : A) - 1‖ := by
  set R := pathHolonomy e V (y + ∑ ν, n ν • e ν)
    (List.replicate L (μ, true) ++ (FreeGroup.invRev Γ₀ ++
      FreeGroup.invRev (List.replicate L (μ, true))))
  have hloop {Γ' : List (ι × Bool)} (h : Γ' ∈ contourFamily n) :
      pathHolonomy e V y (blockLoopWord L μ Γ' Γ₀) = pathHolonomy e V y Γ' * R := by
    rw [blockLoopWord, List.append_assoc, List.append_assoc, pathHolonomy_append,
      pathEnd_of_mem_contourFamily h]
  rw [hloop hΓ, hloop hΓ₀, Submonoid.coe_mul, Submonoid.coe_mul,
    ← CStarRing.norm_mul_coe_unitary _ R, sub_mul]
  calc _ = ‖(((pathHolonomy e V y Γ : unitary A) : A) * R - 1) -
        (((pathHolonomy e V y Γ₀ : unitary A) : A) * R - 1)‖ := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _

/-! ### One step -/

section Step

variable [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

/-- **One step: the average of gauge functions is onto from the gauge functions vanishing at the
block centres** (CMP 99 (3.18)): if `L ≥ 2` and the loops of the double-contour average of `V` at
the block centres are within `1/4` of `1`, every `ζ` is `Q'(V) ω` with `ω ∘ c = 0`. -/
theorem exists_stepGaugeAverage_eq [Nonempty ι] (hL : 1 < L)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (hV : ∀ (z : ι → ZMod M) (μ : ι), ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z)
        (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ < 1 / 4)
    (ζ : (ι → ZMod M) → selfAdjoint A) :
    ∃ ω : (ι → ZMod (L * M)) → selfAdjoint A, ω ∘ torusBlockCenter L M = 0 ∧
      stepGaugeAverage F L M V ω = ζ := by
  have hcard : 1 < #(blockOffsets L : Finset (ι → ℤ)) := by
    rw [card_blockOffsets]
    exact Nat.one_lt_pow Fintype.card_ne_zero hL
  obtain ⟨n₀, hn₀, hn₀0⟩ := exists_mem_ne hcard 0
  obtain ⟨Γ₀, hΓ₀⟩ := (hF n₀).1
  have hc : (0 : ℝ) < #(F n₀) := by exact_mod_cast card_pos.2 (hF n₀).1
  have hLd : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hpre (z : ι → ZMod M) : ∃ a : A, IsSelfAdjoint a ∧
      ∑ Γ ∈ F n₀, ((#(F n₀) : ℝ))⁻¹ •
        unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ) a =
        ((L : ℝ) ^ Fintype.card ι) • (ζ z : A) := by
    refine exists_sum_smul_unitaryConj_eq (hF n₀).1 (fun _ _ ↦ inv_pos.2 hc) ?_ _
      (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ₀) (fun Γ hΓ ↦ ?_)
      ((IsSelfAdjoint.all _).smul (ζ z).2)
    · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
    · have hm (Γ' : List (ι × Bool)) (h : Γ' ∈ F n₀) :
          (⟨n₀, Γ', Γ₀⟩ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) ∈ loopIndex L :=
        mem_loopIndex.2 ⟨hn₀, (hF n₀).2 h, (hF n₀).2 hΓ₀⟩
      have h₁ := hV z (Classical.arbitrary ι) _ (hm Γ hΓ)
      have h₂ := hV z (Classical.arbitrary ι) _ (hm Γ₀ hΓ₀)
      have h := norm_coe_pathHolonomy_sub_le_of_mem_contourFamily (e := (Pi.single · 1)) V
        (torusBlockCenter L M z) L
        (Classical.arbitrary ι) ((hF n₀).2 hΓ) ((hF n₀).2 hΓ₀)
      linarith
  choose a ha hsum using hpre
  refine ⟨fun x ↦ if torusBlockOffset L M x = n₀ then
    ⟨a (torusBlockIndex L M x), ha _⟩ else 0, ?_, ?_⟩
  · funext z
    simp only [Function.comp_apply, Pi.zero_apply, torusBlockOffset_torusBlockCenter,
      ite_eq_right (Ne.symm hn₀0)]
  · funext z
    ext
    have hterm : ∀ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ Γ ∈ F n,
        ((#(F n) : ℝ))⁻¹ • unitaryConj (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ)
          ((if torusBlockOffset L M (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) = n₀
            then ⟨a (torusBlockIndex L M
              (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)), ha _⟩ else 0 :
              selfAdjoint A) : A) =
        if n₀ = n then (ζ z : A) else 0 := by
      intro n hn
      obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) z
        (mem_blockOffsets.1 hn)
      have hend (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :
          pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ =
            torusBlockCenter L M z + fun ν ↦ (n ν : ZMod (L * M)) := by
        rw [pathEnd_of_mem_contourFamily ((hF n).2 hΓ), sum_zsmul_single_one]
      by_cases h : n₀ = n
      · subst h
        rw [ite_eq_left rfl,
          sum_congr rfl fun Γ hΓ ↦ by rw [hend Γ hΓ, h₁, h₂, ite_eq_left rfl], hsum z,
          smul_smul, inv_mul_cancel₀ hLd, one_smul]
      · rw [ite_eq_right h, sum_eq_zero fun Γ hΓ ↦ by
          rw [hend Γ hΓ, h₂, ite_eq_right (Ne.symm h), ZeroMemClass.coe_zero, map_zero,
            smul_zero],
          smul_zero]
    change contourAverage F L _ = _
    rw [contourAverage, sum_congr rfl hterm, sum_ite_eq, ite_eq_left hn₀]

end Step

/-! ### Along the tower -/

section Tower

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The average of gauge functions of every level is onto from the gauge functions vanishing at
the sites of that level** (CMP 99 (3.19)): for `L ≥ 2`, at every background whose loops of every
level are within `r ≤ 1/4` of `1` (`TowerLoopsNear`, volume-uniform), for every level `i < K`
and every `ζ` there is `ω` with `ω ∘ ρ_i = 0` and `Q'_i(U) ω = ζ`. By induction down the tower:
the one-step preimage vanishes at the block centres, which are the sites of the level below. -/
theorem exists_towerGaugeAverage_eq [Nonempty ι] (hL : 1 < L)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {r : ℝ} (hr : r ≤ 1 / 4)
    (hU : TowerLoopsNear A L N K r U) {i : ℕ} (hi : i < K)
    (ζ : (ι → ZMod (towerSize L N i)) → selfAdjoint A) :
    ∃ ω, ω ∘ levelEmbedN L N K i = 0 ∧ towerGaugeAverage F U i ω = ζ := by
  have key (j : ℕ) (hj : j ≤ K) : j < K → ∀ ζ : (ι → ZMod (towerSize L N j)) → selfAdjoint A,
      ∃ ω, ω ∘ levelEmbedN L N K j = 0 ∧ towerGaugeAverage F U j ω = ζ := by
    induction hj using Nat.decreasingInduction with
    | self => exact fun h ↦ absurd h (lt_irrefl K)
    | of_succ j hjK ih =>
      intro _ ζ
      obtain ⟨ξ, hξ0, hξ⟩ := exists_stepGaugeAverage_eq hL hF (levelFieldN A L N K U (j + 1))
        (fun z μ t ht ↦ (hU j hjK ⟨z, μ⟩ t ht).trans_le hr) ζ
      have hle : j + 1 ≤ K := hjK
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨ω, hω0, hω⟩ := ih hlt ξ
        refine ⟨ω, ?_, ?_⟩
        · funext z
          have h : ω (levelEmbedN L N K (j + 1) (torusBlockCenter L (towerSize L N j) z)) = 0 :=
            congrFun hω0 _
          rw [levelEmbedN_succ_torusBlockCenter hjK] at h
          exact h
        · rw [towerGaugeAverage_apply_of_lt F U hjK, hω, hξ]
      · subst heq
        refine ⟨ξ, ?_, ?_⟩
        · funext z
          have h := levelEmbedN_succ_torusBlockCenter (L := L) (N := N) (K := j + 1)
            (Nat.lt_succ_self j) z
          rw [levelEmbedN_self_eq_id] at h
          change ξ (levelEmbedN L N (j + 1) j z) = 0
          rw [← h]
          exact congrFun hξ0 z
        · have h := towerGaugeAverage_apply_of_lt F U hjK ξ
          rw [towerGaugeAverage_self] at h
          exact h.trans hξ
  exact key i hi.le hi ζ

end Tower

/-! ### The average of gauge functions is a contraction -/

section Contraction

open Matrix selfAdjoint

variable [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {τ : A →L[ℝ] ℝ}
  {b : Module.Basis κ ℝ (selfAdjoint A)}

/-- **Conjugation by a unitary is an isometry in a trace-orthonormal basis**:
`|Ad(u) y|² = τ(u y² u⋆) = τ(y²) = |y|²`. -/
theorem dotProduct_equivFun_unitaryConjLinear (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A)
    (y : selfAdjoint A) :
    b.equivFun (unitaryConjLinear u y) ⬝ᵥ b.equivFun (unitaryConjLinear u y) =
      b.equivFun y ⬝ᵥ b.equivFun y := by
  simp only [dotProduct, Module.Basis.equivFun_apply]
  rw [← selfAdjoint.trace_mul_eq_sum_repr_mul hb, ← selfAdjoint.trace_mul_eq_sum_repr_mul hb,
    coe_unitaryConjLinear_apply]
  have hu : star (u : A) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have e : (u : A) * y * star (u : A) * ((u : A) * y * star (u : A)) =
      (u : A) * ((y : A) * y * star (u : A)) := by
    simp only [mul_assoc, ← mul_assoc (star (u : A)) (u : A), hu, one_mul]
  rw [e, hτ, mul_assoc, hu, mul_one]

/-- **One step of the average of gauge functions contracts by `L^{-d}`** in a trace-orthonormal
basis (rs21 (3.7), one step): `∑_z |Q'(V) ω (z)|² ≤ L^{-d} ∑_x |ω (x)|²` at every background
`V`. Each value is a convex combination of conjugates of the values on its block (Jensen,
`Matrix.sum_smul_dotProduct_sum_smul_le`), conjugation is an isometry, and the contours from the
centre end at the sites of the block, each read by one block. -/
theorem sum_dotProduct_equivFun_stepGaugeAverage_le (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L M : ℕ} [NeZero L]
    [NeZero M] (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) :
    ∑ z, b.equivFun (stepGaugeAverage F L M V ω z) ⬝ᵥ b.equivFun (stepGaugeAverage F L M V ω z) ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
  set c : ℝ := ((L : ℝ) ^ Fintype.card ι)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∑ _n ∈ blockOffsets (ι := ι) L, c = 1 := by
    rw [sum_const, card_blockOffsets, nsmul_eq_mul, hc]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  have h1' (n : ι → ℤ) : ∑ _Γ ∈ F n, ((#(F n) : ℝ))⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 (hF n).1).ne')
  have hval (z : ι → ZMod M) : stepGaugeAverage F L M V ω z = ∑ n ∈ blockOffsets L, c • ∑ Γ ∈ F n,
      ((#(F n) : ℝ))⁻¹ • unitaryConjLinear (pathHolonomy (Pi.single · 1) V
        (torusBlockCenter L M z) Γ) (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ)) := by
    ext
    simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, contourAverage,
      AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul, coe_unitaryConjLinear_apply,
      unitaryConj_apply, hc]
  have hz (z : ι → ZMod M) : b.equivFun (stepGaugeAverage F L M V ω z) ⬝ᵥ
      b.equivFun (stepGaugeAverage F L M V ω z) ≤ ∑ n ∈ blockOffsets L,
        c * (b.equivFun (ω (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1)) ⬝ᵥ
          b.equivFun (ω (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1))) := by
    rw [hval]
    simp only [map_sum, map_smul]
    refine (sum_smul_dotProduct_sum_smul_le _ (fun _ _ ↦ hc0) h1 _).trans
      (sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ hc0)
    refine (sum_smul_dotProduct_sum_smul_le _ (fun _ _ ↦ by positivity) (h1' n) _).trans_eq ?_
    rw [sum_congr rfl fun Γ hΓ ↦ by rw [dotProduct_equivFun_unitaryConjLinear hτ hb,
      pathEnd_of_mem_contourFamily ((hF n).2 hΓ)], ← sum_mul, h1' n, one_mul]
  calc ∑ z, _ ≤ ∑ z, ∑ n ∈ blockOffsets L, c * (b.equivFun (ω (torusBlockCenter L M z +
        ∑ ν, n ν • Pi.single ν 1)) ⬝ᵥ b.equivFun (ω (torusBlockCenter L M z +
          ∑ ν, n ν • Pi.single ν 1))) := sum_le_sum fun z _ ↦ hz z
    _ = c * ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
      simp only [← mul_sum]
      rw [Abelian.sum_sum_blockOffsets_torusBlockCenter_add
        (fun x ↦ b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x))]

/-- **The average of gauge functions of level `i` contracts by `L^{-d(K - i)}`** in a
trace-orthonormal basis (rs21 (3.7)): `L^{d(K-i)} ∑_z |Q'_i(U) ω (z)|² ≤ ∑_x |ω (x)|²` at every
background `U`, by the steps (`sum_dotProduct_equivFun_stepGaugeAverage_le`). With `m = L^{K-i}`
this is `‖m^{d/2} Q'_i(U)‖ ≤ 1`. -/
theorem sum_dotProduct_equivFun_towerGaugeAverage_le (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L N K : ℕ} [NeZero L]
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    ((L : ℝ) ^ Fintype.card ι) ^ (K - i) * ∑ z, b.equivFun (towerGaugeAverage F U i ω z) ⬝ᵥ
        b.equivFun (towerGaugeAverage F U i ω z) ≤
      ∑ x, b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) := by
  have hL0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  induction hi using Nat.decreasingInduction with
  | self => simp [towerGaugeAverage_self]
  | of_succ i hiK ih =>
    have h : ∑ z, b.equivFun (towerGaugeAverage F U i ω z) ⬝ᵥ
        b.equivFun (towerGaugeAverage F U i ω z) ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ y, b.equivFun (towerGaugeAverage F U (i + 1) ω y) ⬝ᵥ
            b.equivFun (towerGaugeAverage F U (i + 1) ω y) := by
      rw [towerGaugeAverage_apply_of_lt F U hiK]
      exact sum_dotProduct_equivFun_stepGaugeAverage_le hτ hb hF
        (levelFieldN A L N K U (i + 1)) (towerGaugeAverage F U (i + 1) ω)
    have h' : (L : ℝ) ^ Fintype.card ι * ∑ z, b.equivFun (towerGaugeAverage F U i ω z) ⬝ᵥ
        b.equivFun (towerGaugeAverage F U i ω z) ≤
          ∑ y, b.equivFun (towerGaugeAverage F U (i + 1) ω y) ⬝ᵥ
            b.equivFun (towerGaugeAverage F U (i + 1) ω y) := by
      have := mul_le_mul_of_nonneg_left h hL0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at this
    calc _ = ((L : ℝ) ^ Fintype.card ι) ^ (K - (i + 1)) * ((L : ℝ) ^ Fintype.card ι *
          ∑ z, b.equivFun (towerGaugeAverage F U i ω z) ⬝ᵥ
            b.equivFun (towerGaugeAverage F U i ω z)) := by
          rw [show K - i = K - (i + 1) + 1 by omega, pow_succ, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ _ := ih

end Contraction

/-! ### The average of gauge functions near the flat field, on a cell -/

section Comparison

open selfAdjoint

variable [Fintype ι] [LinearOrder ι]

/-- **One step of the average of gauge functions at `1` is the block mean**:
`Q'(1) ω (z) = L^{-d} ∑_p ω(L z + p)`, for every choice of contours (the contours of `F n` end at
the site of offset `n` from the centre, `pathEnd_of_mem_contourFamily`). -/
theorem stepGaugeAverage_one_apply {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (L M : ℕ) [NeZero L] (ω : (ι → ZMod (L * M)) → selfAdjoint A)
    (z : ι → ZMod M) :
    stepGaugeAverage F L M 1 ω z =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ p : ι → Fin L, ω (torusBlockSite L M z p) := by
  ext
  simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, pathHolonomy_one,
    unitaryConj_apply, OneMemClass.coe_one, one_mul, star_one, mul_one, selfAdjoint.val_smul,
    AddSubmonoidClass.coe_finsetSum]
  have hin (n : ι → ℤ) : ∑ Γ ∈ F n, ((#(F n) : ℝ))⁻¹ •
      (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) : A) =
        ω (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1) := by
    have hc : (#(F n) : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 (hF n).1).ne'
    rw [Finset.sum_congr rfl fun Γ hΓ ↦ by
      rw [pathEnd_of_mem_contourFamily ((hF n).2 hΓ)], sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hc, one_smul]
  simp only [contourAverage, hin, ← Finset.smul_sum]
  rw [Abelian.sum_blockOffsets_torusBlockCenter_add z fun x ↦ (ω x : A)]

/-- **The block of level `i` is the union of its sub-blocks of level `i + 1`**: a sum over the
sites of the finest torus in the block `z` of level `i` is the sum over the positions `p` of the
sums over the blocks `L z + p` of level `i + 1`. -/
theorem sum_filter_towerIndex_eq_sum_torusBlockSite {E : Type*} [AddCommMonoid E] {L N K i : ℕ}
    [NeZero L] [NeZero N] (hi : i + 1 ≤ K) (z : ι → ZMod (towerSize L N i))
    (s : (ι → Fin L) → ι → ZMod (towerSize L N (i + 1)))
    (hs : ∀ p, s p = torusBlockSite L (towerSize L N i) z p)
    (f : (ι → ZMod (towerSize L N K)) → E) :
    ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z), f x =
      ∑ p : ι → Fin L, ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K (i + 1) x = s p), f x := by
  classical
  obtain rfl : s = torusBlockSite L (towerSize L N i) z := funext hs
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hidx := torusBlockIndex_towerIndex_succ (L := L) (N := N) hi x
  have hsite := torusBlockSite_torusBlockIndex_torusBlockPos (L := L) (N := towerSize L N i)
    (towerIndex L N K (i + 1) x)
  by_cases h : towerIndex L N K i x = z
  · simp only [h, ↓reduceIte]
    rw [hidx, h] at hsite
    symm
    rw [Finset.sum_eq_single (torusBlockPos L (towerSize L N i) (towerIndex L N K (i + 1) x))]
    · exact if_pos hsite.symm
    · intro p _ hp
      refine if_neg fun heq ↦ hp ?_
      exact ((congrArg (torusBlockPos L (towerSize L N i)) heq).trans
        (torusBlockPos_torusBlockSite z p)).symm
    · exact fun h' ↦ absurd (Finset.mem_univ _) h'
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    refine if_neg fun heq ↦ h ?_
    exact hidx.symm.trans ((congrArg (torusBlockIndex L (towerSize L N i)) heq).trans
      (torusBlockIndex_torusBlockSite z p))

/-- **The average of gauge functions of level `i` at `1` is the block mean**: for every choice of
contours, `Q'_i(1) ω (z) = L^{-d(K-i)} ∑_{x ↦ z} ω(x)`, the sum over the sites of the finest torus
in the block `z` of level `i`. -/
theorem towerGaugeAverage_one_apply {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (z : ι → ZMod (towerSize L N i)) :
    towerGaugeAverage F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ω z =
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z), ω x := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerGaugeAverage_self, Nat.sub_self, mul_zero, pow_zero, inv_one, one_smul]
    simp [towerIndex_self, Finset.filter_eq']
  | of_succ i hiK ih =>
    rw [towerGaugeAverage_apply_of_lt F 1 hiK, levelFieldN_one]
    refine (stepGaugeAverage_one_apply hF L (towerSize L N i) _ z).trans ?_
    refine (congrArg (((L : ℝ) ^ Fintype.card ι)⁻¹ • ·) (Finset.sum_congr rfl fun p _ ↦
      ih (torusBlockSite L (towerSize L N i) z p))).trans ?_
    simp only [← Finset.smul_sum, smul_smul]
    rw [← sum_filter_towerIndex_eq_sum_torusBlockSite (L := L) (N := N) hiK z
      (torusBlockSite L (towerSize L N i) z) fun _ ↦ rfl]
    congr 1
    have hK : K - i = K - (i + 1) + 1 := by omega
    rw [← mul_inv, ← pow_add, hK, mul_add, mul_one, add_comm]

/-- At a field equal to `1`, one step of the average of gauge functions is the plain average over
the contours of the values at their ends. -/
theorem coe_stepGaugeAverage_of_eq_one (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}
    (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (hV : ∀ l, V l = 1)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) (z : ι → ZMod M) :
    (stepGaugeAverage F L M V ω z : A) = contourAverage F L fun _ Γ ↦
      (ω (pathEnd (Pi.single · 1) (torusBlockCenter L M z) Γ) : A) := by
  obtain rfl : V = 1 := funext hV
  simp [stepGaugeAverage, unitaryConj_apply]

/-- **The average of gauge functions on a cell near the flat field** (rs21 (3.6), last line: the
kernel of `Q'` within `∑ 2 d L b` of the flat one): if the links of every level `i > t` with both
ends in the cell `c_t` of level `t` are within `b i` of `1`, then at every site `z` of a level
`i ≥ t` in the cell, `‖Q'_i(V) ω (z) - Q'_i(1) ω (z)‖ ≤ (∑_{i ≤ j < K} 2 d L b (j + 1)) A(z)`,
`A(z) = L^{-d(K-i)} ∑_{x ↦ z} ‖ω x‖` the flat mean of `‖ω‖` over the block of `z`. Each step moves
the transports of the contours (length `≤ d L`, inside the block) by `≤ d L b`, and conjugation
by `W` moves a value by `≤ 2 ‖W - 1‖` times its norm (`norm_unitaryConj_sub_le`). -/
theorem norm_towerGaugeAverage_sub_one_le_of_cell {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {L N K : ℕ} [NeZero L] [NeZero N]
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ}
    (ct : ι → ZMod (towerSize L N t)) {b : ℕ → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hV : ∀ i, t < i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i t l.site = ct → towerIndex L N i t (l.site + Pi.single l.dir 1) = ct →
      ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) {i : ℕ} (hti : t ≤ i) (hiK : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) (hz : towerIndex L N i t z = ct) :
    ‖(towerGaugeAverage F V i ω z : A) - towerGaugeAverage F 1 i ω z‖ ≤
      (∑ j ∈ Finset.Ico i K, 2 * ((Fintype.card ι * L : ℕ) : ℝ) * b (j + 1)) *
        (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z), ‖(ω x : A)‖) := by
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  have hc0 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  have h1' (n : ι → ℤ) : ∑ _Γ ∈ F n, ((#(F n) : ℝ))⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 (hF n).1).ne')
  have key : ∀ m i, i + m = K → t ≤ i → ∀ w : ι → ZMod (towerSize L N i),
      towerIndex L N i t w = ct →
      ‖(towerGaugeAverage F V i ω w : A) - towerGaugeAverage F 1 i ω w‖ ≤
        (∑ j ∈ Finset.Ico i K, 2 * dL * b (j + 1)) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = w), ‖(ω x : A)‖) := by
    intro m
    induction m with
    | zero =>
      intro i hi _ w _
      obtain rfl : K = i := by omega
      rw [towerGaugeAverage_self, towerGaugeAverage_self, sub_self, norm_zero]
      simp
    | succ m ih =>
      intro i hi hti w hw
      have hiK : i < K := by omega
      set y := torusBlockCenter L (towerSize L N i) w with hy
      set Ai : (ι → ZMod (towerSize L N (i + 1))) → ℝ := fun e ↦
        ((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K (i + 1) x = e), ‖(ω x : A)‖ with hAi
      set E := ∑ j ∈ Finset.Ico (i + 1) K, 2 * dL * b (j + 1) with hE
      have hE0 : 0 ≤ E := Finset.sum_nonneg fun j _ ↦ by have := hb0 (j + 1); positivity
      -- the sites of the block of `w`
      have hblock (n : ι → ℤ) (hn : n ∈ blockOffsets L) :
          towerIndex L N (i + 1) t (y + ∑ ν, n ν • Pi.single ν 1) = ct := by
        have hidx : torusBlockIndex L (towerSize L N i) (y + ∑ ν, n ν • Pi.single ν 1) = w := by
          rw [sum_zsmul_single_one]
          exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add w (mem_blockOffsets.1 hn)).1
        exact (towerIndex_succ_eq_towerIndex_torusBlockIndex hti _).trans
          ((congrArg (towerIndex L N i t) hidx).trans hw)
      -- one contour
      have hterm (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ F n) :
          ‖unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1)) y Γ)
              (towerGaugeAverage F V (i + 1) ω (pathEnd (Pi.single · 1) y Γ)) -
            (towerGaugeAverage F 1 (i + 1) ω (pathEnd (Pi.single · 1) y Γ) : A)‖ ≤
            (E + 2 * dL * b (i + 1)) * Ai (y + ∑ ν, n ν • Pi.single ν 1) := by
        have hend := pathEnd_of_mem_contourFamily
          (e := fun ν ↦ (Pi.single ν 1 : ι → ZMod (L * towerSize L N i))) ((hF n).2 hΓ) y
        set e := pathEnd (Pi.single · 1) y Γ
        set W := pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1)) y Γ
        have hW : ‖((W : unitary A) : A) - 1‖ ≤ dL * b (i + 1) := by
          refine (norm_pathHolonomy_sub_one_le (η := b (i + 1)) fun l hl ↦ ?_).trans ?_
          · obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
            obtain ⟨h1, h2⟩ :=
              torusBlockIndex_of_mem_pathLinks_axialWord ho w (mem_blockOffsets.1 hn) hl
            refine hV (i + 1) (by omega) hiK l ?_ ?_
            · exact (towerIndex_succ_eq_towerIndex_torusBlockIndex hti _).trans
                ((congrArg (towerIndex L N i t) h1).trans hw)
            · exact (towerIndex_succ_eq_towerIndex_torusBlockIndex hti _).trans
                ((congrArg (towerIndex L N i t) h2).trans hw)
          · refine mul_le_mul_of_nonneg_right ?_ (hb0 _)
            rw [hdL]
            exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
        have hg₁e : ‖(towerGaugeAverage F 1 (i + 1) ω e : A)‖ ≤ Ai e := by
          have h1 := towerGaugeAverage_one_apply hF (i := i + 1) (by omega) ω e
          refine (congrArg (fun v : selfAdjoint A ↦ ‖(v : A)‖) h1).trans_le ?_
          simp only [selfAdjoint.val_smul, AddSubmonoidClass.coe_finsetSum]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        have hih := ih (i + 1) (by omega) (by omega) e (hend ▸ hblock n hn)
        have e1 : unitaryConj W (towerGaugeAverage F V (i + 1) ω e) -
            (towerGaugeAverage F 1 (i + 1) ω e : A) =
            unitaryConj W ((towerGaugeAverage F V (i + 1) ω e : A) -
              towerGaugeAverage F 1 (i + 1) ω e) +
            (unitaryConj W (towerGaugeAverage F 1 (i + 1) ω e) -
              towerGaugeAverage F 1 (i + 1) ω e) := by
          rw [map_sub]
          abel
        refine (congrArg norm e1).trans_le ?_
        calc _ ≤ ‖(towerGaugeAverage F V (i + 1) ω e : A) - towerGaugeAverage F 1 (i + 1) ω e‖ +
              2 * ‖((W : unitary A) : A) - 1‖ * ‖(towerGaugeAverage F 1 (i + 1) ω e : A)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_unitaryConj_apply _ _).le
                (norm_unitaryConj_sub_le _ _))
          _ ≤ E * Ai e + 2 * (dL * b (i + 1)) * Ai e := by
              have := norm_nonneg (towerGaugeAverage F 1 (i + 1) ω e : A)
              have := hb0 (i + 1)
              gcongr
          _ = (E + 2 * dL * b (i + 1)) * Ai e := by ring
          _ = (E + 2 * dL * b (i + 1)) * Ai (y + ∑ ν, n ν • Pi.single ν 1) :=
              congrArg (fun e ↦ (E + 2 * dL * b (i + 1)) * Ai e) hend
      -- the step
      have h1 : (towerGaugeAverage F 1 i ω w : A) = contourAverage F L fun _ Γ ↦
          (towerGaugeAverage F 1 (i + 1) ω (pathEnd (Pi.single · 1) y Γ) : A) := by
        rw [towerGaugeAverage_apply_of_lt F 1 hiK]
        exact coe_stepGaugeAverage_of_eq_one F _
          (fun l ↦ congrFun (levelFieldN_one (A := A) (L := L) (N := N) (K := K) (i + 1)) l) _ _
      have hV0 : (towerGaugeAverage F V i ω w : A) = contourAverage F L fun _ Γ ↦
          unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1)) y Γ)
            (towerGaugeAverage F V (i + 1) ω (pathEnd (Pi.single · 1) y Γ)) := by
        rw [towerGaugeAverage_apply_of_lt F V hiK]
        rfl
      have hexp : (towerGaugeAverage F V i ω w : A) - towerGaugeAverage F 1 i ω w =
          contourAverage F L fun _ Γ ↦ unitaryConj (pathHolonomy (Pi.single · 1)
            (levelFieldN A L N K V (i + 1)) y Γ)
              (towerGaugeAverage F V (i + 1) ω (pathEnd (Pi.single · 1) y Γ)) -
            (towerGaugeAverage F 1 (i + 1) ω (pathEnd (Pi.single · 1) y Γ) : A) := by
        rw [h1, hV0, contourAverage_sub]
      refine (congrArg norm hexp).trans_le ?_
      rw [contourAverage]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((E + 2 * dL * b (i + 1)) * Ai (y + ∑ ν, n ν • Pi.single ν 1)) := by
            refine sum_le_sum fun n hn ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg hc0]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hc0
            refine (sum_le_sum fun Γ hΓ ↦ ?_).trans_eq (by rw [← sum_mul, h1' n, one_mul])
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hterm n hn Γ hΓ) (by positivity)
        _ = (E + 2 * dL * b (i + 1)) * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ n ∈ blockOffsets L, Ai (y + ∑ ν, n ν • Pi.single ν 1)) := by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun n _ ↦ by ring
        _ = _ := by
            congr 1
            · rw [Finset.sum_eq_sum_Ico_succ_bot hiK, hE]
              ring
            · simp only [hAi, ← mul_sum]
              have hsum := Abelian.sum_blockOffsets_torusBlockCenter_add (L := L)
                (N := towerSize L N i) w fun e : ι → ZMod (towerSize L N (i + 1)) ↦
                  ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K (i + 1) x = e), ‖(ω x : A)‖
              have hsub := sum_filter_towerIndex_eq_sum_torusBlockSite (L := L) (N := N) hiK w
                (torusBlockSite L (towerSize L N i) w) (fun _ ↦ rfl) fun x ↦ ‖(ω x : A)‖
              beta_reduce at hsub
              rw [hsub]
              refine (congrArg (fun S ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                (((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ * S)) hsum).trans ?_
              rw [← mul_assoc, ← mul_inv, ← pow_add]
              congr 3
              have : K - i = K - (i + 1) + 1 := by omega
              rw [this, mul_add, mul_one, add_comm]
  exact key (K - i) i (by omega) hti z hz

/-- **Gauge covariance of one step of the average of gauge functions**: for the gauge transform
`g · V` and the conjugated gauge function `Ad(g) ω`,
`Q'(g · V)(Ad(g) ω)(z) = Ad(g(y_z)) Q'(V) ω (z)`, `y_z` the centre of the block
(`pathHolonomy_gaugeTransform`). -/
theorem stepGaugeAverage_gaugeTransform (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}
    (g : (ι → ZMod (L * M)) → unitary A) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A) (z : ι → ZMod M) :
    stepGaugeAverage F L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)
        (fun x ↦ unitaryConjLinear (g x) (ω x)) z =
      unitaryConjLinear (g (torusBlockCenter L M z)) (stepGaugeAverage F L M V ω z) := by
  ext
  simp only [stepGaugeAverage, LinearMap.coe_mk, AddHom.coe_mk, coe_unitaryConjLinear_apply,
    pathHolonomy_gaugeTransform]
  rw [mul_contourAverage_mul]
  congr 1
  funext n Γ
  set y := torusBlockCenter L M z
  set e := pathEnd (Pi.single · (1 : ZMod (L * M))) y Γ
  set W := pathHolonomy (Pi.single · 1) V y Γ
  have hg : star ((g e : unitary A) : A) * (g e : A) = 1 := Unitary.star_mul_self_of_mem (g e).2
  rw [unitaryConj_apply, unitaryConj_apply]
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, star_mul, star_star,
    mul_assoc]
  rw [← mul_assoc (star ((g e : unitary A) : A)) (g e : A), hg, one_mul,
    ← mul_assoc (star ((g e : unitary A) : A)) (g e : A), hg, one_mul]

/-- **Gauge covariance of the average of gauge functions** of every level `i ≤ K`:
`Q'_i(u · U)(Ad(u) ω) = Ad(u_i) Q'_i(U) ω`, `u_i = levelGaugeN u i` the gauge of the level (`u` at
the chain of block centres), by the steps (`stepGaugeAverage_gaugeTransform`) and the gauge
covariance of the averaged fields (`levelFieldN_gaugeTransform`). -/
theorem towerGaugeAverage_gaugeTransform (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ}
    [NeZero L] [NeZero N] (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (z : ι → ZMod (towerSize L N i)) :
    towerGaugeAverage F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        i (fun x ↦ unitaryConjLinear (u x) (ω x)) z =
      unitaryConjLinear (levelGaugeN A L N K u i z) (towerGaugeAverage F U i ω z) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerGaugeAverage_self, towerGaugeAverage_self, levelGaugeN_self]
    rfl
  | of_succ i hiK ih =>
    rw [towerGaugeAverage_apply_of_lt F _ hiK, towerGaugeAverage_apply_of_lt F U hiK,
      levelFieldN_gaugeTransform u U (by omega), levelGaugeN_succ u hiK]
    have hfun : towerGaugeAverage F (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u U) (i + 1) (fun x ↦ unitaryConjLinear (u x) (ω x)) =
        fun x ↦ unitaryConjLinear (levelGaugeN A L N K u (i + 1) x)
          (towerGaugeAverage F U (i + 1) ω x) := funext ih
    rw [hfun]
    exact stepGaugeAverage_gaugeTransform F (levelGaugeN A L N K u (i + 1))
      (levelFieldN A L N K U (i + 1)) (towerGaugeAverage F U (i + 1) ω) z

end Comparison

end LatticeGauge
