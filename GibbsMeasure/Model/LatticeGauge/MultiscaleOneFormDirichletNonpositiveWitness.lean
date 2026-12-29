/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletNonpositive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletDecayWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOn

/-!
# A background at which the compression to a domain is not positive

The background `W` equal to `-1` on the links transverse to `μ₀` based on the hyperplane
`x μ₀ = x₀ μ₀ + 1` and to `1` elsewhere has values `±1`, every plaquette through the link
`(x₀, μ₀)` has holonomy `-1` (`plaquetteHolonomy_hyperplaneField_eq_neg_one`), and `W` is `1` on
every link with an end point in a domain `S` that misses the hyperplane
(`hyperplaneField_eq_one_of_mem`).

* `exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add`: at such a
  background, regular on `S`, `Δ_a↾S + Δ'↾S` (the compression `Ω₀ Δ_a Ω₀` of T. Bałaban, CMP 99
  (1985), 389, (3.26)–(3.27), p. 395) is not positive semidefinite, for every colour algebra, `U(1)`
  included; the operator of the action of the plaquettes of `S` (CMP 102 (1985), 277, (5)) has
  the mass `a` at the same entry (`le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_apply`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CStarAlgebra A] {n : ℕ}

/-- **Every plaquette through `(x₀, μ₀)` has holonomy `-1`** at the background equal to `-1` on
the links transverse to `μ₀` based on the hyperplane `x μ₀ = x₀ μ₀ + 1` and to `1` elsewhere: each
such plaquette has exactly one link on that hyperplane. -/
theorem plaquetteHolonomy_hyperplaneField_eq_neg_one (hn : (1 : ZMod n) ≠ 0)
    (x₀ : ι → ZMod n) (μ₀ : ι) (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod n) ι) ∈
      pathLinks (Pi.single · 1) p.site (squareWord p)) :
    plaquetteHolonomy (Pi.single · 1) (fun l : LatticeLink (ι → ZMod n) ι ↦
      if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) p = -1 := by
  obtain ⟨s, d₁, d₂, hd⟩ := p
  rw [pathLinks_squareWord] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, LatticeLink.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 : d₂ ≠ μ₀ := hd.ne'
    simp [plaquetteHolonomy, squareHolonomy, h2, h2.symm, hn]
  · obtain rfl : s = x₀ - Pi.single d₁ 1 := eq_sub_of_add_eq h.symm
    have h1 : d₁ ≠ μ₀ := hd.ne
    simp [plaquetteHolonomy, squareHolonomy, h1, h1.symm, hn]
  · obtain rfl : s = x₀ - Pi.single d₂ 1 := eq_sub_of_add_eq h.symm
    have h2 : d₂ ≠ μ₀ := hd.ne'
    simp [plaquetteHolonomy, squareHolonomy, h2, h2.symm, hn]
  · have h1 : d₁ ≠ μ₀ := hd.ne
    simp [plaquetteHolonomy, squareHolonomy, h1, h1.symm, hn]

/-- **The background is `1` on every link with an end point in a domain that misses the
hyperplane** `x μ₀ = x₀ μ₀ + 1`. -/
theorem hyperplaneField_eq_one_of_mem {S : Finset (ι → ZMod n)} (x₀ : ι → ZMod n) (μ₀ : ι)
    (hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1) (l : LatticeLink (ι → ZMod n) ι)
    (hl : l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) :
    (if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) = 1 := by
  refine ite_eq_right fun ⟨hdir, hsite⟩ ↦ ?_
  rcases hl with h | h
  · exact hS _ h hsite
  · exact hS _ h (by simp [Ne.symm hdir, hsite])

/-- **No plaquette whose links all meet `S` passes through `(x₀, μ₀)`** when `S` misses the
hyperplane `x μ₀ = x₀ μ₀ + 1`: each plaquette through the link has a link transverse to `μ₀` with
both end points on that hyperplane. -/
theorem not_mem_pathLinks_of_forall_mem {S : Finset (ι → ZMod n)} (x₀ : ι → ZMod n) (μ₀ : ι)
    (hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1) (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
      l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) :
    (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod n) ι) ∉ pathLinks (Pi.single · 1) p.site (squareWord p) := by
  intro hmem
  obtain ⟨s, d₁, d₂, hd⟩ := p
  rw [pathLinks_squareWord] at hmem hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, LatticeLink.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 : d₂ ≠ μ₀ := hd.ne'
    rcases hp ⟨x₀ + Pi.single μ₀ 1, d₂⟩ (by simp) with h' | h' <;>
      exact hS _ h' (by simp [h2.symm])
  · obtain rfl : s = x₀ - Pi.single d₁ 1 := eq_sub_of_add_eq h.symm
    have h1 : d₁ ≠ μ₀ := hd.ne
    rcases hp ⟨x₀ - Pi.single d₁ 1 + Pi.single μ₀ 1, d₁⟩ (by simp) with h' | h' <;>
      exact hS _ h' (by simp [h1.symm])
  · obtain rfl : s = x₀ - Pi.single d₂ 1 := eq_sub_of_add_eq h.symm
    have h2 : d₂ ≠ μ₀ := hd.ne'
    rcases hp ⟨x₀ - Pi.single d₂ 1 + Pi.single μ₀ 1, d₂⟩ (by simp) with h' | h' <;>
      exact hS _ h' (by simp [h2.symm])
  · have h1 : d₁ ≠ μ₀ := hd.ne
    rcases hp ⟨x₀ + Pi.single μ₀ 1, d₁⟩ (by simp) with h' | h' <;>
      exact hS _ h' (by simp [h1.symm])

omit [LinearOrder ι] in
/-- A site with a coordinate of value at least `L` is not in the block of side `L` of the
origin. -/
theorem blockCorner_ne_zero_of_le_val [NeZero n] {L : ℕ} (hL : 0 < L) {z : ι → ZMod n} {μ : ι}
    (h : L ≤ (z μ).val) : blockCorner L 1 z ≠ 0 := by
  intro h0
  have hv := congrArg (fun w : ι → ZMod n ↦ (w μ).val) h0
  simp only [val_blockCorner, pow_one, Pi.zero_apply, ZMod.val_zero] at hv
  have h1 : 1 ≤ (z μ).val / L := (Nat.one_le_div_iff hL).2 h
  rcases Nat.mul_eq_zero.1 hv with h2 | h2 <;> omega

/-- Outside the block of the origin, the layer of the geometry of the block of the origin is
`0`. -/
theorem layer_blockOfOrigin_eq_zero [Fintype ι] [NeZero n] {L : ℕ} {z : ι → ZMod n}
    (hz : blockCorner L 1 z ≠ 0) :
    layer 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) z = 0 := by
  refine Nat.findGreatest_eq_iff.2 ⟨Nat.zero_le _, fun h ↦ absurd rfl h, ?_⟩
  intro k hk hk'
  obtain rfl : k = 1 := by omega
  simp only [↓reduceIte, mem_filter, mem_univ, true_and]
  exact hz

/-- A site of layer `1` of the geometry of the block of the origin is in the block. -/
theorem blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one [Fintype ι] [NeZero n] {L : ℕ}
    {z : ι → ZMod n}
    (hz : layer 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) z = 1) :
    blockCorner L 1 z = 0 := by
  have h := (Nat.findGreatest_eq_iff.1 hz).2.1 one_ne_zero
  simpa using h

/-- **The box of side `4 L` around the block of the origin is at graph distance more than `1`
from it**: on a torus of side at least `5 L`, a site at distance at most `1` from the block of side
`L` of the origin has `(x μ + L) mod n < 4 L` at every `μ`. -/
theorem one_lt_dist_of_not_forall_val_add_lt [Finite ι] [NeZero n] {L : ℕ} (hL : 0 < L)
    (hn : 5 * L ≤ n) {x y : ι → ZMod n} (hx : ¬ ∀ μ, (x μ + (L : ZMod n)).val < 4 * L)
    (hy : blockCorner L 1 y = 0) :
    1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y := by
  have := Fintype.ofFinite ι
  have hyv := val_lt_of_blockCorner_one_eq_zero hL hy
  have hvL : ((L : ℕ) : ZMod n).val = L := ZMod.val_natCast_of_lt (show L < n by omega)
  have hv1 : (1 : ZMod n).val = 1 := by
    have h1 : ((1 : ℕ) : ZMod n) = 1 := Nat.cast_one
    rw [← h1, ZMod.val_natCast_of_lt (show 1 < n by omega)]
  have hconn := SimpleGraph.addCayley_connected
    (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)
  refine lt_of_not_ge fun h ↦ hx fun μ ↦ ?_
  have hyL : (y μ + (L : ZMod n)).val = (y μ).val + L := by
    rw [ZMod.val_add_of_lt, hvL]
    rw [hvL]
    linarith [hyv μ]
  have hxl := ZMod.val_lt (x μ + (L : ZMod n))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · rw [hconn.dist_eq_zero_iff.1 h0, hyL]
    linarith [hyv μ]
  · obtain ⟨-, g, ⟨ν, rfl⟩, hg⟩ :=
      (SimpleGraph.addCayley_adj' _ _ _).1 (SimpleGraph.dist_eq_one_iff_adj.1 h1)
    by_cases hμν : μ = ν
    · rw [← hμν] at hg
      rcases hg with hg | hg
      · have he : x μ + (L : ZMod n) + 1 = y μ + (L : ZMod n) := by
          rw [← hg]
          simp only [Pi.add_apply, Pi.single_eq_same]
          ring
        have hv := congrArg ZMod.val he
        rw [hyL, ZMod.val_add, hv1] at hv
        by_cases hlt : (x μ + (L : ZMod n)).val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv
          linarith [hyv μ]
        · have heq : (x μ + (L : ZMod n)).val + 1 = n := by omega
          rw [heq, Nat.mod_self] at hv
          omega
      · have he : x μ + (L : ZMod n) = y μ + (L : ZMod n) + 1 := by
          rw [hg]
          simp only [Pi.add_apply, Pi.single_eq_same]
          ring
        rw [he, ZMod.val_add, hyL, hv1,
          Nat.mod_eq_of_lt (show (y μ).val + L + 1 < n by linarith [hyv μ])]
        linarith [hyv μ]
    · have hxy : x μ = y μ := by
        rcases hg with hg | hg
        · rw [← hg]
          simp [hμν]
        · rw [hg]
          simp [hμν]
      rw [hxy, hyL]
      linarith [hyv μ]

/-- **A site two blocks away from the block of the origin is outside the two blocks of every bond
of positive level** of the geometry of the block of the origin: if the corner of the block of `x₀`
has the value `2 L` at `μ₀` and `3 L < n`, it is neither end block of a bond of level `j ≥ 1`. -/
theorem blockCorner_ne_of_isLevelBond_blockOfOrigin [Fintype ι] [NeZero n] {L : ℕ} (hL : 0 < L)
    (hLn : L ∣ n) (h3 : 3 * L < n) {S : Finset (ι → ZMod n)} {x₀ : ι → ZMod n} {μ₀ : ι}
    (hx : (blockCorner L 1 x₀ μ₀).val = 2 * L) (j : ℕ) (hj : 1 ≤ j) (y : ι → ZMod n) (μ : ι)
    (hb : IsLevelBond S L 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) j y μ) :
    blockCorner L j x₀ ≠ y ∧ blockCorner L j x₀ ≠ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
  have hle : ∀ z : ι → ZMod n, layer 1 (fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) z ≤ 1 :=
    fun z ↦ Nat.findGreatest_le 1
  have hj1 : j = 1 := le_antisymm (by rcases hb.2.2.2.1 with h | h <;> exact h ▸ hle _) hj
  subst hj1
  have hLv : ((L : ℕ) : ZMod n).val = L := ZMod.val_natCast_of_lt (by omega)
  have hsμ : ((L ^ 1) • (Pi.single μ 1 : ι → ZMod n)) μ₀ =
      if μ₀ = μ then (L : ZMod n) else 0 := by
    by_cases h : μ₀ = μ
    · subst h
      simp
    · simp [h]
  have hB0 : blockCorner L 1 x₀ ≠ 0 := fun h ↦ by
    have h' := congrArg (fun w : ι → ZMod n ↦ (w μ₀).val) h
    simp only [Pi.zero_apply, ZMod.val_zero] at h'
    omega
  have hBs : blockCorner L 1 x₀ ≠ (L ^ 1) • (Pi.single μ 1 : ι → ZMod n) := fun h ↦ by
    have h' := congrArg (fun w : ι → ZMod n ↦ (w μ₀).val) h
    simp only [hsμ] at h'
    split_ifs at h'
    · rw [hLv] at h'
      omega
    · rw [ZMod.val_zero] at h'
      omega
  rcases hb.2.2.2.1 with h | h
  · have hy : y = 0 := hb.1.symm.trans (blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one h)
    subst hy
    exact ⟨hB0, by rwa [zero_add]⟩
  · have hy : y + (L ^ 1) • (Pi.single μ 1 : ι → ZMod n) = 0 := by
      rw [← hb.1, ← blockCorner_add_pow_smul_single (j := 1) hL (by simpa using hLn) y μ]
      exact blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one h
    refine ⟨fun hBy ↦ ?_, fun hBy ↦ hB0 (hBy.trans hy)⟩
    have h2 : blockCorner L 1 x₀ + (L ^ 1) • (Pi.single μ 1 : ι → ZMod n) = 0 := by
      rw [hBy]
      exact hy
    have h' := congrArg (fun w : ι → ZMod n ↦ (w μ₀).val) h2
    simp only [Pi.add_apply, hsμ, Pi.zero_apply, ZMod.val_zero] at h'
    split_ifs at h'
    · rw [ZMod.val_add, hx, hLv, Nat.mod_eq_of_lt (show 2 * L + L < n by omega)] at h'
      omega
    · rw [add_zero, hx] at h'
      omega

section Counterexample

open scoped ComplexOrder

variable [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The operator of the action of `P` has the mass `a` on a link through no plaquette of `P`**:
with the Hessian `H_P` of the action of a set `P` of plaquettes none of which passes through
`(x₀, μ₀)`, at a background with values `±1`, the diagonal entry of `T_S + (H_P - ½ Cᴴ C)↾S` at
`((x₀, μ₀), c)` has real part at least `a`, if the link is a bond of level `0` of `S` outside the
two blocks of every bond of positive level. -/
theorem le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_apply {L N K k : ℕ} [NeZero L]
    [NeZero N] (hkK : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (S : Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (QbS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQbS : QbS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (a : ℝ) (x₀ : ι → ZMod (towerSize L N K)) (μ₀ : ι) (c : κ)
    (hn : (1 : ZMod (towerSize L N K)) ≠ 0) (hx₀ : x₀ ∈ S) (hW : ∀ l, W l = 1 ∨ W l = -1)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (hP : ∀ p ∈ P, (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∉
      pathLinks (Pi.single · 1) p.site (squareWord p))
    (hlev : IsLevelBond S L k Ω 0 x₀ μ₀)
    (hfar : ∀ j, 1 ≤ j → ∀ y μ, IsLevelBond S L k Ω j y μ →
      blockCorner L j x₀ ≠ y ∧
        blockCorner L j x₀ ≠ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K))) :
    a ≤ RCLike.re ((multiscaleOneFormOperator S L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
        QbS a + (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))).submatrix
              Subtype.val Subtype.val : Matrix (BondOn S κ) (BondOn S κ) ℂ)
          ⟨((x₀, μ₀), c), Or.inl hx₀⟩ ⟨((x₀, μ₀), c), Or.inl hx₀⟩) := by
  have hdiag : ∀ (M : Matrix (BondOn S κ) (BondOn S κ) ℂ) (i : BondOn S κ),
      RCLike.re (M i i) =
        RCLike.re (star (Pi.single i 1 : BondOn S κ → ℂ) ⬝ᵥ (M *ᵥ Pi.single i 1)) :=
    fun M i ↦ by
    have hs : star (Pi.single i 1 : BondOn S κ → ℂ) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [hs, single_one_dotProduct, mulVec_single_one, col_apply]
  have h1 := re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec S L k Ω
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
    QbS a (torusHessianMatrixOn b τᵣ P W) (Pi.single ⟨((x₀, μ₀), c), Or.inl hx₀⟩ 1)
  rw [extend_val_single_bondOn] at h1
  dsimp only at h1
  have hQ := sum_levelBondWeight_mul_norm_mulVec_single_eq b hkK S W hQbS a c hlev hfar
  have hcoord : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr ((Pi.single (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b c) :
        LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) ⟨r.1.1, r.1.2⟩) r.2 :
          ℝ) : ℂ)) = Pi.single ((x₀, μ₀), c) 1 := by
    funext r
    obtain ⟨⟨x, μ⟩, c'⟩ := r
    by_cases hl : (⟨x, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = ⟨x₀, μ₀⟩
    · obtain ⟨rfl, rfl⟩ : x = x₀ ∧ μ = μ₀ := by simpa using hl
      by_cases hc : c' = c
      · subst hc
        simp
      · simp [hc]
    · have hne : ((x, μ), c') ≠ ((x₀, μ₀), c) := fun h ↦ hl (by
        simp only [Prod.mk.injEq] at h
        rw [h.1.1, h.1.2])
      simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hne]
  have hH := star_dotProduct_torusHessianMatrixOn_mulVec b τᵣ P W
    (Pi.single (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b c))
  have h0 : backgroundHessian (Pi.single · 1) W τᵣ P
      (Pi.single (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b c)) = 0 := by
    rw [backgroundHessian_eq_sum_curlIncrements _ W τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) P]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [trace_expProdDeriv₂_curlIncrements_single_mul τᵣ hW hn _ (b c) p
      (fun h ↦ absurd h (hP p hp)), ite_eq_right (hP p hp)]
  rw [hcoord, h0, Complex.ofReal_zero] at hH
  have hH' : RCLike.re (star (Pi.single ((x₀, μ₀), c) 1 : _ → ℂ) ⬝ᵥ
      (torusHessianMatrixOn b τᵣ P W *ᵥ Pi.single ((x₀, μ₀), c) 1)) = 0 := by
    rw [hH, map_zero]
  have hR : 0 ≤ ∑ x, ‖(multiscaleLandauProjection S L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
        (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
          Pi.single ((x₀, μ₀), c) 1)) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_of_le_of_eq ?_ ((hdiag _ _).trans h1).symm
  linarith [hR, hQ, hH']

/-- **The compression to a domain is not positive under regularity on the domain alone; the
operator of the action of the domain is**: on the torus of side `L N`, `N ≥ 5`, with the geometry
of depth `1` of the block of the origin and the domain `S = {x | ∀ μ, (x μ + L) mod L N < 4 L}`,
which contains `Ω 1` and is at distance more than `1` from it, there is a background `W` with
values `±1`, equal to `1` on every link with an end point in `S`, such that for
`a < 2 (d - 1) - 1` the operator `Δ_a↾S + Δ'↾S` at the print's averages (the multiplier `φ = 0`)
has a diagonal entry of negative real part, at a normal boundary link, hence is not positive
semidefinite, while at the same entry the operator `(H_P + D R Dᴴ + Qᴴ W Q)↾S` of the action of
any set `P` of plaquettes whose links all meet `S` has real part at least `a`. -/
theorem exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add
    [Nonempty κ] {L N : ℕ} [NeZero L] [NeZero N] (hN : 5 ≤ N) (μ₀ : ι) {a : ℝ}
    (ha : a < 2 * (Fintype.card ι - 1 : ℕ) - 1) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
      if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
    let S : Finset (ι → ZMod (towerSize L N 1)) :=
      univ.filter fun x ↦ ∀ μ, (x μ + (L : ZMod (towerSize L N 1))).val < 4 * L
    IsMultiscaleGeometry L 1 Ω ∧ Ω 1 ⊆ S ∧
    (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x y) ∧
    ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S → W l = 1) ∧
      ∀ QbS : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
        QbS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      let T : Matrix (BondOn S κ) (BondOn S κ) ℂ := multiscaleOneFormOperator S L 1 Ω
          (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z 𝒜))
          QbS a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      ¬ T.PosSemidef ∧ ∃ i : BondOn S κ, RCLike.re (T i i) < 0 ∧
        ∀ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι),
          (∀ p ∈ P, ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) →
          a ≤ RCLike.re ((multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω W c z 𝒜)) QbS a +
            (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))).submatrix
                  Subtype.val Subtype.val : Matrix (BondOn S κ) (BondOn S κ) ℂ) i i) := by
  intro Ω S
  obtain ⟨c⟩ := ‹Nonempty κ›
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hn5 : 5 * L ≤ towerSize L N 1 := by
    change 5 * L ≤ L * N
    nlinarith
  have h1c : ((1 : ℕ) : ZMod (towerSize L N 1)) = 1 := Nat.cast_one
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [← h1c, ZMod.val_natCast_of_lt (show 1 < towerSize L N 1 by omega)]
  have hn : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hvL : ((L : ℕ) : ZMod (towerSize L N 1)).val = L :=
    ZMod.val_natCast_of_lt (show L < towerSize L N 1 by omega)
  have hLn : L ∣ towerSize L N 1 := dvd_mul_right L N
  have hc3 : ((3 * L - 1 : ℕ) : ZMod (towerSize L N 1)) = 3 * (L : ZMod _) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 3 * L by omega)]
    push_cast
    ring
  obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ι → ZMod (towerSize L N 1),
      x₀ = Pi.single μ₀ ((3 * L - 1 : ℕ) : ZMod (towerSize L N 1)) := ⟨_, rfl⟩
  have hx₀μ : (x₀ μ₀).val = 3 * L - 1 := by
    rw [hx₀def, Pi.single_eq_same,
      ZMod.val_natCast_of_lt (show 3 * L - 1 < towerSize L N 1 by omega)]
  have h4 : x₀ μ₀ + 1 + (L : ZMod (towerSize L N 1)) = ((4 * L : ℕ) : ZMod _) := by
    rw [hx₀def, Pi.single_eq_same, hc3]
    push_cast
    ring
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, h4, ZMod.val_natCast_of_lt (show 4 * L < towerSize L N 1 by omega)] at h'
    omega
  have hx₀ : x₀ ∈ S := by
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    by_cases hμ : μ = μ₀
    · rw [hμ]
      have h' : x₀ μ₀ + (L : ZMod (towerSize L N 1)) = ((4 * L - 1 : ℕ) : ZMod _) := by
        rw [hx₀def, Pi.single_eq_same, hc3, Nat.cast_sub (show 1 ≤ 4 * L by omega)]
        push_cast
        ring
      rw [h', ZMod.val_natCast_of_lt (show 4 * L - 1 < towerSize L N 1 by omega)]
      omega
    · rw [hx₀def, Pi.single_eq_of_ne hμ, zero_add, hvL]
      omega
  have hx₁ : x₀ + Pi.single μ₀ 1 ∉ S := fun h ↦ hS _ h (by simp)
  have hl0 : layer 1 Ω x₀ = 0 :=
    layer_blockOfOrigin_eq_zero (blockCorner_ne_zero_of_le_val hL (μ := μ₀) (by omega))
  have hl1 : layer 1 Ω (x₀ + Pi.single μ₀ 1) = 0 := by
    refine layer_blockOfOrigin_eq_zero (blockCorner_ne_zero_of_le_val hL (μ := μ₀) ?_)
    rw [Pi.add_apply, Pi.single_eq_same, ZMod.val_add, hx₀μ, hv1,
      Nat.mod_eq_of_lt (show 3 * L - 1 + 1 < towerSize L N 1 by omega)]
    omega
  have hlev := isLevelBond_zero_of_layer_eq_zero (L := L)
    (⟨((x₀, μ₀), c), Or.inl hx₀⟩ : BondOn S κ) hl0 hl1
  have hx2 : (blockCorner L 1 x₀ μ₀).val = 2 * L := by
    rw [val_blockCorner, hx₀μ, pow_one,
      Nat.div_eq_of_lt_le (k := 2) (n := L) (m := 3 * L - 1) (by omega) (by omega)]
  have hfar := blockCorner_ne_of_isLevelBond_blockOfOrigin (S := S) hL hLn
    (show 3 * L < towerSize L N 1 by omega) hx2
  refine ⟨isMultiscaleGeometry_blockOfOrigin hL hLn, fun y hy ↦ ?_, fun x hx y hy ↦
    one_lt_dist_of_not_forall_val_add_lt hL hn5 (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩))
      (by simpa [Ω] using hy),
    fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
      if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1,
    fun l hl ↦ hyperplaneField_eq_one_of_mem x₀ μ₀ hS l hl, fun QbS hQbS ↦ ?_⟩
  · have hyv := val_lt_of_blockCorner_one_eq_zero hL (by simpa [Ω] using hy)
    refine mem_filter.2 ⟨mem_univ _, fun μ ↦ ?_⟩
    have hv : (y μ + (L : ZMod (towerSize L N 1))).val = (y μ).val + L := by
      rw [ZMod.val_add_of_lt, hvL]
      rw [hvL]
      linarith [hyv μ]
    rw [hv]
    linarith [hyv μ]
  · intro T
    have hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
        (if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) = 1 ∨
          (if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) = -1 :=
      fun l ↦ by
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hbound := re_multiscaleOneFormOperator_add_hessianCurlDefect_apply_le b τ htr hb
      le_rfl Ω S (fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) QbS hQbS a x₀ μ₀ c
      hn hx₀ hx₁ hW (plaquetteHolonomy_hyperplaneField_eq_neg_one hn x₀ μ₀) hlev hfar
    have hneg : RCLike.re (T ⟨((x₀, μ₀), c), Or.inl hx₀⟩ ⟨((x₀, μ₀), c), Or.inl hx₀⟩) < 0 :=
      lt_of_le_of_lt hbound (by linarith)
    refine ⟨fun hPSD ↦ ?_, ⟨((x₀, μ₀), c), Or.inl hx₀⟩, hneg, fun P hP ↦
      le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_apply b τ htr hb le_rfl Ω S
        (fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
          if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) QbS hQbS a x₀ μ₀ c
        hn hx₀ hW P (fun p hp ↦ not_mem_pathLinks_of_forall_mem x₀ μ₀ hS p (hP p hp)) hlev hfar⟩
    have h0 := hPSD.diag_nonneg (i := (⟨((x₀, μ₀), c), Or.inl hx₀⟩ : BondOn S κ))
    have h0' := (Complex.le_def.1 h0).1
    rw [RCLike.re_to_complex] at hneg
    simp only [Complex.zero_re] at h0'
    linarith

end Counterexample

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
/-- **The counterexample at `U(1)`**: the hypotheses of
`exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add` hold at `U(1)`
as `M₁(ℂ)` with its trace and Hermitian basis, in dimension `3`, `L = 1`, `N = 5`, `a = 1`.
Exercises: (i) PREMISE SATISFIABILITY of the colour data and of `a < 2 (d - 1) - 1`. -/
example : True :=
  (fun _ ↦ trivial)
    (exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add
      (ι := Fin 3) (A := Matrix (Fin 1) (Fin 1) ℂ) (κ := Fin 1 × Fin 1) hermitianBasis
      (tracePositiveLinearMap (Fin 1) ℂ ℂ) tracePositiveLinearMap_mul_comm (fun c c' ↦ by
        rw [reCLM_comp_tracePositiveLinearMap_eq_reTrace, reTrace_apply]
        exact re_trace_hermitianBasis_mul c c')
      (L := 1) (N := 5) le_rfl 0 (a := 1) (by norm_num))

/-- info:
'LatticeGauge.Multiscale.plaquetteHolonomy_hyperplaneField_eq_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.plaquetteHolonomy_hyperplaneField_eq_neg_one

/-- info:
'LatticeGauge.Multiscale.hyperplaneField_eq_one_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hyperplaneField_eq_one_of_mem

/-- info:
'LatticeGauge.Multiscale.not_mem_pathLinks_of_forall_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.not_mem_pathLinks_of_forall_mem

/-- info:
'LatticeGauge.Multiscale.blockCorner_ne_zero_of_le_val' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_ne_zero_of_le_val

/-- info:
'LatticeGauge.Multiscale.layer_blockOfOrigin_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.layer_blockOfOrigin_eq_zero

/-- info:
'LatticeGauge.Multiscale.blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_eq_zero_of_layer_blockOfOrigin_eq_one

/-- info:
'LatticeGauge.Multiscale.one_lt_dist_of_not_forall_val_add_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.one_lt_dist_of_not_forall_val_add_lt

/-- info:
'LatticeGauge.Multiscale.blockCorner_ne_of_isLevelBond_blockOfOrigin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_ne_of_isLevelBond_blockOfOrigin

/-- info:
'LatticeGauge.Multiscale.le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_re_multiscaleOneFormOperator_add_torusHessianMatrixOn_apply

/-- info:
'LatticeGauge.Multiscale.exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add

end LatticeGauge.Multiscale
