/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroVolume

/-!
# The local determinant of a covering polymer at the levels `k ≥ 1` does not depend on the volume

The determinant entry of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison at `k ≥ 1`
(l.13225–13233: the trace is cycled into `Tr[(𝓑 γ₅ 𝓑) Q_k S_{k,y}(X,B) Q_k^♯]`, the second factor
has both unit indices in `X`, the first stays in their `L`-blocks, all trace indices have common
lifts, and the finite rows and the local polymer lemma identify every factor; l.13242–13243: the
determinant integrals agree). For a covering polymer `X ⊆ ℤ^(n+1)` of cubes of side `sc`, of spread
at most `K_i - 2` on two tori of sides `N_i = sc K_i`, with aligned unit blocks of side `ℓ₁` and
`L`-blocks of side `L ℓ₁ ∣ sc`, FBM1's local determinant terms with the untransported coarse mean
`Π = blockMean βL 1` (the form of the step's `Ẽ_k` one level up,
`localDeterminantC_succ_torusLift_eq`) agree whenever the two connections agree on the links based
in the cube neighbourhood of `X`. The traces are compared through
`localDeterminant_eq_of_submatrix` (`Renormalization/CoverDeterminant`) on the unit spinors of the
first torus over the covering sites; there are no period signs (the tori are periodic; the
boundary character is the seam connection, removed in `Renormalization/ChamberDeterminantVolume`).

* `ZMod.intCast_mul_add_eq_of_val_div_eq`: the arithmetic of a site in an aligned block.
* `IsTorusBlocks.apply_torusCast_eq_iff`: the reductions of two integer sites at distance below
  `N - a` lie in one aligned block of side `a` iff their block indices agree;
  `IsTorusBlocks.apply_coverSpinor_eq_iff`: so the block relation of the covering spinors is the
  same on two tori.
* `mem_range_coverSpinor_of_isTorusBlocks_eq`: the aligned block (side `a ∣ sc`) of a covering site
  consists of covering sites.
* `mem_range_coverSpinor_of_blockedPropagatorC_apply_ne_zero`: the polymer propagator of the
  reduction of `X` is supported on the covering spinors.
* `expPhaseC_nestedPhaseMap_torusCast_eq_pow`, `expPhaseC_nestedPhaseMap_coverSpinor_eq`,
  `expPhaseC_nestedPhaseMap_pow_chartSite_eq_of_cover`: FBM1's phases at depth `d` (blocks of side
  `L^d ∣ sc`) agree at the covering spinors and along the cube charts.
* `blockMeanUnits_apply_chartIndex_eq_of_chart_of_dvd`: block means of side `b ∣ a` agree along two
  charts of side `a`.
* `localDeterminant_eq_of_submatrix_eq`: `localDeterminant_eq_of_submatrix` with trivial
  conjugations.
* **`localDeterminantC_blockMean_one_eq_of_cover`**: the comparison of the local determinant terms.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell
open scoped Kronecker

namespace ZMod

/-- **A site in the aligned block of a site of a cube**: for `a ∣ N` and `a ∣ sc`, if `x ∈ ℤ/N`
lies in the block of side `a` of the reduction of `sc c + r`, it is the reduction of
`sc c + a ⌊r / a⌋ + (x mod a)`. -/
theorem intCast_mul_add_eq_of_val_div_eq {N a sc : ℕ} [NeZero N] (haN : a ∣ N) (has : a ∣ sc)
    (c : ℤ) (r : ℕ) (x : ZMod N)
    (h : x.val / a = ((((sc : ℤ) * c + r : ℤ)) : ZMod N).val / a) :
    ((((sc : ℤ) * c + ((a * (r / a) + x.val % a : ℕ) : ℤ) : ℤ)) : ZMod N) = x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast x.val]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hv : ((x.val : ℕ) : ℤ) / a = ((sc : ℤ) * c + r) % N / a := by
    rw [← ZMod.val_intCast, ← Int.natCast_ediv, ← Int.natCast_ediv, h]
  have e1 := Int.mul_ediv_add_emod ((x.val : ℕ) : ℤ) a
  have e2 := Int.mul_ediv_add_emod (((sc : ℤ) * c + r) % N) a
  have e4 : ((sc : ℤ) * c + r) % N % a = (r : ℤ) % a := by
    rw [Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 haN)]
    obtain ⟨m, rfl⟩ := has
    push_cast
    rw [show (a : ℤ) * m * c + r = r + a * (m * c) by ring, Int.add_mul_emod_self_left]
  have e6 := Int.mul_ediv_add_emod ((sc : ℤ) * c + r) N
  have e7 := Int.mul_ediv_add_emod (r : ℤ) a
  refine ⟨-(((sc : ℤ) * c + r) / N), ?_⟩
  push_cast
  linear_combination -e1 + (a : ℤ) * hv + e2 - e4 - e7 + e6

end ZMod

namespace AffineSignedPerm

section CoverBlocks

variable {n : ℕ} {s : Type*} {X : Finset (Fin (n + 1) → ℤ)}

/-- **Aligned blocks of reduced integer sites**: on `(ℤ/N)^(n+1)` with aligned blocks of side `a`,
the reductions of two integer sites `z`, `z'` with `|z_ν - z'_ν| + a ≤ N` lie in one block iff
`⌊z_ν / a⌋ = ⌊z'_ν / a⌋` for every `ν` (`ZMod.val_intCast_div_eq_iff`). -/
theorem IsTorusBlocks.apply_torusCast_eq_iff {N a : ℕ} [NeZero N] {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks a β) (ha : 0 < a)
    {z z' : Fin (n + 1) → ℤ} (h : ∀ ν, |z ν - z' ν| + a ≤ N) :
    β (ZMod.torusCast N z) = β (ZMod.torusCast N z') ↔ ∀ ν, z ν / a = z' ν / a := by
  rw [hβ.2]
  refine forall_congr' fun ν ↦ ?_
  rw [ZMod.torusCast_apply, ZMod.torusCast_apply]
  exact ZMod.val_intCast_div_eq_iff ha hβ.1 (h ν)

/-- The covering sites of a polymer of spread at most `K - 2` are at distance at most
`sc K - sc` in every direction. -/
theorem abs_coverSpinorSite_sub_add_le {K a sc : ℕ} (has : a ≤ sc)
    (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K) (u u' : CoverSpinor X sc s)
    (ν : Fin (n + 1)) :
    |coverSpinorSite sc u ν - coverSpinorSite sc u' ν| + a ≤ ((sc * K : ℕ) : ℤ) := by
  obtain ⟨⟨c, hc⟩, r, _⟩ := u
  obtain ⟨⟨c', hc'⟩, r', _⟩ := u'
  simp only [coverSpinorSite]
  have h1 := hX c hc c' hc' ν
  have hr : ((r ν : ℕ) : ℤ) < sc := by exact_mod_cast (r ν).2
  have hr' : ((r' ν : ℕ) : ℤ) < sc := by exact_mod_cast (r' ν).2
  have h0 : (0 : ℤ) ≤ ((r ν : ℕ) : ℤ) := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ ((r' ν : ℕ) : ℤ) := Nat.cast_nonneg _
  have hsc : (0 : ℤ) ≤ sc := Nat.cast_nonneg _
  have has' : (a : ℤ) ≤ sc := by exact_mod_cast has
  have hc1 : c ν - c' ν ≤ K - 2 := by linarith [le_abs_self (c ν - c' ν)]
  have hc2 : -((K : ℤ) - 2) ≤ c ν - c' ν := by linarith [neg_abs_le (c ν - c' ν)]
  have hm1 : (sc : ℤ) * (c ν - c' ν) ≤ sc * (K - 2) := mul_le_mul_of_nonneg_left hc1 hsc
  have hm2 : (sc : ℤ) * -((K : ℤ) - 2) ≤ sc * (c ν - c' ν) := mul_le_mul_of_nonneg_left hc2 hsc
  have habs : |(sc : ℤ) * c ν + ((r ν : ℕ) : ℤ) - ((sc : ℤ) * c' ν + ((r' ν : ℕ) : ℤ))| ≤
      sc * K - sc := by
    rw [abs_le]
    constructor <;> linarith
  push_cast
  linarith

/-- **The block relation of the covering spinors does not depend on the torus**: for aligned
blocks of side `a ≤ sc` on two tori of sides `sc K_i` and a covering polymer of spread at most
`K_i - 2`, two covering spinors lie in one block on the first torus iff they do on the second. -/
theorem IsTorusBlocks.apply_coverSpinor_eq_iff {K₁ K₂ a sc : ℕ} [NeZero (sc * K₁)]
    [NeZero (sc * K₂)] {B₁ B₂ : Type*} {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks a β₁)
    (hβ₂ : IsTorusBlocks a β₂) (ha : 0 < a) (has : a ≤ sc)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (u u' : CoverSpinor X sc s) :
    β₁ (coverSpinor sc K₁ u).1.1 = β₁ (coverSpinor sc K₁ u').1.1 ↔
      β₂ (coverSpinor sc K₂ u).1.1 = β₂ (coverSpinor sc K₂ u').1.1 := by
  change β₁ (ZMod.torusCast (sc * K₁) (coverSpinorSite sc u)) =
      β₁ (ZMod.torusCast (sc * K₁) (coverSpinorSite sc u')) ↔
    β₂ (ZMod.torusCast (sc * K₂) (coverSpinorSite sc u)) =
      β₂ (ZMod.torusCast (sc * K₂) (coverSpinorSite sc u'))
  rw [hβ₁.apply_torusCast_eq_iff ha (abs_coverSpinorSite_sub_add_le has hX₁ u u'),
    hβ₂.apply_torusCast_eq_iff ha (abs_coverSpinorSite_sub_add_le has hX₂ u u')]

/-- **The aligned block of a covering site consists of covering sites**: for aligned blocks of
side `a ∣ sc`, every chamber spinor whose site lies in the block of the site of a covering spinor
`u` is the projection of a covering spinor (over the cube of `u`). -/
theorem mem_range_coverSpinor_of_isTorusBlocks_eq {K a sc : ℕ} [NeZero (sc * K)] {B : Type*}
    {β : (Fin (n + 1) → ZMod (sc * K)) → B} (hβ : IsTorusBlocks a β) (ha : 0 < a)
    (has : a ∣ sc) (u : CoverSpinor X sc s)
    {v : ((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s}
    (h : β v.1.1 = β (coverSpinor sc K u).1.1) :
    v ∈ Set.range (coverSpinor (X := X) (s := s) sc K) := by
  obtain ⟨⟨c, hc⟩, r, _⟩ := u
  obtain ⟨⟨x, g'⟩, σ'⟩ := v
  have hb : ∀ ν, a * ((r ν : ℕ) / a) + (x ν).val % a < sc := fun ν ↦ by
    have h1 : (x ν).val % a < a := Nat.mod_lt _ ha
    have h2 : (r ν : ℕ) / a < sc / a := Nat.div_lt_div_of_lt_of_dvd has (r ν).2
    have h3 : a * (sc / a) = sc := Nat.mul_div_cancel' has
    have h4 : a * ((r ν : ℕ) / a + 1) ≤ a * (sc / a) := Nat.mul_le_mul_left _ h2
    rw [mul_add, mul_one] at h4
    omega
  refine ⟨(⟨c, hc⟩, fun ν ↦ ⟨_, hb ν⟩, g', σ'), ?_⟩
  have hx : ZMod.torusCast (sc * K) (fun ν ↦ (sc : ℤ) * c ν +
      ((a * ((r ν : ℕ) / a) + (x ν).val % a : ℕ) : ℤ)) = x := funext fun ν ↦ by
    rw [ZMod.torusCast_apply]
    refine ZMod.intCast_mul_add_eq_of_val_div_eq hβ.1 has (c ν) (r ν) (x ν) ?_
    have := (hβ.2 _ _).1 h ν
    simpa only [coverSpinor, coverSpinorSite, ZMod.torusCast_apply] using this
  change ((ZMod.torusCast (sc * K) (fun ν ↦ (sc : ℤ) * c ν +
      ((a * ((r ν : ℕ) / a) + (x ν).val % a : ℕ) : ℤ)), g'), σ') = ((x, g'), σ')
  rw [hx]

end CoverBlocks

section CoverPropagator

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {X : Finset (Fin (n + 1) → ℤ)}

/-- **The polymer propagator of a reduced covering polymer lives on the covering spinors** (FBM1
Proposition 4.1, support): every nonzero entry of `S_y(pr X)` (`blockedPropagatorC`, walk supports
`cubeNeighbours`) has both indices over covering spinors of `X`
(`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`,
`mem_range_coverSpinor_of_cosCubePartition_ne_zero`). -/
theorem mem_range_coverSpinor_of_blockedPropagatorC_apply_ne_zero
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K : ℕ} [NeZero L]
    [NeZero ℓ₁] [NeZero sc] [NeZero K] (hX : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K)
    (M : ℝ) (Γ : Matrix s s ℂ) (a b bL : ℝ) {B₁ : Type*} [Fintype B₁]
    (z : CubicalCell (Fin (n + 1) → ZMod (sc * K)) (Fin (n + 1)) 1 → ℂ)
    (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' : Matrix (((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (P : Matrix (B₁ × s) (B₁ × s) ℂ) (y : ℝ)
    {v v' : ((Fin (n + 1) → ZMod (sc * K)) × SignedPerm (Fin (n + 1))) × s}
    (h : blockedPropagatorC γ w ρ (ZMod.torusCast (sc * K)) L ℓ₁ M sc Γ a b bL z Q Q' P
      cubeNeighbours (X.image (ZMod.torusCast K)) y v v' ≠ 0) :
    v ∈ Set.range (coverSpinor (X := X) (s := s) sc K) ∧
      v' ∈ Set.range (coverSpinor (X := X) (s := s) sc K) := by
  obtain ⟨⟨k, hk, hv⟩, ⟨k', hk', hv'⟩⟩ :=
    exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (G := fun k ↦ Matrix.chartInverse (cornerChart (s := s) (N := sc * K) (L * ℓ₁)
        (3 * (sc / (L * ℓ₁)) / 2) sc k) (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc k z Γ
            (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K)) M z (1 ⊗ₖ Γ) (Q' * Q)
            (Q' * P * Q) (blockPenaltyCoeffs a b bL y)) k))
      (A := blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K)) M z (1 ⊗ₖ Γ) (Q' * Q)
        (Q' * P * Q) (blockPenaltyCoeffs a b bL y)) cubeNeighbours (X.image (ZMod.torusCast K)) h
  have hs : 0 < sc := NeZero.pos sc
  exact ⟨mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX hk hv,
    mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX hk' hv'⟩

end CoverPropagator

section Phases

variable {n : ℕ} {s : Type*} {X : Finset (Fin (n + 1) → ℤ)}

/-- **The phases of a reduced site at depth `d`**: on two tori of sides divisible by `a^d`, `a`
odd, FBM1's phases `e^{i q τ_d C}` (`nestedPhaseMap` at depth `d` and the canonical lift) of the
reductions of one integer site `z₀` agree when the two connections agree on the links based in the
block of side `a^d` of `z₀` (`nestedContourSumₗ_torusLift_torusCast`,
`complexExtend_nestedContourSumₗ_eq_of_eq_on_block`). -/
theorem expPhaseC_nestedPhaseMap_torusCast_eq_pow {a d N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hodd : Odd a) (ha₁ : a ^ d ∣ N₁) (ha₂ : a ^ d ∣ N₂) (q : ℝ)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ} (z₀ : Fin (n + 1) → ℤ)
    (hC : ∀ z : Fin (n + 1) → ℤ, blockIndex (a ^ d) z = blockIndex (a ^ d) z₀ → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast N₁ z, μ)) = C₂ (linkEquiv (ZMod.torusCast N₂ z, μ)))
    (σ : SignedPerm (Fin (n + 1))) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) a d ZMod.torusLift) C₁
        (ZMod.torusCast N₁ z₀, σ) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) a d ZMod.torusLift) C₂
        (ZMod.torusCast N₂ z₀, σ) := by
  refine Units.ext ?_
  rw [coe_expPhaseC, coe_expPhaseC, nestedPhaseMap_apply, nestedPhaseMap_apply]
  try dsimp only
  rw [nestedContourSumₗ_torusLift_torusCast (N := N₁) hodd.pos d ha₁,
    nestedContourSumₗ_torusLift_torusCast (N := N₂) hodd.pos d ha₂,
    complexExtend_nestedContourSumₗ_eq_of_eq_on_block (ZMod.torusCast N₁) (ZMod.torusCast N₂) hodd
      d z₀ (latticeLinkField C₁) (latticeLinkField C₂) fun z μ hz ↦ hC z hz μ]

/-- **The phases at the covering spinors**: for odd `L` and `L^d ∣ sc`, FBM1's phases at depth `d`
of the two tori agree at the projections of every covering spinor of `X` when the connections
agree on the links based in the cube neighbourhood of `X`: the block of side `L^d` of a covering
site lies in its cube (`ediv_eq_of_blockIndex_eq`). -/
theorem expPhaseC_nestedPhaseMap_coverSpinor_eq {L d sc K₁ K₂ : ℕ} [NeZero sc] [NeZero K₁]
    [NeZero K₂] (hL : Odd L) (hd : L ^ d ∣ sc) (q : ℝ)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (sc * K₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (sc * K₂) z, μ)))
    (u : CoverSpinor X sc s) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₁)) L d ZMod.torusLift) C₁
        (coverSpinor sc K₁ u).1 =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₂)) L d ZMod.torusLift) C₂
        (coverSpinor sc K₂ u).1 := by
  obtain ⟨⟨c, hc⟩, r, g, _⟩ := u
  have hs : (0 : ℤ) < sc := by exact_mod_cast NeZero.pos sc
  have hz : ∀ ν, ((sc : ℤ) * c ν + ((r ν : ℕ) : ℤ)) / sc = c ν := fun ν ↦ by
    rw [show (sc : ℤ) * c ν + ((r ν : ℕ) : ℤ) = ((r ν : ℕ) : ℤ) + sc * c ν by ring,
      Int.add_mul_ediv_left _ _ hs.ne',
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (r ν).2), zero_add]
  exact expPhaseC_nestedPhaseMap_torusCast_eq_pow hL (hd.mul_right K₁) (hd.mul_right K₂) q
    (fun ν ↦ (sc : ℤ) * c ν + ((r ν : ℕ) : ℤ))
    (fun z hz' μ ↦ hC z ⟨c, hc, fun ν ↦ by
      rw [ediv_eq_of_blockIndex_eq hd hz' ν, hz ν, sub_self, abs_zero]
      exact zero_le_one⟩ μ) g

/-- **The phases along the chart of a cube of `X` at depth `d`**: under the hypotheses of
`apply_linkEquiv_chartSite_eq_of_cover` (charts of side `a ∣ sc`), for odd `L` and `L^d ∣ sc`,
FBM1's phases at depth `d` agree at the chart sites of the window of the chart of any cube of `X`:
the covering site and its block of side `L^d` lie in a cube within one of `c`. -/
theorem expPhaseC_nestedPhaseMap_pow_chartSite_eq_of_cover {J sc K₁ K₂ a L d : ℕ} [NeZero K₁]
    [NeZero K₂] (hs : 0 < sc) (hL : Odd L) (hd : L ^ d ∣ sc) (ha : a ∣ sc)
    (hJ₁ : a * J ≤ sc + a * (sc / 2 / a)) (hJ₂ : a * (sc / 2 / a) + a * (J + 1) ≤ 2 * sc) (q : ℝ)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast (sc * K₁) z, μ)) =
        C₂ (linkEquiv (ZMod.torusCast (sc * K₂) z, μ)))
    {c : Fin (n + 1) → ℤ} (hc : c ∈ X) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) (σ : SignedPerm (Fin (n + 1))) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₁)) L d ZMod.torusLift) C₁
        (chartSite (ZMod.torusCast (sc * K₁)) a J sc (ZMod.torusCast K₁ c) y, σ) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₂)) L d ZMod.torusLift) C₂
        (chartSite (ZMod.torusCast (sc * K₂)) a J sc (ZMod.torusCast K₂ c) y, σ) := by
  have : NeZero sc := ⟨hs.ne'⟩
  rw [chartSite_eq_torusCast_of_cast, chartSite_eq_torusCast_of_cast,
    chartOffset_eq_of_dvd ha (ZMod.torusCast K₂ c) (ZMod.torusCast K₁ c) y]
  exact expPhaseC_nestedPhaseMap_torusCast_eq_pow hL (hd.mul_right K₁) (hd.mul_right K₂) q _
    (fun z hz μ ↦ hC z ⟨c, hc, fun ν ↦ by
      rw [ediv_eq_of_blockIndex_eq hd hz ν]
      exact abs_chartSite_ediv_sub_le_one hs ha hJ₁ hJ₂ c hy ν⟩ μ) σ

end Phases

section ChartBlocks

variable {n N₁ N₂ K₁ K₂ a J sc : ℕ} [NeZero N₁] [NeZero N₂] [NeZero a]
  {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂} {s : Type*} [DecidableEq s]

/-- **Block means of side `b ∣ a` agree along two charts of side `a`** at phases agreeing along the
charts (the case `b = a` is `blockMeanUnits_apply_chartIndex_eq_of_chart`; `chart_block_iff`,
`IsTorusBlocks.card_filter`). -/
theorem blockMeanUnits_apply_chartIndex_eq_of_chart_of_dvd {B₁ B₂ : Type*}
    [DecidableEq B₁] [DecidableEq B₂] {b : ℕ}
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks b β₁) (hβ₂ : IsTorusBlocks b β₂) (hb : 0 < b) (hba : b ∣ a)
    (hE₁ : 2 * (a * (J + 1)) ≤ N₁) (hE₂ : 2 * (a * (J + 1)) ≤ N₂)
    {φ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hφ : ∀ z ∈ chartWindow N₁ a J, ∀ σ,
      φ₁ (chartSite (ZMod.torusCast N₁) a J sc k₁ z, σ) =
        φ₂ (chartSite (ZMod.torusCast N₂) a J sc k₂ z, σ))
    {x y : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ a J) (hy : y.1.1 ∈ chartWindow N₁ a J) :
    blockMeanUnits (fun v ↦ β₁ v.1) φ₁
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
      blockMeanUnits (fun v ↦ β₂ v.1) φ₂
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y) := by
  have hW := mem_chartWindow_iff_of_le (n := n) (a := a) (J := J) hE₁ hE₂
  have hb' := (chart_block_iff (sc := sc) (k := k₁) hβ₁ hb hba hE₁ hx hy).symm.trans
    (chart_block_iff (sc := sc) (k := k₂) hβ₂ hb hba hE₂ ((hW _).1 hx) ((hW _).1 hy))
  simp only [blockMeanUnits_apply, chartIndex]
  simp only [hb']
  rw [hφ _ hx, hφ _ hy,
    card_filter_fst_eq_mul (fun z ↦ β₁ z = _),
    card_filter_fst_eq_mul (fun z ↦ β₂ z = _),
    hβ₁.card_filter hb (ZMod.torusCast_single N₁),
    hβ₂.card_filter hb (ZMod.torusCast_single N₂)]

end ChartBlocks

section Trace

/-- **`localDeterminant_eq_of_submatrix` with trivial conjugations**: if both unit-lattice kernels
`Q G_y Q♯` are supported on the lifts `e(T)`, `e'(T)` and the restrictions of `Q G_y Q♯` and of
`𝓑_y S 𝓑_y` along `e'` are those along `e`, the local determinants are equal. -/
theorem localDeterminant_eq_of_submatrix_eq {ι ι' V V' T : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype V] [Fintype V']
    {e : T → ι} {e' : T → ι'} (he : Injective e) (he' : Injective e') {S P : Matrix ι ι ℂ}
    {S' P' : Matrix ι' ι' ℂ} {b c ab2 : ℝ} {Q : Matrix ι V ℂ} {Q' : Matrix V ι ℂ}
    {G : ℝ → Matrix V V ℂ} {R : Matrix ι' V' ℂ} {R' : Matrix V' ι' ℂ} {G' : ℝ → Matrix V' V' ℂ}
    (hsupp : ∀ y > 0, ∀ a a', (Q * G y * Q') a a' ≠ 0 → a ∈ Set.range e ∧ a' ∈ Set.range e)
    (hsupp' : ∀ y > 0, ∀ a a', (R * G' y * R') a a' ≠ 0 →
      a ∈ Set.range e' ∧ a' ∈ Set.range e')
    (hK : ∀ y > 0, (R * G' y * R').submatrix e' e' = (Q * G y * Q').submatrix e e)
    (hO : ∀ y > 0, (coarsePenaltyInverse S' P' b c y * S' *
        coarsePenaltyInverse S' P' b c y).submatrix e' e' =
      (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y).submatrix e e) :
    localDeterminant S P b c ab2 Q Q' G = localDeterminant S' P' b c ab2 R R' G' := by
  classical
  have : Finite T := Finite.of_injective e he
  have := Fintype.ofFinite T
  exact localDeterminant_eq_of_submatrix he he' (fun y ↦ (Q * G y * Q').submatrix e e)
    (fun y ↦ (coarsePenaltyInverse S P b c y * S * coarsePenaltyInverse S P b c y).submatrix e e)
    1 1 hsupp hsupp' (fun y _ ↦ by simp) (fun y hy ↦ by simpa using hK y hy) (fun y _ ↦ by simp)
    (fun y hy ↦ by simpa using hO y hy)

end Trace

section Determinant

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's local determinant term of a covering polymer does not depend on the volume, at the
levels `k ≥ 1`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13225–13233 and
l.13242–13243): on two tori of sides `N_i = sc K_i` with aligned unit blocks `β_i` of side `ℓ₁`
(onto), aligned `L`-blocks `βL_i ∘ β_i` of side `L ℓ₁ ∣ sc` with `L^(n+1)` unit sites each, odd
`L`, `sc / (L ℓ₁)` odd, `4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ N_i` and `L^d ∣ sc`, for a covering polymer
`X` of spread at most `K_i - 2` and two complex connections `C_i` agreeing on the links based in the
cube neighbourhood of `X` (the sites `z` with `|⌊z_μ / sc⌋ - c_μ| ≤ 1` for some `c ∈ X`), the terms
`Ẽ(pr_i X, C_i)` (`localDeterminantC` at depth `d`, the canonical lift, the spin matrix `1 ⊗ Γ'` and
the untransported coarse mean `blockMean βL_i 1`) agree. The trace index is the set of unit spinors
of the first torus over covering sites, sent to the second torus through any covering preimage
(`IsTorusBlocks.apply_coverSpinor_eq_iff`); the kernels `Q G_y Q♯` live there
(`mem_range_coverSpinor_of_blockedPropagatorC_apply_ne_zero`), their restrictions factor through
the covering spinors (`submatrix_mul_mul_of_support`, `mem_range_coverSpinor_of_isTorusBlocks_eq`)
where `Q`, `Q♯` agree (`expPhaseC_nestedPhaseMap_coverSpinor_eq`) and so do the polymer
propagators (`submatrix_blockedPropagatorC_eq_of_cover`: the link fields, `Q♯ Q` and `Q♯ Π Q`
agree along the cube charts); the trace index is closed under the `L`-blocks, so the restrictions
of `𝓑_y S 𝓑_y` are computed from those of `1 ⊗ Γ'` and `Π`, which agree
(`submatrix_coarsePenaltyInverse_mul_mul`); then `localDeterminant_eq_of_submatrix_eq`. -/
theorem localDeterminantC_blockMean_one_eq_of_cover {L ℓ₁ sc N₁ N₂ K₁ K₂ d : ℕ} [NeZero L]
    [NeZero ℓ₁] [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁)
    (hNK₂ : sc * K₂ = N₂) (hL : Odd L) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    (hd : L ^ d ∣ sc) {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂]
    [Fintype B₂] [DecidableEq Bc₁] [DecidableEq Bc₂]
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {βL₁ : B₁ → Bc₁} {βL₂ : B₂ → Bc₂}
    (hβL₁ : IsTorusBlocks (L * ℓ₁) (βL₁ ∘ β₁)) (hβL₂ : IsTorusBlocks (L * ℓ₁) (βL₂ ∘ β₂))
    (hc₁ : ∀ e, #{b | βL₁ b = e} = L ^ (n + 1)) (hc₂ : ∀ e, #{b | βL₂ b = e} = L ^ (n + 1))
    (M : ℝ) (Γ Γ' : Matrix s s ℂ) (b bL q : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {C₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {C₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    (hC : ∀ z : Fin (n + 1) → ℤ, (∃ c ∈ X, ∀ μ, |z μ / (sc : ℤ) - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (ZMod.torusCast N₁ z, μ)) = C₂ (linkEquiv (ZMod.torusCast N₂ z, μ))) :
    localDeterminantC γ w ρ (ZMod.torusCast N₁) β₁ L ℓ₁ M sc Γ b bL q d ZMod.torusLift
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ') (blockMean (s := s) βL₁ 1) cubeNeighbours
        (X.image (ZMod.torusCast K₁)) C₁ =
      localDeterminantC γ w ρ (ZMod.torusCast N₂) β₂ L ℓ₁ M sc Γ b bL q d ZMod.torusLift
        ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ') (blockMean (s := s) βL₂ 1) cubeNeighbours
        (X.image (ZMod.torusCast K₂)) C₂ := by
  subst hNK₁ hNK₂
  have hsurjL₁ : Surjective βL₁ := fun e ↦ by
    have h : 0 < #{b | βL₁ b = e} := by rw [hc₁ e]; exact pow_pos (NeZero.pos L) _
    obtain ⟨b, hb⟩ := Finset.card_pos.1 h
    exact ⟨b, (Finset.mem_filter.1 hb).2⟩
  have hsurjL₂ : Surjective βL₂ := fun e ↦ by
    have h : 0 < #{b | βL₂ b = e} := by rw [hc₂ e]; exact pow_pos (NeZero.pos L) _
    obtain ⟨b, hb⟩ := Finset.card_pos.1 h
    exact ⟨b, (Finset.mem_filter.1 hb).2⟩
  have : Finite Bc₁ := Finite.of_surjective βL₁ hsurjL₁
  have : Finite Bc₂ := Finite.of_surjective βL₂ hsurjL₂
  classical
  have hs : 0 < sc := by omega
  have : NeZero sc := ⟨hs.ne'⟩
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hLℓ : 0 < L * ℓ₁ := Nat.mul_pos (NeZero.pos L) hℓ
  have hLℓsc : L * ℓ₁ ≤ sc := Nat.le_of_dvd hs hdvd
  have hℓsc : ℓ₁ ≤ sc := (Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L)).trans hLℓsc
  have hℓdvd : ℓ₁ ∣ sc := (dvd_mul_left ℓ₁ L).trans hdvd
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have htr := IsTorusBlocks.apply_coverSpinor_eq_iff (s := s) hβ₁ hβ₂ hℓ hℓsc hX₁ hX₂
  have htrL := IsTorusBlocks.apply_coverSpinor_eq_iff (s := s) hβL₁ hβL₂ hLℓ hLℓsc hX₁ hX₂
  unfold localDeterminantC
  set φ₁ := expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₁)) L d ZMod.torusLift) C₁
  set φ₂ := expPhaseC q (nestedPhaseMap (ZMod.torusCast (sc * K₂)) L d ZMod.torusLift) C₂
  have hφf : ∀ u : CoverSpinor X sc s,
      φ₂ (coverSpinor sc K₂ u).1 = φ₁ (coverSpinor sc K₁ u).1 :=
    fun u ↦ (expPhaseC_nestedPhaseMap_coverSpinor_eq hL hd q hC u).symm
  have hφc : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ X.image (ZMod.torusCast K₁)},
      ∀ z ∈ chartWindow (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2), ∀ σ,
        φ₁ (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k.1 z,
          σ) =
          φ₂ (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc
            (coverCornerEquiv hX₁ hX₂ k).1 z, σ) := fun k z hz σ ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := expPhaseC_nestedPhaseMap_pow_chartSite_eq_of_cover (K₁ := K₁) (K₂ := K₂) hs hL hd
      hdvd hJ.1 hJ.2 q hC hm (fun ν ↦ ((Finset.mem_filter.1 hz).2 ν).1) σ
    rw [hkk] at h
    exact h
  -- the trace index: the unit spinors of the first torus over the covering sites
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : {a : B₁ × s // ∃ u : CoverSpinor X sc s,
      β₁ (coverSpinor sc K₁ u).1.1 = a.1} → B₂ × s,
      ∀ t, e₂ t = (β₂ (coverSpinor sc K₂ t.2.choose).1.1, t.1.2) := ⟨_, fun _ ↦ rfl⟩
  have he₂₁ : ∀ t u, β₁ (coverSpinor sc K₁ u).1.1 = t.1.1 →
      (e₂ t).1 = β₂ (coverSpinor sc K₂ u).1.1 := fun t u hu ↦ by
    rw [he₂]
    exact (htr _ _).1 (t.2.choose_spec.trans hu.symm)
  have he₂₂ : ∀ t, (e₂ t).2 = t.1.2 := fun t ↦ by simp only [he₂]
  have he₂inj : Injective e₂ := fun t t' h ↦ by
    have h1 : (e₂ t).1 = (e₂ t').1 := congrArg Prod.fst h
    have h2 : (e₂ t).2 = (e₂ t').2 := congrArg Prod.snd h
    rw [he₂₁ t _ t.2.choose_spec, he₂₁ t' _ t'.2.choose_spec, ← htr, t.2.choose_spec,
      t'.2.choose_spec] at h1
    rw [he₂₂, he₂₂] at h2
    exact Subtype.ext (Prod.ext h1 h2)
  have hcov : ∀ t u, β₂ (coverSpinor sc K₂ u).1.1 = (e₂ t).1 ↔
      β₁ (coverSpinor sc K₁ u).1.1 = t.1.1 := fun t u ↦ by
    rw [he₂₁ t _ t.2.choose_spec]
    exact (htr u t.2.choose).symm.trans (by rw [t.2.choose_spec])
  -- the rows and columns of the block maps at the trace index and at the covering spinors
  have hQrow₁ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ)
      (t : {a : B₁ × s // ∃ u : CoverSpinor X sc s, β₁ (coverSpinor sc K₁ u).1.1 = a.1}) v,
      blockAverageUnits (s := s) (fun v ↦ β₁ v.1) φ t.1 v ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₁) := fun φ t v h ↦ by
    simp only [blockAverageUnits_apply] at h
    have hb : β₁ v.1.1 = t.1.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₁ hℓ hℓdvd t.2.choose
      (hb.trans t.2.choose_spec.symm)
  have hQ'col₁ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ) v
      (t : {a : B₁ × s // ∃ u : CoverSpinor X sc s, β₁ (coverSpinor sc K₁ u).1.1 = a.1}),
      blockLiftUnits (s := s) (fun v ↦ β₁ v.1) φ v t.1 ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₁) := fun φ v t h ↦ by
    simp only [blockLiftUnits_apply] at h
    have hb : β₁ v.1.1 = t.1.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₁ hℓ hℓdvd t.2.choose
      (hb.trans t.2.choose_spec.symm)
  have hQrow₂ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ) t v,
      blockAverageUnits (s := s) (fun v ↦ β₂ v.1) φ (e₂ t) v ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₂) := fun φ t v h ↦ by
    simp only [blockAverageUnits_apply] at h
    have hb : β₂ v.1.1 = (e₂ t).1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₂ hℓ hℓdvd t.2.choose
      (hb.trans (he₂₁ t _ t.2.choose_spec))
  have hQ'col₂ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ) v t,
      blockLiftUnits (s := s) (fun v ↦ β₂ v.1) φ v (e₂ t) ≠ 0 →
        v ∈ Set.range (coverSpinor (X := X) (s := s) sc K₂) := fun φ v t h ↦ by
    simp only [blockLiftUnits_apply] at h
    have hb : β₂ v.1.1 = (e₂ t).1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact mem_range_coverSpinor_of_isTorusBlocks_eq hβ₂ hℓ hℓdvd t.2.choose
      (hb.trans (he₂₁ t _ t.2.choose_spec))
  have hQf₁ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ) a
      (u : CoverSpinor X sc s), blockAverageUnits (s := s) (fun v ↦ β₁ v.1) φ a
        (coverSpinor sc K₁ u) ≠ 0 → ∃ u' : CoverSpinor X sc s,
          β₁ (coverSpinor sc K₁ u').1.1 = a.1 := fun φ a u h ↦ by
    simp only [blockAverageUnits_apply] at h
    have hb : β₁ (coverSpinor sc K₁ u).1.1 = a.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact ⟨u, hb⟩
  have hQ'f₁ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ)
      (u : CoverSpinor X sc s) a, blockLiftUnits (s := s) (fun v ↦ β₁ v.1) φ
        (coverSpinor sc K₁ u) a ≠ 0 → ∃ u' : CoverSpinor X sc s,
          β₁ (coverSpinor sc K₁ u').1.1 = a.1 := fun φ u a h ↦ by
    simp only [blockLiftUnits_apply] at h
    have hb : β₁ (coverSpinor sc K₁ u).1.1 = a.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    exact ⟨u, hb⟩
  have hQf₂ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ) a
      (u : CoverSpinor X sc s), blockAverageUnits (s := s) (fun v ↦ β₂ v.1) φ a
        (coverSpinor sc K₂ u) ≠ 0 → a ∈ Set.range e₂ := fun φ a u h ↦ by
    simp only [blockAverageUnits_apply] at h
    have hb : β₂ (coverSpinor sc K₂ u).1.1 = a.1 ∧ (coverSpinor sc K₂ u).2 = a.2 := by
      by_contra hb
      exact h (ite_eq_right hb)
    exact ⟨⟨(β₁ (coverSpinor sc K₁ u).1.1, a.2), u, rfl⟩, Prod.ext
      ((he₂₁ ⟨(β₁ (coverSpinor sc K₁ u).1.1, a.2), u, rfl⟩ u rfl).trans hb.1) (he₂₂ _)⟩
  have hQ'f₂ : ∀ (φ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ)
      (u : CoverSpinor X sc s) a, blockLiftUnits (s := s) (fun v ↦ β₂ v.1) φ
        (coverSpinor sc K₂ u) a ≠ 0 → a ∈ Set.range e₂ := fun φ u a h ↦ by
    simp only [blockLiftUnits_apply] at h
    have hb : β₂ (coverSpinor sc K₂ u).1.1 = a.1 ∧ (coverSpinor sc K₂ u).2 = a.2 := by
      by_contra hb
      exact h (ite_eq_right hb)
    exact ⟨⟨(β₁ (coverSpinor sc K₁ u).1.1, a.2), u, rfl⟩, Prod.ext
      ((he₂₁ ⟨(β₁ (coverSpinor sc K₁ u).1.1, a.2), u, rfl⟩ u rfl).trans hb.1) (he₂₂ _)⟩
  -- the rows of the spin matrix and of the coarse mean stay in the trace index
  have hSrow₁ : ∀ (t : {a : B₁ × s // ∃ u : CoverSpinor X sc s,
      β₁ (coverSpinor sc K₁ u).1.1 = a.1}) (j : B₁ × s),
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ') t.1 j ≠ 0 → ∃ u : CoverSpinor X sc s,
        β₁ (coverSpinor sc K₁ u).1.1 = j.1 := fun t j h ↦ by
    have hj : t.1.1 = j.1 := by
      by_contra hj
      exact h (by rw [kroneckerMap_apply, one_apply_ne hj, zero_mul])
    obtain ⟨u, hu⟩ := t.2
    exact ⟨u, hu.trans hj⟩
  have hSrow₂ : ∀ t (j : B₂ × s), ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ') (e₂ t) j ≠ 0 →
      j ∈ Set.range e₂ := fun t j h ↦ by
    have hj : (e₂ t).1 = j.1 := by
      by_contra hj
      exact h (by rw [kroneckerMap_apply, one_apply_ne hj, zero_mul])
    exact ⟨⟨(t.1.1, j.2), t.2⟩, Prod.ext ((he₂₁ ⟨(t.1.1, j.2), t.2⟩ _ t.2.choose_spec).trans
      ((he₂₁ t _ t.2.choose_spec).symm.trans hj)) (he₂₂ _)⟩
  have hProw₁ : ∀ (t : {a : B₁ × s // ∃ u : CoverSpinor X sc s,
      β₁ (coverSpinor sc K₁ u).1.1 = a.1}) (j : B₁ × s),
      blockMean (s := s) βL₁ 1 t.1 j ≠ 0 → ∃ u : CoverSpinor X sc s,
        β₁ (coverSpinor sc K₁ u).1.1 = j.1 := fun t j h ↦ by
    rw [blockMean_one_apply] at h
    have hb : βL₁ t.1.1 = βL₁ j.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    obtain ⟨x, hx⟩ := hs₁ j.1
    obtain ⟨u, hu⟩ := mem_range_coverSpinor_of_isTorusBlocks_eq (v := ((x, 1), j.2)) hβL₁ hLℓ
      hdvd t.2.choose (by
        change βL₁ (β₁ x) = βL₁ (β₁ (coverSpinor sc K₁ t.2.choose).1.1)
        rw [hx, t.2.choose_spec]
        exact hb.symm)
    refine ⟨u, ?_⟩
    rw [hu]
    exact hx
  have hProw₂ : ∀ t (j : B₂ × s), blockMean (s := s) βL₂ 1 (e₂ t) j ≠ 0 →
      j ∈ Set.range e₂ := fun t j h ↦ by
    rw [blockMean_one_apply] at h
    have hb : βL₂ (e₂ t).1 = βL₂ j.1 := by
      by_contra hb
      exact h (ite_eq_right fun h' ↦ hb h'.1)
    obtain ⟨x, hx⟩ := hs₂ j.1
    obtain ⟨u, hu⟩ := mem_range_coverSpinor_of_isTorusBlocks_eq (v := ((x, 1), j.2)) hβL₂ hLℓ
      hdvd t.2.choose (by
        change βL₂ (β₂ x) = βL₂ (β₂ (coverSpinor sc K₂ t.2.choose).1.1)
        rw [hx, ← he₂₁ t _ t.2.choose_spec]
        exact hb.symm)
    refine ⟨⟨(β₁ (coverSpinor sc K₁ u).1.1, j.2), u, rfl⟩, Prod.ext ?_ (he₂₂ _)⟩
    rw [he₂₁ ⟨(β₁ (coverSpinor sc K₁ u).1.1, j.2), u, rfl⟩ u rfl, hu]
    exact hx
  -- the restrictions agree
  have hQsub : (blockAverageUnits (s := s) (fun v ↦ β₂ v.1) φ₂).submatrix e₂
      (coverSpinor (X := X) (s := s) sc K₂) =
      (blockAverageUnits (s := s) (fun v ↦ β₁ v.1) φ₁).submatrix Subtype.val
        (coverSpinor (X := X) (s := s) sc K₁) := by
    ext t u
    simp only [submatrix_apply, blockAverageUnits_apply]
    by_cases hc : β₁ (coverSpinor sc K₁ u).1.1 = t.1.1 ∧ (coverSpinor sc K₁ u).2 = t.1.2
    · have hc₂ : β₂ (coverSpinor sc K₂ u).1.1 = (e₂ t).1 ∧
          (coverSpinor sc K₂ u).2 = (e₂ t).2 := ⟨(hcov t u).2 hc.1, hc.2.trans (he₂₂ t).symm⟩
      rw [ite_eq_left hc, ite_eq_left hc₂, hφf]
      simp only [hβ₂.card_filter_fst_eq hℓ hs₂, hβ₁.card_filter_fst_eq hℓ hs₁]
    · have hc₂ : ¬(β₂ (coverSpinor sc K₂ u).1.1 = (e₂ t).1 ∧
          (coverSpinor sc K₂ u).2 = (e₂ t).2) := fun h' ↦
        hc ⟨(hcov t u).1 h'.1, h'.2.trans (he₂₂ t)⟩
      rw [ite_eq_right hc, ite_eq_right hc₂]
  have hQ'sub : (blockLiftUnits (s := s) (fun v ↦ β₂ v.1) φ₂).submatrix
      (coverSpinor (X := X) (s := s) sc K₂) e₂ =
      (blockLiftUnits (s := s) (fun v ↦ β₁ v.1) φ₁).submatrix
        (coverSpinor (X := X) (s := s) sc K₁) Subtype.val := by
    ext u t
    simp only [submatrix_apply, blockLiftUnits_apply]
    by_cases hc : β₁ (coverSpinor sc K₁ u).1.1 = t.1.1 ∧ (coverSpinor sc K₁ u).2 = t.1.2
    · have hc₂ : β₂ (coverSpinor sc K₂ u).1.1 = (e₂ t).1 ∧
          (coverSpinor sc K₂ u).2 = (e₂ t).2 := ⟨(hcov t u).2 hc.1, hc.2.trans (he₂₂ t).symm⟩
      rw [ite_eq_left hc, ite_eq_left hc₂, hφf]
    · have hc₂ : ¬(β₂ (coverSpinor sc K₂ u).1.1 = (e₂ t).1 ∧
          (coverSpinor sc K₂ u).2 = (e₂ t).2) := fun h' ↦
        hc ⟨(hcov t u).1 h'.1, h'.2.trans (he₂₂ t)⟩
      rw [ite_eq_right hc, ite_eq_right hc₂]
  have hSsub : ((1 : Matrix B₂ B₂ ℂ) ⊗ₖ Γ').submatrix e₂ e₂ =
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ').submatrix Subtype.val Subtype.val := by
    ext t t'
    have hcond : (e₂ t).1 = (e₂ t').1 ↔ t.1.1 = t'.1.1 := by
      rw [he₂₁ t _ t.2.choose_spec, he₂₁ t' _ t'.2.choose_spec, ← htr, t.2.choose_spec,
        t'.2.choose_spec]
    simp only [submatrix_apply, kroneckerMap_apply, he₂₂, Matrix.one_apply]
    by_cases hc : t.1.1 = t'.1.1
    · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.1 hc)]
  have hPsub : (blockMean (s := s) βL₂ 1).submatrix e₂ e₂ =
      (blockMean (s := s) βL₁ 1).submatrix Subtype.val Subtype.val := by
    ext t t'
    have hcond : βL₂ (e₂ t).1 = βL₂ (e₂ t').1 ↔ βL₁ t.1.1 = βL₁ t'.1.1 := by
      rw [he₂₁ t _ t.2.choose_spec, he₂₁ t' _ t'.2.choose_spec]
      refine (htrL _ _).symm.trans ?_
      change βL₁ (β₁ (coverSpinor sc K₁ t.2.choose).1.1) =
          βL₁ (β₁ (coverSpinor sc K₁ t'.2.choose).1.1) ↔ _
      rw [t.2.choose_spec, t'.2.choose_spec]
    simp only [submatrix_apply, blockMean_one_apply, he₂₂, hc₁, hc₂]
    by_cases hc : βL₁ t.1.1 = βL₁ t'.1.1 ∧ t.1.2 = t'.1.2
    · rw [ite_eq_left hc, ite_eq_left (And.intro (hcond.2 hc.1) hc.2)]
    · have hc₂ : ¬(βL₂ (e₂ t).1 = βL₂ (e₂ t').1 ∧ t.1.2 = t'.1.2) := fun h' ↦
        hc ⟨hcond.1 h'.1, h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc₂]
  have hGsub : ∀ y, (blockedPropagatorC γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ M sc Γ
        (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q C₁) (blockAverageUnits (s := s) (fun v ↦ β₁ v.1) φ₁)
        (blockLiftUnits (s := s) (fun v ↦ β₁ v.1) φ₁) (blockMean (s := s) βL₁ 1) cubeNeighbours
        (X.image (ZMod.torusCast K₁)) y).submatrix (coverSpinor (X := X) (s := s) sc K₁)
        (coverSpinor (X := X) (s := s) sc K₁) =
      (blockedPropagatorC γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ M sc Γ
        (ℓ₁ : ℝ)⁻¹ b bL (expLinkC q C₂) (blockAverageUnits (s := s) (fun v ↦ β₂ v.1) φ₂)
        (blockLiftUnits (s := s) (fun v ↦ β₂ v.1) φ₂) (blockMean (s := s) βL₂ 1) cubeNeighbours
        (X.image (ZMod.torusCast K₂)) y).submatrix (coverSpinor (X := X) (s := s) sc K₂)
        (coverSpinor (X := X) (s := s) sc K₂) := by
    intro y
    refine submatrix_blockedPropagatorC_eq_of_cover γ w ρ rfl hsc hdvd hodd hN3₁ hN3₂ hX₁ hX₂ M Γ
      _ b bL ?_ ?_ ?_ ?_ ?_ y
    · intro e x x' hne
      rw [blockMean_one] at hne
      exact torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero (ZMod.torusCast_single _)
        (fun x ↦ hβL₁.exists_photonCube hLℓ (ZMod.torusCast_single _) x)
        (fun _ _ h ↦ hβL₁.nest hβ₁ h) Γ βL₁
        (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _
          (hβ₁.card_filter_fst_eq hℓ hs₁) _ ψ) φ₁ e x x' hne
    · intro e x x' hne
      rw [blockMean_one] at hne
      exact torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero (ZMod.torusCast_single _)
        (fun x ↦ hβL₂.exists_photonCube hLℓ (ZMod.torusCast_single _) x)
        (fun _ _ h ↦ hβL₂.nest hβ₂ h) Γ βL₂
        (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _
          (hβ₂.card_filter_fst_eq hℓ hs₂) _ ψ) φ₂ e x x' hne
    · intro k y hy μ
      obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
      have h := apply_linkEquiv_chartSite_eq_of_cover (C₁ := expLinkC q C₁) (C₂ := expLinkC q C₂)
        hs hdvd hJ.1 hJ.2 (fun z' hz' μ' ↦ by simp only [expLinkC, hC z' hz' μ']) hm
        (fun ν ↦ ((Finset.mem_filter.1 hy).2 ν).1) μ
      rw [hkk] at h
      exact h
    · intro k x x' hx hx'
      rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits]
      exact blockMeanUnits_apply_chartIndex_eq_of_chart_of_dvd hβ₁ hβ₂ hℓ (dvd_mul_left ℓ₁ L)
        hE₁ hE₂ (hφc k) hx hx'
    · intro k x x' hx hx'
      rw [blockMean_one, blockMean_one,
        blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _
          (hβ₁.card_filter_fst_eq hℓ hs₁),
        blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _
          (hβ₂.card_filter_fst_eq hℓ hs₂)]
      exact blockMeanUnits_apply_chartIndex_eq_of_chart hβL₁ hβL₂ hE₁ hE₂ (hφc k) hx hx'
  refine localDeterminant_eq_of_submatrix_eq (e := Subtype.val) (e' := e₂) Subtype.val_injective
    he₂inj ?_ ?_ ?_ ?_
  · intro y _ a a' h
    refine mem_range_of_mul_mul_apply_ne_zero (f := coverSpinor (X := X) (s := s) sc K₁) ?_ ?_
      ?_ h
    · exact fun v v' hv ↦ mem_range_coverSpinor_of_blockedPropagatorC_apply_ne_zero γ w ρ hX₁ M Γ
        _ b bL _ _ _ _ y hv
    · exact fun a u h ↦ ⟨⟨a, hQf₁ φ₁ a u h⟩, rfl⟩
    · exact fun u a h ↦ ⟨⟨a, hQ'f₁ φ₁ u a h⟩, rfl⟩
  · intro y _ a a' h
    refine mem_range_of_mul_mul_apply_ne_zero (f := coverSpinor (X := X) (s := s) sc K₂) ?_ ?_
      ?_ h
    · exact fun v v' hv ↦ mem_range_coverSpinor_of_blockedPropagatorC_apply_ne_zero γ w ρ hX₂ M Γ
        _ b bL _ _ _ _ y hv
    · exact fun a u h ↦ hQf₂ φ₂ a u h
    · exact fun u a h ↦ hQ'f₂ φ₂ u a h
  · intro y _
    rw [submatrix_mul_mul_of_support (coverSpinor_injective (X := X) (s := s) hs hX₂)
        (hQrow₂ φ₂) (hQ'col₂ φ₂),
      submatrix_mul_mul_of_support (coverSpinor_injective (X := X) (s := s) hs hX₁)
        (fun t v h ↦ hQrow₁ φ₁ t v h) (fun v t h ↦ hQ'col₁ φ₁ v t h), hQsub, ← hGsub y, hQ'sub]
  · intro y _
    rw [submatrix_coarsePenaltyInverse_mul_mul he₂inj hSrow₂ hProw₂,
      submatrix_coarsePenaltyInverse_mul_mul Subtype.val_injective
        (fun t j h ↦ ⟨⟨j, hSrow₁ t j h⟩, rfl⟩) (fun t j h ↦ ⟨⟨j, hProw₁ t j h⟩, rfl⟩), hSsub,
      hPsub]

end Determinant

end AffineSignedPerm
