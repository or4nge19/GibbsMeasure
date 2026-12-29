/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitives
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitution

/-!
# The component restriction of the second localization

[NL1, prop:rgnl-finite-locality] for the second localization: the interpolated terms of
`G_{≤3}^W + G₄ + G₅` whose block set `Y'(X, P)` is disconnected vanish. This is the premise `h𝒴₂`
of `AbelianGauge.map_sum_finiteActivity_eq`.

The second family substitutes `ψ^# ↦ ψ^# + W_k^#(s'', B)` in expressions `E_{≤3}(X)`, `I(X)` of the
old generators. The fluctuation generators live in the first factor and the old generators in the
second factor of the exterior algebra of a product (the order of `fieldGaussianIntegral`, which
integrates `F(Y)` next), the inputs enter through `map inr`, and the substitution is
`ExteriorAlgebra.fluctuationShift`, the algebra map of `(w, ψ) ↦ (w + W^# ψ, ψ)`. Its rows are:

* unbarred, `W^# = H_k^#(s'', B) Γ_k(s'', B)`: `evalMatrix (H(t) Γ(t)) δ`, the rows of `H(t) Γ(t)`
  at the ordinary legs and their Hölder quotients `δ` at the pair legs;
* barred, `W̄^# = H̄_k^#(s'', B)`: `evalMatrix (H̄(t)) δ̄`.

The results:

* `AffineSignedPerm.two_mul_circleDist_le_of_blockMaps_ne_zero` (the witness of `hloc`): the block
  maps `𝒬♯`, `𝓑 𝒬` join sites of one `L`-block (`coarsePenaltyInverse_apply_eq_zero`,
  WeakenedLocality), so `hloc` holds when the `L`-blocks have sites within half a parameter cube;
  for blocks that are embedded
  cubes of side `ℓ` this is `2 (n + 1) ℓ ≤ s` (`two_mul_circleDist_le_of_photonCube`);
* `AffineSignedPerm.weakenedMeanField_mul_weakenedCovariance_apply_congr`: a row of
  `H(t) Γ(t)` attached to a set `Y` of parameter cubes closed under the active adjacency only reads
  the parameters on `Y` (from W111's `weakenedMeanField_apply_congr` and
  `weakenedCovariance_apply_congr`, given that the block maps `𝒬♯` and `𝓑 𝒬` join chamber sites
  within half a parameter cube);
* `AffineSignedPerm.weakenedMeanField_mul_weakenedCovariance_apply_eq_zero` (FBM1
  `prop:coarse-local-family-bounds`): the column of `H(t) Γ(t)` at `e` vanishes, at every row, if
  `t` vanishes at a cube meeting `K_d` (within `3s/4`) for every site `d` of the `L`-block of `e`
  (`LatticeGauge.cubeIndex_mem_cubeNeighbours_of_four_mul_circleDist_le`, FBM1's
  `3M/4 + 2L < 3M/2`); `evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero` is the premise
  `hW` of `AbelianGauge.localize_secondFamily_mem_localSubalgebra` at these primitives (barred half
  at `H(t)`: `evalMatrix_weakenedMeanField_eq_zero`);
* `AffineSignedPerm.evalMatrix_weakenedMeanField_mul_weakenedCovariance_one`: at `t = 1` the rows
  of `W_k^#` are the fluctuation rows `K⁻ᵀ P₀` of the block integration
  (`meanFieldShift_map_inl_map_pairMap`), the content of the premise `ev ∘ shift 1 = ev₁`;
* `AbelianGauge.interpolate_secondFamily_eq_zero`: if the rows of `W^#(t)`, `W̄^#(t)` at the legs of
  `E_{≤3}(X)` and `I(X)` only read the parameters of a closed set containing `X`, the interpolated
  terms of the second family with a disconnected `Y'(X, P)` vanish
  (`Localization.interpolate_eq_zero_of_not_connected`);
* `AbelianGauge.interpolate_secondFamily_weakened_eq_zero`: the premise `h𝒴₂` at the weakened
  primitives `H(t)`, `Γ(t)` of FBM1 (§4.1 partition cubes, `Y'(X, P) = X ∪ P`, face graph), for
  legs attached to `X` and any barred family with the row congruence of `H(t)`
  (`weakenedMeanField_apply_congr` is a witness).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §5.2,
  prop:rgnl-finite-locality and eq:rgnl-finite-activity.
* FBM1, §4.1, Propositions 4.1 and 4.3 (component restriction and row vanishing).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge ExteriorAlgebra Localization
open scoped Kronecker

namespace LatticeGauge

/-- **A site within `3s/4` of a cutoff's support lies in a neighbouring cube** (FBM1 l.1438–1440,
"since `3M/4 + 2L < 3M/2`, every `M`-cube meeting `K_c` is in `□_0^{~1}`"): on `(ℤ/n)^ι`,
`n = s N`, if `h_k(x) ≠ 0` and `4 |x' - x|_μ ≤ 3 s` in every direction, the cube of `x'` is one
of the `3^d` cubes around `k`. At `x' = x` this is
`cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero`. -/
theorem cubeIndex_mem_cubeNeighbours_of_four_mul_circleDist_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n s N : ℕ} [NeZero n] [NeZero N] (hn : s * N = n) (hs : 0 < s)
    {k : ι → ZMod N} {x x' : ι → ZMod n} (h : cosCubePartition s k x ≠ 0)
    (hx : ∀ μ, 4 * circleDist (x' μ - x μ) ≤ 3 * s) :
    cubeIndex s N x' ∈ cubeNeighbours k := by
  rw [cubeNeighbours, Fintype.mem_piFinset]
  intro μ
  refine val_div_mem_of_circleDist_add_lt hn hs ?_
  set z := cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n)
  have hlt := lt_of_cosCubePartition_ne_zero s hs k h μ
  have ht : (circleDist (x' μ - z) : ℝ) ≤ circleDist (x' μ - x μ) + circleDist (x μ - z) := by
    exact_mod_cast circleDist_sub_le _ (x μ) _
  have h2 : ((s / 2 : ℕ) : ℝ) ≤ s / 2 := by
    rw [le_div_iff₀ two_pos]
    exact_mod_cast Nat.div_mul_le_self s 2
  have h4 : 4 * (circleDist (x' μ - x μ) : ℝ) ≤ 3 * s := by exact_mod_cast hx μ
  have h3 : ((circleDist (x' μ - z) + s / 2 : ℕ) : ℝ) < 2 * s := by
    push_cast
    linarith
  exact_mod_cast h3

end LatticeGauge

namespace AffineSignedPerm

section BlockSupport

variable {s : Type*} [DecidableEq s] [Fintype s] {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁]
  [DecidableEq Bc]

/-- **The block maps join sites of one `L`-block**: if `𝒬♯(d, e) ≠ 0` and `(𝓑 𝒬)(e, x) ≠ 0`, the
photon sites of `d` and `x` lie in one `L`-block `π ∘ β₁`. -/
theorem eq_of_blockLiftUnits_ne_zero_of_mul_ne_zero {n N : ℕ} [NeZero N] (Γ : Matrix s s ℂ)
    (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (b c : ℝ) (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {d x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s} {e : B₁ × s}
    (hd : blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e
      ≠ 0)
    (hx : (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) e x ≠ 0) :
    π (β₁ d.1.1) = π (β₁ x.1.1) := by
  have hde : β₁ d.1.1 = e.1 := by
    rw [blockLiftUnits_apply] at hd
    exact (ite_ne_right_iff.1 hd).1.1
  rw [Matrix.mul_apply] at hx
  obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hxe' : β₁ x.1.1 = e'.1 := by
    have h0 := right_ne_zero_of_mul he'
    rw [blockAverageUnits_apply] at h0
    exact (ite_ne_right_iff.1 h0).1.1
  rw [hde, hxe']
  by_contra h
  exact left_ne_zero_of_mul he' (coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 h)

/-- **The witness of `hloc`**: if every `L`-block `π ∘ β₁` has sites within half a parameter cube
of each other in every direction, the block maps `𝒬♯`, `𝓑 𝒬` join chamber sites within half a
cube (`hloc` of `weakenedMeanField_mul_weakenedCovariance_apply_congr`). -/
theorem two_mul_circleDist_le_of_blockMaps_ne_zero {n N : ℕ} [NeZero N] {sc : ℕ} (Γ : Matrix s s ℂ)
    (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (b c : ℝ) (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (hblk : ∀ y y', π (β₁ y) = π (β₁ y') → ∀ μ, 2 * (circleDist (y μ - y' μ) : ℝ) ≤ sc)
    (d : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (e : B₁ × s)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hd : blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e
      ≠ 0)
    (hx : (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) e x ≠ 0) :
    ∀ μ, 2 * (circleDist (d.1.1 μ - x.1.1 μ) : ℝ) ≤ sc :=
  hblk _ _ (eq_of_blockLiftUnits_ne_zero_of_mul_ne_zero Γ π ψL b c β₁ ψ hd hx)

/-- **Blocks that are embedded cubes have small circle distances**: if every fibre of `β` is an
embedded cube of side `ℓ` and `2 (n + 1) ℓ ≤ s`, two sites of one fibre are within `s / 2` in every
direction (the premise `hblk` of `two_mul_circleDist_le_of_blockMaps_ne_zero` at `β = π ∘ β₁`). -/
theorem two_mul_circleDist_le_of_photonCube {n N : ℕ} [NeZero N] {B : Type*}
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {β : (Fin (n + 1) → ZMod N) → B} [DecidableEq B] {ℓ sc : ℕ}
    (hβ : ∀ x, ∃ k₀, ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ)
    (hsc : 2 * ((n + 1) * ℓ) ≤ sc) (y y' : Fin (n + 1) → ZMod N) (h : β y = β y')
    (μ : Fin (n + 1)) :
    2 * (circleDist (y μ - y' μ) : ℝ) ≤ sc := by
  obtain ⟨k₀, hk₀⟩ := hβ y
  have hy : y ∈ photonCube p k₀ ℓ := by rw [← hk₀]; simp
  have hy' : y' ∈ photonCube p k₀ ℓ := by rw [← hk₀]; simp [h]
  have hd := torusDist_le_of_mem_photonCube hp hy hy'
  have hcd : (circleDist (y μ - y' μ) : ℝ) ≤ torusDist y y' := by
    unfold torusDist
    exact single_le_sum (f := fun ν ↦ ((y ν - y' ν).valMinAbs.natAbs : ℝ))
      (fun ν _ ↦ Nat.cast_nonneg _) (mem_univ μ)
  have hsc' : (2 * ((n + 1) * ℓ) : ℝ) ≤ sc := by exact_mod_cast hsc
  nlinarith

end BlockSupport

section Rows

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ}
  (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The rows of `H_k(s'', B) Γ_k(s'', B)` only read the parameters of their component** ([NL1,
prop:rgnl-finite-locality]: "at a column of this row, the corresponding row of `Γ_k(s'', B)` has
columns in the same component"). At the parameter cubes `□^{~1}` with `n = s K`: let `F_∞`, `F_0`
have ranges `R`, `R₀` with `2 R, 2 R₀ ≤ s`, and let the block maps join chamber sites within half a
cube (`𝒬♯(d, e) ≠ 0`, `(𝓑 𝒬)(e, x) ≠ 0` ⇒ `2 |d - x|_μ ≤ s`). If `Y` contains every cube
face-adjacent to it with a nonzero parameter under `t` or `t'`, `t = t'` on `Y`, and the row `x`
is attached to `Y`, then the rows `x` of `H(t) Γ(t)` and `H(t') Γ(t')` agree. -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_congr (hn : sc * K = N) (hsc : 0 < sc)
    {R R₀ : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hA₀ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R₀) (hR₀ : 2 * R₀ ≤ sc)
    (hloc : ∀ d e x, blockLiftUnits
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e ≠ 0 →
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) e x ≠ 0 →
      ∀ μ, 2 * (circleDist (d.1.1 μ - x.1.1 μ) : ℝ) ≤ sc)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (y : B₁ × s) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t) x y =
      (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t' *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t')
        x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun e _ ↦ ?_
  have hH := weakenedMeanField_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR
    hY htt' hx e
  rw [← hH]
  by_cases h0 : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t
    x e = 0
  · rw [h0, zero_mul, zero_mul]
  have hYt : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y := fun c hc c' hadj ht ↦ hY c hc c' hadj (Or.inl ht)
  obtain ⟨d, hd, k, hkY, hk⟩ := exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero
    γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR hYt hx h0
  have hΓ := weakenedCovariance_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b c z ψ hn hsc
    hA₀ hR₀ hY htt' e (fun x' hx' k' hk' ↦ ⟨k', mem_inter.2 ⟨self_mem_cubeNeighbours k',
      hkY (mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk hk' (hloc d e x' hd hx'))⟩⟩) y
  rw [hΓ]

/-- **The unbarred rows of `W_k^#(s'', B)` at a leg attached to `X`** ([NL1,
prop:rgnl-finite-locality]): under the hypotheses of
`weakenedMeanField_mul_weakenedCovariance_apply_congr` for a set `Y ⊇ X`, the column of
`evalMatrix (H(t) Γ(t)) δ` at a leg whose sites (the ordinary site, or the sites of the Hölder
quotient `δ q`) are attached to `X` is that of `evalMatrix (H(t') Γ(t')) δ`. -/
theorem evalMatrix_weakenedMeanField_mul_weakenedCovariance_apply_congr (hn : sc * K = N)
    (hsc : 0 < sc) {R R₀ : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hA₀ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R₀) (hR₀ : 2 * R₀ ≤ sc)
    (hloc : ∀ d e x, blockLiftUnits
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e ≠ 0 →
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) e x ≠ 0 →
      ∀ μ, 2 * (circleDist (d.1.1 μ - x.1.1 μ) : ℝ) ≤ sc)
    {Q : Type*} (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {X Y : Finset (Fin (n + 1) → ZMod K)} (hXY : X ⊆ Y)
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {j : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ⊕ Q}
    (hj : ∀ x, (j = Sum.inl x ∨ ∃ q, j = Sum.inr q ∧ δ q x ≠ 0) →
      ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ X).Nonempty) (v : B₁ × s) :
    evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t) δ v
        j =
      evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        t' * weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
        t') δ v j :=
  evalMatrix_apply_congr δ (fun x hx ↦ funext fun y ↦
    weakenedMeanField_mul_weakenedCovariance_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b
      c z ψ hn hsc hA hR hA₀ hR₀ hloc hY htt' (fun k hk ↦ by
        obtain ⟨c', hc'⟩ := hj x hx k hk
        exact ⟨c', mem_inter.2 ⟨(mem_inter.1 hc').1, hXY (mem_inter.1 hc').2⟩⟩) y) v

/-- **The weakened mean field has the row congruence**: the witness of the barred premise of
`AbelianGauge.interpolate_secondFamily_weakened_eq_zero`. Under the hypotheses of
`weakenedMeanField_apply_congr`, a row attached to `Y` is the same at `t` and `t'`. -/
theorem weakenedMeanField_row_congr (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) (Y : Finset (Fin (n + 1) → ZMod K))
    (t t' : (Fin (n + 1) → ZMod K) → ℂ)
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t x =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t' x :=
  funext fun e ↦ weakenedMeanField_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc
    hA hR hY htt' hx e

/-- **The columns of `H(t) Γ(t)` vanish off the active cubes, at every row** (FBM1
`prop:coarse-local-family-bounds`, l.1652–1656: `H_k(s, A)`, `Γ_k(s, A)` preserve every component
of the active `M`-cubes; the column assertion of `prop:weakened-polymer-propagators`,
l.1399–1403, with `3M/4 + 2L < 3M/2`, l.1435–1441). At the parameter cubes `□^{~1}`, `n = s K`:
let the cube `c₀` meet `K_d` for every site `d` of the `L`-block of `e` (a site `d'` of `c₀`
with `4 |d' - d|_μ ≤ 3 s`; FBM1's `K_d` has radius `2L < 3M/4`, and `d' = d` when the `L`-blocks
are nested in the cubes). If `t c₀ = 0`, the column of `H(t) Γ(t)` at `e` vanishes. -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_eq_zero (hn : sc * K = N) (hsc : 0 < sc)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {e : B₁ × s} {c₀ : Fin (n + 1) → ZMod K}
    (he : ∀ d, π (β₁ d) = π e.1 → ∃ d', cubeIndex sc K d' = c₀ ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) (ht : t c₀ = 0)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t *
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t) x e = 0 :=
  weakenedMeanField_mul_weakenedCovariance_apply_eq_zero_of_col γ w ρ p L ℓ₁ β₁ M sc Γ
    cubeNeighbours π ψL a b c z ψ t x e fun d hd _ hk ↦ by
      obtain ⟨d', hd'c, hd'⟩ := he d hd
      exact ⟨c₀, hd'c ▸ cubeIndex_mem_cubeNeighbours_of_four_mul_circleDist_le hn hsc hk hd', ht⟩

/-- **The premise `hW` of `AbelianGauge.localize_secondFamily_mem_localSubalgebra` at the weakened
primitives** (NLM1 prop:rgnl-finite-locality, "fluctuation indices only in `Y`"; FBM1
l.1652–1656): let every mode `v` have a cube `blk v` meeting `K_d` for every site `d` of the
`L`-block of `v` (as in `weakenedMeanField_mul_weakenedCovariance_apply_eq_zero`). At parameters
vanishing off `Y`, the entries of `W^# = evalMatrix (H(t) Γ(t)) δ` at every leg and at a mode `v`
with `blk v ∉ Y` vanish. -/
theorem evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero (hn : sc * K = N)
    (hsc : 0 < sc) {Q : Type*}
    (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (blk : B₁ × s → Fin (n + 1) → ZMod K)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) (Y : Finset (Fin (n + 1) → ZMod K)) :
    ∀ t : (Fin (n + 1) → ZMod K) → ℂ, (∀ c ∉ Y, t c = 0) → ∀ g v, blk v ∉ Y →
      evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t *
        weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t) δ v g = 0 := by
  intro t ht g v hv
  have h0 := weakenedMeanField_mul_weakenedCovariance_apply_eq_zero γ w ρ p L ℓ₁ β₁ M Γ π ψL a b
    c z ψ hn hsc (hblk v) (ht _ hv)
  rcases g with x | q
  · exact h0 x
  · rw [evalMatrix_apply_inr]
    exact sum_eq_zero fun x _ ↦ by rw [h0 x, mul_zero]

/-- **The barred half of `hW` at the weakened mean field** (FBM1 l.1399–1403 and l.1652–1656, the
column assertion for `H_k(s, A)` alone): under the hypothesis of
`evalMatrix_weakenedMeanField_mul_weakenedCovariance_eq_zero`, at parameters vanishing off `Y`, the
entries of `evalMatrix (H(t)) δ` at every leg and at a mode `v` with `blk v ∉ Y` vanish. -/
theorem evalMatrix_weakenedMeanField_eq_zero (hn : sc * K = N) (hsc : 0 < sc) {Q : Type*}
    (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (blk : B₁ × s → Fin (n + 1) → ZMod K)
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc K d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) (Y : Finset (Fin (n + 1) → ZMod K)) :
    ∀ t : (Fin (n + 1) → ZMod K) → ℂ, (∀ c ∉ Y, t c = 0) → ∀ g v, blk v ∉ Y →
      evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t) δ v
        g = 0 := by
  intro t ht g v hv
  have h0 : ∀ x, weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t x v = 0 :=
    fun x ↦ weakenedMeanField_apply_eq_zero_of_col γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b
      z ψ t x v fun d hd _ hk ↦ by
        obtain ⟨d', hd'c, hd'⟩ := hblk v d (congrArg π hd)
        exact ⟨blk v, hd'c ▸ cubeIndex_mem_cubeNeighbours_of_four_mul_circleDist_le hn hsc hk hd',
          ht _ hv⟩
  rcases g with x | q
  · exact h0 x
  · rw [evalMatrix_apply_inr]
    exact sum_eq_zero fun x _ ↦ by rw [h0 x, mul_zero]

end Rows

section Unit

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Fintype Bc]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (m : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ₀ : (Fin (n + 1) → ZMod N) → ℂˣ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **The rows of `W_k^#(1, B)` are the fluctuation rows of the block integration** ([NL1, §9]:
`H_k^#(B) Ψ^f = ψ^{0,#} + W_k^#(1, B)`, the premise `ev ∘ shift 1 = ev₁` of
`AbelianGauge.map_sum_finiteActivity_eq`). At `t = 1`, with the exact values of
`exists_weakenedFamiliesC_spec`, `evalMatrix (H(1) Γ(1)) δ = K⁻ᵀ evalMatrix H_k δ` for the quadratic
operator `K = D_k + c P_L` (`ChamberDirac.terminalFineMaps` of the `L`-block maps). This is the
substitution `pairMap (K⁻ᵀ P₀) P₁` of the fluctuation in
`meanFieldShift_map_inl_map_pairMap` at `P₀ = evalMatrix H_k δ`. -/
theorem evalMatrix_weakenedMeanField_mul_weakenedCovariance_one
    (hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1 b z
        (fun v ↦ ψ₀ v.1) 1 =
      ((1 * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
        (fun v ↦ ψ₀ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1)))
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL 1 b c
        z (fun v ↦ ψ₀ v.1) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π ψL -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
          π ψL 1 b z (fun v ↦ ψ₀ v.1) Z)⁻¹)
    (h : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL 1 b z (fun v ↦ ψ₀ v.1) Z =
      ((1 * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((1 * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1)))
    {Q : Type*} (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL
        1 b z (fun v ↦ ψ₀ v.1) 1 * weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
          π ψL 1 b c z (fun v ↦ ψ₀ v.1) 1) δ =
      (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β₁ 1 b m z ψ₀)
          (blockAverageUnits (s := s) π ψL) (blockLiftUnits (s := s) π ψL) c)⁻¹ᵀ *
        evalMatrix (meanFieldC p γ w ρ β₁ 1 (1 * b) m z ψ₀) δ := by
  rw [weakenedMeanField_one_eq_meanFieldC γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL 1 b z ψ₀ hw hH,
    weakenedCovariance_one_eq_inv γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL b c z ψ₀ hw hG h,
    ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits]
  have ht := congrArg Matrix.transpose (transpose_evalMatrix_mul
    (meanFieldC p γ w ρ β₁ 1 (1 * b) m z ψ₀) δ
    (coarseOperatorC p γ w ρ β₁ 1 b m z ψ₀ + (c : ℂ) • blockMeanUnits (s := s) π ψL)⁻¹)
  rw [transpose_mul, transpose_transpose, transpose_transpose] at ht
  exact ht.symm

end Unit

end AffineSignedPerm

namespace AbelianGauge

section Abstract

variable {ι : Type*} [Finite ι] [DecidableEq ι] {κ V : Type*} [Fintype κ] [LinearOrder κ]
  [Finite V] [LinearOrder V]

/-- **The interpolated terms of the second family with a disconnected block set vanish** ([NL1,
prop:rgnl-finite-locality], second localization). The parameter cubes `ι` are the cells of the
polymers, with the face graph `G` and the neighbourhoods `N a ∋ a` (preconnected); `G` induces a
connected graph on `X`. The second family substitutes `ψ^# ↦ ψ^# + W(t)` in `E₃(X)` and `I(X)`,
expressions of the old generators `κ` supported on the legs `S`, `Sb`. If the rows `W(t)`,
`W̄(t)` at the legs only read the parameters of every closed set `Y ⊇ X` on which `t = t'`, and
the union of the neighbourhoods of `X ∪ P` is not connected, the interpolated term vanishes. -/
theorem interpolate_secondFamily_eq_zero {G : SimpleGraph ι} {N : ι → Finset ι}
    (hN : ∀ a, a ∈ N a) (hNc : ∀ a, (G.induce (N a : Set ι)).Preconnected) {X P : Finset ι}
    (hX : (G.induce (X : Set ι)).Connected)
    (hXP : ¬ (G.induce ((X ∪ P).biUnion N : Set ι)).Connected)
    (Wf Wbf : (ι → ℂ) → Matrix V κ ℂ) (y₃ yI : Finset ι → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    {S Sb : Finset κ}
    (h₃ : map (pairMap (diagonal fun j ↦ if j ∈ S then (1 : ℂ) else 0)
      (diagonal fun j ↦ if j ∈ Sb then (1 : ℂ) else 0)) (y₃ X) = y₃ X)
    (hI : map (pairMap (diagonal fun j ↦ if j ∈ S then (1 : ℂ) else 0)
      (diagonal fun j ↦ if j ∈ Sb then (1 : ℂ) else 0)) (yI X) = yI X)
    (hW : ∀ (Y : Finset ι) (t t' : ι → ℂ),
      (∀ c ∈ Y, ∀ c', G.Adj c c' → t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) → (∀ c ∈ Y, t c = t' c) →
        X ⊆ Y → (∀ v, ∀ j ∈ S, Wf t v j = Wf t' v j) ∧ ∀ v, ∀ j ∈ Sb, Wbf t v j = Wbf t' v j) :
    interpolate X P (secondFamily
      (fun t ↦ (fluctuationShift (pairMap (Wf t) (Wbf t))).toLinearMap)
      (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) _) (y₃ X))
      (fun X ↦ map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) _) (yI X)) X) = 0 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite V
  refine interpolate_eq_zero_of_not_connected hN hNc hX hXP fun Y t t' hY htt' hXY ↦ ?_
  obtain ⟨hWS, hWSb⟩ := hW Y t t' hY htt' hXY
  simp only [secondFamily, AlgHom.toLinearMap_apply, fluctuationShift_map_inr,
    map_inr_add_inl_comp_pairMap_congr h₃ hWS hWSb, map_inr_add_inl_comp_pairMap_congr hI hWS hWSb]

end Abstract

section Weakened

open AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ}
  (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {κ : Type*} [Fintype κ]
  [LinearOrder κ] [LinearOrder (B₁ × s)] {Q Qb : Type*}

/-- **The premise `h𝒴₂` of the evaluated localization sums at the weakened primitives** ([NL1,
prop:rgnl-finite-locality], second localization; the premise of
`AbelianGauge.map_sum_finiteActivity_eq` with `P₀ X = X` and `Y' X P = X ∪ P`). The parameter
cubes are FBM1's partition `π_k` into `M`-cubes, which are the cells of the polymers: the cubes
meeting `X` or a cube of `P₀(X) ∪ P` are those of `X ∪ P` (distinct partition cubes share no site),
with the face graph. The second family
substitutes `ψ^# ↦ ψ^# + W_k^#(t)` with:
* unbarred rows `evalMatrix (H(t) Γ(t)) δ`;
* barred rows `evalMatrix (H̄(t)) δ̄`, for a barred family `H̄` with the row congruence of the mean
  field (`AffineSignedPerm.weakenedMeanField_row_congr` is a witness).

The old generators `κ` are labelled by legs (`e`, `eb`), and `E₃(X)`, `I(X)` are supported on the
generators `S X`, `Sb X` whose sites are attached to `X`. Then, for `X` in a family of connected
polymers and `P ⊆ Xᶜ`, if `X ∪ P` lies outside a family `𝒴₂` containing every connected set, the
interpolated term vanishes. -/
theorem interpolate_secondFamily_weakened_eq_zero (hn : sc * K = N) (hsc : 0 < sc) {R R₀ : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hA₀ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R₀) (hR₀ : 2 * R₀ ≤ sc)
    (hloc : ∀ d e x, blockLiftUnits
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e ≠ 0 →
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) e x ≠ 0 →
      ∀ μ, 2 * (circleDist (d.1.1 μ - x.1.1 μ) : ℝ) ≤ sc)
    (δ : Matrix Q (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (e : κ → (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ⊕ Q)
    (Hb : ((Fin (n + 1) → ZMod K) → ℂ) →
      Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (δb : Matrix Qb (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (eb : κ → (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ⊕ Qb)
    (hHb : ∀ (Y : Finset (Fin (n + 1) → ZMod K)) (t t' : (Fin (n + 1) → ZMod K) → ℂ),
      (∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
        t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) → (∀ c ∈ Y, t c = t' c) →
      ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        (∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) →
        Hb t x = Hb t' x)
    (y₃ yI : Finset (Fin (n + 1) → ZMod K) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (S Sb : Finset (Fin (n + 1) → ZMod K) → Finset κ)
    (h₃ : ∀ X, map (pairMap (diagonal fun j ↦ if j ∈ S X then (1 : ℂ) else 0)
      (diagonal fun j ↦ if j ∈ Sb X then (1 : ℂ) else 0)) (y₃ X) = y₃ X)
    (hI : ∀ X, map (pairMap (diagonal fun j ↦ if j ∈ S X then (1 : ℂ) else 0)
      (diagonal fun j ↦ if j ∈ Sb X then (1 : ℂ) else 0)) (yI X) = yI X)
    (hS : ∀ X, ∀ j ∈ S X, ∀ x, (e j = Sum.inl x ∨ ∃ q, e j = Sum.inr q ∧ δ q x ≠ 0) →
      ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ X).Nonempty)
    (hSb : ∀ X, ∀ j ∈ Sb X, ∀ x, (eb j = Sum.inl x ∨ ∃ q, eb j = Sum.inr q ∧ δb q x ≠ 0) →
      ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ X).Nonempty)
    {𝒴 𝒴₂ : Finset (Finset (Fin (n + 1) → ZMod K))}
    (h𝒴 : ∀ X ∈ 𝒴, ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (X : Set (Fin (n + 1) → ZMod K))).Connected)
    (h𝒴₂ : ∀ Y : Finset (Fin (n + 1) → ZMod K),
      ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
        (Y : Set (Fin (n + 1) → ZMod K))).Connected → Y ∈ 𝒴₂) :
    ∀ X ∈ 𝒴, ∀ P ⊆ univ \ X, X ∪ P ∉ 𝒴₂ →
      interpolate X P (secondFamily
        (fun t ↦ (fluctuationShift
          (pairMap ((evalMatrix (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours
              π ψL a b z ψ t * weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ
              cubeNeighbours π ψL a b c z ψ t) δ).submatrix id e)
            ((evalMatrix (Hb t) δb).submatrix id eb))).toLinearMap)
        (fun X ↦ map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _) (y₃ X))
        (fun X ↦ map (LinearMap.inr ℂ ((B₁ × s) ×ₗ Fin 2 → ℂ) _) (yI X)) X) = 0 := by
  intro X hX P _ hXP
  refine interpolate_secondFamily_eq_zero (N := fun a ↦ {a}) (fun a ↦ mem_singleton_self a)
    (fun a u v ↦ by
      have hu := u.2
      have hv := v.2
      simp only [coe_singleton, Set.mem_singleton_iff] at hu hv
      rw [Subtype.ext (hu.trans hv.symm)]) (h𝒴 X hX)
    (fun h ↦ hXP (h𝒴₂ _ (by rwa [biUnion_singleton_eq_self] at h))) _ _ y₃ yI (h₃ X) (hI X)
    fun Y t t' hY htt' hXY ↦ ⟨fun v j hj ↦ ?_, fun v j hj ↦ ?_⟩
  · exact evalMatrix_weakenedMeanField_mul_weakenedCovariance_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a
      b c z ψ hn hsc hA hR hA₀ hR₀ hloc δ hXY hY htt' (hS X j hj) v
  · exact evalMatrix_apply_congr δb (fun x hx ↦ hHb Y t t' hY htt' x fun k hk ↦ by
      obtain ⟨c', hc'⟩ := hSb X j hj x hx k hk
      exact ⟨c', mem_inter.2 ⟨(mem_inter.1 hc').1, hXY (mem_inter.1 hc').2⟩⟩) v

end Weakened

end AbelianGauge
