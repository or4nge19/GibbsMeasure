/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseCovarianceComplex
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.WeakenedLocalize
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Row vanishing of the weakened mean field

FBM1 Proposition 4.3: "The row of `H_k(s, A)` at `(c, g)` vanishes unless all cubes meeting `K_c`
are active." A polymer propagator `S(Z)` has its rows under the cutoffs `h_k` of the corners `k`
with `X'_k ⊆ Z` (`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`), so in the
weakened sum `∑_Z t^Z S(Z)` the row at `x` only sees the parameters of the cubes `X'_k` of the
corners `k` whose cutoff is nonzero at `x`.

* `weakenedMeanField_apply_eq_zero`: if every such corner has a cube with parameter `0`, the row
  of `H(t)` at `x` vanishes.
* `interpolate_weakenedMeanField_apply_eq_zero` (the form used by NLM1's localization,
  prop:rgnl-finite-locality): if every such corner has a cube outside the active set `P₀ ∪ P`,
  the interpolated term `T_P` of the row of `H` at `x` vanishes.

The local Dirac primitives `M(Z)` do not depend on the parameters.

**Component restriction** at the parameter cubes of FBM1 §4.1, `X'_k = □_k^{~1}`
(`cubeNeighbours`, the corners within one step of `k`), on the torus `n = s K` of the corners
(FBM1 Proposition 4.1: a surviving walk has its face-connected support `X_ω` in one component of
the active cubes; NLM1 prop:rgnl-finite-locality):

* `LatticeGauge.mem_cubeNeighbours_of_cosCubePartition_ne_zero`: cutoffs `h_k`, `h_{k'}` nonzero
  at sites within `s/2` belong to neighbouring corners (at one site:
  `mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero`), and every site lies under a cutoff
  (`exists_cosCubePartition_ne_zero`);
  `LatticeGauge.preconnected_induce_cubeNeighbours`: `□_k^{~1}` is face-connected.
* `cutoffMatrix_mul_lie_eq_zero`, `lie_mul_cutoffMatrix_eq_zero`: for an operator of sup range `R`,
  `2 R ≤ s`, `h_k ⁅h_{k'}, A⁆ = 0 = ⁅A, h_{k'}⁆ h_k` unless `k' ∈ □_k^{~1}`; hence
  (`preconnected_of_polymerKernel_apply_ne_zero`, `preconnected_of_polymerKernelLeft_apply_ne_zero`)
  a nonzero entry of a right or left polymer propagator `S(Z)` has `Z` face-connected.
* `weakenedSum_perturbedPolymerKernel_apply_congr`,
  `exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero`: let `Y` contain every cube
  face-adjacent to it with a nonzero parameter (a union of components of the active cubes) and
  let the row `x` be attached to `Y` (every corner whose cutoff is nonzero at `x` has a cube of
  `□_k^{~1}` in `Y`). Then the row `x` of the weakened right and left expansions reads only the
  parameters on `Y`, and its nonzero columns lie under cutoffs of corners `k` with
  `□_k^{~1} ⊆ Y`.
* `weakenedMeanField_apply_congr`,
  `exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero`,
  `weakenedCovariance_apply_congr`,
  `exists_cubeNeighbours_subset_of_weakenedCovariance_apply_ne_zero`: the same for the rows of
  `H(t)` and `Γ(t)`, the columns of `Γ(t)` being reached through `𝒬♯ 𝓑` from such sites.

The sup range `R` of `F_∞`, `F_0` is a hypothesis here; it is the sup range of the blocked
operator (`torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero`, from the sup range of the
penalty pieces).

## References

* FBM1: *Chamber fermion locality and local integration*, §4.3, Proposition 4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (prop:rgnl-finite-locality).
-/

@[expose] public section

noncomputable section

open Finset Matrix Parametrix LatticeGauge
open scoped Kronecker

namespace LatticeGauge

/-! ### The parameter cubes `□^{~1}` -/

section Neighbours

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n s N : ℕ}

/-- **Cutoffs meeting within half a side belong to neighbouring corners** (FBM1 §3.3: `h_□`
vanishes at distance `3M/4` from the centre): on `(ℤ/n)^ι`, `n = s N`, if `h_k(x) ≠ 0`,
`h_{k'}(y) ≠ 0` and `x`, `y` are within `s/2` in every direction, then `k' ∈ □_k^{~1}`. -/
theorem mem_cubeNeighbours_of_cosCubePartition_ne_zero [NeZero N] (hn : s * N = n)
    (hs : 0 < s) {k k' : ι → ZMod N} {x y : ι → ZMod n} (hx : cosCubePartition s k x ≠ 0)
    (hy : cosCubePartition s k' y ≠ 0) (hxy : ∀ μ, 2 * (circleDist (x μ - y μ) : ℝ) ≤ s) :
    k' ∈ cubeNeighbours k := by
  rw [cubeNeighbours, Fintype.mem_piFinset]
  intro μ
  refine mem_triple_of_circleDist_cubeCorner_sub_lt hn hs ?_
  set z := cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n)
  set z' := cubeCorner s n (k' μ) + ((s / 2 : ℕ) : ZMod n)
  have e : cubeCorner s n (k μ) - cubeCorner s n (k' μ) = z - z' :=
    (add_sub_add_right_eq_sub ..).symm
  rw [e]
  have h1 := lt_of_cosCubePartition_ne_zero s hs k hx μ
  have h2 := lt_of_cosCubePartition_ne_zero s hs k' hy μ
  have t1 : (circleDist (z - z') : ℝ) ≤ circleDist (z - x μ) + circleDist (x μ - z') := by
    exact_mod_cast circleDist_sub_le _ (x μ) _
  have t2 : (circleDist (x μ - z') : ℝ) ≤ circleDist (x μ - y μ) + circleDist (y μ - z') := by
    exact_mod_cast circleDist_sub_le _ (y μ) _
  have hneg : circleDist (z - x μ) = circleDist (x μ - z) := by
    rw [← circleDist_neg, neg_sub]
  rw [hneg] at t1
  have h3 := hxy μ
  have : (circleDist (z - z') : ℝ) < 2 * s := by linarith
  exact_mod_cast this

/-- **Two cutoffs nonzero at one site belong to neighbouring corners.** -/
theorem mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero [NeZero N] (hn : s * N = n)
    (hs : 0 < s) {k k' : ι → ZMod N} {x : ι → ZMod n} (hk : cosCubePartition s k x ≠ 0)
    (hk' : cosCubePartition s k' x ≠ 0) : k' ∈ cubeNeighbours k :=
  mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hs hk hk' fun μ ↦ by simp [circleDist]

omit [DecidableEq ι] in
/-- **Every site lies under a cutoff** (FBM1 §3.3, from `∑_□ h_□² = 1`). -/
theorem exists_cosCubePartition_ne_zero [NeZero n] [NeZero N] (hn : s * N = n) (hs : 0 < s)
    (hN : 2 ≤ N) (x : ι → ZMod n) : ∃ k : ι → ZMod N, cosCubePartition s k x ≠ 0 := by
  classical
  by_contra h
  have h1 := sum_cosCubePartition_sq_eq_one (ι := ι) hn hs hN x
  rw [sum_eq_zero fun k _ ↦ by rw [not_not.1 fun hk ↦ h ⟨k, hk⟩]; norm_num] at h1
  exact zero_ne_one h1

/-- **The neighbourhood `□_k^{~1}` is face-connected**: the cube wall graph induces a
preconnected graph on the corners within one step of `k` in every direction. -/
theorem preconnected_induce_cubeNeighbours (k : ι → ZMod N) :
    ((SimpleGraph.cubeWallGraph ι (ZMod N)).induce
      (cubeNeighbours k : Set (ι → ZMod N))).Preconnected := by
  set H := (SimpleGraph.cubeWallGraph ι (ZMod N)).induce (cubeNeighbours k : Set (ι → ZMod N))
  have hk : k ∈ cubeNeighbours k := self_mem_cubeNeighbours k
  have hmem : ∀ v ∈ cubeNeighbours k, ∀ D : Finset ι,
      (fun μ ↦ if μ ∈ D then v μ else k μ) ∈ cubeNeighbours k := by
    intro v hv D
    rw [cubeNeighbours, Fintype.mem_piFinset] at hv ⊢
    intro μ
    by_cases h : μ ∈ D
    · simpa [h] using hv μ
    · simp [h]
  have hreach : ∀ v (hv : v ∈ cubeNeighbours k) (D : Finset ι),
      H.Reachable ⟨k, hk⟩ ⟨_, hmem v hv D⟩ := by
    intro v hv D
    induction D using Finset.induction_on with
    | empty =>
      have e : (⟨_, hmem v hv ∅⟩ : (cubeNeighbours k : Set (ι → ZMod N))) = ⟨k, hk⟩ :=
        Subtype.ext (funext fun μ ↦ by simp)
      exact e ▸ SimpleGraph.Reachable.refl _
    | insert μ D hμ ih =>
      refine ih.trans ?_
      by_cases hvk : v μ = k μ
      · have e : (⟨_, hmem v hv (insert μ D)⟩ : (cubeNeighbours k : Set (ι → ZMod N))) =
            ⟨_, hmem v hv D⟩ := Subtype.ext (funext fun ν ↦ by
              by_cases hν : ν = μ
              · subst hν
                simp [hμ, hvk]
              · simp [hν])
        exact e ▸ SimpleGraph.Reachable.refl _
      · have hvμ : v μ = k μ - 1 ∨ v μ = k μ + 1 := by
          have := (Fintype.mem_piFinset.1 hv) μ
          simp only [mem_insert, mem_singleton] at this
          tauto
        refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
          (SimpleGraph.cubeWallGraph_adj_iff.2 ⟨fun h ↦ hvk ?_, μ, ?_⟩))
        · have := congr_fun h μ
          simpa [hμ] using this.symm
        · rcases hvμ with h | h
          · refine Or.inr (funext fun ν ↦ ?_)
            by_cases hν : ν = μ
            · subst hν
              simp [hμ, h]
            · simp [hν]
          · refine Or.inl (funext fun ν ↦ ?_)
            by_cases hν : ν = μ
            · subst hν
              simp [hμ, h]
            · simp [hν]
  intro u w
  have hu := hreach u u.2 univ
  have hw := hreach w w.2 univ
  have eu : (⟨_, hmem u u.2 univ⟩ : (cubeNeighbours k : Set (ι → ZMod N))) = u :=
    Subtype.ext (funext fun μ ↦ by simp)
  have ew : (⟨_, hmem w w.2 univ⟩ : (cubeNeighbours k : Set (ι → ZMod N))) = w :=
    Subtype.ext (funext fun μ ↦ by simp)
  rw [eu] at hu
  rw [ew] at hw
  exact hu.symm.trans hw

end Neighbours

end LatticeGauge

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The rows of the weakened mean field vanish off the active cubes** (FBM1 Proposition 4.3):
if every corner `k` whose cutoff is nonzero at `x` has a cube `c ∈ X'_k` with `t c = 0`, the row
of `H(t)` at `x` vanishes. -/
theorem weakenedMeanField_apply_eq_zero (t : κ' → ℂ)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (e : B₁ × s)
    (h : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → ∃ c ∈ X' k, t c = 0) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t x e = 0 := by
  rw [weakenedMeanField, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun d _ ↦ ?_)
  rw [weakenedSum_apply_eq_zero _ t x d (fun Z hZ ↦ ?_), zero_mul]
  obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁)
        (3 * (sc / (L * ℓ₁)) / 2) sc k)
      (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ fun _ ↦
            ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) k))
    (A := penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ)) X' Z hZ).1
  obtain ⟨c, hc, htc⟩ := h k hk
  exact ⟨c, hkZ hc, htc⟩

/-- **The interpolated rows of the weakened mean field vanish off the active cubes** (FBM1
Proposition 4.3 in the form of NLM1 prop:rgnl-finite-locality): if every corner `k` whose cutoff
is nonzero at `x` has a cube of `X'_k` outside `P₀ ∪ P`, the interpolated term `T_P` at the
vertex `1_{P₀}` of the row of `H` at `x` vanishes. -/
theorem interpolate_weakenedMeanField_apply_eq_zero (P₀ P : Finset κ')
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (e : B₁ × s)
    (h : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → ¬ X' k ⊆ P₀ ∪ P) :
    Localization.interpolate P₀ P
      (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t x e) = 0 :=
  Localization.interpolate_eq_zero_of_apply_eq_zero P₀ P fun y hy ↦
    weakenedMeanField_apply_eq_zero γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ y x e
      fun k hk ↦ by
        obtain ⟨c, hcZ, hc⟩ := not_subset.1 (h k hk)
        exact ⟨c, hcZ, hy c hc⟩

end AffineSignedPerm

namespace AffineSignedPerm

/-! ### Walk supports at the parameter cubes `□^{~1}` -/

section Walks

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  {J sc : ℕ}

/-- **Cutoffs of non-neighbouring corners do not meet through a finite-range operator**: if `A`
has sup range `R` with `2 R ≤ s` and `n = s K`, then `h_k ⁅h_{k'}, A⁆ = 0` unless
`k' ∈ □_k^{~1}`. -/
theorem cutoffMatrix_mul_lie_eq_zero (hn : sc * K = N) (hsc : 0 < sc)
    {A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {R : ℕ}
    (hA : ∀ d e, A d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {k k' : Fin (n + 1) → ZMod K} (hk : k' ∉ cubeNeighbours k) :
    cutoffMatrix (s := s) (N := N) sc k * ⁅cutoffMatrix (s := s) (N := N) sc k', A⁆ = 0 := by
  ext d e
  simp only [cutoffMatrix]
  rw [diagonal_mul, lie_diagonal_apply, Matrix.zero_apply]
  by_contra hne
  have hkd : cosCubePartition sc k d.1.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have hA0 : A d e ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have hde := hA d e hA0
  have hcd : ∀ μ, (circleDist (d.1.1 μ - e.1.1 μ) : ℝ) ≤ R := fun μ ↦ by
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hde μ
  have hR' : 2 * (R : ℝ) ≤ sc := by exact_mod_cast hR
  apply hk
  by_cases hk'd : cosCubePartition sc k' d.1.1 = 0
  · have hk'e : cosCubePartition sc k' e.1.1 ≠ 0 := fun h0 ↦ hne (by rw [hk'd, h0]; simp)
    exact mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hkd hk'e fun μ ↦ by
      linarith [hcd μ]
  · exact mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hkd hk'd fun μ ↦ by
      simp [circleDist]

/-- **The left form**: `⁅A, h_{k'}⁆ h_k = 0` unless `k' ∈ □_k^{~1}`. -/
theorem lie_mul_cutoffMatrix_eq_zero (hn : sc * K = N) (hsc : 0 < sc)
    {A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {R : ℕ}
    (hA : ∀ d e, A d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {k k' : Fin (n + 1) → ZMod K} (hk : k' ∉ cubeNeighbours k) :
    ⁅A, cutoffMatrix (s := s) (N := N) sc k'⁆ * cutoffMatrix (s := s) (N := N) sc k = 0 := by
  ext d e
  simp only [cutoffMatrix]
  rw [mul_diagonal, Ring.lie_def, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    Matrix.zero_apply]
  by_contra hne
  have hke : cosCubePartition sc k e.1.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have hA0 : A d e ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have hde := hA d e hA0
  have hcd : ∀ μ, (circleDist (e.1.1 μ - d.1.1 μ) : ℝ) ≤ R := fun μ ↦ by
    rw [ZMod.torusSupDist_comm] at hde
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hde μ
  have hR' : 2 * (R : ℝ) ≤ sc := by exact_mod_cast hR
  apply hk
  by_cases hk'e : cosCubePartition sc k' e.1.1 = 0
  · have hk'd : cosCubePartition sc k' d.1.1 ≠ 0 := fun h0 ↦ hne (by rw [hk'e, h0]; simp)
    exact mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hke hk'd fun μ ↦ by
      linarith [hcd μ]
  · exact mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hke hk'e fun μ ↦ by
      simp [circleDist]

/-- **The walk supports are face-connected** (FBM1 §4.1, `X_ω = ⋃ □_i^{~1}` is a polymer): at the
parameter cubes `X'_k = □_k^{~1}`, with `n = s K` and an operator `A` of sup range `R`, `2 R ≤ s`, a
nonzero entry of the polymer kernel `S(Z)` of the walks `(h G h)_{ω₀} (⁅h, A⁆ G h)_{ω₁} ⋯` has a
face-connected `Z`. -/
theorem preconnected_of_polymerKernel_apply_ne_zero (hn : sc * K = N) (hsc : 0 < sc)
    {G : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {R : ℕ}
    (hA : ∀ d e, A d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (Z : Finset (Fin (n + 1) → ZMod K))
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : polymerKernel (X := ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        cubeNeighbours (ω.2 0) ∪ walkSupport cubeNeighbours ω.2) 1
        (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) Z a b ≠ 0) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Preconnected := by
  obtain ⟨ω, hω, hne⟩ := exists_apply_ne_zero_of_polymerKernel_apply_ne_zero h
  rw [Matrix.one_mul] at hne
  have hT : ∀ k k', k' ∉ cubeNeighbours k →
      (⁅cutoffMatrix (s := s) (N := N) sc k, A⁆ * G k * cutoffMatrix sc k) *
        (⁅cutoffMatrix (s := s) (N := N) sc k', A⁆ * G k' * cutoffMatrix sc k') = 0 := by
    intro k k' hkk'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cutoffMatrix (s := s) (N := N) sc k),
      cutoffMatrix_mul_lie_eq_zero hn hsc hA hR hkk']
    simp
  have hP : ∀ k k', k' ∉ cubeNeighbours k →
      (cutoffMatrix (s := s) (N := N) sc k * G k * cutoffMatrix sc k) *
        (⁅cutoffMatrix (s := s) (N := N) sc k', A⁆ * G k' * cutoffMatrix sc k') = 0 := by
    intro k k' hkk'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (cutoffMatrix (s := s) (N := N) sc k)
      ⁅cutoffMatrix (s := s) (N := N) sc k', A⁆, cutoffMatrix_mul_lie_eq_zero hn hsc hA hR hkk']
    simp
  have hrel := rel_of_walkProd_ne_zero (fun k k' ↦ k' ∈ cubeNeighbours k) hT hP ω.2
    fun h0 ↦ hne (by rw [h0, Matrix.zero_apply])
  rw [← hω]
  exact preconnected_induce_union_walkSupport preconnected_induce_cubeNeighbours _
    (fun i i' hii' ↦ ⟨i', mem_inter.2 ⟨hii', self_mem_cubeNeighbours i'⟩⟩) ω.2 hrel

/-- **The left walk supports are face-connected**: as
`preconnected_of_polymerKernel_apply_ne_zero`, for the left walks
`(h G ⁅A, h⁆)_{ω_j} ⋯ (h G ⁅A, h⁆)_{ω₁} (h G h)_{ω₀}`. -/
theorem preconnected_of_polymerKernelLeft_apply_ne_zero (hn : sc * K = N) (hsc : 0 < sc)
    {G : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {R : ℕ}
    (hA : ∀ d e, A d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (Z : Finset (Fin (n + 1) → ZMod K))
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        cubeNeighbours (ω.2 0) ∪ walkSupport cubeNeighbours ω.2)
        (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G k * ⁅A, cutoffMatrix (s := s) (N := N) sc k⁆) Z a b ≠ 0) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Preconnected := by
  obtain ⟨ω, hω, hne⟩ := exists_apply_ne_zero_of_polymerKernelLeft_apply_ne_zero h
  have hT : ∀ k k', k' ∉ cubeNeighbours k →
      (cutoffMatrix sc k' * G k' * ⁅A, cutoffMatrix (s := s) (N := N) sc k'⁆) *
        (cutoffMatrix sc k * G k * ⁅A, cutoffMatrix (s := s) (N := N) sc k⁆) = 0 := by
    intro k k' hkk'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ⁅A, cutoffMatrix (s := s) (N := N) sc k'⁆,
      lie_mul_cutoffMatrix_eq_zero hn hsc hA hR hkk']
    simp
  have hP : ∀ k k', k' ∉ cubeNeighbours k →
      (cutoffMatrix sc k' * G k' * ⁅A, cutoffMatrix (s := s) (N := N) sc k'⁆) *
        (cutoffMatrix (s := s) (N := N) sc k * G k * cutoffMatrix sc k) = 0 := by
    intro k k' hkk'
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ⁅A, cutoffMatrix (s := s) (N := N) sc k'⁆,
      lie_mul_cutoffMatrix_eq_zero hn hsc hA hR hkk']
    simp
  have hrel := rel_of_walkProdLeft_ne_zero (fun k k' ↦ k' ∈ cubeNeighbours k) hT hP ω.2
    fun h0 ↦ hne (by rw [h0, Matrix.zero_apply])
  rw [← hω]
  exact preconnected_induce_union_walkSupport preconnected_induce_cubeNeighbours _
    (fun i i' hii' ↦ ⟨i', mem_inter.2 ⟨hii', self_mem_cubeNeighbours i'⟩⟩) ω.2 hrel

end Walks

/-! ### Component restriction of the weakened families -/

section Families

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {J sc : ℕ}
  (Fy : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **A weakened polymer propagator only reads the parameters of the component of its row**
(FBM1 Proposition 4.1, locality, at `X'_k = □_k^{~1}`): let `Y` contain every cube face-adjacent
to it with a nonzero parameter under `t` or `t'`, let `t = t'` on `Y`, and let every corner whose
cutoff is nonzero at the row `x` have a cube of `□_k^{~1}` in `Y`. Then the row `x` of the
weakened right and left walk expansions is the same at `t` and `t'`. -/
theorem weakenedSum_perturbedPolymerKernel_apply_congr (hn : sc * K = N) (hsc : 0 < sc)
    {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    weakenedSum (perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours)
        t x x' =
      weakenedSum (perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours)
        t' x x' ∧
    weakenedSum
        (perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' cubeNeighbours)
        t x x' =
      weakenedSum
        (perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' cubeNeighbours)
        t' x x' := by
  have hmeet : ∀ Z : Finset (Fin (n + 1) → ZMod K),
      (∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0) → (Z ∩ Y).Nonempty := by
    rintro Z ⟨k, hkZ, hk⟩
    obtain ⟨c, hc⟩ := hx k hk
    exact ⟨c, mem_inter.2 ⟨hkZ (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩⟩
  refine ⟨weakenedSum_apply_congr_of_preconnected _ x x' (fun Z hZ ↦ ⟨?_, hmeet Z ?_⟩) hY htt',
    weakenedSum_apply_congr_of_preconnected _ x x' (fun Z hZ ↦ ⟨?_, hmeet Z ?_⟩) hY htt'⟩
  · exact preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
      chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z hZ
  · exact (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
      chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F')
      cubeNeighbours Z hZ).1
  · exact preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
      chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z hZ
  · exact (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
      chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k))
      (A := F') cubeNeighbours Z hZ).1

/-- **The columns of the weakened walk sums vanish off the active cubes** (FBM1
`prop:weakened-polymer-propagators`, "the corresponding assertion holds for columns"; the last
cutoff of a right walk, the first of a left walk): if every corner `k` whose cutoff is nonzero at
the column `y` has a cube `c ∈ X'_k` with `t c = 0`, the column `y` of the weakened right and
left walk expansions vanishes. -/
theorem weakenedSum_perturbedPolymerKernel_apply_eq_zero_of_col {κ' : Type*} [Fintype κ']
    [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ)
    (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (h : ∀ k, cosCubePartition sc k y.1.1 ≠ 0 → ∃ c ∈ X' k, t c = 0) :
    weakenedSum (perturbedPolymerKernel L ℓ₁ J sc Fy F' X') t x y = 0 ∧
      weakenedSum (perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' X') t x y = 0 := by
  refine ⟨weakenedSum_apply_eq_zero _ t x y fun Z hZ ↦ ?_,
    weakenedSum_apply_eq_zero _ t x y fun Z hZ ↦ ?_⟩
  · obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F') X' Z hZ).2
    obtain ⟨c, hc, htc⟩ := h k hk
    exact ⟨c, hkZ hc, htc⟩
  · obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) (A := F') X' Z hZ).2
    obtain ⟨c, hc, htc⟩ := h k hk
    exact ⟨c, hkZ hc, htc⟩

/-- **The columns of the weakened symmetrized walk sum vanish off the active cubes** (the
average of the two assertions of `weakenedSum_perturbedPolymerKernel_apply_eq_zero_of_col`). -/
theorem weakenedSum_perturbedPolymerKernelSym_apply_eq_zero_of_col {κ' : Type*} [Fintype κ']
    [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (t : κ' → ℂ)
    (x y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (h : ∀ k, cosCubePartition sc k y.1.1 ≠ 0 → ∃ c ∈ X' k, t c = 0) :
    weakenedSum (perturbedPolymerKernelSym L ℓ₁ J sc Fy F' X') t x y = 0 := by
  refine weakenedSum_apply_eq_zero _ t x y fun Z hZ ↦ ?_
  by_cases h₁ : perturbedPolymerKernel L ℓ₁ J sc Fy F' X' Z x y = 0
  · have h₂ : perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' X' Z x y ≠ 0 := fun h₂ ↦
      hZ (by simp [perturbedPolymerKernelSym, h₁, h₂])
    obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) (A := F') X' Z h₂).2
    obtain ⟨c, hc, htc⟩ := h k hk
    exact ⟨c, hkZ hc, htc⟩
  · obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F') X' Z h₁).2
    obtain ⟨c, hc, htc⟩ := h k hk
    exact ⟨c, hkZ hc, htc⟩

/-- **The columns of a row in a component** (FBM1 Proposition 4.1, locality): if `Y` contains
every cube face-adjacent to it with a nonzero parameter and the row `x` is attached to `Y`, a
nonzero entry `(x, x')` of the weakened right or left walk expansion has a corner `k` with
`□_k^{~1} ⊆ Y` and `h_k(x') ≠ 0`. -/
theorem exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc) {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    {x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty)
    (h : weakenedSum
        (perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours) t x x' ≠ 0 ∨
      weakenedSum
        (perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' cubeNeighbours)
        t x x' ≠ 0) :
    ∃ k, cubeNeighbours k ⊆ Y ∧ cosCubePartition sc k x'.1.1 ≠ 0 := by
  have hmeet : ∀ Z : Finset (Fin (n + 1) → ZMod K),
      (∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0) → (Z ∩ Y).Nonempty := by
    rintro Z ⟨k, hkZ, hk⟩
    obtain ⟨c, hc⟩ := hx k hk
    exact ⟨c, mem_inter.2 ⟨hkZ (mem_inter.1 hc).1, (mem_inter.1 hc).2⟩⟩
  rcases h with h | h
  · obtain ⟨Z, hZY, hZ⟩ := exists_subset_of_weakenedSum_apply_ne_zero _ (fun Z hZ ↦
      ⟨preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z hZ,
      hmeet Z (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperator L ℓ₁ J sc Fy F' k))
        (A := F') cubeNeighbours Z hZ).1⟩) hY h
    obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F'
        k)) (A := F') cubeNeighbours Z hZ).2
    exact ⟨k, hkZ.trans hZY, hk⟩
  · obtain ⟨Z, hZY, hZ⟩ := exists_subset_of_weakenedSum_apply_ne_zero _ (fun Z hZ ↦
      ⟨preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z hZ,
      hmeet Z (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
        chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k))
        (A := F') cubeNeighbours Z hZ).1⟩) hY h
    obtain ⟨k, hkZ, hk⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperatorLeft L ℓ₁ J sc Fy
        F' k)) (A := F') cubeNeighbours Z hZ).2
    exact ⟨k, hkZ.trans hZY, hk⟩

/-- **The symmetrized weakened expansion is the mean of the right and left ones.** -/
theorem weakenedSum_perturbedPolymerKernelSym (t : (Fin (n + 1) → ZMod K) → ℂ) :
    weakenedSum (perturbedPolymerKernelSym L ℓ₁ J sc Fy F' cubeNeighbours)
        t =
      (1 / 2 : ℂ) • (weakenedSum
          (perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours) t +
        weakenedSum
          (perturbedPolymerKernelLeft L ℓ₁ J sc Fy F' cubeNeighbours)
          t) := by
  rw [← weakenedSum_add, ← weakenedSum_smul]
  rfl

end Families

/-! ### The weakened mean field and coarse covariance -/

section Coarse

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {J sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The rows of the weakened mean field only read the parameters of their component** (FBM1
Proposition 4.3; NLM1 prop:rgnl-finite-locality, "the row of `H_k(s'', B)` then has columns in that
component"), at the parameter cubes `X'_k = □_k^{~1}`: for `n = s K`, `F_∞` of sup range `R`,
`2 R ≤ s`, `Y` containing every cube face-adjacent to it with a nonzero parameter under `t` or
`t'`, `t = t'` on `Y`, and a row `x` attached to `Y`, the row `x` of `H(t)` is that of `H(t')`. -/
theorem weakenedMeanField_apply_congr (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (e : B₁ × s) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t x e =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t' x e := by
  simp only [weakenedMeanField, Matrix.smul_apply, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun d _ ↦ ?_
  rw [(weakenedSum_perturbedPolymerKernel_apply_congr L ℓ₁ _ _ hn hsc
    hA hR hY htt' hx d).1]

/-- **The columns of a row of the weakened mean field lie in its component** (NLM1
prop:rgnl-finite-locality): under the hypotheses of `weakenedMeanField_apply_congr` for `t`
alone, a nonzero entry `(x, e)` of `H(t)` has a chamber site `d` of the unit block `e`
(`𝒬♯(d, e) ≠ 0`) under the cutoff of a corner `k` with `□_k^{~1} ⊆ Y`. -/
theorem exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) {e : B₁ × s}
    (h : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t x e ≠
      0) :
    ∃ d, blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e
        ≠ 0 ∧ ∃ k, cubeNeighbours k ⊆ Y ∧ cosCubePartition sc k d.1.1 ≠ 0 := by
  simp only [weakenedMeanField, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at h
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨d, right_ne_zero_of_mul hd,
    exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero L ℓ₁ _ _
      hn hsc hA hR hY hx (Or.inl (left_ne_zero_of_mul hd))⟩

/-- **The rows of the weakened coarse covariance only read the parameters of their component**
(NLM1 prop:rgnl-finite-locality, "the corresponding row of `Γ_k(s'', B)` has columns in the same
component"): at `X'_k = □_k^{~1}`, for `F_0` of sup range `R`, `2 R ≤ s`, `Y` containing every cube
face-adjacent to it with a nonzero parameter under `t` or `t'` and `t = t'` on `Y`, if every
chamber site `x` reached from the unit site `y` by `𝓑 𝒬` is attached to `Y`, the row `y` of
`Γ(t)` is that of `Γ(t')`. -/
theorem weakenedCovariance_apply_congr (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t t' : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 ∨ t' c' ≠ 0 → c' ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c) (y : B₁ × s)
    (hy : ∀ x, (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) y x ≠ 0 →
      ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (y' : B₁ × s) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t y y' =
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t' y
        y' := by
  rw [weakenedCovariance, weakenedCovariance, Matrix.add_apply, Matrix.add_apply, add_right_inj]
  have hrow : ∀ x', (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) cubeNeighbours)
        t) y x' =
      (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
      weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
            (blockPenaltyCoeffs a b c 0))
        (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0)) cubeNeighbours)
        t') y x' := by
    intro x'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun x _ ↦ mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0 ↦ ?_)
    have hc := weakenedSum_perturbedPolymerKernel_apply_congr L ℓ₁
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
          (blockPenaltyCoeffs a b c 0))
      _ hn hsc hA hR hY htt' (hy x h0) x'
    rw [weakenedSum_perturbedPolymerKernelSym, weakenedSum_perturbedPolymerKernelSym,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply, hc.1, hc.2]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [hrow]

/-- **The columns of a row of the weakened coarse covariance lie in its component** (NLM1
prop:rgnl-finite-locality): under the hypotheses of `weakenedCovariance_apply_congr` for `t`
alone, a nonzero entry `(y, y')` of `Γ(t)` is an entry of the penalty inverse `𝓑`, or is reached
from a unit site `y''` with `𝓑(y'', y') ≠ 0`, joined by `𝒬♯` to a chamber site `x'` under the
cutoff of a corner `k` with `□_k^{~1} ⊆ Y`. -/
theorem exists_cubeNeighbours_subset_of_weakenedCovariance_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y) {y y' : B₁ × s}
    (hy : ∀ x, (coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) y x ≠ 0 →
      ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty)
    (h : weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t y
      y' ≠ 0) :
    coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 y y' ≠ 0 ∨
      ∃ x' y'', (((a * b ^ 2 : ℝ) : ℂ) • blockLiftUnits
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) x' y'' ≠ 0 ∧
        coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 y'' y' ≠ 0 ∧
        ∃ k, cubeNeighbours k ⊆ Y ∧ cosCubePartition sc k x'.1.1 ≠ 0 := by
  rw [weakenedCovariance, Matrix.add_apply] at h
  by_cases h𝓑 : coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 y y' ≠ 0
  · exact Or.inl h𝓑
  rw [not_not.1 h𝓑, zero_add, Matrix.mul_apply] at h
  obtain ⟨y'', -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have h2 := left_ne_zero_of_mul h1
  rw [Matrix.mul_apply] at h2
  obtain ⟨x', -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  have h4 := left_ne_zero_of_mul h3
  rw [Matrix.mul_apply] at h4
  obtain ⟨x, -, h5⟩ := exists_ne_zero_of_sum_ne_zero h4
  have hW := right_ne_zero_of_mul h5
  rw [weakenedSum_perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul] at hW
  have hW' := right_ne_zero_of_mul hW
  refine Or.inr ⟨x', y'', right_ne_zero_of_mul h3, right_ne_zero_of_mul h1,
    exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero L ℓ₁
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ
          (blockPenaltyCoeffs a b c 0))
      _ hn hsc hA hR hY (hy x (left_ne_zero_of_mul h5)) ?_⟩
  by_contra hc
  push Not at hc
  exact hW' (by rw [hc.1, hc.2, add_zero])

end Coarse

section Columns

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The coarse penalty inverse lives on the `L`-blocks** (FBM1 l.1690, "`𝓑_{k,0}(z, z')` vanishes
unless `z`, `z'` belong to one `L`-block"): an entry `(e, e')` of
`𝓑_{k,y} = ∑ (b + c_σ + i σ y)⁻¹ E_σ Π_σ` for the spin involution `1 ⊗ Γ` and the `L`-block mean
`P_L` vanishes unless `e`, `e'` lie in the same `L`-block. -/
theorem coarsePenaltyInverse_apply_eq_zero (y : ℝ) {e e' : B₁ × s} (h : π e.1 ≠ π e'.1) :
    coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c y e e' = 0 := by
  rw [coarsePenaltyInverse, Matrix.sum_apply]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [Matrix.smul_apply, penaltyPiece, Matrix.mul_apply]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun f _ ↦ ?_)
  by_cases hf : e.1 = f.1
  · have hfe' : π f.1 ≠ π e'.1 := hf ▸ h
    have hP : blockMeanUnits (s := s) π ψL f e' = 0 := by
      rw [blockMeanUnits_apply]
      exact ite_eq_right_iff.2 fun h' ↦ absurd h'.1 hfe'
    have h1 : (1 : Matrix (B₁ × s) (B₁ × s) ℂ) f e' = 0 :=
      Matrix.one_apply_ne fun h' ↦ hfe' (by rw [h'])
    refine mul_eq_zero_of_right _ ?_
    split_ifs
    · exact hP
    · rw [Matrix.sub_apply, hP, h1, sub_zero]
  · refine mul_eq_zero_of_left ?_ _
    have h1 : (1 : Matrix (B₁ × s) (B₁ × s) ℂ) e f = 0 :=
      Matrix.one_apply_ne fun h' ↦ hf (by rw [h'])
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      Matrix.one_apply_ne hf, h1, zero_mul, smul_zero, zero_add, smul_zero]

/-- **The columns of the weakened mean field vanish off the active cubes** (FBM1
`prop:weakened-polymer-propagators`, column form, through `𝒬♯`): if every corner `k` whose
cutoff is nonzero at a site of the unit block of `e` has a cube `c ∈ X'_k` with `t c = 0`, the
column of `H(t)` at `e` vanishes. -/
theorem weakenedMeanField_apply_eq_zero_of_col (t : κ' → ℂ)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (e : B₁ × s)
    (h : ∀ d : Fin (n + 1) → ZMod N, β₁ d = e.1 → ∀ k, cosCubePartition sc k d ≠ 0 →
      ∃ c ∈ X' k, t c = 0) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t x e = 0 := by
  rw [weakenedMeanField, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun d _ ↦ ?_)
  by_cases hd : β₁ d.1.1 = e.1
  · rw [(weakenedSum_perturbedPolymerKernel_apply_eq_zero_of_col L ℓ₁ _ _ X' t x d
      (h d.1.1 hd)).1, zero_mul]
  · rw [blockLiftUnits_apply, ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hd h'.1),
      mul_zero]

/-- **Off the active cubes the columns of the weakened coarse covariance are those of `𝓑`** (FBM1
`prop:coarse-local-family-bounds`, l.1652–1656 and l.1704–1712: `𝓑` joins sites of one `L`-block,
and the columns of `S_0^{sy}(t)` vanish off the active cubes, `prop:weakened-polymer-propagators`,
l.1399–1403): if every corner `k` whose cutoff is nonzero at a site of the `L`-block of `e` has a
cube `c ∈ X'_k` with `t c = 0`, the column of `Γ(t)` at `e` is that of `𝓑 = 𝓑_{k,0}`. -/
theorem weakenedCovariance_apply_eq_of_col (t : κ' → ℂ) (y e : B₁ × s)
    (h : ∀ d : Fin (n + 1) → ZMod N, π (β₁ d) = π e.1 → ∀ k, cosCubePartition sc k d ≠ 0 →
      ∃ c ∈ X' k, t c = 0) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t y e =
      coarsePenaltyInverse (1 ⊗ₖ Γ) (blockMeanUnits (s := s) π ψL) b c 0 y e := by
  rw [weakenedCovariance, Matrix.add_apply, add_eq_left, Matrix.mul_apply]
  refine sum_eq_zero fun e'' _ ↦ ?_
  by_cases he : π e''.1 = π e.1
  · refine mul_eq_zero_of_left ?_ _
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun d _ ↦ ?_
    by_cases hd : β₁ d.1.1 = e''.1
    · refine mul_eq_zero_of_left ?_ _
      rw [Matrix.mul_apply]
      exact sum_eq_zero fun x _ ↦ mul_eq_zero_of_right _
        (weakenedSum_perturbedPolymerKernelSym_apply_eq_zero_of_col L ℓ₁ _ _ X' t x d
          (h d.1.1 (hd ▸ he)))
    · rw [Matrix.smul_apply, blockLiftUnits_apply,
        ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hd h'.1), smul_zero, mul_zero]
  · rw [coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 he, mul_zero]

/-- **The columns of `H(t) Γ(t)` vanish off the active cubes, at every row** (FBM1
`prop:coarse-local-family-bounds`, l.1652–1656: `H_k(s, A)` and `Γ_k(s, A)` preserve every
component of the active cubes; the column assertion of `prop:weakened-polymer-propagators`,
l.1399–1403, through `𝒬♯ 𝓑`): if every corner `k` whose cutoff is nonzero at a site of the
`L`-block of `e` has a cube `c ∈ X'_k` with `t c = 0`, the column of `H(t) Γ(t)` at `e`
vanishes. -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_eq_zero_of_col (t : κ' → ℂ)
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (e : B₁ × s)
    (h : ∀ d : Fin (n + 1) → ZMod N, π (β₁ d) = π e.1 → ∀ k, cosCubePartition sc k d ≠ 0 →
      ∃ c ∈ X' k, t c = 0) :
    (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t *
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t) x e = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun e' _ ↦ ?_
  rw [weakenedCovariance_apply_eq_of_col γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ t e' e h]
  by_cases he : π e'.1 = π e.1
  · rw [weakenedMeanField_apply_eq_zero_of_col γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ t x e'
      fun d hd ↦ h d (hd ▸ he), zero_mul]
  · rw [coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 he, mul_zero]

end Columns

end AffineSignedPerm
