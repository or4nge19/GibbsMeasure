/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAveragePerturbation

/-!
# The operator of the `1`-forms with the print's averages on a domain with Dirichlet conditions

THE PRINT'S SETTING: the operator `Δ_a↾Ω₀ = Ω₀ (Δ + D R D* + Q* a Q) Ω₀` with Dirichlet conditions
on `Ω₀ᶜ` (T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395; every operator in it with
Dirichlet conditions on `Ω₀`, pp. 394, 417), on a domain `S = Ω₀ ⊇ Ω₁` separated from `Sᶜ` by more
than one step. WEAKER THAN THE PRINT, FIRST: the hypothesis on the background is the plaquettes
only, on every plaquette of the torus (the print's `U` is defined on `Ω₀`, p. 417, and asked
(3.35)); the part `Δ' - Δ'_π` is absent at `E = 0` and a binder under a premise otherwise; the line
sums are the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15); the adjoint
representation acts on `selfAdjoint A`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print
is qualitative.

* `cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero`: the print's average of gauge
  transformations is the identity on the sites of layer `0`;
* `towerLevelLineSum_entry_eq_zero_of_level_zero`: a line sum of level `0` reads its own bond only;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`:
  `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, Δ_a↾Ω₀ v⟩` on the `1`-forms of `Ω₀`, the constants before the volume, the
  depth, the domains, `Ω₀`, the contour family and the background;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum_on`
  (REDUCTION, the premise named first: `𝒩_ν(ℓ E ℓ) ≤ (2 K₃)⁻¹`, `ℓ` the scale): the same with
  the part `E`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter
open scoped Real Topology NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The print's average of gauge transformations is the identity on the sites of layer `0`**
(T. Bałaban, CMP 99 (1985), 389, (3.18)–(3.19), p. 393: `Q'_j(U)` averages over the cells of
layer `j`, and a cell of layer `0` is a point, with the empty contour): at a site `x` of layer `0`,
the row `(x, i)` of the cell matrix of the kernel, for every contour family and every `ρ`, is the
unit row at `(x, i)`. -/
theorem cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero {B : Type*} [CStarAlgebra B]
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {x : ι → ZMod (towerSize L N K)} (hx : layer k Ω x = 0) (i : κ)
    (y : (ι → ZMod (towerSize L N K)) × κ) :
    cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ) (x, i) y =
      if y = (x, i) then 1 else 0 := by
  have hc : layerCorner L k Ω x = x := by
    ext μ
    simp [layerCorner, blockCorner, hx]
  have hf (z : ι → ZMod (towerSize L N K)) : layerCorner L k Ω z = x ↔ z = x := by
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc, hx]
    have hz (w : ι → ZMod (towerSize L N K)) : blockCorner L 0 w = w := by
      ext μ
      simp [blockCorner]
    rw [hz, hz]
  obtain ⟨z, j⟩ := y
  simp only [cellKernelMatrix, of_apply, hf, gaugeAverageKernel, hx, contourFrame_zero]
  by_cases hzx : z = x
  · subst hzx
    by_cases hji : j = i
    · subst hji
      simp
    · have hij : i ≠ j := fun h ↦ hji h.symm
      simp [hji, hij]
  · simp [hzx]

/-- **A line sum of level `0` reads its own bond only** (T. Bałaban, CMP 99 (1985), 389, (3.15),
p. 393: `Q_j(U)` is the composition of `j` one-step averages, the identity for `j = 0`; here the
block-sum average of the finest level is the identity, `towerBlockSumAverage_self`): at a bond
`(y, μ)` of level `0`, the entry of the matrix of the print's line sums at a link `p ≠ (y, μ)`
vanishes. -/
theorem towerLevelLineSum_entry_eq_zero_of_level_zero {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j = 0)
    (y : ι → ZMod (towerSize L N K)) (μ : ι) (i : κ)
    (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) (hp : p.1 ≠ (y, μ)) :
    (L : ℝ) ^ (Fintype.card ι * j) * LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
      (towerBlockSumAverage contourFamily U (K - j)) (⟨towerIndex L N K (K - j) y, μ⟩, i)
        (⟨p.1.1, p.1.2⟩, p.2) = 0 := by
  subst hj
  change (L : ℝ) ^ (Fintype.card ι * 0) * LinearMap.toMatrix (levelBasis b K) (levelBasis b K)
      (towerBlockSumAverage contourFamily U K) (⟨towerIndex L N K K y, μ⟩, i)
        (⟨p.1.1, p.1.2⟩, p.2) = 0
  rw [towerBlockSumAverage_self, LinearMap.toMatrix_id, Matrix.one_apply, towerIndex_self,
    ite_eq_right, mul_zero]
  intro h
  have h1 := congrArg (fun w : LatticeLink (ι → ZMod (towerSize L N K)) ι × κ ↦ w.1.site) h
  have h2 := congrArg (fun w : LatticeLink (ι → ZMod (towerSize L N K)) ι × κ ↦ w.1.dir) h
  exact hp (Prod.ext h1.symm h2.symm)

/-- THE PRINT'S SETTING, the operator on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (T. Bałaban,
CMP 99 (1985), 389, (3.26)–(3.27), p. 395), for every domain `S = Ω₀ ⊇ Ω₁` separated from `Sᶜ` by
more than one step (the print's `Ω₀` is a union of big blocks around `Ω₁`, p. 394). WEAKER THAN THE
PRINT, FIRST: the hypothesis on the background is the plaquettes only, `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`,
on every plaquette of the torus, in the place of (3.35) on `Ω₀`; the part `Δ' - Δ'_π` of the
print's operator is absent; the averaging of the gauge functions is the print's `Q'_j(U)` of
(3.18)–(3.19), p. 393, in the adjoint representation `R` of a trace-orthonormal basis of
`selfAdjoint A`; the line sums are the carrier's block-sum averages `Q^B_{K-j}(U)` (a READING of
`Q_j(U)` of (3.15)) on the bonds of the levels of `S`, the matrix `Q` given by its entries; the
volume hypotheses `4 L^k ≤ L^K N`, `2 ((2 d + 3) L + 1) ≤ L N`, `2 (8 d + 7) ≤ N`; `L ≥ 3`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The operator of the `1`-forms with the print's averages on a domain with Dirichlet conditions
is bounded below in the scale norm, uniformly**: for `L ≥ 3` and `a > 0` there are `K₃ > 0`, `ϱ₀`
and `ε₁ > 0`, bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`,
`S`, `Q` and `v`, such that on every multiscale geometry of depth `k ≤ K` on the tower torus
separated by `ϱ ≥ ϱ₀`, for every contour family, at every `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, on
every `S ⊇ Ω₁` with `dist(Sᶜ, Ω₁) > 1`, for the matrix `Q` of the print's line sums on the bonds
of the levels of `S` and every `v` on the `1`-form coordinates of `S`,
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T_S v⟩`, `T_S = multiscaleOneFormOperator S L k Ω (R ∘ U) Q'(U) Q a`:
`T_S` is the compression of the operator of the torus
(`multiscaleOneFormOperator_eq_submatrix_univ_of_supp`), whose lower bound is
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨K₃, max ϱ₀ ϱa, min ε₁ εa, hK₃, lt_min hε₁ hεa,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ v ↦ ?_⟩
  obtain ⟨hϱ0, hϱa⟩ := max_le_iff.1 hϱ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U _ (lt_min hε₁ hεa).le
    (min_le_right _ _) hU
  have hBS := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hKS := (hKa S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx).1
  have hKT := (hKa univ fun x _ ↦ mem_univ x).1
  -- the rows of the line sums of the torus that are not rows of `S` vanish on the `1`-forms of `S`
  have hQT : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ,
        ((Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) :
          Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
            (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) r p.1 = 0 := by
    intro r hr p
    have hT := r.1.2
    have hj : (r.1.1.1.1 : ℕ) = 0 := by
      by_contra hj
      exact hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
        IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
    have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
      have hn : ¬ (r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S) :=
        fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
      simpa only [hj, pow_zero, one_smul, not_or] using hn
    have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rcases p.2 with h' | h'
      · rw [h1] at h'
        exact hends.1 h'
      · rw [h1, h2] at h'
        exact hends.2 h'
    simp only [Matrix.of_apply]
    rw [towerLevelLineSum_entry_eq_zero_of_level_zero b U hj _ _ _ _ hp, Complex.ofReal_zero]
  -- the operator on `S` is the compression of the operator of the torus
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) hgeom hS hsepS
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦ cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) hBS hBT hKS hKT Q _
    (by subst hQ; ext r p; rfl) hQT
  have hinj : Function.Injective (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have hsum := sum_extend_zero hinj v
    (fun (x : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) (w : ℂ) ↦
      (layerScale L k Ω x.1.1.1 ^ 2)⁻¹ * ‖w‖ ^ 2) (fun _ ↦ by simp)
  rw [hcomp, star_dotProduct_submatrix_mulVec hinj]
  exact hsum.symm.trans_le (H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U hU₀ _ rfl
    (Function.extend (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) v 0))

/-- REDUCTION, THE PREMISE NAMED FIRST: the scaled block Schur norm of the part `E` at a rate
`ν ≥ 0` is at most `(2 K₃)⁻¹` — the print's `Δ' - Δ'_π` of (3.10), (3.120) of T. Bałaban, CMP 99
(1985), 389, bounded by the print through (3.131), p. 422; its bound for the actual `E` is not
proved here. THE PRINT'S SETTING, the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420,
on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), for every domain `S = Ω₀ ⊇ Ω₁` separated
from `Sᶜ` by more than one step; only the compression of `E` to the `1`-forms of `S` enters. WEAKER
THAN THE PRINT, FIRST: the plaquettes only, on every plaquette of the torus, in the place of
(3.35); the line sums a READING of `Q_j(U)` of (3.15); the adjoint representation on
`selfAdjoint A`; the volume hypotheses and `L ≥ 3` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The operator of the `1`-forms with the print's averages and a part `E` on a domain with
Dirichlet conditions is bounded below, uniformly**: there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound
after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, `ν`, `E` and
`v` (the threshold `(2 K₃)⁻¹` is bound with `K₃`), such that under the hypotheses of the statement
at `E = 0`, for every rate `ν ≥ 0` and every `E` on the links of the torus with
`𝒩_ν(ℓ E ℓ) ≤ (2 K₃)⁻¹` (`ℓ` the scale), `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, (T_S + E_S) v⟩` on the
`1`-forms of `S`, from
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum` and
`multiscaleOneFormOperator_eq_submatrix_univ_of_supp`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum_on
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ ν : ℝ, 0 ≤ ν →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ)) * E *
            diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ))) : ℝ) ≤ (2 * K₃)⁻¹ →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a +
              E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  have hCad0 : 0 ≤ 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) (selfAdjoint.adjointColour b τ hτ hb) hCad0
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) (by omega : 2 ≤ L) ha
  refine ⟨K₃, max ϱ₀ ϱa, min ε₁ εa, hK₃, lt_min hε₁ hεa,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ
      ν hν E hE v ↦ ?_⟩
  obtain ⟨hϱ0, hϱa⟩ := max_le_iff.1 hϱ
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
        K))))).dist x y : ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hU₀ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa o ho ho' F hF U _ (lt_min hε₁ hεa).le
    (min_le_right _ _) hU
  have hBS := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hKS := (hKa S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx).1
  have hKT := (hKa univ fun x _ ↦ mem_univ x).1
  -- the rows of the line sums of the torus that are not rows of `S` vanish on the `1`-forms of `S`
  have hQT : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ,
        ((Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) :
          Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
            (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) r p.1 = 0 := by
    intro r hr p
    have hT := r.1.2
    have hj : (r.1.1.1.1 : ℕ) = 0 := by
      by_contra hj
      exact hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
        IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
    have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
      have hn : ¬ (r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S) :=
        fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
      simpa only [hj, pow_zero, one_smul, not_or] using hn
    have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rcases p.2 with h' | h'
      · rw [h1] at h'
        exact hends.1 h'
      · rw [h1, h2] at h'
        exact hends.2 h'
    simp only [Matrix.of_apply]
    rw [towerLevelLineSum_entry_eq_zero_of_level_zero b U hj _ _ _ _ hp, Complex.ofReal_zero]
  -- the operator on `S` is the compression of the operator of the torus
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) hgeom hS hsepS
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦ cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) hBS hBT hKS hKT Q _
    (by subst hQ; ext r p; rfl) hQT
  have hinj : Function.Injective (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have hsum := sum_extend_zero hinj v
    (fun (x : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) (w : ℂ) ↦
      (layerScale L k Ω x.1.1.1 ^ 2)⁻¹ * ‖w‖ ^ 2) (fun _ ↦ by simp)
  have h1 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U hU₀ _ rfl ν hν E hE
    (Function.extend (fun w : BondOn S κ ↦
      (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) v 0)
  rw [add_mulVec, dotProduct_add, map_add] at h1
  have hE' : E.submatrix (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) =
      (E.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)).submatrix
        (fun w : BondOn S κ ↦
          (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun w : BondOn S κ ↦
          (⟨w.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    rfl
  rw [hcomp, add_mulVec, dotProduct_add, map_add, star_dotProduct_submatrix_mulVec hinj, hE',
    star_dotProduct_submatrix_mulVec hinj]
  exact hsum.symm.trans_le h1

end LatticeGauge.Multiscale
