/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCoercive
public import GibbsMeasure.Model.LatticeGauge.TowerRegulated

/-!
# The lower bound of `G⁻¹` on a domain from form bounds on the torus; at the Hessian of the action

THE PRINT'S SETTING: the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985),
389, (3.122), p. 420, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), with `Δ = D*D + Δ'`
((3.10), p. 392) and `⟨A, Δ_π A⟩ = ⟨A, Δ A⟩ - ⟨A, Δ'_π A⟩` ((3.120), p. 419). Its part beyond the
operator `T_S` is the compression to the `1`-forms of `S = Ω₀` of the part
`E = 𝖲ᴴ H 𝖲 - ½ Cᴴ C = (H - ½ Cᴴ C) - (H - 𝖲ᴴ H 𝖲)` of the torus (`𝖲 = 1 - D 𝖵`, `𝖵` the Landau
gauge function of the torus), the print's `Δ' - Δ'_π`. A form bound of each of the two parts on
all links of the torus, with the scale weight at the base site of each link, gives the form bound
of `E` on the `1`-forms of every domain: the extension by zero.

* `norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus`: a form bound on the torus restricts
  to the `1`-forms of a domain;
* `norm_star_dotProduct_submatrix_bondOn_sub_mulVec_le_of_torus`: the bounds of `H - Y` and of
  `H - X` give the bound of `(Y - X)↾S`, the constants added;
* `exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_torus`
  (REDUCTION, the premises named first: the torus form bounds of `Δ'_π` and of `Δ'`);
* `exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on` (REDUCTION, the premise
  named first: the torus form bound of `Δ'_π` at the Hessian of the action; then the form bound
  `8 (d - 1) L² ε₁ ∑ ℓ⁻² ‖v‖²` of `Δ'` there).

WEAKER THAN THE PRINT, FIRST: the plaquettes only, on every plaquette of the torus, in the place
of (3.35); the line sums a READING of `Q_j(U)` of (3.15); the adjoint representation on
`selfAdjoint A`; the bound of `Δ'_π` is a premise in the scale form `∑ ℓ⁻² ‖v‖²`, which is not the
form of the print's bound (3.131), p. 422 (it carries `‖D* A‖` and enters the series (3.130), not
a lower bound). NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- **A form bound on the torus restricts to the `1`-forms of a domain** (the print's operators
are on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p. 417;
on the fields supported in `Ω₀` their forms are those of the principal submatrices, (3.26)–(3.27),
p. 395): if `|v* M v| ≤ c ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²` for every `v` on all links of the torus, the
weight at the base site of each link, then `|w* M↾S w| ≤ c ∑ ℓ⁻² ‖w‖²` for every `w` on the
`1`-forms of `S`: the extension of `w` by zero. -/
theorem norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus {n : ℕ} [NeZero n]
    (S : Finset (ι → ZMod n))
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (ℓ : (ι → ZMod n) → ℝ) {c : ℝ}
    (hM : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ, ‖star v ⬝ᵥ (M *ᵥ v)‖ ≤
      c * ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2)
    (w : BondOn S κ → ℂ) :
    ‖star w ⬝ᵥ (M.submatrix Subtype.val Subtype.val *ᵥ w)‖ ≤
      c * ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 := by
  have hinj : Function.Injective (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  have hsum : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2 =
        ∑ x : ((ι → ZMod n) × ι) × κ, (ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := fun v ↦ by
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    rw [div_eq_inv_mul, Finset.mul_sum]
    rfl
  have hext : ∑ x : ((ι → ZMod n) × ι) × κ,
      (ℓ x.1.1 ^ 2)⁻¹ * ‖Function.extend Subtype.val w 0 x‖ ^ 2 =
        ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 :=
    Matrix.sum_mul_norm_sq_extend hinj (fun x ↦ (ℓ x.1.1 ^ 2)⁻¹) w
  rw [Matrix.star_dotProduct_submatrix_mulVec hinj M w, ← hext,
    ← hsum (Function.extend Subtype.val w 0)]
  exact hM _

omit [DecidableEq κ] in
/-- **Two form bounds on the torus give the form bound of a difference on a domain** (the print's
operators are on a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417): if
the forms of `H - Y` and of `H - X` on all links of the torus are bounded by `c₂` and by `c₁`
times `∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`, then the form of `(Y - X)↾S` on the `1`-forms of `S` is
bounded by `(c₁ + c₂) ∑ ℓ⁻² ‖w‖²`, since `Y - X = (H - X) - (H - Y)`. At the Hessian `H`, with
`Y = 𝖲ᴴ H 𝖲` and `X = ½ Cᴴ C`, `Y - X` is the print's `Δ' - Δ'_π` ((3.10), p. 392; (3.120),
p. 419). -/
theorem norm_star_dotProduct_submatrix_bondOn_sub_mulVec_le_of_torus {n : ℕ} [NeZero n]
    (S : Finset (ι → ZMod n))
    (H X Y : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (ℓ : (ι → ZMod n) → ℝ) {c₁ c₂ : ℝ}
    (hY : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ, ‖star v ⬝ᵥ ((H - Y) *ᵥ v)‖ ≤
      c₂ * ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2)
    (hX : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ, ‖star v ⬝ᵥ ((H - X) *ᵥ v)‖ ≤
      c₁ * ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2)
    (w : BondOn S κ → ℂ) :
    ‖star w ⬝ᵥ ((Y - X).submatrix Subtype.val Subtype.val *ᵥ w)‖ ≤
      (c₁ + c₂) * ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 :=
  norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus S (Y - X) ℓ (fun v ↦ by
    rw [← sub_sub_sub_cancel_left X Y H, Matrix.sub_mulVec, dotProduct_sub, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hX v) (hY v))) w

/-- REDUCTION, THE PREMISES NAMED FIRST: the form of `Δ'_π = H - 𝖲ᴴ H 𝖲` (`𝖲 = 1 - D 𝖵`, `𝖵` the
Landau gauge function of the torus; (3.119)–(3.120) of T. Bałaban, CMP 99 (1985), 389, p. 419) on
all links of the torus is bounded by `c₂ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`, and that of
`Δ' = H - ½ Cᴴ C` ((3.10), p. 392) by `c₁ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`, with `c₁ + c₂ ≤ (2 K₃)⁻¹`;
neither bound is proved here (the print bounds `Δ'_π` through (3.131), p. 422, in another form).
THE PRINT'S SETTING, the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122), p. 420, on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ` (p. 417), `Δ_π` built on the gauge function of `S = Ω₀` ((3.119),
p. 419), for every domain `S ⊇ Ω₁` separated from `Sᶜ` by more than one step. WEAKER THAN THE
PRINT, FIRST: the plaquettes only, on every plaquette of the torus, in the place of (3.35); the
line sums a READING of `Q_j(U)` of (3.15); the adjoint representation on `selfAdjoint A`; the
volume hypotheses and `L ≥ 3` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` on a domain with Dirichlet conditions is bounded below, uniformly,
under form bounds of `Δ'_π` and of `Δ'` on the torus**: there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`,
bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q`, `H`,
`c₁`, `c₂` and `v` (the threshold `(2 K₃)⁻¹` is bound with `K₃`), the constants of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_norm_le`, such
that under its hypotheses, for every matrix `H` on the links and all `c₁`, `c₂` with
`c₁ + c₂ ≤ (2 K₃)⁻¹` and the two form bounds, and every `v` on the `1`-forms of `S`,
`∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, G⁻¹↾S v⟩`: the form bound of `E↾S` is
`norm_star_dotProduct_submatrix_bondOn_sub_mulVec_le_of_torus`. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_torus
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
      ∀ H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      ∀ c₁ c₂ : ℝ, c₁ + c₂ ≤ (2 * K₃)⁻¹ →
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ ((H - (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)) *ᵥ v)‖ ≤
          c₂ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ ((H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))) *ᵥ v)‖ ≤
          c₁ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ * H *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) +
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  Subtype.val *
                multiscaleLandauProjection S L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a *
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H0⟩ :=
    exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_norm_le
      (ι := ι) (κ := κ) hL b hτ hb ha
  refine ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S
    hS hsepS Q hQ H c₁ c₂ hc hπ h' v ↦ H0 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU
      S hS hsepS Q hQ H (fun w ↦ ?_) v⟩
  exact (norm_star_dotProduct_submatrix_bondOn_sub_mulVec_le_of_torus S H _ _
    (layerScale L k Ω) hπ h' w).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ ↦ by positivity))

/-- REDUCTION, THE PREMISE NAMED FIRST: at `H` the Hessian of the action (the second derivative
at `0` of `Y ↦ ∑_p τ (1 - U_p (exp (i Y) U))` in the directions `δ_l b_c`: `towerHessianMatrix` at
depth `0` and zero multipliers, reindexed and cast), the form of `Δ'_π = H - 𝖲ᴴ H 𝖲`
((3.119)–(3.120) of T. Bałaban, CMP 99 (1985), 389, p. 419) on all links of the torus is bounded
by `(4 K₃)⁻¹ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`; not proved here, and not the form of the print's bound
(3.131), p. 422. SECOND PREMISE: the form bound of `Δ' = H - ½ Cᴴ C` ((3.10), p. 392) with the
constant `8 (d - 1) L² ε₁`, the conclusion of
`norm_star_dotProduct_hessianCurlDefect_mulVec_le_sum_norm_sq` at `κ₁ = ε₁` (through
`torusHessianMatrix_eq_map_submatrix_towerHessianMatrix`) for `τ` the real part of a positive
tracial functional, whose hypotheses are those of this statement with `ϱ ≥ 4 L`; not applied
here. THE PRINT'S SETTING, the operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of
(3.122), p. 420, on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417), `Δ_π` built on the gauge
function of `S = Ω₀` ((3.119), p. 419), at the Hessian `Δ` of the action, for every domain
`S ⊇ Ω₁` separated from `Sᶜ` by more than one step. WEAKER THAN THE PRINT, FIRST: the plaquettes
only, on every plaquette of the torus, in the place of (3.35); the line sums a READING of `Q_j(U)`
of (3.15); the adjoint representation on `selfAdjoint A`; the volume hypotheses and `L ≥ 3` of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`. NO
PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The print's operator `G⁻¹` at the Hessian of the action on a domain with Dirichlet conditions
is bounded below, uniformly, under the two form bounds**: there are `K₃ > 0`, `ϱ₀` and `ε₁ > 0`,
bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q` and
`v` (the thresholds `(4 K₃)⁻¹` and `8 (d - 1) L² ε₁ ≤ (4 K₃)⁻¹` bound with them), such that under
the hypotheses of
`exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_torus` and
the two form bounds, for every `v` on the `1`-forms of `S`,
`∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, G⁻¹↾S v⟩`: that statement at `c₁ = 8 (d - 1) L² ε₁`,
`c₂ = (4 K₃)⁻¹`, with `ε₁` shrunk. -/
theorem exists_sum_mul_norm_sq_le_re_gaugeComplement_towerHessianMatrix_on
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
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ ((((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) - (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ *
              ((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauGauge univ L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)) *ᵥ v)‖ ≤
          (4 * K₃)⁻¹ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      (∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star v ⬝ᵥ ((((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *
                covariantCurlMatrix (Pi.single · 1)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))) *ᵥ v)‖ ≤
          8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε₁ *
            ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ (((1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a)ᴴ *
              ((towerHessianMatrix b τ univ U 0 0).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (⟨p.1.1, p.1.2⟩, p.2))).map
                  (algebraMap ℝ ℂ) *
              (1 - (torusDiffMatrix (fun l ↦
                selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
                multiscaleLandauGauge S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a) +
              (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix id
                  Subtype.val *
                multiscaleLandauProjection S L k Ω
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
                  (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                    (selfAdjoint.adjointColour b τ hτ hb))) a *
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))).submatrix
                  id Subtype.val)ᴴ +
              Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H0⟩ :=
    exists_sum_mul_norm_sq_le_re_gaugeComplement_gaugeAverage_towerLevelLineSum_on_of_torus
      (ι := ι) (κ := κ) hL b hτ hb ha
  have hd : (0 : ℝ) ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by positivity
  have key : ∀ x ε : ℝ, 0 ≤ x → 0 ≤ ε → ε ≤ (4 * K₃ * (x + 1))⁻¹ → x * ε ≤ (4 * K₃)⁻¹ := by
    intro x ε hx hε0 hε
    have h1 : 0 < x + 1 := by linarith
    calc x * ε ≤ (x + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε0
      _ ≤ (x + 1) * (4 * K₃ * (x + 1))⁻¹ := mul_le_mul_of_nonneg_left hε h1.le
      _ = (4 * K₃)⁻¹ := by
        rw [mul_inv (4 * K₃) (x + 1), mul_comm, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
  have hε₂ : 0 < (4 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos four_pos hK₃) (by positivity))
  have hc : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      min ε₁ (4 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ +
        (4 * K₃)⁻¹ ≤ (2 * K₃)⁻¹ := by
    have h1 := key _ _ hd (le_min hε₁.le hε₂.le) (min_le_right _ _)
    have h2 : (4 * K₃)⁻¹ + (4 * K₃)⁻¹ = (2 * K₃)⁻¹ := by
      rw [mul_inv, mul_inv]
      ring
    linarith
  refine ⟨K₃, ϱ₀, min ε₁ (4 * K₃ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹,
    hK₃, lt_min hε₁ hε₂, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS
      hsepS Q hQ hπ h' v ↦ H0 N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U
        (fun p ↦ (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
        S hS hsepS Q hQ _ _ _ hc hπ h' v⟩

end LatticeGauge.Multiscale
