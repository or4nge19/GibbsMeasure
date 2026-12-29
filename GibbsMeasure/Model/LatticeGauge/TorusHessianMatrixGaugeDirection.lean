/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrection
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator
public import GibbsMeasure.Model.LatticeGauge.TwistHessianGaugeDirection

/-!
# The Hessian matrix at the gauge directions: `H D = 𝒦`

T. Bałaban, CMP 99 (1985), 389, (3.116)–(3.117), pp. 418–419, in the coordinates of a basis `b`
of `selfAdjoint A` on the links of the torus `(ℤ/n)^ι`. The source's operators are on the
`1`-forms of a domain with Dirichlet conditions on its complement (p. 417); here all links and
all plaquettes of the torus, the torus being the first domain, at unit spacing. No criticality of
the background is assumed anywhere.

* `torusHessianMatrix_mulVec_repr_apply`: on the coordinates of a field `V`, the row `p` of the
  Hessian matrix is the second derivative of the action at `0` in the directions `δ_p b` and `V`.
* `torusHessianMatrix_mulVec_repr_gaugeDirection`: **the matrix row of the linear half of
  (3.117)**: on the coordinates of a gauge direction `D(W) ω`, the row `p` is
  `-S′(0)(c⁽¹⁾(δ_p b, ω))`, `c⁽¹⁾` the cross term of (3.116) (`gaugeChartCross`).
* `torusHessianMatrix_mul_torusDiffMatrix_adjointColour`: **`H D = 𝒦`** as matrices, `D` the
  covariant differences at the colour field `Ad W` (the source's `D`; the gauge direction
  `D(W) ω` is minus it) and `𝒦_{p g} = S′(0)(c⁽¹⁾(δ_p b, δ_g b))`, for a trace `τ` and `b`
  orthonormal for `τ`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- **The Hessian matrix on the coordinates of a field** (the source's operator is on a domain
with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417; here all links of the torus):
for every real functional `τ`, every basis `b` and every field `V`, the row `p` of the Hessian
matrix on the coordinates of `V` is the second derivative at `0` of
`Z ↦ ∑_p τ (1 - U_p (exp (i Z) W))` in the directions `δ_p b` and `V`. -/
theorem torusHessianMatrix_mulVec_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (V : LatticeLink (ι → ZMod n) ι → selfAdjoint A) (p : ((ι → ZMod n) × ι) × κ) :
    (torusHessianMatrix b τ W *ᵥ fun r ↦ ((b.repr (V ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) p =
      ((fderiv ℝ (fderiv ℝ fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField W Z)) 0
          (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) V : ℝ) : ℂ) := by
  have hV : ∑ q : ((ι → ZMod n) × ι) × κ, b.repr (V ⟨q.1.1, q.1.2⟩) q.2 •
      (Pi.single (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod n) ι) (b q.2) :
        LatticeLink (ι → ZMod n) ι → selfAdjoint A) = V := by
    funext l
    obtain ⟨x, μ⟩ := l
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single (x, μ)]
    · simp only [Pi.smul_apply, Pi.single_eq_same]
      exact b.sum_repr (V ⟨x, μ⟩)
    · rintro ⟨y, ν⟩ - hne
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h ↦ hne (Prod.ext
        (congrArg LatticeLink.site h).symm (congrArg LatticeLink.dir h).symm)), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  conv_rhs => rw [← hV]
  simp only [mulVec, dotProduct, torusHessianMatrix_apply, map_sum, map_smul, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- **The matrix row of the linear half of (3.117)** (T. Bałaban, CMP 99 (1985), 389, (3.116)–
(3.117), pp. 418–419; the source's operator is on a domain with Dirichlet conditions, p. 417,
here all links and plaquettes of the torus): for a trace `τ`, every background `W`, every gauge
function `ω` and every row `p = (l, c)`, the Hessian matrix applied to the coordinates of the
gauge direction `D(W) ω` has the entry `-S′(0)(c⁽¹⁾(δ_l b_c, ω))`,
`S(Z) = ∑_p τ (1 - U_p (exp (i Z) W))`,
`c⁽¹⁾(Y, ω)(b) = (i/2) [ω(b₋) + R_b ω(b₊), Y(b)]` (`gaugeChartCross`). No criticality is
assumed. `D(W) ω = ω(b₋) - R_b ω(b₊)` (`gaugeDirection`) is minus the source's `Dλ` (p. 418). -/
theorem torusHessianMatrix_mulVec_repr_gaugeDirection (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (ω : (ι → ZMod n) → selfAdjoint A)
    (p : ((ι → ZMod n) × ι) × κ) :
    (torusHessianMatrix b τ W *ᵥ fun r ↦
        ((b.repr (gaugeDirection (Pi.single · 1) W ω ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) p =
      -((fderiv ℝ (fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField W Z)) 0
          (fun l ↦ selfAdjointPart ℝ (gaugeChartCross (Pi.single · 1) W
            (fun l ↦ ((Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink (ι → ZMod n) ι) (b p.2) :
              LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A))
            (fun x ↦ (ω x : A)) l)) : ℝ) : ℂ) := by
  have hsymm := (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ univ W
    0).contDiffAt.isSymmSndFDerivAt_of_omega
  rw [torusHessianMatrix_mulVec_repr_apply b τ W (gaugeDirection (Pi.single · 1) W ω) p,
    hsymm (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (gaugeDirection (Pi.single · 1) W ω),
    fderiv_fderiv_plaquetteAction_gaugeDirection_apply (Pi.single · 1) τ hτ univ W ω,
    Complex.ofReal_neg]

/-- **`H D = 𝒦`: the Hessian matrix times the covariant differences** (T. Bałaban, CMP 99 (1985),
389, (3.116)–(3.117), pp. 418–419, the linear half of (3.117) in matrix form; the source's
operator is on a domain with Dirichlet conditions, p. 417, here all links and plaquettes of the
torus): for a trace `τ` and a basis `b` orthonormal for `τ`, at every background `W`, with `D`
the covariant differences at the colour field `Ad W` (the source's `D`), the entry of `H D` at
the row `p = (l, c)` and the column `g = (x, a)` is `S′(0)(c⁽¹⁾(δ_l b_c, δ_x b_a))`,
`S(Z) = ∑_p τ (1 - U_p (exp (i Z) W))` and `c⁽¹⁾` the cross term of (3.116) (`gaugeChartCross`).
No criticality is assumed: at a critical background the right side is `0`. -/
theorem torusHessianMatrix_mul_torusDiffMatrix_adjointColour
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) =
      Matrix.of fun p g ↦ ((fderiv ℝ (fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField W Z)) 0
          (fun l ↦ selfAdjointPart ℝ (gaugeChartCross (Pi.single · 1) W
            (fun l ↦ ((Pi.single (⟨p.1.1, p.1.2⟩ : LatticeLink (ι → ZMod n) ι) (b p.2) :
              LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A))
            (fun x ↦ ((Pi.single g.1 (b g.2) : (ι → ZMod n) → selfAdjoint A) x : A)) l)) :
            ℝ) : ℂ) := by
  ext p g
  have hg : (fun r : (ι → ZMod n) × κ ↦ ((b.repr ((Pi.single g.1 (b g.2) :
      (ι → ZMod n) → selfAdjoint A) r.1) r.2 : ℝ) : ℂ)) = Pi.single g 1 := by
    funext r
    by_cases h1 : r.1 = g.1
    · by_cases h2 : r.2 = g.2
      · have : r = g := Prod.ext h1 h2
        subst this
        simp
      · have hr : r ≠ g := fun h ↦ h2 (by rw [h])
        rw [Pi.single_eq_of_ne hr, h1, Pi.single_eq_same, b.repr_self,
          Finsupp.single_eq_of_ne h2]
        simp
    · have hr : r ≠ g := fun h ↦ h1 (by rw [h])
      rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne h1]
      simp
  have hcol : (fun j ↦ torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) j g) =
      -fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (gaugeDirection (Pi.single · 1) W
        (Pi.single g.1 (b g.2)) ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) := by
    funext r
    obtain ⟨⟨x, μ⟩, α⟩ := r
    have h := torusDiffMatrix_adjointColour_mulVec b hτ hb W (Pi.single g.1 (b g.2)) x μ α
    rw [hg, mulVec_single_one] at h
    exact h
  calc (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) p g =
      (torusHessianMatrix b τ W *ᵥ
        fun j ↦ torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) j g) p := rfl
    _ = _ := by
      rw [hcol, mulVec_neg, Pi.neg_apply,
        torusHessianMatrix_mulVec_repr_gaugeDirection b τ hτ W _ p, neg_neg, of_apply]

end LatticeGauge
