/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusHessianMatrixGaugeDirection

/-!
# `Δ'_π` in three terms through `H D = 𝒦`

T. Bałaban, CMP 99 (1985), 389, (3.117)–(3.120), p. 419, and the remark on the third term of
`Δ'_π`, p. 421. The source's operators are on the `1`-forms of a domain with Dirichlet conditions
on its complement (p. 417); here every object is on all links of the torus `(ℤ/n)^ι`, at unit
spacing, the Hessian is the matrix of the action over all plaquettes (`torusHessianMatrix`) and
the gauge function `𝖵` of a `1`-form is ANY matrix from the `1`-forms to the gauge functions of a
set `S` of sites (the source's is `G' R D*`, (3.119); `multiscaleLandauGauge`). No criticality of
the background and no bound on it is assumed: every statement is an identity.

With `D'` the covariant differences at `Ad W` read on the gauge functions of `S` and
`𝒦_{p g} = S′(0)(c⁽¹⁾(δ_p b, δ_g b))` (`torusHessianMatrix_mul_torusDiffMatrix_adjointColour`),
`𝒦'` its columns on `S`:

* `torusHessianMatrix_sub_gaugeComplement_eq`: **`Δ'_π` in three terms** ((3.120) through
  (3.117)): `H - (1 - D' 𝖵)ᴴ H (1 - D' 𝖵) = 𝒦' 𝖵 + (𝒦' 𝖵)ᴴ - (D' 𝖵)ᴴ (𝒦' 𝖵)`; the first two
  terms are the linear half of (3.117), the third its quadratic half, grouped through the second
  difference `D' 𝖵` (`D G' R D*` at the source's `𝖵`, p. 421);
* `Multiscale.hessianGaugeDefect_eq`: the same at `hessianGaugeDefect` (`S` all sites, `𝖵` the
  Landau gauge function `multiscaleLandauGauge`);
* `torusHessianMatrix_gaugeComplement_sub_curl_eq`: the part
  `E = (1 - D' 𝖵)ᴴ H (1 - D' 𝖵) - ½ Cᴴ C` beyond the curl is `Δ' - Δ'_π` with `Δ'_π` in the
  three terms, `Δ' = H - ½ Cᴴ C` (`C` the covariant curl at `Ad W`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The matrix `𝒦_{p g} = S′(0)(c⁽¹⁾(δ_p b, δ_g b))` of the linear half of (3.117). -/
local notation "𝒦[" b ", " τ ", " W "]" =>
  Matrix.of fun (p : ((ι → ZMod n) × ι) × κ) (g : (ι → ZMod n) × κ) ↦
    ((fderiv ℝ (fun Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A ↦
      plaquetteAction (fun μ ↦ Pi.single μ 1) τ univ (twistField W Z)) 0
        (fun l ↦ selfAdjointPart ℝ (gaugeChartCross (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ ((Pi.single (LatticeLink.mk (Prod.fst (Prod.fst p)) (Prod.snd (Prod.fst p)))
            (b (Prod.snd p)) :
            LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A))
          (fun x ↦ ((Pi.single (Prod.fst g) (b (Prod.snd g)) : (ι → ZMod n) → selfAdjoint A) x :
            A)) l)) :
          ℝ) : ℂ)

/-- **`Δ'_π` in three terms** (T. Bałaban, CMP 99 (1985), 389, (3.117), (3.119)–(3.120), p. 419;
the third term as on p. 421; the source's operator is on a domain with Dirichlet conditions,
p. 417, here all links and plaquettes of the torus): for a trace `τ`, a basis `b` orthonormal
for `τ`, every background `W`, every set `S` of sites and EVERY matrix `𝖵` from the `1`-forms to
the gauge functions of `S` (the source's `G' R D*` is one), with `H` the Hessian matrix, `D'` the
covariant differences at `Ad W` on the gauge functions of `S` (the source's `D`) and `𝒦'` the
columns on `S` of `𝒦_{p g} = S′(0)(c⁽¹⁾(δ_p b, δ_g b))`,
`H - (1 - D' 𝖵)ᴴ H (1 - D' 𝖵) = 𝒦' 𝖵 + (𝒦' 𝖵)ᴴ - (D' 𝖵)ᴴ (𝒦' 𝖵)`. The first two terms are the
linear half of (3.117) at `λ = 𝖵 A`, the third is its quadratic half `⟨D λ, 𝒦 λ⟩`, grouped
through the second difference `D' 𝖵`. No criticality and no bound on `W` is assumed. -/
theorem torusHessianMatrix_sub_gaugeComplement_eq (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (S : Finset (ι → ZMod n))
    (V : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (((ι → ZMod n) × ι) × κ) ℂ) :
    torusHessianMatrix b τ W -
        (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val * V)ᴴ * torusHessianMatrix b τ W *
        (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val * V) =
      (𝒦[b, τ, W]).submatrix id Subtype.val * V + ((𝒦[b, τ, W]).submatrix id Subtype.val * V)ᴴ -
        ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val * V)ᴴ * ((𝒦[b, τ, W]).submatrix id Subtype.val * V) := by
  have hH : (torusHessianMatrix b τ W)ᴴ = torusHessianMatrix b τ W :=
    isHermitian_torusHessianMatrix b τ W
  have hK : (𝒦[b, τ, W]).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) =
      torusHessianMatrix b τ W *
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val := by
    rw [← torusHessianMatrix_mul_torusDiffMatrix_adjointColour b hτ hb W]
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, id]
  rw [hK, Matrix.mul_assoc (torusHessianMatrix b τ W)]
  generalize (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
    Subtype.val * V = M
  generalize torusHessianMatrix b τ W = H at hH ⊢
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hH]
  noncomm_ring

/-- **`E = Δ' - Δ'_π` with `Δ'_π` in three terms** (T. Bałaban, CMP 99 (1985), 389, (3.10),
p. 392, (3.117), (3.119)–(3.120), p. 419; the source's operator is on a domain with Dirichlet
conditions, p. 417, here all links and plaquettes of the torus): for a trace `τ`, a basis `b`
orthonormal for `τ`, every background `W`, every set `S` of sites and every matrix `𝖵` from the
`1`-forms to the gauge functions of `S`, the part beyond the curl
`E = (1 - D' 𝖵)ᴴ H (1 - D' 𝖵) - ½ Cᴴ C` is
`(H - ½ Cᴴ C) - (𝒦' 𝖵 + (𝒦' 𝖵)ᴴ - (D' 𝖵)ᴴ (𝒦' 𝖵))`, `C` the covariant curl at `Ad W`, `D'`
and `𝒦'` as in `torusHessianMatrix_sub_gaugeComplement_eq`. At `S` all sites and `𝖵` the Landau
gauge function, `E` is the part whose block norm (or form) is bounded in the premises of the
coercivity of the source's `G⁻¹` ((3.122), p. 420). No bound is stated here. -/
theorem torusHessianMatrix_gaugeComplement_sub_curl_eq (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (S : Finset (ι → ZMod n))
    (V : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (((ι → ZMod n) × ι) × κ) ℂ) :
    (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val * V)ᴴ * torusHessianMatrix b τ W *
        (1 - (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
          Subtype.val * V) -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) =
      (torusHessianMatrix b τ W - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)))) -
        ((𝒦[b, τ, W]).submatrix id Subtype.val * V +
          ((𝒦[b, τ, W]).submatrix id Subtype.val * V)ᴴ -
          ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id
            Subtype.val * V)ᴴ * ((𝒦[b, τ, W]).submatrix id Subtype.val * V)) := by
  rw [← torusHessianMatrix_sub_gaugeComplement_eq b hτ hb W S V]
  exact (sub_sub_sub_cancel_left _ _ _).symm

namespace Multiscale

variable [PartialOrder A] [StarOrderedRing A] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)
  (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **`Δ'_π = H - Δ_π` in three terms** (T. Bałaban, CMP 99 (1985), 389, (3.117),
(3.119)–(3.120), p. 419; the third term as on p. 421; the source's operator is on a domain with
Dirichlet conditions, p. 417, here all links and plaquettes of the torus): for a positive tracial
`τ` and `b` orthonormal for its real part, at the Landau gauge function
`𝖵 = multiscaleLandauGauge univ L k Ω (Ad W) Q' a`,
`hessianGaugeDefect = 𝒦' 𝖵 + (𝒦' 𝖵)ᴴ - (D' 𝖵)ᴴ (𝒦' 𝖵)`, `𝒦_{p g} = S′(0)(c⁽¹⁾(δ_p b, δ_g b))`
at the real part of `τ`, `D'` the covariant differences at `Ad W`. It is the source's object only
at the source's averages (3.15), (3.19) and with the torus as first domain. -/
theorem hessianGaugeDefect_eq :
    hessianGaugeDefect L k Ω b τ htr hb W Q' a =
      (𝒦[b, τᵣ, W]).submatrix id Subtype.val * multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a +
        ((𝒦[b, τᵣ, W]).submatrix id Subtype.val *
          multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a)ᴴ -
        ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val *
          multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a)ᴴ *
          ((𝒦[b, τᵣ, W]).submatrix id Subtype.val *
            multiscaleLandauGauge univ L k Ω (𝒰 W) Q' a) :=
  torusHessianMatrix_sub_gaugeComplement_eq (τ := τᵣ) b
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W univ _

end Multiscale

end LatticeGauge
