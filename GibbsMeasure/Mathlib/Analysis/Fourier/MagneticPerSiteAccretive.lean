/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticPerSite
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticLogDet
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SaddleDeterminant

/-!
# The per-site log-determinant of one accretive family

The constant-curvature coefficient of `MagneticPerSite` compares two families of kernels along
the segment between their jets, and asks for invertible symbols along that segment. For ONE
family `h(s)` measured against the identity kernel `δ₀`, the per-site quantity on the torus is
`N^{-d} log |det T_N(h(s))|`, and the segment condition follows from two properties of the symbol
of order zero alone: it is invertible, and it is accretive, `Re ⟨v, ĥ(κ) v⟩ ≥ 0`. No
self-adjointness is asked: the saddle-point matrix `[[A, Qᴴ], [-Q, 0]]` of a constrained form with
an accretive corner `A` is accretive
(`Matrix.re_star_dotProduct_fromBlocks_conjTranspose_neg_zero_mulVec`), and it is not Hermitian
when `Q ≠ 0` (`Matrix.eq_zero_of_isHermitian_fromBlocks_conjTranspose_neg_zero`).

* `hasTwistedJet_single_zero_one`, `hasTwistedJet_const`: the unit family has the unit jet and a
  constant finitely supported family `k` has the jet `(k, 0, 0)`, with remainder `0`;
* `isUnit_symbT_segment_one`: **invertibility along the segment from the identity**: the
  symbols `(1 - t) + t Ĵ(κ)` are invertible for `0 ≤ t ≤ 1` when `Ĵ(κ)` is invertible and
  accretive (strictly accretive with constant `1 - t` for `t < 1`);
* `HasTwistedJet.exists_isUnit_segment_one`: **the segment from `1` in the weighted twisted
  algebra**: for a family with a jet whose symbol of order zero is invertible and accretive, the
  elements `(1 - t) 1 + t h(s)` of `TwistedL1 (expL1 ε')` of the phase `s θ` are units for
  `|s| ≤ s₀`, with `‖((1 - t) 1 + t h(s))⁻¹ (h(s) - 1)‖ ≤ Y` uniformly in `s` and `t`: the
  hypotheses of `TwistedL1.det_torusHom_eq` from `1` to `h(s)`;
  `HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks`: the same when the symbol
  is, after a relabelling, the saddle-point matrix of an accretive form and a constraint `Q` with
  `Q Qᴴ` invertible whose augmented form is strictly accretive;
  `exists_fromBlocks_symbT_saddle_unit`, `exists_isUnit_segment_one_saddle_unit`: its
  hypotheses hold together at a kernel on `Unit ⊕ Unit` whose symbol varies with the momentum;
  `exists_fromBlocks_symbT_saddle_augmented`, `exists_isUnit_segment_one_saddle_augmented`: the
  same at a kernel whose corner is accretive and is `0` at every momentum with `κ·v = π`, where
  only its augmented form is strictly accretive;
* `torusLogDetPerSite_single_zero_one`: against the identity the per-site difference is
  `N^{-d} log |det T_N(k)|`;
* `HasTwistedJet.curvatureCoeff_single_zero_one_eq`: **the constant-curvature coefficient of one
  accretive family** is the real part of the regulator transgression from the unit jet;
  `HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one`: the second symmetric
  difference that defines it converges to that value along the quantized fluxes;
* `symbT_laplaceKernel_add_smul`, `curvatureCoeff_laplaceKernel_add_smul_eq`: **the massive
  lattice Laplacian** `Δ + m`, `m > 0`, on `ℤ^ι` with a phase of rational direction: its symbol
  is `(ε(κ) + m) · 1`, and the coefficient of `s²` of its per-site log-determinant along the
  quantized tori and fluxes equals the real part of the transgression, the second symmetric
  difference converging to it (`tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul`)
  (`isUnit_symbT_laplaceKernel_add_smul`,
  `re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg`: its symbol is invertible and
  accretive). Here every hypothesis of `HasTwistedJet.curvatureCoeff_eq` holds together, at a
  constant kernel into which the flux enters through the phase of the periodization alone.
  Not proved: that this coefficient is nonzero.

Searched: Mathlib at the pin (no per-site determinant limits); open Mathlib pull requests
(accretive matrices as a predicate: #46486, not used here); the carrier:
`HasTwistedJet.curvatureCoeff_eq`, `nhdsWithin_quantizedFluxes_neBot` (`MagneticPerSite`),
`TJet.one`, `TJet.ofKJet`, `TJet.hasExpMoments_ofKJet`, `IsExpFamily.exists_hasTwistedJet`
(`MagneticTwistedJacobi`: jets of exponential families, by existence, not the constant jet as a
term), `Matrix.isUnit_det_of_mul_re_le` (`AccretiveInverse`), `laplaceKernel`,
`symb_laplaceKernel` (`MagneticLogDet`); no statement of the segment condition from accretivity
and no instance of `HasTwistedJet.curvatureCoeff_eq`. For the segment in the twisted algebra:
`HasTwistedJet.exists_inverse_segment`, `HasTwistedJet.exists_jacobi_expansion`,
`TJet.norm_ofKernel_eval_le` (`MagneticTwistedJacobi`: the units and the bounds, used; no
statement in the form of the hypotheses of `TwistedL1.det_torusHom_eq` from `1`).
-/

@[expose] public section

open Complex Filter Topology
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- **The unit family has the unit jet**: the constant family `δ₀` has the jet `TJet.one` with
remainder `0`, at every rate. -/
theorem hasTwistedJet_single_zero_one (ε : ℝ≥0) :
    HasTwistedJet ε (fun _ : ℝ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
      (TJet.one : TJet ι n) 0 where
  hasExpMoments := ⟨expMoments_finsupp _,
    by simpa [TJet.one] using expMoments_finsupp (ε := ε) (0 : (ι → ℤ) →₀ Matrix n n ℂ),
    by simpa [TJet.one] using expMoments_finsupp (ε := ε) (0 : (ι → ℤ) →₀ Matrix n n ℂ)⟩
  wSummable _ _ := wSummable_finsupp _
  norm_sub_le s _ := by
    have e : (TJet.one : TJet ι n).eval s = ⇑(Finsupp.single 0 1) := by
      simp [TJet.eval, TJet.one]
    rw [e, sub_self, zero_mul]
    simp [momentNorm]

omit [DecidableEq ι] in
/-- **Invertibility along the segment from the identity to an accretive symbol**: if the symbol
of order zero of a jet is invertible and accretive (`Re ⟨v, Ĵ(κ) v⟩ ≥ 0`) at every momentum, the
symbols `(1 - t) + t Ĵ(κ)` of the segment from the unit jet are invertible for `0 ≤ t ≤ 1`: for
`t < 1` they are strictly accretive with constant `1 - t`. -/
theorem isUnit_symbT_segment_one {J : TJet ι n} (hJ : Summable fun v ↦ ‖J.k₀ v‖)
    (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hacc : ∀ κ (v : n → ℂ), 0 ≤ (star v ⬝ᵥ (symbT J.k₀ κ *ᵥ v)).re) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment TJet.one J t).k₀ κ) := by
  intro t ht κ
  have hk : (TJet.segment TJet.one J t).k₀ =
      ((1 - t : ℝ) : ℂ) • ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) +
        ((t : ℝ) : ℂ) • J.k₀ := rfl
  have hs : symbT (TJet.segment TJet.one J t).k₀ κ =
      ((1 - t : ℝ) : ℂ) • (1 : Matrix n n ℂ) + ((t : ℝ) : ℂ) • symbT J.k₀ κ := by
    rw [hk, symbT_add (summable_norm_smul _ (expMoments_finsupp (ε := 0)
      (Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))).summable_norm)
      (summable_norm_smul _ hJ), symbT_smul, symbT_smul, symbT_single_zero_one]
  rw [hs]
  obtain rfl | h1 := eq_or_lt_of_le ht.2
  · simpa using hu κ
  · refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_mul_re_le (c := 1 - t)
      (by linarith) fun v ↦ ?_)
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    linarith [mul_nonneg ht.1 (hacc κ v)]

/-- **The per-site log-determinant against the identity**: for the reference kernel `δ₀` the
per-site difference on the torus is `N^{-d} log |det T_N(k)|`. -/
theorem torusLogDetPerSite_single_zero_one {N : ℕ} [NeZero N]
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (k : (ι → ℤ) → Matrix n n ℂ) :
    torusLogDetPerSite N θ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) k =
      ((N : ℝ) ^ Fintype.card ι)⁻¹ * Real.log ‖(magneticPeriodize N θ k).det‖ := by
  rw [torusLogDetPerSite_eq, magneticPeriodize_single_zero_one, Matrix.det_one, norm_one,
    Real.log_one, sub_zero]

/-- **The constant-curvature coefficient of one accretive family**: for a family `h(s)` with a
second-order jet `J` whose symbol of order zero is invertible and accretive at every momentum,
the coefficient of `s²` of the per-site limit of `N^{-d} log |det T_N(h(s))|` along the quantized
tori and fluxes (`curvatureCoeff` against the identity kernel) is the real part of the regulator
transgression from the unit jet to `J`. The invertibility along the segment required by
`HasTwistedJet.curvatureCoeff_eq` is `isUnit_symbT_segment_one`. -/
theorem HasTwistedJet.curvatureCoeff_single_zero_one_eq {Θ : ι → ι → ℝ} {ε : ℝ≥0} (hε : 0 < ε)
    {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ} (hh : HasTwistedJet ε h J B)
    (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hacc : ∀ κ (v : n → ℂ), 0 ≤ (star v ⬝ᵥ (symbT J.k₀ κ *ᵥ v)).re)
    [(𝓝[quantizedFluxes ι Θ] (0 : ℝ)).NeBot] :
    curvatureCoeff Θ (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) h =
      (MagneticSymbol.regulatorTransgression Θ 0 (TJet.one : TJet ι n).symb J.symb).re :=
  (hasTwistedJet_single_zero_one ε).curvatureCoeff_eq hε hh
    (isUnit_symbT_segment_one hh.hasExpMoments.exp₀.summable_norm hu hacc)

/-- **The second symmetric difference of one accretive family converges**: for a family `h(s)`
with a second-order jet `J` whose symbol of order zero is invertible and accretive at every
momentum, the second symmetric difference in `s` of the per-site log-determinant difference
against the identity kernel tends, along the quantized fluxes, to the real part of the regulator
transgression from the unit jet to `J`
(`HasTwistedJet.tendsto_perSiteLogDet_secondDifference` with `isUnit_symbT_segment_one`). -/
theorem HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one {Θ : ι → ι → ℝ}
    {ε : ℝ≥0} (hε : 0 < ε) {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ}
    (hh : HasTwistedJet ε h J B) (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hacc : ∀ κ (v : n → ℂ), 0 ≤ (star v ⬝ᵥ (symbT J.k₀ κ *ᵥ v)).re) :
    Tendsto (fun s ↦
      (perSiteLogDet (s • intPhase Θ) ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) (h s) +
          perSiteLogDet ((-s) • intPhase Θ) ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
            (h (-s)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ)
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) (h 0)) / (2 * s ^ 2))
      (𝓝[quantizedFluxes ι Θ] 0)
      (𝓝 (MagneticSymbol.regulatorTransgression Θ 0 (TJet.one : TJet ι n).symb J.symb).re) :=
  (hasTwistedJet_single_zero_one ε).tendsto_perSiteLogDet_secondDifference hε hh
    (isUnit_symbT_segment_one hh.hasExpMoments.exp₀.summable_norm hu hacc)

omit [DecidableEq ι] in
/-- **A constant family has the constant jet**: a finitely supported kernel `k` that does not
depend on the field has the jet `(k, 0, 0)` with remainder `0`, at every rate. The field then
enters its magnetic periodizations through the phase alone. -/
theorem hasTwistedJet_const (ε : ℝ≥0) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    HasTwistedJet ε (fun _ : ℝ ↦ ⇑k) (TJet.ofKJet ⟨k, 0, 0⟩) 0 where
  hasExpMoments := TJet.hasExpMoments_ofKJet _
  wSummable _ _ := wSummable_finsupp _
  norm_sub_le s _ := by
    have e : (TJet.ofKJet (⟨k, 0, 0⟩ : KJet ι n)).eval s = ⇑k := by
      simp [TJet.eval, TJet.ofKJet]
    rw [e, sub_self, zero_mul]
    simp [momentNorm]

omit [Fintype n] in
/-- **The symbol of the massive lattice Laplacian** `Δ + m`: `(ε(κ) + m) · 1`,
`ε(κ) = ∑_μ 4 sin² (κ_μ / 2)`. -/
theorem symbT_laplaceKernel_add_smul (m : ℝ) (κ : ι → ℝ) :
    symbT ⇑(laplaceKernel ι n + (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) κ =
      ((latticeLaplaceSymbol κ + m : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [symbT_finsupp, symb_add, symb_laplaceKernel, ← symbT_finsupp, Finsupp.coe_smul,
    symbT_smul, symbT_single_zero_one, ← add_smul, Complex.ofReal_add]

/-- The symbol of the massive lattice Laplacian `Δ + m`, `m > 0`, is invertible at every
momentum. -/
theorem isUnit_symbT_laplaceKernel_add_smul {m : ℝ} (hm : 0 < m) (κ : ι → ℝ) :
    IsUnit (symbT ⇑(laplaceKernel ι n +
      (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) κ) := by
  have hpos : 0 < latticeLaplaceSymbol κ + m := by linarith [latticeLaplaceSymbol_nonneg κ]
  rw [symbT_laplaceKernel_add_smul, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
    Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.2 (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hpos.ne'))

/-- The symbol of the massive lattice Laplacian `Δ + m`, `m > 0`, is accretive at every
momentum: `Re ⟨v, (ε(κ) + m) v⟩ = (ε(κ) + m) ‖v‖² ≥ 0`. -/
theorem re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg {m : ℝ} (hm : 0 < m)
    (κ : ι → ℝ) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ (symbT ⇑(laplaceKernel ι n +
      (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) κ *ᵥ v)).re := by
  have hpos : 0 < latticeLaplaceSymbol κ + m := by linarith [latticeLaplaceSymbol_nonneg κ]
  rw [symbT_laplaceKernel_add_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_nonneg hpos.le (Matrix.re_star_dotProduct_self_nonneg v)

/-- **The diamagnetic coefficient of the massive lattice Laplacian is a number**: for `m > 0`
and a phase `Θ` with `c Θ` integral for some `c ≠ 0`, the coefficient of `s²` along the quantized
fluxes (`curvatureCoeff`) of the per-site log-determinant difference of `Δ + m` against the
identity kernel equals the real part of the regulator transgression from the unit jet to the
constant jet of `Δ + m`; the second symmetric difference that defines it converges
(`tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul`).
All hypotheses of `HasTwistedJet.curvatureCoeff_eq` hold
together here: the kernel does not depend on the field (`hasTwistedJet_const`), the symbol
`(ε(κ) + m) · 1` is invertible and accretive (`isUnit_symbT_laplaceKernel_add_smul`,
`re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg`), and the quantized
fluxes accumulate at `0` (`nhdsWithin_quantizedFluxes_neBot`). The flux enters the determinants
through the phase of the periodization alone. That the coefficient is nonzero is not proved. -/
theorem curvatureCoeff_laplaceKernel_add_smul_eq {m : ℝ} (hm : 0 < m) {Θ : ι → ι → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hΘ : ∀ a b, ∃ z : ℤ, c * Θ a b = z) :
    curvatureCoeff Θ (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)))
        (fun _ ↦ ⇑(laplaceKernel ι n +
          (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) =
      (MagneticSymbol.regulatorTransgression Θ 0 (TJet.one : TJet ι n).symb
        (TJet.ofKJet ⟨laplaceKernel ι n +
          (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ), 0, 0⟩).symb).re := by
  have := nhdsWithin_quantizedFluxes_neBot (ι := ι) hc hΘ
  exact HasTwistedJet.curvatureCoeff_single_zero_one_eq one_pos (hasTwistedJet_const 1 _)
    (isUnit_symbT_laplaceKernel_add_smul hm)
    (re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg hm)

/-- **The second symmetric difference of the massive lattice Laplacian converges**: for `m > 0`
and every phase `Θ`, the second symmetric difference in `s` of the per-site log-determinant
difference of `Δ + m` against the identity kernel tends, along the quantized fluxes, to the real
part of the regulator transgression from the unit jet to the constant jet of `Δ + m`
(`HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one`). -/
theorem tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul {m : ℝ} (hm : 0 < m)
    (Θ : ι → ι → ℝ) :
    Tendsto (fun s ↦
      (perSiteLogDet (s • intPhase Θ) ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
            ⇑(laplaceKernel ι n + (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) +
          perSiteLogDet ((-s) • intPhase Θ) ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
            ⇑(laplaceKernel ι n + (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) -
        2 * perSiteLogDet ((0 : ℝ) • intPhase Θ)
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))
          ⇑(laplaceKernel ι n + (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ))) /
        (2 * s ^ 2))
      (𝓝[quantizedFluxes ι Θ] 0)
      (𝓝 (MagneticSymbol.regulatorTransgression Θ 0 (TJet.one : TJet ι n).symb
        (TJet.ofKJet ⟨laplaceKernel ι n +
          (m : ℂ) • Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ), 0, 0⟩).symb).re) :=
  HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one one_pos
    (hasTwistedJet_const 1 _) (isUnit_symbT_laplaceKernel_add_smul hm)
    (re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg hm)

omit [DecidableEq ι] in
/-- **The segment from the identity to a family with an invertible accretive flat symbol
consists of units, uniformly**: for a family `h(s)` with a second-order jet `J` of rate `ε > 0`
whose symbol of order zero is invertible and accretive (`Re ⟨v, Ĵ(κ) v⟩ ≥ 0`) at every momentum,
there are a rate `ε' ∈ (0, ε]`, a field bound `s₀ > 0` and a bound `Y` such that for `|s| ≤ s₀`
and `t ∈ [0, 1]` the element `X_t = (1 - t) 1 + t X`, `X = h(s)` in the weighted twisted algebra
`TwistedL1 (expL1 ε')` of the phase `s θ`, `θ = intPhase Θ`, is a unit with
`‖X_t⁻¹ (X - 1)‖ ≤ Y`: the hypotheses of `TwistedL1.det_torusHom_eq` from `1` to `X`, with `Y`
independent of `s` and `t` (`HasTwistedJet.exists_inverse_segment` from the unit jet,
`hasTwistedJet_single_zero_one`, `isUnit_symbT_segment_one`, `TJet.norm_ofKernel_eval_le`). -/
theorem HasTwistedJet.exists_isUnit_segment_one (Θ : ι → ι → ℝ) {ε : ℝ≥0} (hε : 0 < ε)
    {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ} (hh : HasTwistedJet ε h J B)
    (hu : ∀ κ, IsUnit (symbT J.k₀ κ))
    (hacc : ∀ κ (v : n → ℂ), 0 ≤ (star v ⬝ᵥ (symbT J.k₀ κ *ᵥ v)).re) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ ∃ s₀ > 0, ∃ Y : ℝ, ∀ s, |s| ≤ s₀ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)) ∧
        ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel (h s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)) *
          ((TwistedL1.ofKernel (h s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) - 1)‖ ≤ Y := by
  classical
  obtain ⟨ε', hε'0, hε'ε, s₀, hs₀, N, C, H⟩ := HasTwistedJet.exists_inverse_segment Θ hε
    (hasTwistedJet_single_zero_one ε) hh
    (isUnit_symbT_segment_one hh.hasExpMoments.exp₀.summable_norm hu hacc)
  have hh' := hh.mono hε'ε
  have hJN : ∀ a, momentNorm ε' 0 (J.comp a) ≤ N := fun a ↦ by
    have h1 := ((H 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1 a 0 (by norm_num)).1
    have e : (TJet.segment (TJet.one : TJet ι n) J 1).comp a = J.comp a := by
      rw [TJet.segment_comp]
      simp
    rwa [e] at h1
  refine ⟨ε', hε'0, hε'ε, min s₀ 1, lt_min hs₀ one_pos, C * (B + 3 * N + 1),
    fun s hs t ht ↦ ?_⟩
  have hs₀' : |s| ≤ s₀ := hs.trans (min_le_left _ _)
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  have hw := hh'.wSummable s hs1
  obtain ⟨hU, hC, -⟩ := (H t ht).2.2.2.2 s hs₀'
  have hx : (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) •
      ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) + ((t : ℝ) : ℂ) • h s) :
        TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) =
      ((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • TwistedL1.ofKernel (h s) := by
    rw [TwistedL1.ofKernel_add ((wSummable_finsupp _).smul _) (hw.smul _),
      TwistedL1.ofKernel_smul _ (wSummable_finsupp _), TwistedL1.ofKernel_smul _ hw,
      TwistedL1.ofKernel_single_zero_one]
  rw [hx] at hU hC
  refine ⟨hU, ?_⟩
  have hX : ‖(TwistedL1.ofKernel (h s) :
      TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)‖ ≤ B + 3 * N := by
    have h1 := hh'.norm_ofKernel_sub_le (θ := s • intPhase Θ) hs1
    have h2 := TJet.norm_ofKernel_eval_le (θ := s • intPhase Θ)
      (hh.hasExpMoments.mono hε'ε) hJN hs1
    have h3 : B * |s| ^ 3 ≤ B :=
      mul_le_of_le_one_right hh.nonneg (pow_le_one₀ (abs_nonneg s) hs1)
    calc ‖(TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)‖ =
          ‖(TwistedL1.ofKernel (h s) - TwistedL1.ofKernel (J.eval s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) +
            TwistedL1.ofKernel (J.eval s)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ B + 3 * N := by linarith
  have h1 : ‖(1 : TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)‖ ≤ 1 :=
    TwistedL1.norm_one_le_of_apply_zero (by simp [SubmulWeight.expL1_apply])
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  calc _ ≤ ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n))‖ *
        ‖(TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) - 1‖ := norm_mul_le _ _
    _ ≤ C * (B + 3 * N + 1) := by
        refine mul_le_mul hC ((_root_.norm_sub_le _ _).trans ?_) (norm_nonneg _) hC0
        linarith

omit [DecidableEq ι] in
/-- **The segment from the identity to a family with a saddle flat symbol consists of units,
uniformly**: as in `HasTwistedJet.exists_isUnit_segment_one`, for a family `h(s)` with values in
the matrices on `n` whose symbol of order zero is, at every momentum `κ` and after a relabelling
`e : n ≃ m ⊕ p`, the saddle-point matrix `[[A, Qᴴ], [-Q, 0]]` of an accretive form `A`
(`Re ⟨v, A v⟩ ≥ 0`) and a constraint `Q` with `Q Qᴴ` invertible, whose augmented form
`A + Qᴴ S Q` is strictly accretive for some `S`: the symbol is then invertible and accretive
(`Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero`,
`Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks`), and the segment from `1` to
`h(s)` consists of units for small `s`, with a bound `Y` uniform in `s` and `t`. -/
theorem HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks (Θ : ι → ι → ℝ)
    {ε : ℝ≥0} (hε : 0 < ε) {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (e : n ≃ m ⊕ p) {h : ℝ → (ι → ℤ) → Matrix n n ℂ} {J : TJet ι n} {B : ℝ}
    (hh : HasTwistedJet ε h J B)
    (hJ : ∀ κ, ∃ (A : Matrix m m ℂ) (Q : Matrix p m ℂ) (S : Matrix p p ℂ) (c : ℝ), 0 < c ∧
      Matrix.reindex e e (symbT J.k₀ κ) = Matrix.fromBlocks A Qᴴ (-Q) 0 ∧
      (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
      (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ v)).re) ∧
      IsUnit (Q * Qᴴ).det) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ ∃ s₀ > 0, ∃ Y : ℝ, ∀ s, |s| ≤ s₀ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel (h s) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)) ∧
        ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel (h s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n)) *
          ((TwistedL1.ofKernel (h s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) - 1)‖ ≤ Y := by
  classical
  exact HasTwistedJet.exists_isUnit_segment_one Θ hε hh
    (fun κ ↦ (hJ κ).elim fun _ hA ↦ hA.elim fun _ hQ ↦ hQ.elim fun _ hS ↦ hS.elim fun _ hc ↦
      Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero e hc.1 hc.2.1 hc.2.2.2.1
        hc.2.2.2.2)
    (fun κ v ↦ (hJ κ).elim fun _ hA ↦ hA.elim fun _ hQ ↦ hQ.elim fun _ hS ↦ hS.elim fun _ hc ↦
      Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks e hc.2.1 hc.2.2.1 v)

omit [DecidableEq ι] in
open scoped ComplexOrder in
/-- **Witness of the saddle hypothesis of
`HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` at a symbol that varies with
the momentum**: on the fibre `Unit ⊕ Unit`, the kernel `δ₀ [[2, 1], [-1, 0]] + δ_v [[1, 0], [0, 0]]`
has at `κ` the symbol `[[2 + e^{-iκ·v}, 1], [-1, 0]]`, the saddle-point matrix of the form
`A = 2 + e^{-iκ·v}` (accretive, and strictly accretive with `c = 1` since `Re A ≥ 1`; not
Hermitian when `κ·v ∉ πℤ`) and of the constraint `Q = 1`, with `Q Qᴴ = 1`. -/
theorem exists_fromBlocks_symbT_saddle_unit (v : ι → ℤ) (κ : ι → ℝ) :
    ∃ (A : Matrix Unit Unit ℂ) (Q : Matrix Unit Unit ℂ) (S : Matrix Unit Unit ℂ) (c : ℝ), 0 < c ∧
      Matrix.reindex (Equiv.refl (Unit ⊕ Unit)) (Equiv.refl (Unit ⊕ Unit))
        (symbT ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix Unit Unit ℂ))
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) κ) =
        Matrix.fromBlocks A Qᴴ (-Q) 0 ∧
      (∀ w, 0 ≤ (star w ⬝ᵥ (A *ᵥ w)).re) ∧
      (∀ w, c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ w)).re) ∧
      IsUnit (Q * Qᴴ).det := by
  set x : ℝ := dotInt κ v with hx
  set z : ℂ := exp (-(x : ℂ) * I) with hz
  have h0 : dotInt κ 0 = 0 := by simp [dotInt]
  have hzre : z.re = Real.cos (-x) := by
    rw [hz, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re]
  have hre : 1 ≤ (2 + z).re := by
    have h1 := Real.neg_one_le_cos (-x)
    have h2 : (2 : ℂ).re = 2 := by norm_num
    rw [Complex.add_re, hzre, h2]
    linarith
  have hacc (w : Unit → ℂ) : (star w ⬝ᵥ (((2 + z) • (1 : Matrix Unit Unit ℂ)) *ᵥ w)).re =
      (2 + z).re * (star w ⬝ᵥ w).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      ← (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg w)).2, mul_zero, sub_zero]
  refine ⟨(2 + z) • 1, 1, 0, 1, one_pos, ?_, fun w ↦ ?_, fun w ↦ ?_, ?_⟩
  · rw [Matrix.reindex_refl_refl, symbT_finsupp, symb_add, symb_single, symb_single]
    simp only [monoSymbol, h0, ← hx, ← hz, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero,
      add_zero, Matrix.conjTranspose_one, ← add_smul]
  · rw [hacc]
    exact mul_nonneg (zero_le_one.trans hre) (Matrix.re_star_dotProduct_self_nonneg w)
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, hacc, one_mul]
    exact le_mul_of_one_le_left (Matrix.re_star_dotProduct_self_nonneg w) hre
  · rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.det_one]
    exact isUnit_one

omit [DecidableEq ι] in
/-- **Joint witness of `HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks`**: for
every phase `Θ` and every `v`, the constant family of the kernel
`δ₀ [[2, 1], [-1, 0]] + δ_v [[1, 0], [0, 0]]` on the fibre `Unit ⊕ Unit` has the jet of rate `1`
(`hasTwistedJet_const`) and, at every momentum, the saddle symbol with an accretive corner that
varies with the momentum (`exists_fromBlocks_symbT_saddle_unit`): all hypotheses hold together, and
the segment from `1` to the kernel consists of units of `TwistedL1 (expL1 ε') (s • intPhase Θ)`
for `|s| ≤ s₀`, with `‖X_t⁻¹ (X - 1)‖ ≤ Y`. The flux enters through the phase alone. -/
theorem exists_isUnit_segment_one_saddle_unit (Θ : ι → ι → ℝ) (v : ι → ℤ) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ 1 ∧ ∃ s₀ : ℝ, s₀ > 0 ∧ ∃ Y : ℝ, ∀ s : ℝ, |s| ≤ s₀ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix Unit Unit ℂ))
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit))) ∧
        ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix Unit Unit ℂ))
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit))) *
          ((TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks ((2 : ℂ) • (1 : Matrix Unit Unit ℂ))
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit)) - 1)‖ ≤ Y := by
  classical
  exact HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks Θ one_pos
    (Equiv.refl (Unit ⊕ Unit)) (hasTwistedJet_const 1 _)
    (fun κ ↦ exists_fromBlocks_symbT_saddle_unit v κ)

omit [DecidableEq ι] in
open scoped ComplexOrder in
/-- **Witness of the saddle hypothesis of
`HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` that needs the augmentation**:
on the fibre `Unit ⊕ Unit`, the kernel `δ₀ [[1, 1], [-1, 0]] + δ_v [[1, 0], [0, 0]]` has at `κ`
the symbol `[[1 + e^{-iκ·v}, 1], [-1, 0]]`, the saddle-point matrix of the form
`A = (1 + e^{-iκ·v}) • 1` and of the constraint `Q = 1`, with `Q Qᴴ = 1`. The corner is accretive
(`Re A = 1 + cos (κ·v) ≥ 0`) and is `0` at the momenta with `κ·v = π`, where it is not strictly
accretive; its augmented form `A + Qᴴ S Q = (2 + e^{-iκ·v}) • 1` at `S = 1` is strictly accretive
with `c = 1`. -/
theorem exists_fromBlocks_symbT_saddle_augmented (v : ι → ℤ) (κ : ι → ℝ) :
    ∃ (A : Matrix Unit Unit ℂ) (Q : Matrix Unit Unit ℂ) (S : Matrix Unit Unit ℂ) (c : ℝ), 0 < c ∧
      Matrix.reindex (Equiv.refl (Unit ⊕ Unit)) (Equiv.refl (Unit ⊕ Unit))
        (symbT ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) κ) =
        Matrix.fromBlocks A Qᴴ (-Q) 0 ∧
      (∀ w, 0 ≤ (star w ⬝ᵥ (A *ᵥ w)).re) ∧
      (∀ w, c * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ ((A + Qᴴ * S * Q) *ᵥ w)).re) ∧
      IsUnit (Q * Qᴴ).det ∧
      A = (1 + exp (-((dotInt κ v : ℝ) : ℂ) * I)) • (1 : Matrix Unit Unit ℂ) ∧
      (dotInt κ v = Real.pi → A = 0) := by
  set x : ℝ := dotInt κ v with hx
  set z : ℂ := exp (-(x : ℂ) * I) with hz
  have h0 : dotInt κ 0 = 0 := by simp [dotInt]
  have hzre : z.re = Real.cos (-x) := by
    rw [hz, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re]
  have hre1 : 0 ≤ (1 + z).re := by
    have h1 := Real.neg_one_le_cos (-x)
    rw [Complex.add_re, hzre, Complex.one_re]
    linarith
  have hre2 : 1 ≤ (2 + z).re := by
    have h1 := Real.neg_one_le_cos (-x)
    have h2 : (2 : ℂ).re = 2 := by norm_num
    rw [Complex.add_re, hzre, h2]
    linarith
  have hacc (a : ℂ) (w : Unit → ℂ) :
      (star w ⬝ᵥ ((a • (1 : Matrix Unit Unit ℂ)) *ᵥ w)).re = a.re * (star w ⬝ᵥ w).re := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      ← (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg w)).2, mul_zero, sub_zero]
  have hA : (1 : Matrix Unit Unit ℂ) + z • 1 = (1 + z) • 1 := by
    rw [add_smul, one_smul]
  have hS : (1 + z) • (1 : Matrix Unit Unit ℂ) + (1 : Matrix Unit Unit ℂ)ᴴ * 1 * 1 =
      (2 + z) • 1 := by
    ext i j
    cases i
    cases j
    simp
    ring
  refine ⟨(1 + z) • 1, 1, 1, 1, one_pos, ?_, fun w ↦ ?_, fun w ↦ ?_, ?_, rfl, fun hπ ↦ ?_⟩
  · rw [Matrix.reindex_refl_refl, symbT_finsupp, symb_add, symb_single, symb_single]
    simp only [monoSymbol, h0, ← hx, ← hz, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero,
      add_zero, Matrix.conjTranspose_one, hA]
  · rw [hacc]
    exact mul_nonneg hre1 (Matrix.re_star_dotProduct_self_nonneg w)
  · rw [hS, hacc, one_mul]
    exact le_mul_of_one_le_left (Matrix.re_star_dotProduct_self_nonneg w) hre2
  · rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.det_one]
    exact isUnit_one
  · have h1 : z = -1 := by
      rw [hz, hπ, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [h1, add_neg_cancel, zero_smul]

omit [DecidableEq ι] in
/-- **Joint witness of `HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` at a
corner that is only accretive**: for every phase `Θ` and every `v`, the constant family of the
kernel `δ₀ [[1, 1], [-1, 0]] + δ_v [[1, 0], [0, 0]]` on the fibre `Unit ⊕ Unit` has the jet of rate
`1` (`hasTwistedJet_const`) and, at every momentum, the saddle symbol of
`exists_fromBlocks_symbT_saddle_augmented`: its corner is accretive and is `0` where `κ·v = π`,
its augmented form is strictly accretive. All hypotheses hold together, and the segment from `1`
to the kernel consists of units of `TwistedL1 (expL1 ε') (s • intPhase Θ)` for `|s| ≤ s₀`, with
`‖X_t⁻¹ (X - 1)‖ ≤ Y`. -/
theorem exists_isUnit_segment_one_saddle_augmented (Θ : ι → ι → ℝ) (v : ι → ℤ) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ 1 ∧ ∃ s₀ > 0, ∃ Y : ℝ, ∀ s : ℝ, |s| ≤ s₀ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit))) ∧
        ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • (TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit))) *
          ((TwistedL1.ofKernel
          ⇑(Finsupp.single (0 : ι → ℤ) (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
            (1 : Matrix Unit Unit ℂ) (-1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)) +
          Finsupp.single v (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ)
            (0 : Matrix Unit Unit ℂ) (0 : Matrix Unit Unit ℂ))) :
          TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) (Unit ⊕ Unit)) - 1)‖ ≤ Y := by
  classical
  exact HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks Θ one_pos
    (Equiv.refl (Unit ⊕ Unit)) (hasTwistedJet_const 1 _)
    (fun κ ↦ (exists_fromBlocks_symbT_saddle_augmented v κ).elim fun A hA ↦ hA.elim
      fun Q hQ ↦ hQ.elim fun S hS ↦ hS.elim fun c hc ↦
        ⟨A, Q, S, c, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)

end MagneticKernel

/-! ### Axiom guards -/

/-- info:
'MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference

/-- info:
'MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one

/-- info:
'MagneticKernel.tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.tendsto_perSiteLogDet_secondDifference_laplaceKernel_add_smul

/-- info:
'MagneticKernel.hasTwistedJet_single_zero_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.hasTwistedJet_single_zero_one

/-- info:
'MagneticKernel.isUnit_symbT_segment_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.isUnit_symbT_segment_one

/-- info:
'MagneticKernel.torusLogDetPerSite_single_zero_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.torusLogDetPerSite_single_zero_one

/-- info:
'MagneticKernel.HasTwistedJet.curvatureCoeff_single_zero_one_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.HasTwistedJet.curvatureCoeff_single_zero_one_eq

/-- info:
'MagneticKernel.hasTwistedJet_const' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.hasTwistedJet_const

/-- info:
'MagneticKernel.symbT_laplaceKernel_add_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.symbT_laplaceKernel_add_smul

/-- info:
'MagneticKernel.isUnit_symbT_laplaceKernel_add_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.isUnit_symbT_laplaceKernel_add_smul

/-- info:
'MagneticKernel.re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.re_star_dotProduct_symbT_laplaceKernel_add_smul_mulVec_nonneg

/-- info:
'MagneticKernel.curvatureCoeff_laplaceKernel_add_smul_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.curvatureCoeff_laplaceKernel_add_smul_eq

/-- info:
'MagneticKernel.HasTwistedJet.exists_isUnit_segment_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.HasTwistedJet.exists_isUnit_segment_one

/-- info:
'MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks

/-- info:
'MagneticKernel.exists_fromBlocks_symbT_saddle_unit' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_fromBlocks_symbT_saddle_unit

/-- info:
'MagneticKernel.exists_isUnit_segment_one_saddle_unit' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_isUnit_segment_one_saddle_unit

/-- info:
'MagneticKernel.exists_fromBlocks_symbT_saddle_augmented' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_fromBlocks_symbT_saddle_augmented

/-- info:
'MagneticKernel.exists_isUnit_segment_one_saddle_augmented' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_isUnit_segment_one_saddle_augmented
