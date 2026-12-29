/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusHolder
public import GibbsMeasure.Model.AbelianGauge.CoordinateAmplifiedPower

/-!
# The pressure comparison of the amplification

The last step of the proof of thm:diag-amplification (QED3.tex 31a47c5:3377–3378, "Finally, the
pressure comparison gives `Z_{T_i}[1]/Z_{D_i}[1] ≤ e^{n_i³ Δ_i}`") compares the partition
functions of the adapted torus `D_i = D(nᵢ/2, nᵢ, nᵢ)` and of the coordinate torus
`T_i = C(nᵢ/2, 2nᵢ, nᵢ)` that carries the second chessboard estimate:

* `AbelianGauge.chamberFunctional_one_elongated_le_exp_mul` (**the pressure comparison**,
  from prop:slab-pressure, :2167–2186): for every even `n = 2k ≥ 8`,
  `Z_{C(n/2, 2n, n)}[1] ≤ e^{n³ Δ(n)} Z_{D(n/2, n, n)}[1]` in the order of `ℂ`,
  `Δ(n) = f(n/2, 2n, n) - f(n, n, n)` (eq:slab-pressure-error, :2179–2181), by the last clause
  of prop:slab-pressure (`cubicPressure_untwisting_chain`: the logarithms of the partition
  functions of eq:slab-partition-chain differ by at most `n³ Δ(n)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexOrder

namespace AbelianGauge

/-- **The pressure comparison of thm:diag-amplification** (QED3.tex 31a47c5:3377–3378:
"the pressure comparison gives `Z_{T_i}[1]/Z_{D_i}[1] ≤ e^{n_i³ Δ_i}`"), for every even
`n = 2k ≥ 8` (prop:slab-pressure, :2167–2186): on `T = C(n/2, 2n, n)` (the quotient presentation
`frameLattice coordFrame ![k, 4k, n]` with its three coordinate seams, all characters `-1`) and
`D = D(n/2, n, n)` (`diagTorus k n n` with its background `diagTorusBackground k n n 1 1 1`),

  `Z_T[1] ≤ e^{n³ Δ(n)} Z_D[1]` in the order of `ℂ`, `Δ(n) = f(n/2, 2n, n) - f(n, n, n)`,

`f = cubicPressure` (eq:slab-pressure-error, :2179–2181), with the Pauli doubling
`γ_μ = diag(σ_μ, -σ_μ)`, `r > 0`, `w_i > 0`, `|ρ| < 1` (containing the source's `0 < ρ < 1`) and
`M` real. Proof: the last clause of `cubicPressure_untwisting_chain`
(`|log Z_D[1] - log Z_T[1]| ≤ n³ Δ(n)`, :2182–2184), both partition functions being positive
reals (`chamberFunctional_algebraMap_fromBlocks`, `integral_photonFermionWeight_pos`). -/
theorem chamberFunctional_one_elongated_le_exp_mul {n k : ℕ} (hn : n = 2 * k) (h8 : 8 ≤ n)
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
    [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n])]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k : ℤ), 4 * k, n]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) :
    chamberFunctional (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n]))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one k n) * axisCoordSeam 2 (coordTorus_dvd_two k n) *
          axisCoordSeam 0 (coordTorus_dvd_zero k n)) r 1 ≤
      (Real.exp ((n : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n / 2, 2 * n, n] -
          cubicPressure pauli w ρ M r ![n, n, n])) : ℂ) *
        chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (diagTorusBackground k n n 1 1 1) r
          1 := by
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hρ' : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hn0 : NeZero n := ⟨by omega⟩
  let _ : Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) :=
    @Fintype.ofFinite _ (finite_quotient_of_cubicTorus_le (L := n) le_rfl)
  classical
  have hchain := cubicPressure_untwisting_chain hn h8 r w ρ M hr hw hρ
  have hlog := hchain.2.2.2.2.2.2.2 3 2
  set ZT := ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(k : ℤ), 4 * k, n])) (Pi.single μ 1)) r 1,
    photonFermionWeight (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n]))
      pauli w ρ M (axisCoordSeam 1 (coordTorus_dvd_one k n) *
        axisCoordSeam 2 (coordTorus_dvd_two k n) * axisCoordSeam 0 (coordTorus_dvd_zero k n)) u
    with hZT
  set ZD := ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) (Pi.single μ 1)) r 1,
    photonFermionWeight (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      pauli w ρ M (diagTorusBackground k n n 1 1 1) u with hZD
  have hlog' : |Real.log ZT - Real.log ZD| ≤ (n : ℝ) ^ 3 *
      (cubicPressure pauli w ρ M r ![n / 2, 2 * n, n] -
        cubicPressure pauli w ρ M r ![n, n, n]) := hlog
  have hTpos : 0 < ZT := integral_photonFermionWeight_pos
    (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n])) pauli w ρ M
    (axisCoordSeam 1 (coordTorus_dvd_one k n) * axisCoordSeam 2 (coordTorus_dvd_two k n) *
      axisCoordSeam 0 (coordTorus_dvd_zero k n)) hr pauli_mul_add_pauli_mul hw' hρ'
  have hDpos : 0 < ZD := integral_photonFermionWeight_pos
    (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))) pauli w ρ M
    (diagTorusBackground k n n 1 1 1) hr pauli_mul_add_pauli_mul hw' hρ'
  have hle : ZT ≤ Real.exp ((n : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n / 2, 2 * n, n] -
      cubicPressure pauli w ρ M r ![n, n, n])) * ZD := by
    have h1 := (le_abs_self _).trans hlog'
    calc ZT = Real.exp (Real.log ZT) := (Real.exp_log hTpos).symm
      _ ≤ Real.exp ((n : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n / 2, 2 * n, n] -
            cubicPressure pauli w ρ M r ![n, n, n]) + Real.log ZD) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hDpos]
  have hone : ∀ {X : Type} [AddCommGroup X] [DecidableEq X] [Fintype X]
      [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] (p : (Fin 3 → ℤ) →+ X)
      (τ : CubicalCell X (Fin 3) 1 → Circle),
      chamberFunctional p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r 1 =
        ((∫ c, photonFermionWeight (r := r) p pauli w ρ M τ c : ℝ) : ℂ) := by
    intro X _ _ _ _ p τ
    have h := chamberFunctional_algebraMap_fromBlocks p w ρ M τ r isHermitian_pauli (fun _ ↦ 1)
    simp only [map_one, mul_one] at h
    exact h.trans integral_complex_ofReal
  rw [hone (QuotientAddGroup.mk' (frameLattice coordFrame ![(k : ℤ), 4 * k, n])),
    hone (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ))), ← Complex.ofReal_mul]
  exact Complex.real_le_real.2 hle

/-- **The root of the amplified power** (the arithmetic closing the proof of
thm:diag-amplification, QED3.tex 31a47c5:3371–3378): if `(‖x / D‖^N : ℂ) ≤ Y / D`
(eq:diag-amplified-power), `‖Y‖ ≤ e^{a} C^N ‖Z_T‖` (the numerator), `e^{-b} Z_D ≤ D`
(eq:diag-tilt-denominator) and `Z_T ≤ e^{e} Z_D` (the pressure comparison), with `Z_D, Z_T > 0`,
`C ≥ 0` and `N > 0`, then `‖x / D‖ ≤ C e^{(a + b + e)/N}`. -/
theorem norm_div_le_mul_exp_of_pow_le {x Y D ZD ZT : ℂ} {N : ℕ} (hN : 0 < N) {C a b e : ℝ}
    (hC : 0 ≤ C) (hamp : ((‖x / D‖ ^ N : ℝ) : ℂ) ≤ Y / D)
    (hY : ‖Y‖ ≤ Real.exp a * (C ^ N * ‖ZT‖)) (hD : (Real.exp (-b) : ℂ) * ZD ≤ D)
    (hZD : 0 < ZD) (hT : ZT ≤ (Real.exp e : ℂ) * ZD) (hZT : 0 < ZT) :
    ‖x / D‖ ≤ C * Real.exp ((a + b + e) / N) := by
  have hZDn : 0 < ‖ZD‖ := norm_pos_iff.2 hZD.ne'
  have hDn : Real.exp (-b) * ‖ZD‖ ≤ ‖D‖ := by
    have h0 : (0 : ℂ) ≤ (Real.exp (-b) : ℂ) * ZD :=
      mul_nonneg (Complex.zero_le_real.2 (Real.exp_pos _).le) hZD.le
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hD h0
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hTn : ‖ZT‖ ≤ Real.exp e * ‖ZD‖ := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg hT hZT.le
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZDn) hDn
  have hpow : ‖x / D‖ ^ N ≤ ‖Y‖ / ‖D‖ := by
    have h1 := (Complex.le_def.1 hamp).1
    rw [Complex.ofReal_re] at h1
    exact h1.trans ((Complex.re_le_norm _).trans (le_of_eq (norm_div _ _)))
  have hbound : ‖x / D‖ ^ N ≤ (C * Real.exp ((a + b + e) / N)) ^ N := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
    refine hpow.trans ?_
    rw [div_le_iff₀ hDpos]
    calc ‖Y‖ ≤ Real.exp a * (C ^ N * (Real.exp e * ‖ZD‖)) :=
          hY.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTn (pow_nonneg hC _))
            (Real.exp_pos _).le)
      _ = C ^ N * Real.exp (a + b + e) * (Real.exp (-b) * ‖ZD‖) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_neg]
          field_simp
      _ ≤ C ^ N * Real.exp (a + b + e) * ‖D‖ :=
          mul_le_mul_of_nonneg_left hDn (mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    hN.ne').1 hbound

/-- **The volume of the coarse cells** of `D(n/2, n, n)`, `n = 2k'`, carrying the coarse cells of
width `H` (`k' = N₀ H`, `2k' = N₁ H`, `k' = N₂ H`): `n³ = N' H³ / 2`, `N' = ∏ᵢ 2Nᵢ` (the source's
`n_i³ / N'_i = |Q| k³`, eq:diag-coarse-cell-counts, QED3.tex 31a47c5:3298–3304, `|Q| = h³/2`,
`H = kh`). -/
theorem cube_eq_prod_mul_div_two {k' H : ℕ} {N : Fin 3 → ℕ} (ha : k' = N 0 * H)
    (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H) :
    ((2 * k' : ℕ) : ℝ) ^ 3 = ((∏ i, (2 * N i) : ℕ) : ℝ) * (H : ℝ) ^ 3 / 2 := by
  have e : ((2 * k' : ℕ) : ℝ) ^ 3 = 4 * (k' : ℝ) * ((2 * k' : ℕ) : ℝ) * (k' : ℝ) := by
    push_cast; ring
  rw [e, Fin.prod_univ_three]
  have ha' : (k' : ℝ) = N 0 * H := by exact_mod_cast ha
  have hb' : ((2 * k' : ℕ) : ℝ) = N 1 * H := by exact_mod_cast hb
  have hm' : (k' : ℝ) = N 2 * H := by exact_mod_cast hm
  rw [hb']
  nth_rewrite 1 [ha']
  rw [hm']
  push_cast
  ring

/-- A complex bound `(x : ℂ) ≤ C^N Z` with `Z > 0` is the real bound `x ≤ C^N ‖Z‖`. -/
theorem le_pow_mul_norm_of_ofReal_le {x C : ℝ} {N : ℕ} {Z : ℂ} (hZ : 0 < Z)
    (h : (x : ℂ) ≤ (C : ℂ) ^ N * Z) : x ≤ C ^ N * ‖Z‖ := by
  have h1 := (Complex.le_def.1 h).1
  rw [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at h1
  rwa [← Complex.re_eq_norm.2 hZ.le]

/-- **The exponent of eq:diag-amplification** (QED3.tex 31a47c5:3322–3323): with `N = k³N'` fine
cells (`c = k³ N'`) and `n³ = N' H³ / 2`, `H = kh`, the root of order `N'` of
`e^{2tN|O|₁} e^{n³Δ}` is `e^{2t|O|₁k³ + |Q|k³Δ}`, `|Q| = h³/2`. -/
theorem amplification_exponent_eq {c l t n3 Δ N' k h H : ℝ} (hc : c = k ^ 3 * N')
    (hn : n3 = N' * H ^ 3 / 2) (hH : H = k * h) (hN : N' ≠ 0) :
    (t * (c * l) + t * (c * l) + n3 * Δ) / N' =
      2 * t * l * k ^ 3 + h ^ 3 / 2 * k ^ 3 * Δ := by
  subst hc hn hH
  field_simp
  ring

section Frame

variable {k' : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool} {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype (torusWallGroup diagFrame A (2 * h)
    ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]) ×
    SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k',
  ((2 * k' : ℕ) : ℤ)]) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **The denominator of the tilted functional of `D(n/2, n, n)`** (eq:diag-tilt-denominator,
QED3.tex 31a47c5:2739–2741, `Z_{D_i}[e^{tV_i}] ≥ e^{-tN_i|O|₁} Z_{D_i}[1]`), with the bound
`|V| ≤ N |O|₁` of the whole-torus array tilt (`norm_lift_arrayTilt_le`, `N` the number of fine
cells). -/
theorem exp_neg_mul_chamberFunctional_one_le_arrayTilt (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-(t * (Fintype.card (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) *
        AddMonoidAlgebra.l1Norm cO))) : ℂ) *
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r 1 ≤
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • 1) :=
  exp_neg_mul_chamberFunctional_one_le
    (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) w ρ M
    (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
    (arrayTilt diagFrame A (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)
    (lift_arrayTilt_eq_torusFold 2 cO hO)
    (fun F ↦ by
      have hF := norm_lift_arrayTilt_le (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) 2 cO F
      have e := lift_arrayTilt_eq_torusFold (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) 2 cO hO F
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact (congrArg (‖·‖) e).symm.trans_le hF) ht

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k',
  ((2 * k' : ℕ) : ℤ)]) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
open Classical in
/-- **The numerator of the amplified power from its character bound** (QED3.tex
31a47c5:3348–3373, "expand `e^{tV_i}` in curvature characters. The coefficient sum is at most
`exp(tN_i|O|₁)` … the coefficient sum therefore bounds the numerator"): if
`‖Z_D[φ_β Y]‖ ≤ B` for every exponent `β` generated by those of the array tilt `V`, then
`‖Z_D[e^{tV} Y]‖ ≤ e^{tN|O|₁} B`, `N` the number of fine cells
(`norm_chamberFunctional_exp_smul_le`, `l1Norm_arrayTilt_le`). -/
theorem norm_chamberFunctional_arrayTilt_smul_le_of_char
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {t : ℝ} (ht : 0 ≤ t) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (Y : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ ((((((Fin 3 → ℤ) ⧸
        diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) {B : ℝ}
    (hB : ∀ β ∈ AddSubmonoid.closure ((arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO).coeff.support :
          Set (CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) (Fin 3) 2 →₀ ℝ)),
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r
        (fun c ↦ char β (fieldStrength _ r 1 c) • Y c)‖ ≤ B) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • Y c)‖ ≤
      Real.exp (t * (Fintype.card (torusWallGroup diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) *
          AddMonoidAlgebra.l1Norm cO)) * B :=
  (norm_chamberFunctional_exp_smul_le (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) _ Y ht hB).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (l1Norm_arrayTilt_le 2 cO) ht))
      ((norm_nonneg _).trans (hB 0 (AddSubmonoid.zero_mem _))))

open Classical in
/-- **Reduction of [QED3, thm:diag-amplification] to its numerator bound, at the frame**
(QED3.tex 31a47c5:3313–3378; NOT the source statement: the numerator bound `hnum`, the display
:3367–3371, is a premise here). On `D = D(n/2, n, n)`, `n = 2k' ≥ 8`
(`diagTorus k' n n`, the seam background `diagTorusBackground k' n n 1 1 1`), with the fine
diagonal cells `(diagFrame, A, 2h)`, `A ≡ (0, 0, -1)` (or `(-2, 0, -1)`, `oddMinus`) `mod 2h`,
carrying the coarse cells of width `H = kh` of the frame `(0, 0, -½)` (or `(-1, 0, -½)`) (any
ratio `k`; `k' = N₀H`, `n = N₁H`, `k' = N₂H`, `N' = ∏ᵢ 2Nᵢ` coarse cells), the
whole-torus array tilt `V` of a real trigonometric polynomial `O` in the base fine cell, `t ≥ 0`,
`γ_μ = diag(σ_μ, -σ_μ)`, `w > 0`, `|ρ| < 1`, `r > 0`, and an insertion `F ∈ 𝒜(Q'_{κ₀})` of a
coarse cell: if, for every character `φ_β` of the expansion of `e^{tV}` (`β` in the additive
closure of the exponents of `V`),
`|Z_D[φ_β ∏_κ ι(F^{[κ]})]| ≤ C^{N'} Z_T[1]` on `T = C(n/2, 2n, n)` (the display :3367–3371,
`F^{[κ]} = diagTorusCellCopy … κ₀ κ F` the source's copies), then

  `|μ(F)| = |Z_D[e^{tV} ι F] / Z_D[e^{tV}]| ≤ C exp(2t|O|₁k³ + |Q|k³ Δ(n))`,

`|Q| = h³/2` the volume of a fine cell, `Δ(n) = f(n/2, 2n, n) - f(n, n, n)`
(eq:slab-pressure-error, :2179–2181), i.e. eq:diag-amplification (:3320–3324). Proof as printed:
eq:diag-amplified-power (`norm_chamberFunctional_arrayTilt_quotRead_div_pow_le`), the character
expansion of the numerator with coefficient sum `|V|₁ ≤ N|O|₁`
(`norm_chamberFunctional_exp_smul_le`, `l1Norm_arrayTilt_le`, `N = k³N'` fine cells,
`card_torusWallGroup_diagTorus`), the denominator
eq:diag-tilt-denominator (`exp_neg_mul_chamberFunctional_one_le`), the pressure comparison
(`chamberFunctional_one_elongated_le_exp_mul`) and the root of order `N'`
(`norm_div_le_mul_exp_of_pow_le`, `n³/N' = |Q|k³`). The numerator bound is proved at the frame by
`norm_chamberFunctional_char_diagCopies_le` (DiagonalNumerator). -/
theorem norm_chamberFunctional_arrayTilt_quotRead_div_le_of_numerator [NeZero k']
    [∀ i, NeZero (N i)] (hh : h ≠ 0) (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : k' = N 0 * H) (hb : 2 * k' = N 1 * H) (hm : k' = N 2 * H) (h4 : 4 ≤ k')
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {t : ℝ} (ht : 0 ≤ t) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (hr : 0 < r) (κ₀ : ∀ i, Fin (2 * N i))
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : F ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![bif oddMinus then -2 else 0, 0, -1] (2 * (H : ℤ))
        fun i ↦ ((κ₀ i : ℕ) : ℤ)))
    {C : ℝ} (hC : 0 ≤ C)
    (Y : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ ((((((Fin 3 → ℤ) ⧸
        diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
    (hY : ∀ c, Y c = ((∏ κ : ∀ i, Fin (2 * N i),
      ⟨quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) r (diagTorusCellCopy H false oddMinus 0
        (fun i ↦ ((κ₀ i : ℕ) : ℤ)) (fun i ↦ ((κ i : ℕ) : ℤ)) F) c,
        quotRead_mem_even (diagTorusCellCopy_frame_mem_admissible hF _) _ c⟩ :
          CliffordAlgebra.even (0 : QuadraticForm ℂ _)) : ExteriorAlgebra ℂ _))
    (hnum : ∀ β ∈ AddSubmonoid.closure ((arrayTilt diagFrame A (2 * h)
        ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO).coeff.support :
          Set (CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) (Fin 3) 2 →₀ ℝ)),
      ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦
            char β (fieldStrength _ r 1 c) • Y c)‖ : ℝ) : ℂ) ≤
        (C : ℂ) ^ (∏ i, (2 * N i)) * chamberFunctional (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
            axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
            axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) r 1) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • quotRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
              ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) r F c) /
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • 1)‖ ≤
      C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
        (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r
          ![2 * k' / 2, 2 * (2 * k'), 2 * k'] -
          cubicPressure pauli w ρ M r ![2 * k', 2 * k', 2 * k'])) := by
  have _ : NeZero (2 * k') := ⟨by have := NeZero.ne k'; omega⟩
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have hρ' : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hH0 : 0 < H := by rw [hH]; positivity
  -- eq:diag-amplified-power
  have hamp := norm_chamberFunctional_arrayTilt_quotRead_div_pow_le (a := k') (b := 2 * k')
    (m := k') (N := N) hh hk hH ha hb hm hA cO hO hsupp ht hw hρ M hr κ₀ hF
  -- the numerator, the denominator and the pressure comparison
  have hYZ : chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
          (fieldStrength _ r 1 c) • Y c) = _ :=
    congrArg (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) r) (funext fun c ↦ by rw [hY c])
  have hamp' := hamp.trans_eq (congrArg (· / _) hYZ.symm)
  have hden := exp_neg_mul_chamberFunctional_one_le_arrayTilt (k' := k') (A := A) (h := h) hr hw
    hρ M cO hO ht
  have hZD := chamberFunctional_one_pos
    (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) w ρ M
    (diagTorusBackground k' (2 * k') (2 * k') 1 1 1) isHermitian_pauli hr
    pauli_mul_add_pauli_mul hw' hρ'
  have hZT := chamberFunctional_one_pos (QuotientAddGroup.mk'
    (frameLattice coordFrame ![(k' : ℤ), 4 * k', ((2 * k' : ℕ) : ℤ)])) w ρ M
    (axisCoordSeam 1 (coordTorus_dvd_one k' (2 * k')) *
      axisCoordSeam 2 (coordTorus_dvd_two k' (2 * k')) *
      axisCoordSeam 0 (coordTorus_dvd_zero k' (2 * k'))) isHermitian_pauli hr
    pauli_mul_add_pauli_mul hw' hρ'
  have hYb := norm_chamberFunctional_arrayTilt_smul_le_of_char (A := A) (h := h) cO ht w ρ M Y
    (fun β hβ ↦ le_pow_mul_norm_of_ofReal_le hZT (hnum β hβ))
  have hpres := chamberFunctional_one_elongated_le_exp_mul (n := 2 * k') (k := k') rfl
    (by omega) hr hw hρ M
  -- the root of order `N'`
  have hN : 0 < ∏ i, (2 * N i) := Finset.prod_pos fun i _ ↦ by
    have := NeZero.ne (N i); omega
  have key := norm_div_le_mul_exp_of_pow_le hN hC hamp' hYb hden hZD hpres hZT
  -- the number of fine cells and the exponent
  have hcard := card_torusWallGroup_diagTorus (A := A) (a := k') (b := 2 * k') (m := k')
    hh hk hH ha hb hm (two_dvd_of_dvd_sub hA (by cases oddMinus <;> simp))
    (two_dvd_of_dvd_sub hA (by simp))
  have hcardR : (Fintype.card (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) : ℝ) =
      (k : ℝ) ^ 3 * ((∏ i, (2 * N i) : ℕ) : ℝ) := by
    rw [hcard]
  have hNR : ((∏ i, (2 * N i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hHR : (H : ℝ) = k * h := by rw [hH]; push_cast; ring
  exact key.trans_eq (congrArg (C * ·) (congrArg Real.exp (amplification_exponent_eq hcardR
    (cube_eq_prod_mul_div_two ha hb hm) hHR hNR)))

end Frame

end AbelianGauge
