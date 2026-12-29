/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideBound
public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideAssembly

/-!
# The any-side chessboard at every admissible width

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(eq:sides-partition-comparison, L4566–4600). The print fixes `r ≥ 1`, an even width `h ≥ 18` and
`h > 8r + 8` (L4420–4422); the family `hchess` of
`exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison` asks the inequality at
every even `h > 0` with `8 r_O + 8 < h` for a real radius `r_O`. The widths `h ≥ 4` are
`integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow`; this file treats `h = 2`,
where `r_O < 0`: the box `y + [-r_O, r_O]³` is empty, so the observable is a constant `c₀` and
both sides carry the factor `e^{t R c₀}`.

* `AbelianGauge.eq_of_lift_charMonoidHom_of_subset_cube`: a character expression whose
  exponents live in a cube of negative radius is constant.
* `AbelianGauge.integral_photonFermionWeight_le_anySide_of_forall_eq`: the partition comparison
  for a constant observable, at every width.
* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow_of_lt_four`:
  the inequality of `hchess` at the width `h = 2` (witness at `C(9)`, `O ≡ 1`).
* `AbelianGauge.eventually_partitionComparison`: the hypothesis `hchess` of
  `exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison`, verbatim, at every side
  sequence (both cases).
* `AbelianGauge.exists_mem_reflectionPositiveLaws_integral_le_cubic`: eq:diag-dominating-state at
  `c₀ = 0` along arbitrary cubic sides (§12 L4735–4770), with no remaining hypothesis (witness at
  the curvature cosines).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

/-- **A character expression whose exponents live in an empty cube is constant**: if the closed
cube of every plaquette of every exponent of `c_O` lies in `y + [-r, r]^ι` and `r < 0`, then
`O(F) = O(F')` for all fields (every cell contains its base point, so no exponent has a
plaquette and `O` reads nothing). -/
theorem eq_of_lift_charMonoidHom_of_subset_cube {ι : Type*} [Nonempty ι] {k : ℕ}
    {cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)}
    {O : (CubicalCell (ι → ℤ) ι k → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {y : ι → ℝ} {r : ℝ}
    (hcube : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube y r) (hr : r < 0)
    (F F' : CubicalCell (ι → ℤ) ι k → ℝ) : O F = O F' :=
  eq_of_lift_charMonoidHom hO fun β hβ σ hσ ↦ absurd hr (not_lt.2 ((abs_nonneg _).trans
    (hcube β hβ σ hσ (intVec_site_mem_cellSet σ) (Classical.arbitrary ι))))

/-- **The factor of a constant observable**: if `Z_C ≤ E Z_D^{R/𝒩}`, `Z_D ≥ 0` and `𝒩 ≠ 0`, then
`Z_C e^{t R c} ≤ E (Z_D e^{t 𝒩 c})^{R/𝒩}`. -/
theorem mul_exp_le_mul_rpow_of_le {ZC ZD E R N t c : ℝ} (hZD : 0 ≤ ZD) (hN : N ≠ 0)
    (h : ZC ≤ E * ZD ^ (R / N)) :
    ZC * Real.exp (t * (R * c)) ≤ E * (ZD * Real.exp (t * (N * c))) ^ (R / N) := by
  have e : t * (N * c) * (R / N) = t * (R * c) := by
    rw [mul_div_assoc', div_eq_iff hN]
    ring
  rw [Real.mul_rpow hZD (Real.exp_pos _).le, ← Real.exp_mul, e, ← mul_assoc E]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

open Classical in
/-- **The partition comparison of the any-side chessboard for a constant observable**, at every
width ([LP1] eq:sides-partition-comparison, L4596–4600, at `O ≡ c₀`): for `h > 0`,
`a = (k + 1) h ≥ 4`, `2a ≤ N`, `w > 0`, `|ρ| < 1`, `r > 0`, every family of translates `v` and
every observable `O` equal to `c₀` everywhere, `Z_{C(N)}[e^{t ∑_κ O(τ_{v(κ)} F̃)}] ≤
e^{f̄ (N³ - V^reg)} (Z_{D_m}[e^{t O^fold}])^{R/𝒩}`: both sides are the instance at `O = 0`
(`integral_photonFermionWeight_le_anySide_zero`) times `e^{t R c₀}`, since `O^fold ≡ 𝒩 c₀`. -/
theorem integral_photonFermionWeight_le_anySide_of_forall_eq {N a h k : ℕ} [NeZero N] [NeZero a]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : 0 < h) (ha : a = (k + 1) * h) (ha4 : 4 ≤ a) (hN : 2 * a ≤ N) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (v : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) → Fin 3 → ℤ)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} {c₀ : ℝ} (hc : ∀ F, O F = c₀) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ N) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ N) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ N) 1) c *
        Real.exp (t * ∑ κ, O (translateField (v κ) 2
          (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ N) 2 (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * ((N : ℝ) ^ 3 -
          (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  have hρ2 : ρ ^ 2 ≠ 1 := fun h' ↦ by
    have := abs_lt.1 hρ
    nlinarith
  have hw' : ∀ i, w i ≠ 0 := fun i ↦ (hw i).ne'
  have h0 := integral_photonFermionWeight_le_anySide_zero hh ha ha4 hN hw hρ M hr t v
  simp only [CubicalCochain.torusFold, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
    Real.exp_zero, mul_one] at h0
  simp only [hc, CubicalCochain.torusFold, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    integral_mul_const]
  exact mul_exp_le_mul_rpow_of_le (le_of_lt (integral_photonFermionWeight_pos _ pauli w ρ M _ hr
    Matrix.pauli_mul_add_pauli_mul hw' hρ2)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h0

open Classical in
/-- **The partition comparison of the any-side chessboard at the width `h = 2`** (the inequality
of `hchess` in `exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison` at the even
widths `h < 4`, i.e. `h = 2`; the print's widths are `h ≥ 18`, [LP1] L4420–4422): for
`a = (k + 1) h`, `4h ≤ 2a ≤ n`, `w > 0`, `|ρ| < 1`, `r > 0` and every real character expression
`O` whose exponents live in `y + [-r_O, r_O]³` with `8 r_O + 8 < h`,
`Z_{C(n)}[e^{t ∑_{κ ∈ 𝒦^reg} O(τ_{v(κ)} F̃)}] ≤ e^{f̄ (n³ - (m - h)²(2m - h)/2)} X₃^{R/𝒩}`,
`m = 2a`, `X₃ = Z_{D_m}[e^{t O^fold}]`: here `r_O < 0`, the box is empty and `O` is constant
(`eq_of_lift_charMonoidHom_of_subset_cube`), and `a ≥ 4`
(`integral_photonFermionWeight_le_anySide_of_forall_eq`). -/
theorem integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow_of_lt_four
    {h k a n : ℕ} [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : 0 < h) (heven : Even h) (h4 : h < 4) (ha : a = (k + 1) * h) (h4a : 4 * h ≤ 2 * a)
    (hn : 2 * a ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {rO : ℝ} {yO : Fin 3 → ℝ}
    (hcube : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrO : 8 * rO + 8 < h) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2
              (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * ((n : ℝ) ^ 3 -
          (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  have hrO' : rO < 0 := by
    have h3 : (h : ℝ) ≤ 3 := by exact_mod_cast (by omega : h ≤ 3)
    linarith
  obtain ⟨q, hq⟩ := heven
  have ha4 : 4 ≤ a := by omega
  have _ : NeZero a := ⟨by omega⟩
  have hconst := eq_of_lift_charMonoidHom_of_subset_cube hO hcube hrO'
  exact integral_photonFermionWeight_le_anySide_of_forall_eq hh ha ha4 hn hw hρ M hr t
    (fun κ ↦ ∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) fun F ↦ hconst F 0

open Classical in
/-- **The width `h = 2` at an odd side** (`k = 1`, `a = 4`, `n = 9`, `D_m = D(4, 8, 8)`), for the
constant observable `O ≡ 1 = Re φ_0` (exponent `0`, radius `r_O = -1`, `8 r_O + 8 = 0 < 2`). -/
theorem integral_photonFermionWeight_cubicProjHom_nine_anySide_two_le_exp_mul_rpow
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((4 : ℕ) : ℤ) ((2 * 4 : ℕ) : ℤ) ((2 * 4 : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * ((2 : ℕ) : ℤ))
      ![2 * ((4 : ℕ) : ℤ), 2 * ((2 * 4 : ℕ) : ℤ), ((2 * 4 : ℕ) : ℤ)])]
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 9) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 9) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ 9) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
          (1 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
            (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (2 / 2) μ) 2
              (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 9) 2
                (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * (((9 : ℕ) : ℝ) ^ 3 -
          (((2 * 4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) ^ 2 *
            (2 * ((2 * 4 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus ((4 : ℕ) : ℤ)
            ((2 * 4 : ℕ) : ℤ) ((2 * 4 : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((4 : ℕ) : ℤ) ((2 * 4 : ℕ) : ℤ)
            ((2 * 4 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 4 (2 * 4) (2 * 4) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * ((2 : ℕ) : ℤ)) 2
            (1 : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * ((2 : ℕ) : ℤ))
            ![2 * ((4 : ℕ) : ℤ), 2 * ((2 * 4 : ℕ) : ℤ), ((2 * 4 : ℕ) : ℤ)])) := by
  have hcube : ∀ β ∈ (AddMonoidAlgebra.single (0 : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)
      (1 : ℂ)).coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube (0 : Fin 3 → ℝ) (-1) := by
    intro β hβ c hc
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hβ
    subst hβ
    simp at hc
  exact integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow_of_lt_four (h := 2)
    (k := 1) (a := 4) (n := 9) (by norm_num) ⟨1, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hw hρ M hr (fun F ↦ by simp) hcube (by norm_num) t

open Classical in
/-- **The any-side chessboard** ([LP1] `prop:fold-any-side`, eq:sides-partition-comparison
L4566–4600, with the data of L4420–4430 and `lem:companions-exist` L4643): the hypothesis `hchess`
of `exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison`, verbatim, holds for
every side sequence `n`, every `w > 0`, `|ρ| < 1`, `M` and `r > 0`. For every even width `h > 0`,
every real character expression `O` in the base cell `frameCell diagFrame (0, 0, -1) (2h) 0`
whose exponents live in `y + [-r_O, r_O]³` with `8 r_O + 8 < h`, every `t > 0`, every index `i`
(hence eventually), every `m = 2a` with `a = (k + 1) h`, `4h ∣ m`, `4h ≤ m ≤ nᵢ`:
`Z_{C(nᵢ)}[e^{t ∑_{κ ∈ 𝒦^reg} O(τ_{v(κ)} F̃)}] ≤ e^{f̄ (nᵢ³ - V^reg)} Z_{D_m}[e^{t O^fold}]^{R/𝒩}`.
The widths `h ≥ 4` are `integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow`, the
width `h = 2` (an empty box, `r_O < 0`) is
`integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow_of_lt_four`; the print fixes
`h ≥ 18`, `r ≥ 1` (L4420–4422), so the widths `2 ≤ h ≤ 16` go beyond it. -/
theorem eventually_partitionComparison {n : ℕ → ℕ} [∀ i, NeZero (n i)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ (h : ℕ) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
      (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) (rO : ℝ) (yO : Fin 3 → ℝ),
      0 < h → Even h → (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
        c ∈ frameCell diagFrame ![0, 0, -1] (2 * h) 0 2) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ t : ℝ, 0 < t → ∀ᶠ i in Filter.atTop, ∀ a k : ℕ, companionSide (n i) = 2 * a →
        a = (k + 1) * h → 4 * h ∣ 2 * a → 4 * h ≤ 2 * a → 2 * a ≤ n i →
        ∀ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)))
          (_ : Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])),
        ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n i) (Pi.single μ 1)) r 1,
            photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n i) pauli w ρ M
              (cubicBackground (fun _ : Fin 3 ↦ n i) 1) c *
            Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
              O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
                (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n i) 2
                  (fieldStrength _ r 1 c)))) ≤
          Real.exp (pressureCeiling w ρ M r * ((n i : ℝ) ^ 3 -
              (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
            (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
                ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
              photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
                ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
              Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
            ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
              Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
                ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  intro h _ _ _ _ hh heven hO hsupp hcube hrO t _
  refine Filter.Eventually.of_forall fun _ _ _ _ ha _ h4a hle _ _ ↦ ?_
  by_cases h4 : 4 ≤ h
  · exact integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow heven h4 ha hle hw hρ
      M hr hO hsupp t
  · exact integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow_of_lt_four hh heven
      (by omega) ha h4a hle hw hρ M hr hO hcube hrO t

/-- **[LP1, eq:diag-dominating-state] at `c₀ = 0` along arbitrary cubic sides** (lgt's `hdom` in
`chamberLaw_periodicExtension_limit_basic`; [LP1] §12 L4735–4770 with `thm:comparison-any-side`
L4668–4713, `prop:fold-any-side` L4429–4632 and `lem:companions-exist` L4643–4666). Let
`nᵢ → ∞` be any sides (any parity), `μ_{C(nᵢ)}` the cubic chamber laws (the field strength of the
chamber law on `(ℤ/nᵢ)³`, periodically extended) and `ν` a probability measure with
`∫ g dμ_{C(nᵢ)} → ∫ g dν` for bounded continuous `g`. Then every real trigonometric polynomial
`O` has a law `ν₀ ∈ reflectionPositiveLaws (1/2) θ P` (`θ` the mirror `x₀ - x₁ = 0`, `P` its
positive half) with `ν(O) ≤ ν₀(O)`. Parameters: `r > 0`, `w > 0`, `|ρ| < 1`, `M` real. The
reduction `exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison` at the any-side
chessboard `eventually_partitionComparison`. -/
theorem exists_mem_reflectionPositiveLaws_integral_le_cubic {n : ℕ → ℕ}
    [∀ i, NeZero (n i)] (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ g : BoundedContinuousFunction (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) ℝ,
      Filter.Tendsto (fun i ↦ ∫ F, g F ∂(Measure.map (periodicExtension (cubicProjHom
        fun _ : Fin 3 ↦ n i) 2) (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom
          fun _ : Fin 3 ↦ n i) pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ n i) 1) r))))
        Filter.atTop (nhds (∫ F, g F ∂ν))) :
    ∀ O ∈ RandomField.realTrigPolynomial (CubicalCell (Fin 3 → ℤ) (Fin 3) 2),
      ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, O F ∂ν ≤ ∫ F, O F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) :=
  exists_mem_reflectionPositiveLaws_integral_le_of_partitionComparison hn hw hρ M hr ν hν
    (eventually_partitionComparison hw hρ M hr)

/-- **The dominating state at a curvature cosine** (the witness of
`exists_mem_reflectionPositiveLaws_integral_le_cubic` at the observable `F ↦ cos ⟨β, F⟩`, for
every finitely supported `β`, along every side sequence and weak limit). -/
theorem exists_mem_reflectionPositiveLaws_integral_cosChar_le_cubic {n : ℕ → ℕ}
    [∀ i, NeZero (n i)] (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ g : BoundedContinuousFunction (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) ℝ,
      Filter.Tendsto (fun i ↦ ∫ F, g F ∂(Measure.map (periodicExtension (cubicProjHom
        fun _ : Fin 3 ↦ n i) 2) (Measure.map (fieldStrength _ r 1) (chamberLaw (cubicProjHom
          fun _ : Fin 3 ↦ n i) pauli w ρ M (cubicBackground (fun _ : Fin 3 ↦ n i) 1) r))))
        Filter.atTop (nhds (∫ F, g F ∂ν)))
    (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) :
    ∃ ν₀ ∈ RandomField.reflectionPositiveLaws (1 / 2)
        (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1)
          0).toFun (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
        (halfSpaceCells (diagonalNormal 0 1) 0 2),
      ∫ F, cosChar β F ∂ν ≤
        ∫ F, cosChar β F ∂(ν₀ : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) :=
  exists_mem_reflectionPositiveLaws_integral_le_cubic hn hw hρ M hr ν hν _
    (cosChar_mem_realTrigPolynomial β)

end AbelianGauge
