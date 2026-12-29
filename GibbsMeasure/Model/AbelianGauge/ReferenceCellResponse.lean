/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeCells
public import GibbsMeasure.Model.AbelianGauge.MatterPartition
public import GibbsMeasure.Model.ChamberDirac.FreeResponse

/-!
# The reference data of the volume transfer: cell sources, free coefficients, reference roots

The volume transfer of [VT] compares the chamber laws on large tori with three numbers computed
on the two reference tori `C(n_*)` and `C(L n_*)`:

* the zero-flux matter factor `z_{r,n}` ([VT] `eq:external-matter-factor`): the carrier's
  `matterPartition n q σ w ρ M` (`Z_n⁽⁰⁾ / Z_nᵖʰ`, positive by `matterPartition_pos`);
* the free response coefficients `c_m = N₀⁽ᵐ⁾(0)` ([VT] `eq:response-coefficient-relations`),
  the derivatives at `0` of the free one-cell determinant ratio
  `N₀(t) = det(D^ch[q(t/e) â₀] + m̄η) / det(D^ch[0] + m̄η)` (`freeResponseCoeff`,
  `referenceFreeCoeff`); `q(t/e) = t√η` for the charge `q = e√η`;
* the reference roots `Θ_m⁽⁰⁾ = |E⁽⁰⁾_{n_*} ∏_c W_m(X_c; v_η, c_m)|^{1/N_*}`
  ([VT] `eq:vtm-reference-root`), `X_c = ⟨d â_c, F⟩` the probe observables of the `N_* = (2L)³`
  reference cells under the zero-flux law (`referenceRoot`).

**The reference cells at half-integer width.** The reference torus has the odd side
`n_* = R^*/η` and `2L` cells per side of width `w = p/2`, `p = n_*/L` odd ([VT] L449–453,
[RR1] L491–498). The wall map carrying the base cell to the cell `c` is, in the coordinate `μ`,
the translation by `c_μ w` (even `c_μ`) or the reflection `y_μ ↦ (c_μ + 1) w - y_μ` (odd `c_μ`):
both are lattice symmetries, `c_μ w ∈ pℤ` resp. `(c_μ + 1) w ∈ pℤ`. They are the carrier's
`wallForm p (η/2) c` (cells of side `p · (η/2)`), applied to the placed probe
(`referenceCellForm`); `d â_c` is the periodized plaquette sample of its test two-form
(`referenceCellSample`), and `â₀` the periodized bond source of the base copy
(`periodizedSource`). The walls alternate between site planes (even `c_μ`) and link planes (odd
`c_μ`); the integer-width cells of `ProbeCells` (`wallForm n η c` on the even torus `2Ln`) are
the case of an even period `p = 2n` (`referenceCellForm_two_mul`).

## Main results

* `ofReal_freeResponseCoeff`, `freeResponseCoeff_zero`, `freeResponseCoeff_of_odd`,
  `freeResponseCoeff_four`: the coefficients are the (real) Taylor coefficients of `N₀`,
  `c₀ = 1`, the odd ones vanish and `c₄ = Re b_ch + 3 c₂²` ([VT] L216–222, [PR1] §5.1).
* `finite_support_probeSource`: a probe of bounded support has a finitely supported source.
* `referenceRoot_nonneg`, `referenceRoot_pow_card`: `Θ ≥ 0` and `Θ^{N_*} = |E⁽⁰⁾ ∏_c W_m|`.
* `integral_referenceWick_eq_centeredMixedDeriv` ([VT] `eq:external-Wick-product`, [RR1]
  Proposition 3.2): the reference product is the centred mixed derivative of the compensated
  generating function of the zero-flux probe observables, so `Θ_m⁽⁰⁾` is the response norm of
  [RR1] (VT L568).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §1 L170–246, §2.1–2.3 L377–574.
* [RR1] *Reference response* (`…/Reference response (RR1)/RRM1.tex`), §2 L483–498, §3.6.
* [PR1] *Positive probes and free response* (`…/PR1/PRM1.tex`), §5.1.

## Searches

`grep -rn "freeResponse\|referenceRoot\|periodizedSource\|N₀" GibbsMeasure`: `chamberFreeRatio`
(`ChamberDirac/FreeResponse`, the ratio for a general link connection `B`) and the integer-width
cells of `ProbeCells`; no Taylor coefficient on the reference torus, no reference root, no
periodized bond source.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain Matrix
open scoped ComplexConjugate

namespace AbelianGauge

/-! ### The reference cell sources -/

/-- **The copy in the reference cell `c` of the probe `β` placed at `v`**, for cells of side
`p η / 2` (`p` the odd period `p_cell` of [VT] L449): the wall maps of `ProbeCells` at the cell
side `p · (η/2)` ([VT] L482–488, [RR1] §4). -/
def referenceCellForm (p : ℕ) (η : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (c : Fin 3 → ℕ) : Fin 3 → Fin 3 → ProbeSpace → ℝ :=
  wallForm p (η / 2) c (translateForm v β)

/-- At an even period the reference cells are the integer-width cells of `ProbeCells`. -/
theorem referenceCellForm_two_mul (n : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (c : Fin 3 → ℕ) :
    referenceCellForm (2 * n) η v β c = wallForm n η c (translateForm v β) := by
  have hl : ∀ μ (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ),
      wallLayer (2 * n) (η / 2) c μ γ = wallLayer n η c μ γ := by
    intro μ γ
    have ht : latticePoint (η / 2) (Pi.single μ ((c μ * (2 * n) : ℕ) : ℤ)) =
        latticePoint η (Pi.single μ ((c μ * n : ℕ) : ℤ)) := by
      funext i
      by_cases hi : i = μ
      · subst hi; simp [latticePoint]; ring
      · simp [latticePoint, hi]
    have hr : η / 2 * (((c μ + 1) * (2 * n) : ℕ) : ℤ) = η * (((c μ + 1) * n : ℕ) : ℤ) := by
      push_cast; ring
    simp only [wallLayer, ht, hr]
  simp only [referenceCellForm, wallForm, hl]

/-- **The reference cell sample** `d â_c` ([VT] L208–212, L486–488): on the torus `(ℤ/n)³` of
physical side `n η`, the periodized plaquette sample of the test two-form of the copy of the
placed probe in the cell `c`. Its pairing with a field strength is `X_c = ⟨d â_c, F⟩`. -/
def referenceCellSample (n p : ℕ) (η : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (c : Fin 3 → ℕ) : CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 →₀ ℝ :=
  periodizedSample (fun _ ↦ n) η (probeTest η (referenceCellForm p η v β c))

open Classical in
/-- **The periodized bond source** on the torus `∏ᵢ ℤ/mᵢ`: the image of the covering source
`â = probeSource η g` ([VT] L205–206) under `RandomField.torusCell`, when it is finitely
supported (`0` otherwise). -/
def periodizedSource (m : Fin 3 → ℕ) (η : ℝ) (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1 →₀ ℝ :=
  if h : (Function.support (probeSource η g)).Finite then
    (Finsupp.ofSupportFinite _ h).mapDomain (RandomField.torusCell (cubicProjHom m) 1)
  else 0

/-- The source of a two-form supported in the cube `‖y - z‖ ≤ r` lives on the bonds with sites
`‖η x - z‖ ≤ r + 3η/2`. -/
theorem norm_latticePoint_sub_le_of_probeSource_ne_zero {g : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 ≤ η)
    {b : CubicalCell ProbeLattice (Fin 3) 1} (hb : probeSource η g b ≠ 0) :
    ‖latticePoint η b.site - z‖ ≤ r + 3 * η / 2 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
  rw [probeSource_link] at hb
  have hpot : ∀ y, probePotential η g ν y ≠ 0 → ‖y - z‖ ≤ r + η / 2 := by
    intro y h
    by_contra hy
    push Not at hy
    refine h ?_
    simp only [probePotential, neg_eq_zero]
    exact Finset.sum_eq_zero fun l _ ↦ centeredDiff_eq_zero_of_far (hg l ν) hη l hy
  have hc : ‖latticePoint η x + (η / 2) • unitVec ν - z‖ ≤ r + η := by
    by_contra hc
    push Not at hc
    exact hb (by rw [cubeAverage_eq_zero_of_far hpot hη (by linarith), mul_zero])
  have hs : ‖(η / 2) • unitVec ν‖ = η / 2 := by
    rw [norm_smul, norm_unitVec, Real.norm_of_nonneg (by positivity), mul_one]
  have hsite : (CubicalCell.linkEquiv (x, ν)).site = x := by
    simp [CubicalCell.linkEquiv]
  rw [hsite]
  calc ‖latticePoint η x - z‖ =
        ‖(latticePoint η x + (η / 2) • unitVec ν - z) - (η / 2) • unitVec ν‖ := by
          congr 1; abel
    _ ≤ (r + η) + η / 2 := (norm_sub_le _ _).trans (add_le_add hc hs.le)
    _ = r + 3 * η / 2 := by ring

/-- **The source of a probe of bounded support is finitely supported.** -/
theorem finite_support_probeSource {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    {r : ℝ} (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) :
    (Function.support (probeSource η g)).Finite := by
  set R := r + 3 * η / 2
  have hbox : {x : ProbeLattice | ‖latticePoint η x - z‖ ≤ R}.Finite := by
    refine (Set.Finite.pi (t := fun i ↦ Set.Icc ⌈(z i - R) / η⌉ ⌊(z i + R) / η⌋)
      fun i ↦ Set.finite_Icc _ _).subset ?_
    intro x hx
    have hi : ∀ i, |η * x i - z i| ≤ R := fun i ↦
      (norm_le_pi_norm (latticePoint η x - z) i).trans hx
    refine fun i _ ↦ ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · rw [div_le_iff₀ hη]; have := (abs_le.1 (hi i)).1; linarith
    · rw [le_div_iff₀ hη]; have := (abs_le.1 (hi i)).2; linarith
  have h2 : (_ ×ˢ (Set.univ : Set (Fin 3))).Finite := hbox.prod Set.finite_univ
  refine (h2.image (CubicalCell.linkEquiv (X := ProbeLattice) (ι := Fin 3))).subset ?_
  intro b hb
  refine ⟨CubicalCell.linkEquiv.symm b, ⟨?_, Set.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩
  have := norm_latticePoint_sub_le_of_probeSource_ne_zero hg hη.le hb
  obtain ⟨⟨x, ν⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
  simpa [CubicalCell.linkEquiv] using this

/-! ### The free response coefficients -/

/-- The antiperiodic background of the cubic torus is real: `τ⁻¹ = τ`. -/
theorem cubicBackground_inv (n : ℕ) (c : Set.powersetCard (Fin 3) 1 → ℤ) :
    (cubicBackground (fun _ : Fin 3 ↦ n) c)⁻¹ = cubicBackground (fun _ ↦ n) c := by
  have h1 : (-1 : Circle)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  funext b
  simp only [Pi.inv_apply, cubicBackground]
  rw [← _root_.inv_zpow, h1]

/-- **The free response coefficient** `c_k = N₀⁽ᵏ⁾(0)` ([VT] `eq:response-coefficient-relations`)
on the cubic torus `(ℤ/n)³` with antiperiodic fermions: the `k`-th derivative at `0` of the free
determinant ratio `N₀(t) = det(D^ch[τ e^{itB}] + m₀) / det(D^ch[τ] + m₀)` of the chamber operator
with the doubled Pauli spins `γ_μ = diag(σ_μ, -σ_μ)`, weights `w`, Wilson parameter `ρ` and lattice
mass `m₀` (diagonal parameter `m₀ + (ρ/2) ∑ᵢ wᵢ`), for the real link connection `B`. Its real
part; it is real for `m₀ > 0` (`ofReal_freeResponseCoeff`). -/
def freeResponseCoeff (n : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ m₀ : ℝ)
    (B : CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 1 → ℝ) (k : ℕ) : ℝ :=
  (iteratedDeriv k (AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (m₀ + ρ / 2 * ∑ i, w i)
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) B) 0).re

/-- **The free coefficients of the reference torus** ([VT] L216–221, L1164–1167): `c_k` on the
torus `(ℤ/n)³` at the free mass `m̄η`, with the connection `q(t/e) â₀ = t √η â₀` of the periodized
source `â₀` of the copy of the placed probe in the base cell (cells of side `pη/2`). -/
def referenceFreeCoeff (n p : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ mbar η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) : ℝ :=
  freeResponseCoeff n w ρ (mbar * η)
    (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) k

section FreeCoeff

variable {n : ℕ} [NeZero n] {w : Fin 4 → ℝ} {ρ m₀ : ℝ}
  (B : CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 1 → ℝ)

/-- **The coefficients are the Taylor coefficients of `N₀`**: for positive mass, `N₀` is real on
the real axis, so its derivatives at `0` are real ([PR1] §5.1). -/
theorem ofReal_freeResponseCoeff (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < m₀) (k : ℕ) :
    (freeResponseCoeff n w ρ m₀ B k : ℂ) =
      iteratedDeriv k (AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (m₀ + ρ / 2 * ∑ i, w i)
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) B) 0 := by
  have hm' : 0 < m₀ + ρ / 2 * ∑ i, w i - ρ / 2 * ∑ i, w i := by simpa using hm
  rw [freeResponseCoeff, ← Complex.conj_eq_iff_re]
  exact AffineSignedPerm.conj_iteratedDeriv_chamberFreeRatio _ w ρ _ _ B isHermitian_pauli hρ hw
    hm' k

/-- `c₀ = N₀(0) = 1`. -/
theorem freeResponseCoeff_zero (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < m₀) :
    freeResponseCoeff n w ρ m₀ B 0 = 1 := by
  have hm' : 0 < m₀ + ρ / 2 * ∑ i, w i - ρ / 2 * ∑ i, w i := by simpa using hm
  rw [freeResponseCoeff, iteratedDeriv_zero,
    AffineSignedPerm.chamberFreeRatio_zero _ w ρ _ _ B
      (fun μ ↦ AffineSignedPerm.isHermitian_fromBlocks_pauli μ) hρ hw hm', Complex.one_re]

/-- **The odd coefficients vanish** (charge conjugation, [PR1] §5.1). -/
theorem freeResponseCoeff_of_odd {k : ℕ} (hk : Odd k) : freeResponseCoeff n w ρ m₀ B k = 0 := by
  rw [freeResponseCoeff, AffineSignedPerm.iteratedDeriv_chamberFreeRatio_of_odd _ w ρ _ _ B
    (fun μ ↦ AffineSignedPerm.isHermitian_fromBlocks_pauli μ)
    AffineSignedPerm.fromBlocks_pauli_one_mul_self
    AffineSignedPerm.fromBlocks_pauli_one_mul_map_star_mul (cubicBackground_inv n 1) hk,
    Complex.zero_re]

/-- **`c₄ = Re b_ch + 3 c₂²`** ([VT] L245, [PR1] (response-coefficient-relations)): `c₄ - 3c₂²`
is the real part of the quartic logarithmic response `b_ch = (log N₀)''''(0)`. -/
theorem freeResponseCoeff_four (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < m₀) :
    freeResponseCoeff n w ρ m₀ B 4 =
      (AffineSignedPerm.quarticChamberResponse (cubicProjHom fun _ : Fin 3 ↦ n)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (m₀ + ρ / 2 * ∑ i, w i)
        (cubicBackground (fun _ : Fin 3 ↦ n) 1) B).re + 3 * freeResponseCoeff n w ρ m₀ B 2 ^ 2 := by
  have hm' : 0 < m₀ + ρ / 2 * ∑ i, w i - ρ / 2 * ∑ i, w i := by simpa using hm
  have h4 := AffineSignedPerm.iteratedDeriv_four_chamberFreeRatio
    (cubicProjHom fun _ : Fin 3 ↦ n) w ρ (m₀ + ρ / 2 * ∑ i, w i)
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) B
    (fun μ ↦ AffineSignedPerm.isHermitian_fromBlocks_pauli μ)
    AffineSignedPerm.fromBlocks_pauli_one_mul_self
    AffineSignedPerm.fromBlocks_pauli_one_mul_map_star_mul (cubicBackground_inv n 1) hρ hw hm'
  rw [← ofReal_freeResponseCoeff B hρ hw hm, ← ofReal_freeResponseCoeff B hρ hw hm] at h4
  have := congrArg Complex.re h4
  simp only [Complex.ofReal_re, Complex.add_re] at this
  rw [this]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]

end FreeCoeff

/-! ### The reference roots -/

/-- **The zero-flux field-strength law** `E⁽⁰⁾_n` of the cubic torus `(ℤ/n)³` ([VT] L223–224):
the field strength of the chamber law with Pauli spins, weights `w`, Wilson parameter `ρ`,
lattice mass `μ` (diagonal `μ + (ρ/2) ∑ᵢ wᵢ`) and charge `q` (period `2π/q`), antiperiodic
fermions, conditioned on zero flux (`zeroFluxLaw`, `zeroFluxLaw_eq_cond`). -/
abbrev cubicZeroFluxFieldLaw (n : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q : ℝ) :
    Measure (CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 2 → ℝ) :=
  (zeroFluxLaw (m := fun _ : Fin 3 ↦ n) pauli w ρ (μ + ρ / 2 * ∑ i, w i)
    (2 * Real.pi / q)).map (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ n)
      (Pi.single ν 1)) (2 * Real.pi / q) 1)

/-- **The reference product** `E⁽⁰⁾_n ∏_c (e⁻ᵏ Hₖ(X_c; v_η) - c)` over the `(2L)³` reference
cells of side `pη/2` ([VT] `eq:vtm-reference-root`, inside the modulus). -/
def referenceProduct (n p L : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q η e c : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) : ℝ :=
  ∫ F, ∏ a : Fin 3 → Fin (2 * L), (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
    (RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F) - c)
      ∂cubicZeroFluxFieldLaw n w ρ μ q

/-- **The reference root** `Θ_k⁽⁰⁾` ([VT] `eq:vtm-reference-root`): on the reference torus
`(ℤ/n)³` with `2L` cells of side `pη/2` per direction (`n = Lp`), the `N_*`-th root,
`N_* = (2L)³`, of the modulus of the zero-flux expectation of the product over the cells of the
translated Wick polynomials `e⁻ᵏ Hₖ(X_c; v_η) - c` of the probe observables
`X_c = ⟨d â_c, F⟩`, `v_η = latticeVariance η β` the probe variance (`referenceProduct`). -/
def referenceRoot (n p L : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q η e c : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) : ℝ :=
  |referenceProduct n p L w ρ μ q η e c v β k| ^ (1 / ((2 * L : ℕ) : ℝ) ^ 3)

theorem referenceRoot_nonneg (n p L : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ μ q η e c : ℝ)
    (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) :
    0 ≤ referenceRoot n p L w ρ μ q η e c v β k := by
  rw [referenceRoot]
  exact Real.rpow_nonneg (abs_nonneg _) _

/-- **`Θ^{N_*}` is the modulus of the reference product**, `N_* = (2L)³`. -/
theorem referenceRoot_pow_card (n p : ℕ) [NeZero n] {L : ℕ} (hL : 0 < L) (w : Fin 4 → ℝ)
    (ρ μ q η e c : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) :
    referenceRoot n p L w ρ μ q η e c v β k ^ ((2 * L) ^ 3) =
      |referenceProduct n p L w ρ μ q η e c v β k| := by
  rw [referenceRoot, one_div, ← Nat.cast_pow]
  exact Real.rpow_inv_natCast_pow (abs_nonneg _) (pow_ne_zero 3 (by omega))

/-- The test two-form of a reference cell copy of a probe of bounded support has a finitely
supported plaquette sample. -/
theorem finite_support_plaquetteSample_referenceCellForm {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) {η : ℝ}
    (hη : 0 < η) (v : ProbeSpace) (c : Fin 3 → ℕ) :
    (Function.support (plaquetteSample η (probeTest η (referenceCellForm p η v β c)))).Finite := by
  have hs := wallForm_support (translateForm_support hβ v) p (η / 2) c
  refine finite_support_plaquetteSample (z := wallCentre p (η / 2) c (z + v)) (r := r + η)
    (fun μ ν y hy ↦ ?_) hη
  by_contra h
  exact hy (probeTest_eq_zero_of_far hs hη.le μ ν (lt_of_not_ge h))

/-- **The reference product is a centred mixed derivative** ([VT] `eq:external-Wick-product`,
[RR1] Proposition 3.2): for a probe of bounded support, the reference product is
`∏_c (∂_{t_c}ᵏ - c)` at `t = 0` of the compensated generating function
`t ↦ e^{-v_η ∑_c (t_c/e)²/2} E⁽⁰⁾ e^{∑_c (t_c/e) X_c}` of the zero-flux probe observables; hence
`Θ_k⁽⁰⁾` is the reference response norm of [RR1] (VT L568). -/
theorem referenceProduct_eq_centeredMixedDeriv (n p L : ℕ) [NeZero n] (hn : 2 ≤ n)
    {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ}
    (hρ : |ρ| < 1) (μ : ℝ) {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 < η) (e c : ℝ)
    (v : ProbeSpace) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (k : ℕ) :
    referenceProduct n p L w ρ μ q η e c v β k =
      centeredMixedDeriv k c (Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList (fun t ↦
        Real.exp (-latticeVariance η β * (∑ a, (e⁻¹ * t a) ^ 2) / 2) *
          ∫ F, Real.exp (∑ a, e⁻¹ * t a *
            RandomField.pairing (referenceCellSample n p η v β fun i ↦ a i) F)
            ∂cubicZeroFluxFieldLaw n w ρ μ q) := by
  have hfin := fun a : Fin 3 → Fin (2 * L) ↦
    finite_support_plaquetteSample_referenceCellForm hβ p hη v fun i ↦ (a i : ℕ)
  have h := integral_prod_pow_mul_scaledHermite_sub_pairing_probeCurvature_eq_centeredMixedDeriv
    (m := fun _ : Fin 3 ↦ n) (r := 2 * Real.pi / q) isHermitian_pauli pauli_mul_add_pauli_mul hw
    hw0 hw3 hρ (μ + ρ / 2 * ∑ i, w i) (div_pos (mul_pos two_pos Real.pi_pos) hq)
    (l := [0, 1, 2]) (by simp) (by simp) (fun _ _ ↦ hn)
    (fun a : Fin 3 → Fin (2 * L) ↦ referenceCellForm p η v β fun i ↦ (a i : ℕ)) hfin k
    (latticeVariance η β) e⁻¹ c (Finset.univ : Finset (Fin 3 → Fin (2 * L))).toList
    (Finset.nodup_toList _)
  rw [Finset.toList_toFinset] at h
  simp only [← periodizedSample_eq (hfin _)] at h
  exact h

end AbelianGauge
