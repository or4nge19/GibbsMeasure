/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ProbeResponseFourth
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants

/-!
# The ultraviolet threshold `N_uv(e)` of the free fourth-order coefficient

[QED3] eq:transfer-free-input (QED3.tex 31a47c5 L19842–19846; L19851–19855): "For each fixed
`e > 0`, qualitative lattice convergence in [`prop:response-fourth`] supplies a finite threshold
`N_uv(e) ≥ N_ref(e)` so that `|b_ch(η, R*) - b_{R*}(f)| ≤ e^σ` for every `N ≥ N_uv(e)`."

* `exists_uvThreshold_quarticChamberResponse_twoForm`: at the carrier's `b_ch(η, R)`
  (`quarticChamberResponse` of `prop:response-fourth`, `tendsto_quarticChamberResponse_twoForm`)
  on the meshes `η = L^{-N}` of an integer side `R` (`R L^N` sites per direction), every positive
  tolerance `δ` (the source's `e^σ`) and every `N_ref` admit `N_uv ≥ N_ref` with
  `‖b_ch(L^{-N}, R) - b_R(f)‖ ≤ δ` for all `N ≥ N_uv`. No rate of convergence is used.
* `exists_norm_probeTorusFourthResponse_sub_le_charge`: the volume clause
  `|b_{R*}(f) - b(f)| ≤ C_β^fr e` (L19847–19850) at the reference side `R* = h M r_K / L`, from the
  torus-removal bound of `prop:response-fourth` and eq:transfer-volume-error
  (`exp_neg_mass_mul_referenceScale_le`), with `C_β^fr = C e^{m̄ D} √h` for every probe position.

The identification `b_ch = c_4 - 3c_2²` of the free jets (`iteratedDeriv_four_chamberFreeRatio`)
and the remaining clauses of eq:transfer-free-input at the reference objects are owed
(Divergences QED3-RG-LEAF).
-/

@[expose] public section

open Filter Finset Matrix ContinuousLinearMap MeasureTheory MeasureTheory.Lp SchwartzMap Set
open CubicalCell (linkEquiv)
open CubicalCochain (cubicProjHom cubicProjHom_single)
open scoped Topology ContDiff

noncomputable section

namespace AbelianGauge

/-! ### Transport of the probe arguments -/

/-- The translate by `0` is the two-form itself. -/
theorem translateForm_zero (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) : translateForm 0 β = β := by
  funext μ ν y
  simp only [translateForm, sub_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [FiniteDimensional ℂ F] {γ : Fin 3 → F →L[ℂ] F} (hγ : IsCliffordFamily γ) {M : ℝ}
  (hM : 0 < M)

/-- **Transport of the torus fourth response**: `b_R(f)` depends on the side, the box corner and
the two-form only, not on the proofs of positivity and regularity passed with them. -/
theorem probeTorusFourthResponse_congr {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {c c' : Fin 3 → ℝ}
    {β β' : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hβ' : ∀ μ ν, ContDiff ℝ ∞ (β' μ ν) ∧ HasCompactSupport (β' μ ν))
    (hRR : R = R') (hc : c = c') (hββ : β = β') :
    probeTorusFourthResponse hγ hM hR c hβ = probeTorusFourthResponse hγ hM hR' c' hβ' := by
  subst hRR hc hββ
  rfl

omit [FiniteDimensional ℂ F] in
/-- **Transport of the continuum fourth response** `b(f)` along an equality of two-forms. -/
theorem probeFourthResponse_congr {β β' : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hβ' : ∀ μ ν, ContDiff ℝ ∞ (β' μ ν) ∧ HasCompactSupport (β' μ ν)) (hββ : β = β') :
    probeFourthResponse hγ hM hβ = probeFourthResponse hγ hM hβ' := by
  subst hββ
  rfl

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge

/-- **[QED3] eq:transfer-free-input, the threshold `N_uv(e)`** (QED3.tex 31a47c5 L19851–19855), at
the hypotheses of `prop:response-fourth` (`tendsto_quarticChamberResponse_twoForm`): for an integer
side `R ≥ D + 1` and an integer `L ≥ 2`, on the meshes `η = R / (R L^N) = L^{-N}`, every `δ > 0`
and every `N_ref` admit `N_uv ≥ N_ref` such that `‖b_ch(L^{-N}, R) - b_R(f)‖ ≤ δ` for every
`N ≥ N_uv` (qualitative convergence along the subsequence `R L^N → ∞`). -/
theorem exists_uvThreshold_quarticChamberResponse_twoForm {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) {L R : ℕ+} (hL : 2 ≤ (L : ℕ))
    (hDR : D + 1 ≤ ((R : ℕ) : ℝ)) {δ : ℝ} (hδ : 0 < δ) (Nref : ℕ) :
    ∃ Nuv ≥ Nref, ∀ N ≥ Nuv,
      ‖quarticChamberResponse
          (cubicProjHom (fun _ ↦ ((R * L ^ N : ℕ+) : ℕ)) :
            (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod ((R * L ^ N : ℕ+) : ℕ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) +
            ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
          (constantLink fun _ ↦ Real.pi / ((R * L ^ N : ℕ+) : ℕ))
          (fun b ↦ ((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) * ∑' z : Fin 3 → ℤ,
            probePotential (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
              (fun μ ν ↦ cubeAverage (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) (β μ ν))
              (linkEquiv.symm b).2
              (fun i ↦ (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
                  (ZMod.torusLift (linkEquiv.symm b).1) +
                (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i +
                ((R : ℕ) : ℝ) * z i)) -
        probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q - fun _ ↦ (((R : ℕ) : ℝ) - D) / 2) hβ‖ ≤ δ := by
  have hφ : Tendsto (fun N : ℕ ↦ R * L ^ N) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨(b : ℕ), fun N hN ↦ ?_⟩
    refine (PNat.coe_le_coe _ _).1 ?_
    rw [PNat.mul_coe, PNat.pow_coe]
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ (L : ℕ) ^ N := Nat.pow_le_pow_left hL N
    have h3 : (L : ℕ) ^ N ≤ (R : ℕ) * (L : ℕ) ^ N := Nat.le_mul_of_pos_left _ R.pos
    omega
  have h := ((tendsto_quarticChamberResponse_twoForm hρ hmbar hβ hanti hD hQ).1 _ hDR).1.comp hφ
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h δ hδ
  refine ⟨max Nref N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have h' := hN₀ N (le_of_max_le_right hN)
  rw [_root_.dist_eq_norm] at h'
  exact h'.le

/-- **[QED3] eq:transfer-free-input, the volume clause** (QED3.tex 31a47c5 L19847–19850: "`C_β^fr`
is independent of `e, N, T` and placement. Indeed, `prop:response-fourth` and
eq:transfer-volume-error give `|b_{R*}(f) - b(f)| ≤ C_β^fr e`"), at the reference side
`R* = h M r_K / L` under the scale premises of eq:transfer-volume-error (L19783–19786:
`1/L < m̄ h`, `M ≥ L²`, `r_K ≥ -log(e √h)`; `exp_neg_mass_mul_referenceScale_le`): one `C` serves
every probe position `v`, and `|b_{R*}(f_v) - b(f_v)| ≤ C e^{m̄ D} √h e`. -/
theorem exists_norm_probeTorusFourthResponse_sub_le_charge {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) :
    ∃ C : ℝ, ∀ (v : ProbeSpace) {h M rK L e : ℝ}, 0 < h → 0 < L → 0 < e → 0 ≤ rK →
      1 / L < mbar * h → L ^ 2 ≤ M → -Real.log (e * Real.sqrt h) ≤ rK →
      ∀ hDR : D + 1 ≤ h * M * rK / L,
      ‖probeTorusFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 ((add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
          (q + v - fun _ ↦ (h * M * rK / L - D) / 2)
          (contDiff_hasCompactSupport_translateForm hβ v) -
        probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 (contDiff_hasCompactSupport_translateForm hβ v)‖ ≤
        C * Real.exp (mbar * D) * Real.sqrt h * e := by
  obtain ⟨C, hC⟩ := (tendsto_quarticChamberResponse_twoForm hρ hmbar hβ hanti hD hQ).2.2.2
  have hC0 : 0 ≤ C := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1
    ((norm_nonneg _).trans (hC 0 (D + 1) le_rfl))
  refine ⟨C, fun v h M rK L e hh hL he hrK hmh hM hvK hDR ↦ (hC v _ hDR).trans ?_⟩
  have hvol := AbelianGauge.exp_neg_mass_mul_referenceScale_le hh hL he hrK hmh hM hvK
  have hsplit : Real.exp (-(mbar * (h * M * rK / L - D))) =
      Real.exp (mbar * D) * Real.exp (-(mbar * (h * M * rK / L))) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  calc C * (Real.exp (mbar * D) * Real.exp (-(mbar * (h * M * rK / L))))
      ≤ C * (Real.exp (mbar * D) * (e * Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le) hC0
    _ = C * Real.exp (mbar * D) * Real.sqrt h * e := by ring

/-- **[QED3] eq:transfer-free-input, the third display at `b_ch`** (QED3.tex 31a47c5 L19844–19859:
"`|c_4 - 3c_2² - b(f)| ≤ (C_β^fr + 1) e^σ` … Use `b_ch = c_4 - 3c_2²` and `e ≤ e^σ`"), at the
objects of `prop:response-fourth` and the untranslated probe (placement `v = 0`): one constant
`C ≥ 0` of the probe such that, under the scale premises of eq:transfer-volume-error
(`1/L < m̄h`, `M ≥ L²`, `r_K ≥ -log(e√h)`, L19783–19786) at an integer reference side
`R* = h M r_K / L ≥ D + 1`, for `0 < e ≤ 1` and `σ ≤ 1`, every `N_ref` admits
`N_uv ≥ N_ref` with `‖b_ch(L^{-N}, R*) - b(f)‖ ≤ (C_β^fr + 1) e^σ` for all `N ≥ N_uv`, where
`C_β^fr = C e^{m̄D} √h`. The identification `b_ch = c_4 - 3c_2²` at the reference coefficients
`referenceFreeCoeff` is owed (Divergences QED3-RG-LEAF). -/
theorem exists_uvThreshold_norm_quarticChamberResponse_sub_le {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv,
      ‖quarticChamberResponse
          (cubicProjHom (fun _ ↦ ((R * L ^ N : ℕ+) : ℕ)) :
            (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod ((R * L ^ N : ℕ+) : ℕ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) +
            ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i)
          (constantLink fun _ ↦ Real.pi / ((R * L ^ N : ℕ+) : ℕ))
          (fun b ↦ ((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) * ∑' z : Fin 3 → ℤ,
            probePotential (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
              (fun μ ν ↦ cubeAverage (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) (β μ ν))
              (linkEquiv.symm b).2
              (fun i ↦ (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
                  (ZMod.torusLift (linkEquiv.symm b).1) +
                (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) / 2) • unitVec (linkEquiv.symm b).2) i +
                ((R : ℕ) : ℝ) * z i)) -
        probeFourthResponse (isCliffordFamily_toEuclideanCLM_spinLift
          isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ‖ ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC⟩ := exists_norm_probeTorusFourthResponse_sub_le_charge hρ hmbar hβ hanti hD hQ
  refine ⟨max C 0, le_max_right _ _, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe
    hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := exists_uvThreshold_quarticChamberResponse_twoForm hρ hmbar hβ hanti
    hD hQ hL hDR (Real.rpow_pos_of_pos he σ) Nref
  refine ⟨Nuv, hNuv, fun N hN' ↦ ?_⟩
  have hDR' : D + 1 ≤ h * M * rK / ((L : ℕ) : ℝ) := hRe ▸ hDR
  have hvol := hC 0 hh (by positivity) he hrK hmh hM hvK hDR'
  rw [probeTorusFourthResponse_congr (hβ' := hβ)
      (hR' := (add_pos_of_nonneg_of_pos hD one_pos).trans_le hDR)
      (c := q + 0 - fun _ ↦ (h * M * rK / ((L : ℕ) : ℝ) - D) / 2)
      (c' := q - fun _ ↦ (((R : ℕ) : ℝ) - D) / 2) _ _ _ _ hRe.symm (by rw [add_zero, hRe])
      (translateForm_zero β),
    probeFourthResponse_congr (hβ' := hβ) _ _ _ (translateForm_zero β)] at hvol
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (hN N hN') hvol).trans ?_)
  have hes : e ≤ e ^ σ := by simpa using Real.rpow_le_rpow_of_exponent_ge he he1 hσ
  have hX : 0 ≤ Real.exp (mbar * D) * Real.sqrt h := by positivity
  have hA : C * (Real.exp (mbar * D) * Real.sqrt h * e) ≤
      max C 0 * (Real.exp (mbar * D) * Real.sqrt h * e) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hB : max C 0 * (Real.exp (mbar * D) * Real.sqrt h * e) ≤
      max C 0 * (Real.exp (mbar * D) * Real.sqrt h * e ^ σ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hes hX) (le_max_right _ _)
  calc e ^ σ + C * Real.exp (mbar * D) * Real.sqrt h * e
      = e ^ σ + C * (Real.exp (mbar * D) * Real.sqrt h * e) := by ring
    _ ≤ e ^ σ + max C 0 * (Real.exp (mbar * D) * Real.sqrt h * e ^ σ) :=
        add_le_add_right (hA.trans hB) _
    _ = (max C 0 * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by ring

end AffineSignedPerm
