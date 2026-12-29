/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ProbeResponseThreshold
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.ChamberDirac.ComplexGauge

/-!
# The reference free coefficients are the free response of `prop:response-fourth`

[QED3] eq:response-free-ratio (QED3.tex 31a47c5 L15886–15899): on antiperiodic chamber spinors
of `ℤ³/nℤ³`, `n = R/η`, the free ratio `N_0(t)` has the connection `B_t = tηA_η` of the sampled
periodic probe eq:response-periodic-probe, `c_j = N_0^{(j)}(0)`, `b_ch(η, R) = (log N_0)⁽⁴⁾(0)`;
"in the charge convention `q = e√η` and `â = √η A_η` … eq:cells-midpoint-source gives precisely
this source for the probe subsequently placed in a reference cell", and
eq:response-coefficient-relations gives `c_4 = b_ch + 3c_2²`.

The carrier has the two parametrizations of the source's one object: the reference coefficients
`referenceFreeCoeff` (antiperiodic background `cubicBackground`, `-1` on the seam links; source
`√η â_0` the periodized bond source of the cell copy, `periodizedSource`) and the response of
`prop:response-fourth` (`quarticChamberResponse` at the constant background `e^{iπ/n}` on every
link, `constantLink`; source `η ∑_z a⁰_{η,ν}(ηc + ηe_ν/2 + Rz)`). This file proves they agree:

* `chamberFreeRatio_mul_gaugeLinkField`, `quarticChamberResponse_mul_gaugeLinkField`: the free
  ratio and `b_ch` are gauge invariant;
* `cubicBackground_mul_gaugeLinkField`: the seam background is gauge equivalent to the constant
  background `e^{iπ/n}` (both have holonomy `-1` around every coordinate cycle);
* `sqrt_mul_periodizedSource_eq_tsum`: `√η â_0 = ηA_η` at every link of `(ℤ/n)³`
  (L15883, L15893–15895), for a continuous probe of bounded support and every mesh `η > 0`;
* `referenceFreeCoeff_four_sub`: **`c_4 - 3c_2² = Re b_ch(η, nη)`** at the reference
  coefficients of the probe placed at `0` (eq:response-coefficient-relations, L15911–15915, at
  the reference objects);
* `abs_referenceFreeCoeff_four_sub_sub_le`: **[QED3] eq:transfer-free-input, the third display at
  the reference coefficients** `|c_4 - 3c_2² - Re b(f)| ≤ (C_β^fr + 1) e^σ` (L19844–19859);
* `referenceCellForm_zero`, `periodizedSource_translateForm`, `referenceFreeCoeff_latticePoint`:
  the coefficients are **independent of the lattice placement** `v = ηx` (L19858);
* `abs_referenceFreeCoeff_four_sub_sub_le_latticePoint`: the third display at every lattice
  placement.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain CubicalCell Filter
open scoped ContDiff

namespace AffineSignedPerm

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
  (B : CubicalCell X (Fin (n + 1)) 1 → ℝ)

omit [DecidableEq X] [Fintype X] in
/-- The probe link field of a gauged background is the gauged probe link field. -/
theorem probeLink_mul_gaugeLinkField (g : X → Circle) (t : ℂ) :
    probeLink (τ * gaugeLinkField p g) B t =
      probeLink τ B t * fun b ↦ (gaugeLinkField p g b : ℂ) := by
  funext b
  simp only [probeLink, Pi.mul_apply, Circle.coe_mul]
  ring

/-- **Gauge invariance of the free ratio**: `N_0` is unchanged when the background `τ` is
multiplied by the link field of a gauge transformation. -/
theorem chamberFreeRatio_mul_gaugeLinkField (g : X → Circle) :
    chamberFreeRatio p γ w ρ M (τ * gaugeLinkField p g) B = chamberFreeRatio p γ w ρ M τ B := by
  funext t
  have hD := chamberDiracC_eq_diagonal_mul_mul_diagonal p γ w ρ M (z := probeLink τ B t)
    (z' := probeLink (τ * gaugeLinkField p g) B t) (fun x ↦ Circle.toUnits (g x))
    (fun x i ↦ by
      rw [probeLink_mul_gaugeLinkField]
      exact bondPhaseC_mul_gaugeLinkField p _ g x i)
  unfold chamberFreeRatio
  rw [hD, det_mul, det_mul, det_chamberDirac_mul_gaugeLinkField]
  congr 1
  rw [mul_comm (det (diagonal _)), mul_assoc, ← det_mul, diagonal_mul_diagonal]
  simp

/-- **Gauge invariance of `b_ch`**. -/
theorem quarticChamberResponse_mul_gaugeLinkField (g : X → Circle) :
    quarticChamberResponse p γ w ρ M (τ * gaugeLinkField p g) B =
      quarticChamberResponse p γ w ρ M τ B := by
  unfold quarticChamberResponse
  rw [chamberFreeRatio_mul_gaugeLinkField]

end Gauge

/-- `(a + 1).val - a.val` is `1`, except at `a = -1`, where it is `1 - N`. -/
theorem val_add_one_sub_val {N : ℕ} [NeZero N] (a : ZMod N) :
    (((a + 1).val : ℝ) - a.val) = if a = -1 then 1 - (N : ℝ) else 1 := by
  have hk := ZMod.val_lt a
  have hcast : ((a.val + 1 : ℕ) : ZMod N) = a + 1 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hv : (a + 1).val = (a.val + 1) % N := by rw [← hcast, ZMod.val_natCast]
  rcases Nat.lt_or_ge (a.val + 1) N with h | h
  · have hne : a ≠ -1 := by
      rintro rfl
      rw [neg_add_cancel, ZMod.val_zero, Nat.mod_eq_of_lt h] at hv
      omega
    rw [ite_eq_right hne, hv, Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hN : a.val + 1 = N := by omega
    have heq : a = -1 := by
      have h0 : a + 1 = 0 := by rw [← hcast, hN, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    have hR : (a.val : ℝ) + 1 = N := by exact_mod_cast hN
    rw [ite_eq_left heq, hv, hN, Nat.mod_self]
    push_cast
    linarith

/-- **The seam background is gauge equivalent to the constant background `e^{iπ/N}`**: with
`g(x) = exp(iπ/N ∑_μ x_μ)` (`x_μ ∈ {0, …, N-1}`), `τ · dg = constantLink (π/N)`. -/
theorem cubicBackground_mul_gaugeLinkField {n N : ℕ} [NeZero N] :
    AbelianGauge.cubicBackground (fun _ : Fin (n + 1) ↦ N) 1 *
        gaugeLinkField (cubicProjHom fun _ : Fin (n + 1) ↦ N)
          (fun x ↦ Circle.exp (Real.pi / N * ∑ μ, ((x μ).val : ℝ))) =
      constantLink fun _ ↦ Real.pi / N := by
  have hpi : Circle.exp Real.pi = -1 := by
    ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have hsum : ∑ μ, (((x + Pi.single ν (1 : ZMod N) : Fin (n + 1) → ZMod N) μ).val : ℝ) =
      ∑ μ, ((x μ).val : ℝ) + (((x ν + 1).val : ℝ) - (x ν).val) := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single ν]
    · simp
    · intro μ hμ
      simp [Pi.single_eq_of_ne hμ]
  rw [Pi.mul_apply, AbelianGauge.cubicBackground_linkEquiv, gaugeLinkField_linkEquiv,
    cubicProjHom_single, constantLink_linkEquiv, hsum, val_add_one_sub_val, mul_add,
    Circle.exp_add, inv_mul_cancel_left]
  split_ifs with h
  · rw [Pi.one_apply, zpow_one, mul_sub, mul_one, div_mul_cancel₀ _ hN, Circle.exp_sub, hpi,
      mul_comm, div_mul_cancel]
  · rw [mul_one, one_mul]

end AffineSignedPerm

namespace AbelianGauge

/-- **The reference cell copy at the cell `0` of the probe placed at `0` is the probe.** -/
theorem referenceCellForm_zero_zero (p : ℕ) (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    referenceCellForm p η 0 β 0 = β := by
  have hl : ∀ μ (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ), wallLayer p (η / 2) 0 μ γ = γ := by
    intro μ γ
    have h0 : latticePoint (η / 2) (Pi.single μ ((((0 : Fin 3 → ℕ) μ) * p : ℕ) : ℤ)) = 0 := by
      funext i
      simp [latticePoint]
    unfold wallLayer
    rw [ite_eq_left (show Even ((0 : Fin 3 → ℕ) μ) from ⟨0, rfl⟩), h0, translateForm_zero]
  simp only [referenceCellForm, wallForm, translateForm_zero, hl]

/-- **The reference bond source is the printed sampled periodic probe** (QED3.tex 31a47c5 L15883,
L15893–15895: `â = √η A_η`, `B_t = q(t/e)â`): on `(ℤ/n)³` with mesh `η > 0` and `R = nη`, for a
continuous two-form vanishing off a ball, `√η â_0(c, ν) = η ∑_z a⁰_{η,ν}(ηc + ηe_ν/2 + Rz)`,
`a⁰_{η,ν} = -∑_{μ≠ν} δ_{η,μ} J_η β_{μν}`, `ηc` the lattice point of `ZMod.torusLift c`. -/
theorem sqrt_mul_periodizedSource_eq_tsum {n : ℕ} [NeZero n] {η R : ℝ} (hη : 0 < η)
    (hR : (n : ℝ) * η = R) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (b : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1) :
    √η * periodizedSource (fun _ ↦ n) η β b =
      η * ∑' k : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν))
        (linkEquiv.symm b).2 (fun i ↦ (latticePoint η (ZMod.torusLift (linkEquiv.symm b).1) +
          (η / 2) • unitVec (linkEquiv.symm b).2) i + R * k i) := by
  classical
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  simp only [Equiv.symm_apply_apply]
  have hfin := finite_support_probeSource hsupp hη
  obtain ⟨G, hG⟩ : ∃ G : CubicalCell ProbeLattice (Fin 3) 1 → ℝ, G = fun a ↦
      if RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 a = linkEquiv (x, ν) then
        probeSource η β a else 0 := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin 3 → ℤ) → CubicalCell ProbeLattice (Fin 3) 1, ℓ = fun k ↦
      linkEquiv (ZMod.torusLift x + periodVec (fun _ ↦ n) k, ν) := ⟨_, rfl⟩
  have hcell : ∀ y : ProbeLattice, ∀ μ : Fin 3,
      RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (linkEquiv (y, μ)) =
        linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) y, μ) := fun _ _ ↦ rfl
  have hper : ∀ k, cubicProjHom (fun _ : Fin 3 ↦ n) (periodVec (fun _ ↦ n) k) = 0 := fun k ↦ by
    funext i
    simp [cubicProjHom_apply, periodVec]
  have hGℓ : ∀ k, G (ℓ k) = probeSource η β (ℓ k) := fun k ↦ by
    have hc : RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (ℓ k) =
        linkEquiv (x, ν) := by
      simp only [hℓ]
      rw [hcell, map_add, hper, add_zero, cubicProjHom_torusLift]
    rw [hG]
    exact ite_eq_left hc
  have hinj : Function.Injective ℓ := fun k k' hk ↦ by
    simp only [hℓ] at hk
    have h1 := congrArg Prod.fst (linkEquiv.injective hk)
    funext i
    have h2 := congrFun (add_left_cancel h1) i
    simp only [periodVec] at h2
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne n) h2
  have hrange : Function.support G ⊆ Set.range ℓ := fun a ha ↦ by
    obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective a
    have hc : RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1 (linkEquiv (y, μ)) =
        linkEquiv (x, ν) := by
      by_contra hne
      refine ha ?_
      rw [hG]
      exact ite_eq_right hne
    rw [hcell] at hc
    have hc' := linkEquiv.injective hc
    simp only [Prod.mk.injEq] at hc'
    obtain ⟨k, hk⟩ := torusLift_cubicProjHom (m := fun _ : Fin 3 ↦ n) y
    refine ⟨k, ?_⟩
    simp only [hℓ]
    rw [← hc'.1, ← hk, hc'.2]
  have hmap : periodizedSource (fun _ ↦ n) η β (linkEquiv (x, ν)) = ∑' a, G a := by
    rw [periodizedSource, dite_eq_left hfin, Finsupp.mapDomain, Finsupp.sum_apply,
      tsum_eq_sum (s := (Finsupp.ofSupportFinite _ hfin).support)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finsupp.single_apply, Finsupp.ofSupportFinite_coe, hG]
    · intro a ha
      simp only [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at ha
      simp only [hG, ha, ite_self]
  rw [hmap, ← hinj.tsum_eq hrange, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [hGℓ]
  simp only [hℓ]
  rw [probeSource_link, ← probePotential_cubeAverage hβ, ← mul_assoc, Real.mul_self_sqrt hη.le]
  congr 2
  funext i
  simp only [latticePoint, periodVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hR]
  push_cast
  ring

/-- **`c_4 - 3c_2² = Re b_ch` at the reference coefficients** ([QED3]
eq:response-coefficient-relations, QED3.tex 31a47c5 L15911–15915, and L15893–15895, at the
reference objects): for `ρ ≥ 0`, `w ≥ 0`,
`m̄ > 0`, `η > 0`, `R = nη` and a continuous probe vanishing off a ball, the reference
coefficients of the probe placed at `0` satisfy `c_4 - 3c_2² = Re b_ch(η, R)`, `b_ch` the quartic
response of `prop:response-fourth` (constant background `e^{iπ/n}`, connection `ηA_η`). -/
theorem referenceFreeCoeff_four_sub {n p : ℕ} [NeZero n] {w : Fin 4 → ℝ} {ρ mbar η R : ℝ}
    (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < mbar) (hη : 0 < η) (hR : (n : ℝ) * η = R)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, Continuous (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) :
    referenceFreeCoeff n p w ρ mbar η 0 β 4 - 3 * referenceFreeCoeff n p w ρ mbar η 0 β 2 ^ 2 =
      (AffineSignedPerm.quarticChamberResponse (cubicProjHom fun _ : Fin 3 ↦ n)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
        (AffineSignedPerm.constantLink fun _ ↦ Real.pi / n)
        (fun b ↦ η * ∑' k : Fin 3 → ℤ, probePotential η (fun μ ν ↦ cubeAverage η (β μ ν))
          (linkEquiv.symm b).2 (fun i ↦ (latticePoint η (ZMod.torusLift (linkEquiv.symm b).1) +
            (η / 2) • unitVec (linkEquiv.symm b).2) i + R * k i))).re := by
  have h4 := freeResponseCoeff_four
    (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η 0 β 0) b) hρ hw
    (mul_pos hm hη)
  unfold referenceFreeCoeff
  rw [h4, add_sub_cancel_right,
    ← AffineSignedPerm.quarticChamberResponse_mul_gaugeLinkField (cubicProjHom fun _ ↦ n) _ w ρ
      _ _ _ (fun x ↦ Circle.exp (Real.pi / n * ∑ μ, ((x μ).val : ℝ))),
    AffineSignedPerm.cubicBackground_mul_gaugeLinkField]
  congr 2
  funext b
  rw [referenceCellForm_zero_zero]
  exact sqrt_mul_periodizedSource_eq_tsum hη hR hβ hsupp b

/-- **[QED3] eq:transfer-free-input, the third display at the reference coefficients**
(QED3.tex 31a47c5 L19844–19859: "`|c_4 - 3c_2² - b(f)| ≤ (C_β^fr + 1) e^σ` … Use
`b_ch = c_4 - 3c_2²` and `e ≤ e^σ`"), at the hypotheses of `prop:response-fourth` and the probe
placed at `0`: one `C ≥ 0` of the probe such that, under the scale premises of
eq:transfer-volume-error at an integer reference side `R* = h M r_K / L ≥ D + 1`, for
`0 < e ≤ 1` and `σ ≤ 1`, every `N_ref` admits `N_uv ≥ N_ref` with
`|c_4 - 3c_2² - Re b(f)| ≤ (C_β^fr + 1) e^σ` for all `N ≥ N_uv`, `C_β^fr = C e^{m̄D} √h`, where
`c_j` are the reference coefficients on `(ℤ/(R* L^N))³` at mesh `η = L^{-N}` (any cell period
`p`). `b(f)` is real (`tendsto_quarticChamberResponse_twoForm`). -/
theorem abs_referenceFreeCoeff_four_sub_sub_le {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) {mbar : ℝ}
    (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv,
      |referenceFreeCoeff ((R * L ^ N : ℕ+) : ℕ) p ![6, 6 * √2, 6 * √2, 6] ρ mbar
          (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) 0 β 4 -
        3 * referenceFreeCoeff ((R * L ^ N : ℕ+) : ℕ) p ![6, 6 * √2, 6 * √2, 6] ρ mbar
          (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) 0 β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC0, hC⟩ :=
    AffineSignedPerm.exists_uvThreshold_norm_quarticChamberResponse_sub_le hρ hmbar hβ hanti hD hQ
  refine ⟨C, hC0, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := hC hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref
  refine ⟨Nuv, hNuv, fun N hN' ↦ ?_⟩
  have hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - q‖ ≤ D := fun μ ν y hy ↦ by
    have hy' := hQ μ ν (subset_tsupport _ hy)
    refine (pi_norm_le_iff_of_nonneg hD).2 fun i ↦ ?_
    have h1 := hy'.1 i
    have h2 := hy'.2 i
    simp only [Pi.add_apply] at h2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hn : (0 : ℝ) < ((R * L ^ N : ℕ+) : ℕ) := by exact_mod_cast PNat.pos _
  have hη : (0 : ℝ) < ((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ) :=
    div_pos (by exact_mod_cast PNat.pos _) hn
  have hRn : (((R * L ^ N : ℕ+) : ℕ) : ℝ) * (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) =
      ((R : ℕ) : ℝ) := mul_div_cancel₀ _ hn.ne'
  have hw : ∀ i, 0 ≤ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp
  rw [referenceFreeCoeff_four_sub hρ.1.le hw hmbar.1 hη hRn (fun μ ν ↦ (hβ μ ν).1.continuous)
    hsupp, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (hN N hN')

/-! ### Lattice placements -/

/-- **The reference cell copy at the cell `0` is the placed probe** `τ_v β`. -/
theorem referenceCellForm_zero (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    referenceCellForm p η v β 0 = translateForm v β := by
  have hl : ∀ μ (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ), wallLayer p (η / 2) 0 μ γ = γ := by
    intro μ γ
    have h0 : latticePoint (η / 2) (Pi.single μ ((((0 : Fin 3 → ℕ) μ) * p : ℕ) : ℤ)) = 0 := by
      funext i
      simp [latticePoint]
    unfold wallLayer
    rw [ite_eq_left (show Even ((0 : Fin 3 → ℕ) μ) from ⟨0, rfl⟩), h0, translateForm_zero]
  simp only [referenceCellForm, wallForm, hl]

/-- **Translation of the periodized bond source**: the periodized source of `τ_{ηw} g` is the
torus translate, by the image of `w`, of the periodized source of `g`. -/
theorem periodizedSource_translateForm (m : Fin 3 → ℕ) (η : ℝ)
    (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (w : ProbeLattice) :
    periodizedSource m η (translateForm (latticePoint η w) g) =
      (periodizedSource m η g).mapDomain (cellTranslate (cubicProjHom m w)) := by
  have hinj : ∀ v : ProbeLattice, Function.Injective (cellTranslate (ι := Fin 3) (k := 1) v) :=
    fun v c c' h ↦ by
      simpa only [cellTranslate_neg_cellTranslate] using congrArg (cellTranslate (-v)) h
  have hpt : probeSource η (translateForm (latticePoint η w) g) =
      probeSource η g ∘ cellTranslate (-w) := funext fun c ↦ by
    rw [probeSource_translateForm, Function.comp_apply]
    exact congrArg _ (CubicalCell.ext (sub_eq_add_neg _ _) rfl)
  by_cases h : (Function.support (probeSource η g)).Finite
  · have h' : (Function.support
        (probeSource η (translateForm (latticePoint η w) g))).Finite := by
      rw [hpt, Function.support_comp_eq_preimage]
      exact h.preimage (hinj _).injOn
    have hof : Finsupp.ofSupportFinite _ h' =
        (Finsupp.ofSupportFinite _ h).mapDomain (cellTranslate w) := by
      ext c
      conv_rhs => rw [← cellTranslate_cellTranslate_neg w c]
      rw [Finsupp.mapDomain_apply_of_injective (hinj w), Finsupp.ofSupportFinite_coe,
        Finsupp.ofSupportFinite_coe, hpt, Function.comp_apply]
    rw [periodizedSource, dite_eq_left h', periodizedSource, dite_eq_left h, hof,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext c
    exact CubicalCell.ext (map_add _ _ _) rfl
  · have h' : ¬ (Function.support
        (probeSource η (translateForm (latticePoint η w) g))).Finite := fun h' ↦ h <| by
      have he : probeSource η g =
          probeSource η (translateForm (latticePoint η w) g) ∘ cellTranslate w := by
        rw [hpt]
        funext c
        simp only [Function.comp_apply, cellTranslate_neg_cellTranslate]
      rw [he, Function.support_comp_eq_preimage]
      exact h'.preimage (hinj _).injOn
    simp only [periodizedSource, h, h', dite_false, Finsupp.mapDomain_zero]

/-- **The reference coefficients are independent of the lattice placement** (QED3.tex 31a47c5
L19858: "The coefficients are real and independent of lattice placement"; placements
`v ∈ ηℤ³`, L16255–16256): `c_k` of the probe placed at `ηx` equals `c_k` of the probe placed at
`0`. The seam background is gauge equivalent to the constant one (`cubicBackground_mul_…`),
under which the free ratio is translation invariant (`chamberFreeRatio_translate`). -/
theorem referenceFreeCoeff_latticePoint (n p : ℕ) [NeZero n] (w : Fin 4 → ℝ) (ρ mbar η : ℝ)
    (x : ProbeLattice) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : ℕ) :
    referenceFreeCoeff n p w ρ mbar η (latticePoint η x) β k =
      referenceFreeCoeff n p w ρ mbar η 0 β k := by
  set B₀ : CubicalCell (∀ _ : Fin 3, ZMod n) (Fin 3) 1 → ℝ := fun b ↦
    √η * periodizedSource (fun _ ↦ n) η β b with hB₀
  have hB : (fun b ↦ √η * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η (latticePoint η x) β 0) b) =
      fun b ↦ B₀ ⟨b.site + -cubicProjHom (fun _ : Fin 3 ↦ n) x, b.dirs⟩ := by
    funext b
    have hinj : Function.Injective (cellTranslate (ι := Fin 3) (k := 1)
        (cubicProjHom (fun _ : Fin 3 ↦ n) x)) := fun c c' h ↦ by
      simpa only [cellTranslate_neg_cellTranslate] using
        congrArg (cellTranslate (-cubicProjHom (fun _ : Fin 3 ↦ n) x)) h
    rw [referenceCellForm_zero, periodizedSource_translateForm]
    simp only [hB₀]
    congr 1
    conv_lhs => rw [← cellTranslate_cellTranslate_neg (cubicProjHom (fun _ : Fin 3 ↦ n) x) b]
    rw [Finsupp.mapDomain_apply_of_injective hinj]
    rfl
  have h0 : (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η 0 β 0) b) = B₀ := by
    rw [referenceCellForm_zero, translateForm_zero]
  have hgauge : ∀ B, AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
      (cubicBackground (fun _ : Fin 3 ↦ n) 1) B =
      AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
      (AffineSignedPerm.constantLink fun _ ↦ Real.pi / n) B := fun B ↦ by
    rw [← AffineSignedPerm.chamberFreeRatio_mul_gaugeLinkField (cubicProjHom fun _ ↦ n) _ w ρ
      _ _ B (fun x ↦ Circle.exp (Real.pi / n * ∑ μ, ((x μ).val : ℝ))),
      AffineSignedPerm.cubicBackground_mul_gaugeLinkField]
  unfold referenceFreeCoeff freeResponseCoeff
  rw [hB, h0, hgauge, hgauge, AffineSignedPerm.chamberFreeRatio_translate _ _ w ρ _ _ _
    (AffineSignedPerm.constantLink_translate _ _) B₀]

/-- **[QED3] eq:transfer-free-input, the third display at every lattice placement**
(QED3.tex 31a47c5 L19844–19859, with L19858 "independent of lattice placement" and the
placements `v ∈ ηℤ³` of L16255–16256): `abs_referenceFreeCoeff_four_sub_sub_le` at the
coefficients of the probe placed at `ηx`, for every `x ∈ ℤ³`, with the same `C` and thresholds
(`referenceFreeCoeff_latticePoint`). -/
theorem abs_referenceFreeCoeff_four_sub_sub_le_latticePoint {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    {mbar : ℝ} (hmbar : mbar ∈ Set.Ioc 0 1) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν) ∧ HasCompactSupport (β μ ν))
    (hanti : ∀ μ ν, β ν μ = -β μ ν) {q : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hQ : ∀ μ ν, tsupport (β μ ν) ⊆ Set.Icc q (q + fun _ ↦ D)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h M rK e σ : ℝ} {L R : ℕ+}, 2 ≤ (L : ℕ) → 0 < h → 0 < e → e ≤ 1 →
      σ ≤ 1 → 0 ≤ rK → 1 / ((L : ℕ) : ℝ) < mbar * h → ((L : ℕ) : ℝ) ^ 2 ≤ M →
      -Real.log (e * Real.sqrt h) ≤ rK → ((R : ℕ) : ℝ) = h * M * rK / ((L : ℕ) : ℝ) →
      D + 1 ≤ ((R : ℕ) : ℝ) → ∀ Nref : ℕ, ∃ Nuv ≥ Nref, ∀ N ≥ Nuv, ∀ x : ProbeLattice,
      |referenceFreeCoeff ((R * L ^ N : ℕ+) : ℕ) p ![6, 6 * √2, 6 * √2, 6] ρ mbar
          (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) x) β 4 -
        3 * referenceFreeCoeff ((R * L ^ N : ℕ+) : ℕ) p ![6, 6 * √2, 6 * √2, 6] ρ mbar
          (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ))
          (latticePoint (((R : ℕ) : ℝ) / ((R * L ^ N : ℕ+) : ℕ)) x) β 2 ^ 2 -
        (probeFourthResponse (AffineSignedPerm.isCliffordFamily_toEuclideanCLM_spinLift
          AffineSignedPerm.isHermitian_fromBlocks_pauli
          (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul))
          hmbar.1 hβ).re| ≤ (C * Real.exp (mbar * D) * Real.sqrt h + 1) * e ^ σ := by
  obtain ⟨C, hC0, hC⟩ := abs_referenceFreeCoeff_four_sub_sub_le hρ hmbar hβ hanti hD hQ p
  refine ⟨C, hC0, fun {h M rK e σ L R} hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref ↦ ?_⟩
  obtain ⟨Nuv, hNuv, hN⟩ := hC hL hh he he1 hσ hrK hmh hM hvK hRe hDR Nref
  refine ⟨Nuv, hNuv, fun N hN' x ↦ ?_⟩
  rw [referenceFreeCoeff_latticePoint, referenceFreeCoeff_latticePoint]
  exact hN N hN'

end AbelianGauge
