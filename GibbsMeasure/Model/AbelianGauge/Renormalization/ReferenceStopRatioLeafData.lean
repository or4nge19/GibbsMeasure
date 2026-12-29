/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeRepresentation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeLogPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowProjectedFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepInteractionScalar

/-!
# The terminal ratio and the twist mean at the leaf's data

The reference frame at the top tuned pair asks of the logarithm `G` of the stop's terminal ratio
the ratio identity `S_hG` (on the box `θ ∈ [-π, π]³` of `Ω_sf`, QED-TWIN r12) and, at fields of
nonzero directional mean, the one-mark bound `hw1M` (no line of the print). At the leaf's objects
(the stop level `k = k₀ + 1`, the field `P θ A = A + θ_{dir}/(e_k N')`, the tree logarithm `W` and
the determinant part `D` of the join's named premise N5), for `G = D + W - W(0)` (the frame's
`hrep`, QED3.tex 31a47c5 l.18991–18995):

* `AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`: `S_hG` on the box, a
  REDUCTION to the first line of eq:interacting-differentiated-norms at the leaf (l.18534–18536)
  and the tree smallness, with `D(0) = 0` and the covariance data discharged;
  `..._regime` and `..._regime_instance`: the other premises hold together at the print's
  `μ₋ = L^{-3}` eventually in the charge (joint witness, ruling 452/454).
* `AbelianGauge.add_div_dirConst_eq_sub_add`, `AbelianGauge.sub_dirConst_dirMean_mem_terminalSmall`,
  `AbelianGauge.add_dirConst_mem_terminalSmall`: a constant field moves between the twist and the
  field (`P θ A = P (θ + e_k N' a) (A - a)`), and the terminal small-field set is stable.
* `AbelianGauge.treeLog_eq_of_twist_eq_leafData`: `W` reads the field only through `P θ A`.
* `AbelianGauge.forall_mem_stopField_iff_dirMean_zero_leafData`: a one-mark bound of `G` holds on
  all of `Ω_sf` iff it holds at every `θ ∈ ℝ³` and every field of zero directional mean with
  `|curl A| ≤ p_t`: the twist `θ ∈ ℝ³` of prop:interacting-factor (l.18101–18104) and
  prop:interacting-one-cell (l.18185–18216) and the mean-zero fields of l.14864, which the print
  reduces to `V_t` by gauge invariance (l.14864–14870, l.18132); the premise `hw1M` at nonzero
  mean is the one-cell bound at the shifted twist `θ + e_k N' a`, in general outside the box.
* `AbelianGauge.exists_norm_exp_treeLog_le_leafData`: the premise P5 (`|e^G| ≤ B_t` on the torus
  `|t_c| = r_t`), a REDUCTION to the first line at radius `r_t`, the tree smallness, a bound of the
  scalar part of the interaction and the continuity of `D` (the size of the tree logarithm from
  `norm_treeLog_le_of_treeRootNorm`).
* `AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem`: the ratio identity
  at every field of the terminal small-field set (any directional mean), the stronger twin of the
  box statement (now its corollary).
* `AbelianGauge.twist_box_iff_all_iff_meanZero` (RV278): a property of the twisted field holds on
  `Ω_sf` iff at every twist, iff at every twist and zero mean, iff at the zero twist.
* `AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`: the regime
  implications at every `ε_V` with `7 ε_V < 1/4`; `..._regime_instance_orderedEpsilon`: the
  joint witness at the leaf's `ε_V = orderedEpsilon` (the `1/56` forms lie outside, ruling 481).
* `AbelianGauge.exists_norm_algebraMapInv_stepInteraction_le_leafData`: the premise (V0) of P5, a
  theorem; `AbelianGauge.exists_norm_exp_treeLog_le_leafData_of_line`: P5 without (V0).
* `AbelianGauge.add_div_dirConst_eq_sub_add_witness`,
  `AbelianGauge.dirConst_mem_terminalSmall_witness`: witnesses of the twist lemmas.

## References

* QED3.tex 31a47c5: l.18094–18107, l.18185–18216, l.18499–18536, l.18991–18995.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace Filter Topology

namespace AbelianGauge

open AffineSignedPerm Extraction Polymer

/-- **A constant field moves between the twist and the field**: for `s ≠ 0`,
`A + θ_{dir}/s = (A - a_{dir}) + (θ + s a)_{dir}/s` (the twist `c_θ` of the reference frame,
`P θ A = A + θ_{dir}/(e_k N')`, absorbs the directional mean of `A`). -/
theorem add_div_dirConst_eq_sub_add {X ι : Type*} (A : LatticeLink X ι → ℝ) (θ a : ι → ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    A + (fun l : LatticeLink X ι ↦ θ l.dir / s) =
      (A - fun l : LatticeLink X ι ↦ a l.dir) +
        fun l : LatticeLink X ι ↦ (θ + s • a) l.dir / s := by
  funext l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_div, mul_comm s, mul_div_assoc, div_self hs, mul_one]
  ring

/-- **Removing the directional mean keeps the terminal small-field set** and gives mean zero: the
curl of a field constant along each direction vanishes (`curl_dirConst`). -/
theorem sub_dirConst_dirMean_mem_terminalSmall {N : ℕ} [NeZero N] {t : ℝ}
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} (hA : A ∈ terminalSmall (Fin 3) N t) :
    (A - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean A l.dir) ∈
        terminalSmall (Fin 3) N t ∧
      dirMean (A - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean A l.dir) = 0 := by
  have hc : LatticeGauge.Abelian.curl (Pi.single · (1 : ZMod N))
      (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean A l.dir) = 0 :=
    curl_dirConst _ (dirMean A)
  refine ⟨?_, ?_⟩
  · intro p
    rw [map_sub, hc, sub_zero]
    exact hA p
  · rw [dirMean_sub, dirMean_dirConst, sub_self]

/-- **Adding a field constant along each direction keeps the terminal small-field set**. -/
theorem add_dirConst_mem_terminalSmall {N : ℕ} [NeZero N] {t : ℝ}
    {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ} (hA : A ∈ terminalSmall (Fin 3) N t)
    (f : Fin 3 → ℝ) :
    (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ f l.dir) ∈ terminalSmall (Fin 3) N t := by
  have hc : LatticeGauge.Abelian.curl (Pi.single · (1 : ZMod N))
      (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ f l.dir) = 0 :=
    curl_dirConst _ f
  intro p
  rw [map_add, hc, add_zero]
  exact hA p

/-- **Witness** (non-constant data) for `add_div_dirConst_eq_sub_add`: the hypothesis `s ≠ 0`
holds at `s = 2`, with the field `A(l) = l.dir + 1` (not constant: different values in different
directions, nonzero), the twist `θ(μ) = μ` and the constant `a(μ) = μ` (nonzero). -/
theorem add_div_dirConst_eq_sub_add_witness :
    (2 : ℝ) ≠ 0 ∧
      (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ) + 1) ⟨0, 0⟩ ≠
        (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ) + 1) ⟨0, 1⟩ ∧
      (fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ)) ≠ 0 ∧
      (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ) + 1) +
          (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ) / 2) =
        ((fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ) + 1) -
            fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) +
          fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦
            ((fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ)) + (2 : ℝ) • fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ))
              l.dir / 2 := by
  refine ⟨two_ne_zero, by norm_num, fun h ↦ ?_,
    add_div_dirConst_eq_sub_add (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦
      ((l.dir : ℕ) : ℝ) + 1) (fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ)) (fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ))
      two_ne_zero⟩
  have h1 := congrFun h 1
  norm_num at h1

/-- **Witness** (non-constant data) for `sub_dirConst_dirMean_mem_terminalSmall` and
`add_dirConst_mem_terminalSmall`: the field `A(l) = l.dir` (constant along each direction,
different in different directions) lies in the terminal small-field set at `t = 0` (its curl
vanishes, `curl_dirConst`) and has the nonzero directional mean `μ ↦ μ`, so the first lemma
moves a nonzero mean into the twist. -/
theorem dirConst_mem_terminalSmall_witness :
    (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) ∈
        terminalSmall (Fin 3) 2 0 ∧
      dirMean (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) ≠ 0 := by
  have hc : LatticeGauge.Abelian.curl (Pi.single · (1 : ZMod 2))
      (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) = 0 :=
    curl_dirConst _ (fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ))
  have hm : dirMean (fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦ ((l.dir : ℕ) : ℝ)) =
      fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ) :=
    dirMean_dirConst (fun μ : Fin 3 ↦ ((μ : ℕ) : ℝ))
  refine ⟨fun p ↦ ?_, fun h ↦ ?_⟩
  · simp only [hc, Pi.zero_apply, abs_zero, le_refl]
  · rw [hm] at h
    have h1 := congrFun h 1
    norm_num at h1

/-- **The box of `Ω_sf` is irrelevant for a property of the twisted field** (RV278's
`box_iff_all_iff_meanZero`, ruling 481; the print's twist `θ ∈ ℝ³` of prop:interacting-factor,
QED3.tex 31a47c5 l.18101–18104, and its mean-zero fields of l.14864): for `s ≠ 0`, the twisted
field `P θ A = A + θ_{dir}/s` and every property `Φ` of it, `Φ (P x.1 x.2)` holds on
`[-π, π]³ × {|curl A| ≤ p_t}` iff at every twist `θ ∈ ℝ³`, iff at every twist and every field of
zero directional mean, iff at the zero twist at every field. Proof: `P θ A = P 0 (A + θ_{dir}/s)`
(`add_dirConst_mem_terminalSmall`) and `P θ A = P (θ + s a) (A - a)` for the mean `a`
(`add_div_dirConst_eq_sub_add`, `sub_dirConst_dirMean_mem_terminalSmall`). The hypothesis `s ≠ 0`
holds at the leaf (`s = e_k N' > 0`); non-constant data: `dirConst_mem_terminalSmall_witness`. -/
theorem twist_box_iff_all_iff_meanZero {N : ℕ} [NeZero N] {pt s : ℝ} (hs : s ≠ 0)
    (Φ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Prop) :
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
        LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ :=
      fun θ A ↦ A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / s
    ((∀ x ∈ (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) N pt, Φ (P x.1 x.2)) ↔
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P θ A))) ∧
    ((∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P θ A)) ↔
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N pt, dirMean A = 0 → Φ (P θ A))) ∧
    ((∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P θ A)) ↔
      (∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P 0 A))) := by
  intro P
  have hP0 : ∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      P θ A = P 0 (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / s) := by
    intro θ A
    funext l
    simp only [P, Pi.add_apply, Pi.zero_apply, zero_div, add_zero]
  have hbox0 : (0 : Fin 3 → ℝ) ∈ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi :=
    Set.mem_univ_pi.2 fun _ ↦ ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩
  have hall0 : (∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P 0 A)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N pt, Φ (P θ A) := by
    intro H θ A hA
    rw [hP0 θ A]
    exact H _ (add_dirConst_mem_terminalSmall hA fun μ ↦ θ μ / s)
  refine ⟨⟨fun H ↦ hall0 fun A hA ↦ H (0, A) ⟨hbox0, hA⟩, fun H x hx ↦ H x.1 x.2 hx.2⟩,
    ⟨fun H θ A hA _ ↦ H θ A hA, fun H θ A hA ↦ ?_⟩, ⟨fun H A hA ↦ H 0 A hA, hall0⟩⟩
  have h2 := sub_dirConst_dirMean_mem_terminalSmall hA
  have h := H (θ + s • dirMean A) _ h2.1 h2.2
  have hP : P (θ + s • dirMean A)
      (A - fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ dirMean A l.dir) = P θ A :=
    (add_div_dirConst_eq_sub_add A θ (dirMean A) hs).symm
  rw [← hP]
  exact h

/-- WEAKER THAN THE PRINT, said first: as `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`
(the twist on the box `[-π, π]³`, the print's prop:interacting-factor has `θ ∈ ℝ³`, l.18101–18104;
the covariance at a lower mass bound). REDUCTION to the same premises (L1) and (T), with the same
regime implications (`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`) and
joint witness at the leaf's `ε_V` (`..._regime_instance_orderedEpsilon`).
**The ratio identity at every field of the terminal small-field set** (QED3.tex 31a47c5
prop:interacting-factor l.18094–18107, eq:interacting-terminal-ratio, with l.18510–18513, l.18801
and l.18991–18995): the stronger twin of `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`
without the zero-mean premise; for the leaf's objects of the join's named premise N5, every mark
`|t_i| < t_x`, every `θ ∈ [-π, π]³` and every field `A` with `|curl A| ≤ p_t` (any directional
mean), `Y_stop(P θ A; 𝒞(t)) = Y_stop(P θ A; 𝒞(0)) e^{D(t) + W(t; θ, A) - W(0; θ, A)}`. Its zero-mean
premise is the one of the box statement, which is unused there (RV278); with
`twist_box_iff_all_iff_meanZero` it reaches every twist `θ ∈ ℝ³` (ruling 481). -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (pt tx : ℝ)
    {μm ϑ₀ rbar : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℕ)
    (hsmall : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * μm⁻¹ *
      (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2) :
    let k : ℕ := k₀ + 1
    let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
    let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
              ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
            (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K
                (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
              (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
        (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
          (depthMass L mbar K) (q j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
    (∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt,
      ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) →
        ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + μm⁻¹))
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ (θ, A))) (Vp (θ, A) t) ≤ rbar) →
    ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) →
      ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt,
      Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) =
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) *
          Complex.exp (D t + W (θ, A) t - W (θ, A) 0) := by
  obtain rfl : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  obtain rfl : αχ = fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)) := funext hαχ
  intro k mt εv Ystop P μs mtc Cf Dop Iw Vp W D hline t ht θ hθ A hA
  have h0 : ∀ i : ↥F, ‖(0 : ↥F → ℂ) i‖ < tx := fun i ↦ by
    simpa using (norm_nonneg (t i)).trans_lt (ht i)
  have hD0 : D 0 = 0 := by
    simp only [D, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m Tr K _ k X
  have hk : 1 ≤ k := Nat.le_add_left 1 k₀
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL')
  have hb : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff L k := sub_le_blockPenaltyCoeff hL' hk
  exact chamberTerminalDensity_eq_mul_exp_add_treeLog_sub hρ0 hρ1 ((L : ℝ) ^ k * depthMass L mbar K)
    L hL1 k hk (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m)
    (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1)
    (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - k)))
    (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
      ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) mt εv k : ℂ) mtc
    (connectedPolymers (L * chamberFlowSide L m Tr K k))
    (fun X ζ ↦ accumulatedDeterminant
      (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
      (A := fun n ↦ LatticeLink
        (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
      (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
      (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
        (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding
        else ∅)
      (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
        (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦
            Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
              (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
      (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K n) n
        (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
      k X ζ)
    (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs k).1.1)
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
    (P θ A) (fun u : ↥F ↦ ĉ u) (fun _ σ ↦ σ.equivFin.symm) hb0 hb hμm0 hμm hμe hϑ₀ hϑ₀θ
    (dJ (θ, A)) hsmall t (hline θ hθ A hA t ht) (hline θ hθ A hA 0 h0) hD0

/-- WEAKER THAN THE PRINT, said first: the twist `θ` on the box `[-π, π]³` of `Ω_sf` only (the
print's prop:interacting-factor has `θ ∈ ℝ³`, l.18101–18104; the reference frame reads `S_hG` only
on the box, QED-TWIN r12); the marks on the open polydisc of radius `t_x` (the print's ratio is
on `D(t_x^+)`, l.18101–18102, `t_x < t_x^+`); the covariance at a lower mass bound
`0 < μ₋ ≤ μ_k = L^k m̂(K)`, `μ₋ ≤ 12e`, `b₋ = 1 - L⁻¹`, `0 ≤ ϑ₀ ≤ θ_CT/2`; any index distance `d_J`.
REDUCTION, premises named first: (L1) the first line of eq:interacting-differentiated-norms at the
leaf, `ρ_G(V_+(t; θ, A); w_δ) ≤ r̄` for every field of the box and every mark of the open polydisc
of radius `t_x` (QED3.tex 31a47c5 l.18534–18536 on `|t|_∞ ≤ t_x`; its frame form is
`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le`, which reaches this
`V_+` through `ExteriorAlgebra.gaussianForm_eq_neg_sum_barredRows` and
`chamberStepInteraction_eq_sum_map_localInteraction` (the join bridge
ReferenceStopFieldJoinBridges.lean:327, QED-TWIN's branch); joint witness of
its premises `exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`); (T) the tree smallness
`α_G r̄ ≤ 1/2` (l.18521–18527). REGIME-DEPENDENT hypotheses (ruling 454): `μ₋ ≤ L^k m̂(K)` and (T),
both implied at the print's `μ₋ = L^{-3}` (l.14696–14699) by
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime` (stop depth at most two,
`inv_pow_three_le_stopMass`; the tree smallness eventually in the charge, `treeSmall_eventually`);
JOINT witness at the leaf's `ε_V = orderedEpsilon`:
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance_orderedEpsilon` (the
`ε_V = 1/56` forms `..._regime`, `..._regime_instance` lie OUTSIDE the leaf's regime, ruling 481;
the general form is `..._regime_of_eps`). DISCHARGED:
the vanishing `D(0) = 0` (`accumulatedDeterminant_flow_apply_zero`), the covariance bounds and the
invertibility at `D_*(𝒜)` (`chamberTerminalDensity_eq_mul_exp_add_treeLog`), `b₋ ≤ b_k`
(`sub_le_blockPenaltyCoeff`).
**The premise `S_hG` of the reference frame at the leaf's data, on the box** (QED3.tex 31a47c5
prop:interacting-factor l.18094–18107, the terminal ratio of eq:interacting-terminal-ratio, with
eq:interacting-real-Gaussian-factor l.18510–18513 and l.18801): for the leaf's objects of the
join's named premise N5 (`Y_stop`, `P`, `D`, `W` as written there) and every mark `t` with
`|t_i| < t_x`, every `θ ∈ [-π, π]³` and every field `A` of the terminal small-field set,
`Y_stop(P θ A; 𝒞(t)) = Y_stop(P θ A; 𝒞(0)) e^{G(t; θ, A)}` for `G = D + W - W(0)`. -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (pt tx : ℝ)
    {μm ϑ₀ rbar : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℕ)
    (hsmall : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * μm⁻¹ *
      (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2) :
    let k : ℕ := k₀ + 1
    let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
    let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) (399 / 400)
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
              ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m Tr K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m Tr K n))
            (fun n Y ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m Tr K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m Tr K n = L * chamberFlowSide L m Tr K
                (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m Tr K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m Tr K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (fun n ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
              (chamberFlowProjectedFamily L hL m Tr K bE) mt n).1) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
        (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
          (depthMass L mbar K) (q j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
    (∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt,
      ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) →
        ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + μm⁻¹))
          (ExteriorAlgebra.diamWeight ϑ₀ (dJ (θ, A))) (Vp (θ, A) t) ≤ rbar) →
    ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) →
      ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt, dirMean A = 0 →
      Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) =
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) *
          Complex.exp (D t + W (θ, A) t - W (θ, A) 0) := by
  intro k mt εv Ystop P μs mtc Cf Dop Iw Vp W D hline t ht θ hθ A hA _
  exact chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem hρ0 hρ1 L hL hL1 bE m Tr K
    vK mbar k₀ q hq αχ hαχ F ĉ pt tx hμm0 hμm hμe hϑ₀ hϑ₀θ dJ hsmall hline t ht θ hθ A hA

/-- **The regime implications for `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData` at every
tree-smallness exponent** (ruling 454; ruling 481 D1: the leaf's exponent is
`ε_V = orderedEpsilon = 1/200`, premises.md (N1, `εV`), QED3.tex 31a47c5 l.13374): at the print's
lower mass `μ₋ = L^{-3}` (l.14696–14699), with `ϑ₀ = θ_CT/2` and
`r̄ = 4 h_G² C_K e_V^{2ε_V} + 650 K_pol e_V^{1/4-7ε_V}` (the bound of the frame's first line,
l.18534–18536), for every `0 < ε_V` with `7 ε_V < 1/4`, every `L > 1`, every stop of depth
`s ≤ 2` (`k + s = K`) and all `C_K`, `K_pol`: the premises `0 < μ₋ ≤ L^k m̂(K)`, `μ₋ ≤ 12e`,
`0 ≤ ϑ₀ ≤ θ_CT/2` and the tree smallness `α_G r̄ ≤ 1/2` hold together for every charge `e_V`
near `0⁺` (`inv_pow_three_le_stopMass`, `treeSmall_eventually`). -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps {L : ℕ} (hL : 1 < L)
    {mbar : ℝ} (hm : 0 < mbar) {K k s : ℕ} (hks : k + s = K) (hs : s ≤ 2) (CK KV : ℝ)
    {εV : ℝ} (hε : 0 < εV) (hε' : 7 * εV < 1 / 4) :
    ∀ᶠ eV in 𝓝[>] (0 : ℝ),
      0 < (L : ℝ)⁻¹ ^ 3 ∧ (L : ℝ)⁻¹ ^ 3 ≤ (L : ℝ) ^ k * depthMass L mbar K ∧
      (L : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 ∧ 0 ≤ (L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
      (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
        (4 * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 * CK * eV ^ (2 * εV) +
          650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have hμ0 : 0 < (L : ℝ)⁻¹ ^ 3 := pow_pos (inv_pos.2 hL0) 3
  have hμ1 : (L : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 := by
    have h1 : (L : ℝ)⁻¹ ^ 3 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hL.le))
    have h2 := Real.add_one_le_exp (1 : ℝ)
    linarith
  filter_upwards [treeSmall_eventually (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 *
    ((L : ℝ)⁻¹ ^ 3)⁻¹ * (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3)
    (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) CK KV εV hε hε']
    with eV hev
  exact ⟨hμ0, inv_pow_three_le_stopMass hL hm hks hs, hμ1, by positivity, hev⟩

/-- **The regime implications for `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`**
(ruling 454): at the print's lower mass `μ₋ = L^{-3}` (QED3.tex 31a47c5 l.14696–14699), with
`ϑ₀ = θ_CT/2` and `r̄ = 4 h_G² C_K e_V^{2ε_V} + 650 K_pol e_V^{1/4-7ε_V}` (the bound of the frame's
first line, l.18534–18536, at `ε_V = 1/56`), for every stop of depth `s ≤ 2` (`k + s = K`; the
reference stop has depth `1` or `2`, `exists_chargeCeiling_referenceStop_massWindow`) and all
`C_K`, `K_pol`: the premises `0 < μ₋ ≤ L^k m̂(K)`, `μ₋ ≤ 12e`, `0 ≤ ϑ₀ ≤ θ_CT/2` and the tree
smallness `α_G r̄ ≤ 1/2` hold together for every charge `e_V` near `0⁺`. PINNED at `ε_V = 1/56`,
OUTSIDE the leaf's `ε_V = orderedEpsilon = 1/200` (ruling 481); the corollary at `ε_V = 1/56` of
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`. -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime {L : ℕ} (hL : 1 < L)
    {mbar : ℝ} (hm : 0 < mbar) {K k s : ℕ} (hks : k + s = K) (hs : s ≤ 2) (CK KV : ℝ) :
    ∀ᶠ eV in 𝓝[>] (0 : ℝ),
      0 < (L : ℝ)⁻¹ ^ 3 ∧ (L : ℝ)⁻¹ ^ 3 ≤ (L : ℝ) ^ k * depthMass L mbar K ∧
      (L : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 ∧ 0 ≤ (L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
      (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
          (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
        (4 * (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 * CK * eV ^ (2 * (1 / 56 : ℝ)) +
          650 * KV * eV ^ (1 / 4 - 7 * (1 / 56 : ℝ))) ≤ 1 / 2 :=
  chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps hL hm hks hs CK KV
    (by norm_num) (by norm_num)

/-- **JOINT witness (ruling 452/454) for `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`**:
at `L = 3` (odd, `1 < L`), `m̄ = 1/2`, the stop level `k = 4` at depth `2` (`K = 6`),
`C_K = K_pol = 1`,
`ε_V = 1/56` (OUTSIDE the leaf's `ε_V = orderedEpsilon`, ruling 481; the leaf's instance is
`..._regime_instance_orderedEpsilon`): one charge `e_V > 0` at which all premises other than (L1)
hold together at
`μ₋ = 3^{-3}`, `ϑ₀ = θ_CT/2`, `r̄ = 4 h_G² e_V^{1/28} + 650 e_V^{1/8}`; the premises `0 ≤ ρ ≤ 1`,
`q_i = e^{-v̂_{K-i}}` and `α_χ = π/q` hold at the leaf's own data (by definition, any
`0 ≤ ρ ≤ 1`). (L1) is the conclusion of the frame's first line
(`exists_treeRootNorm_polymerInteraction_stopLegMap_chamberPhotonField_le`), named with its joint
witness `exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`. -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance :
    ∃ eV : ℝ, 0 < eV ∧
      0 < ((3 : ℕ) : ℝ)⁻¹ ^ 3 ∧ ((3 : ℕ) : ℝ)⁻¹ ^ 3 ≤ ((3 : ℕ) : ℝ) ^ 4 * depthMass 3 (1 / 2) 6 ∧
        ((3 : ℕ) : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 ∧ 0 ≤ ((3 : ℕ) : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
        (2 * (1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * (((3 : ℕ) : ℝ)⁻¹ ^ 3)⁻¹ *
            (24 / (((3 : ℕ) : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
          (4 * (1 + √((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + (((3 : ℕ) : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 * 1 *
            eV ^ (2 * (1 / 56 : ℝ)) +
            650 * 1 * eV ^ (1 / 4 - 7 * (1 / 56 : ℝ))) ≤ 1 / 2 := by
  obtain ⟨eV, h, hpos⟩ := ((chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime
    (L := 3) (by norm_num) (mbar := 1 / 2) (by norm_num) (K := 6) (k := 4) (s := 2) rfl le_rfl
      1 1).and self_mem_nhdsWithin).exists
  exact ⟨eV, hpos, h⟩

/-- **JOINT witness (ruling 452/454/481) for `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`
and its twin `..._of_mem`, at the leaf's `ε_V = orderedEpsilon`**: one charge `e_V > 0` at which
all premises other than (L1) hold together at `μ₋ = 3^{-3}`, `ϑ₀ = θ_CT/2`,
`r̄ = 4 h_G² e_V^{2ε_V} + 650 e_V^{1/4-7ε_V}`, `ε_V = orderedEpsilon = 1/200` (the leaf's), at the
toy values `L = 3`, `m̄ = 1/2`, `k = 4`, `K = 6` (depth `2`), `C_K = K_pol = 1`. The toy values
`L`, `C_K`, `K_pol` are not the leaf's; they are covered by the `∀` of
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps` (every `L > 1`, `C_K`,
`K_pol`, depth at most two). (L1) is named with
`exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`. -/
theorem chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance_orderedEpsilon :
    ∃ eV : ℝ, 0 < eV ∧
      0 < ((3 : ℕ) : ℝ)⁻¹ ^ 3 ∧ ((3 : ℕ) : ℝ)⁻¹ ^ 3 ≤ ((3 : ℕ) : ℝ) ^ 4 * depthMass 3 (1 / 2) 6 ∧
        ((3 : ℕ) : ℝ)⁻¹ ^ 3 ≤ 12 * Real.exp 1 ∧ 0 ≤ ((3 : ℕ) : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2 ∧
        (2 * (1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * (((3 : ℕ) : ℝ)⁻¹ ^ 3)⁻¹ *
            (24 / (((3 : ℕ) : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3) *
          (4 * (1 + √((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + (((3 : ℕ) : ℝ)⁻¹ ^ 3)⁻¹)) ^ 2 * 1 *
            eV ^ (2 * orderedEpsilon) +
            650 * 1 * eV ^ (1 / 4 - 7 * orderedEpsilon)) ≤ 1 / 2 := by
  obtain ⟨eV, h, hpos⟩ := ((chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps
    (L := 3) (by norm_num) (mbar := 1 / 2) (by norm_num) (K := 6) (k := 4) (s := 2) rfl le_rfl
      1 1 (εV := orderedEpsilon) (by norm_num [orderedEpsilon])
      (by norm_num [orderedEpsilon])).and self_mem_nhdsWithin).exists
  exact ⟨eV, hpos, h⟩

/-- **The tree logarithm at the leaf reads the field only through the twisted field** `P θ A`: for
the leaf's objects of the join's named premise N5, `P θ A = P θ' A'` implies `W (θ, A) = W (θ', A')`
(definitional: `D_*`, `I` and `V_+` are evaluated at `H_k^ph(P θ A)`). Used by
`forall_mem_stopField_iff_dirMean_zero_leafData` at the shift `P θ A = P (θ + e_k N' a) (A - a)`. -/
theorem treeLog_eq_of_twist_eq_leafData {ρ : ℝ} (L : ℕ) [NeZero L] (hL : Odd L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) :
    let k : ℕ := k₀ + 1
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    ∀ x x' : (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ),
      P x.1 x.2 = P x'.1 x'.2 → W x = W x' := by
  intro k P μs mtc Cf Dop Iw Vp W x x' h
  funext t
  simp only [W, Iw, Vp, Dop, h]

/-- **The premise `hw1M` is the print's one-cell bound at the shifted twist** (the paper gap of the
frame's `hw1M`, which the print does not state: QED3.tex 31a47c5 prop:interacting-factor
l.18101–18104 and prop:interacting-one-cell l.18185–18216 take `θ ∈ ℝ³` and `A ∈ V_t` (l.16515,
l.13860), reached from the mean-zero fields with `|curl A| ≤ p_t` of l.14864 by gauge invariance
(l.14864–14870, l.18132); the frame's `Ω_sf` takes `θ` in the box and every field of
`|curl A| ≤ p_t`). For the leaf's objects of the join's named premise N5, `G = D + W - W(0)`, every
function `ℓ₀`, bound `M₁` and radius `r`: the one-mark bound `|G(t e_c; x) - ℓ₀(t)| ≤ M₁` on
`|t| = r` holds at every field `x` of `Ω_sf` iff it holds at every `θ ∈ ℝ³` and every field of
`|curl A| ≤ p_t` with zero directional mean. Proof: `P θ A = P (θ + e_k N' a) (A - a)` for the mean
`a` of `A` (`add_div_dirConst_eq_sub_add`, `sub_dirConst_dirMean_mem_terminalSmall`), and
`P θ A = P 0 (A + θ_{dir}/(e_k N'))` with `0` in the box; `W` reads `x` only through `P`
(`treeLog_eq_of_twist_eq_leafData`). So `hw1M` at a field of mean `a ≠ 0` and twist `θ` is the
print's bound eq:interacting-one-cell-error at `θ + e_k N' a`, in general outside the box. -/
theorem forall_mem_stopField_iff_dirMean_zero_leafData {ρ : ℝ} (L : ℕ) [NeZero L] (hL : Odd L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (pt : ℝ) :
    let k : ℕ := k₀ + 1
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
        (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
          (depthMass L mbar K) (q j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
    ∀ (ℓ₀ : ℂ → ℂ) (M₁ r : ℝ),
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Metric.sphere (0 : ℂ) r,
        ‖D (Pi.single c z) + W x (Pi.single c z) - W x 0 - ℓ₀ z‖ ≤ M₁) ↔
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt,
        dirMean A = 0 → ∀ c : ↥F, ∀ z ∈ Metric.sphere (0 : ℂ) r,
          ‖D (Pi.single c z) + W (θ, A) (Pi.single c z) - W (θ, A) 0 - ℓ₀ z‖ ≤ M₁) := by
  intro k Ωsf P μs mtc Cf Dop Iw Vp W D ℓ₀ M₁ r
  have hW : ∀ x x' : (Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ),
      P x.1 x.2 = P x'.1 x'.2 → W x = W x' :=
    treeLog_eq_of_twist_eq_leafData (ρ := ρ) L hL bE m Tr K vK mbar k₀ q αχ F ĉ
  have hs : Real.exp (-depthLogCharge L vK (K - k)) *
      ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (Nat.cast_pos.2 (NeZero.pos _))).ne'
  constructor
  · intro H θ A hA _ c z hz
    have hx : ((0 : Fin 3 → ℝ), A + fun l : LatticeLink (Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
          ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))) ∈ Ωsf :=
      Set.mem_prod.2 ⟨Set.mem_univ_pi.2 fun _ ↦
        ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩,
        add_dirConst_mem_terminalSmall hA fun μ ↦ θ μ / (Real.exp (-depthLogCharge L vK (K - k)) *
          ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))⟩
    have hP : P (0 : Fin 3 → ℝ) (A + fun l : LatticeLink (Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
          ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))) = P θ A := by
      funext l
      simp only [P, Pi.add_apply, Pi.zero_apply, zero_div, add_zero]
    have h := H _ hx c z hz
    rwa [hW (_, _) (θ, A) hP] at h
  · intro H x hx c z hz
    obtain ⟨θ, A⟩ := x
    have h2 := sub_dirConst_dirMean_mem_terminalSmall (Set.mem_prod.1 hx).2
    have hP : P (θ + (Real.exp (-depthLogCharge L vK (K - k)) *
        ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ)) • dirMean A)
        (A - fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
          dirMean A l.dir) =
        P θ A :=
      (add_div_dirConst_eq_sub_add A θ (dirMean A) hs).symm
    have h := H (θ + (Real.exp (-depthLogCharge L vK (K - k)) *
      ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ)) • dirMean A) _ h2.1 h2.2 c z hz
    rwa [hW (_, _) (θ, A) hP] at h

/-- WEAKER THAN THE PRINT (no print line: the frame's premise P5), said first: the covariance at a
lower mass bound as in `chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`.
REDUCTION, premises named first: (L1) the first line of eq:interacting-differentiated-norms at the
leaf on the closed polydisc of radius `r_t` at every field of `Ω_sf` (QED3.tex 31a47c5
l.18534–18536 on `|t|_∞ ≤ t_x`; the frame's `r_t = t_x/4`), as in
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData`; (T) the tree smallness `α_G r̄ ≤ 1/2`;
(V0) a bound `B₀` of the scalar part `|V_0(t; x)| = |∑_X E^a_{00}(X; t)|` of the interaction on that
polydisc at every field of `Ω_sf` (a theorem at every field and mark:
`exists_norm_algebraMapInv_stepInteraction_le_leafData`; the corollary without (V0) is
`exists_norm_exp_treeLog_le_leafData_of_line`); (D) the determinant part `D` continuous on that
closed polydisc (QED-TWIN's `D` analytic at the leaf:
`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData`,
ReferenceStopFieldJoinBridges.lean:153 on QED-TWIN's branch, on the `t_x^+` polydisc, restricted by
`ContinuousOn.mono`). REGIME-DEPENDENT: (T) and `μ₋ ≤ L^k m̂(K)` (implied by
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`, joint instance at the
leaf's `ε_V`: `..._regime_instance_orderedEpsilon`).
DISCHARGED: the size of the tree logarithm `|W(t; x)| ≤ |V_0(t; x)| + 2 |X × 2| r̄`
(`norm_treeLog_le_of_treeRootNorm`) and the bound of `D` on the compact polydisc.
**The premise P5 of the reference frame at the leaf's data**: for `G = D + W - W(0)` there is `B_t`
with `|e^{G(t; x)}| ≤ B_t` at every field of `Ω_sf` and every mark of the torus `|t_c| = r_t`,
namely `B_t = exp(B_D + 2 (B₀ + 2 |X × 2| r̄))`. -/
theorem exists_norm_exp_treeLog_le_leafData {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (pt rt : ℝ)
    {μm ϑ₀ rbar B₀ : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℕ)
    (hsmall : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * μm⁻¹ *
      (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2) :
    let k : ℕ := k₀ + 1
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
        (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
          (depthMass L mbar K) (q j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ rt) →
      ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + μm⁻¹)) (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (Vp x t) ≤
          rbar) →
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ rt) →
      ‖ExteriorAlgebra.algebraMapInv (Iw x t)‖ ≤ B₀) →
    ContinuousOn D (Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) rt) →
    ∃ Bt : ℝ, ∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) →
      ‖Complex.exp (D t + W x t - W x 0)‖ ≤ Bt := by
  obtain rfl : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  obtain rfl : αχ = fun i _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)) := funext hαχ
  intro k Ωsf P μs mtc Cf Dop Iw Vp W D hline hV0 hDc
  obtain ⟨BD, hBD⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) rt).exists_bound_of_continuousOn hDc
  have hk : 1 ≤ k := Nat.le_add_left 1 k₀
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL')
  have hb : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff L k := sub_le_blockPenaltyCoeff hL' hk
  obtain ⟨cX, hcX⟩ : ∃ cX : ℝ, cX = 2 * Fintype.card (((Fin 3 → ZMod
      (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) * rbar := ⟨_, rfl⟩
  have hW : ∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ rt) → ‖W x t‖ ≤ B₀ + cX := by
    intro x hx t ht
    have h := norm_treeLog_le_of_treeRootNorm hρ0 hρ1 ((L : ℝ) ^ k * depthMass L mbar K) L k
      (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m)
      (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1)
      (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - k))) mtc
      (connectedPolymers (L * chamberFlowSide L m Tr K k))
      (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs k).1.1)
      (P x.1 x.2) (fun u : ↥F ↦ ĉ u) (fun _ σ ↦ σ.equivFin.symm) hb0 hb hμm0 hμm hμe hϑ₀ hϑ₀θ
      (dJ x) hsmall t (hline x hx t ht)
    rw [← hcX] at h
    exact h.trans (add_le_add_left (hV0 x hx t ht) _)
  refine ⟨Real.exp (BD + 2 * (B₀ + cX)), fun x hx t ht ↦ ?_⟩
  have ht' : ∀ b, ‖t b‖ ≤ rt := fun b ↦ (ht b).le
  have h0 : ∀ b, ‖(0 : ↥F → ℂ) b‖ ≤ rt := fun b ↦ by
    simpa using (norm_nonneg (t b)).trans (ht b).le
  have hmem : t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) rt :=
    fun b _ ↦ mem_closedBall_zero_iff.2 (ht' b)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  calc ‖D t + W x t - W x 0‖ ≤ ‖D t‖ + ‖W x t‖ + ‖W x 0‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ BD + (B₀ + cX) + (B₀ + cX) :=
        add_le_add (add_le_add (hBD t hmem) (hW x hx t ht')) (hW x hx 0 h0)
    _ = BD + 2 * (B₀ + cX) := by ring

/-- **The premise (V0) of `exists_norm_exp_treeLog_le_leafData` at the leaf's data, a THEOREM**
(the frame's premise P5 has no print line; the scalar part of the interaction is the vacuum part
of QED3.tex 31a47c5 eq:rg-step-interaction-action l.10634–10642, bounded by the activity norm
eq:rg-activity-norm l.8616–8621): for the leaf's objects of the join's named premise N5, the
scalar part `V₀(t; x) = ∑_X 𝓔_{00}(X; H_k^ph(P θ A), 𝒞(t))` of the interaction at the stop is
bounded uniformly in every field `x` and every mark `t`, by `∑_{X ∈ 𝒫_k} ‖𝓔_k‖ e^{-κ d(X)}`
(`algebraMapInv_chamberStepInteraction`, `Extraction.norm_algebraMapInv_extendFamily_le`: the
stop activity lies in the real pair space, of finite norm). No hypothesis; the frame's activity
bound `B_hE` is not needed. -/
theorem exists_norm_algebraMapInv_stepInteraction_le_leafData {ρ : ℝ} (L : ℕ) [NeZero L]
    (hL : Odd L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) :
    let k : ℕ := k₀ + 1
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    ∃ B₀ : ℝ, ∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) (t : ↥F → ℂ),
      ‖ExteriorAlgebra.algebraMapInv (Iw x t)‖ ≤ B₀ := by
  intro k P μs mtc Cf Iw
  have := chamberFlowSpace.fact_weight_pos L m Tr K vK orderedEpsilon k₀
  exact ⟨_, fun x t ↦ (le_of_eq (congrArg norm (algebraMapInv_chamberStepInteraction ρ
    ((L : ℝ) ^ k * depthMass L mbar K) L k (L * (L ^ m * chamberFlowSide L m Tr K k))
    (L ^ k * L ^ m) rfl (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1)
    (q k) (399 / 400) (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
    (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs k).1.1)
    (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
    (Cf t)))).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun X _ ↦
      Extraction.norm_algebraMapInv_extendFamily_le (chamberFlowPairActivityOf ρ L m Tr K vK
        orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
        (chamberFlowProjectedFamily L hL m Tr K bE) μs k).1 X _))⟩

/-- WEAKER THAN THE PRINT (no print line: the frame's premise P5), said first: as
`exists_norm_exp_treeLog_le_leafData`.
REDUCTION, premises named first: (L1) at radius `r_t`, (T) and (Dc) as in
`exists_norm_exp_treeLog_le_leafData`; its premise (V0) is DISCHARGED
(`exists_norm_algebraMapInv_stepInteraction_le_leafData`). REGIME-DEPENDENT: (T) and
`μ₋ ≤ L^k m̂(K)`, implied by
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps`; JOINT
witness of the premises other than the rows (L1), (Dc) at the leaf's `ε_V`:
`chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance_orderedEpsilon` (the same
mass, angle and tree-smallness premises); (L1) named with
`exists_referenceTail_hW_hmixed_treeLog_joinedPack_witness`, (Dc) by
`exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData` (ReferenceStopFieldJoinBridges.lean
:153, QED-TWIN's branch) restricted by `ContinuousOn.mono`.
**The premise P5 of the reference frame at the leaf's data, without (V0)**: for
`G = D + W - W(0)` there is `B_t` with `|e^{G(t; x)}| ≤ B_t` at every field of `Ω_sf` and every
mark of the torus `|t_c| = r_t`. -/
theorem exists_norm_exp_treeLog_le_leafData_of_line {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : ∀ i, αχ i = fun _ ↦ Real.pi / q i)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) (pt rt : ℝ)
    {μm ϑ₀ rbar : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    (hμe : μm ≤ 12 * Real.exp 1) (hϑ₀ : 0 ≤ ϑ₀) (hϑ₀θ : ϑ₀ ≤ μm / (12 * Real.exp 1) / 2)
    (dJ : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 →
      ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℕ)
    (hsmall : (2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * μm⁻¹ *
      (24 / (μm / (12 * Real.exp 1))) ^ 3) * rbar ≤ 1 / 2) :
    let k : ℕ := k₀ + 1
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m Tr K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m Tr K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m Tr K j))
        (fun j X ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m Tr K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m Tr K j = L * chamberFlowSide L m Tr K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m Tr K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m Tr K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m Tr K j) j
          (depthMass L mbar K) (q j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ rt) →
      ExteriorAlgebra.treeRootNorm (Pi.basisFun ℂ (((Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (1 + √((1 - (L : ℝ)⁻¹)⁻¹ + μm⁻¹)) (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (Vp x t) ≤
          rbar) →
    ContinuousOn D (Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) rt) →
    ∃ Bt : ℝ, ∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) →
      ‖Complex.exp (D t + W x t - W x 0)‖ ≤ Bt := by
  intro k Ωsf P μs mtc Cf Dop Iw Vp W D hline hDc
  obtain ⟨B₀, hB₀⟩ := exists_norm_algebraMapInv_stepInteraction_le_leafData (ρ := ρ) L hL bE m
    Tr K vK mbar k₀ q αχ F ĉ
  exact exists_norm_exp_treeLog_le_leafData hρ0 hρ1 L hL hL1 bE m Tr K vK mbar k₀ q hq αχ hαχ F
    ĉ pt rt hμm0 hμm hμe hϑ₀ hϑ₀θ dJ hsmall hline (fun x _ t _ ↦ hB₀ x t) hDc

/-- info:
'AbelianGauge.add_div_dirConst_eq_sub_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_div_dirConst_eq_sub_add

/-- info:
'AbelianGauge.sub_dirConst_dirMean_mem_terminalSmall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_dirConst_dirMean_mem_terminalSmall

/-- info:
'AbelianGauge.add_dirConst_mem_terminalSmall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_dirConst_mem_terminalSmall

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance

/-- info:
'AbelianGauge.treeLog_eq_of_twist_eq_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms treeLog_eq_of_twist_eq_leafData

/-- info:
'AbelianGauge.forall_mem_stopField_iff_dirMean_zero_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_mem_stopField_iff_dirMean_zero_leafData

/-- info:
'AbelianGauge.exists_norm_exp_treeLog_le_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_exp_treeLog_le_leafData

/-- info:
'AbelianGauge.add_div_dirConst_eq_sub_add_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms add_div_dirConst_eq_sub_add_witness

/-- info:
'AbelianGauge.dirConst_mem_terminalSmall_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dirConst_mem_terminalSmall_witness

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_of_mem

/-- info:
'AbelianGauge.exists_norm_algebraMapInv_stepInteraction_le_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_algebraMapInv_stepInteraction_le_leafData

/-- info:
'AbelianGauge.exists_norm_exp_treeLog_le_leafData_of_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_exp_treeLog_le_leafData_of_line

/-- info:
'AbelianGauge.twist_box_iff_all_iff_meanZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twist_box_iff_all_iff_meanZero

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_of_eps

/-- info:
'AbelianGauge.chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance_orderedEpsilon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chamberTerminalDensity_ratio_eq_exp_treeLog_leafData_regime_instance_orderedEpsilon

end AbelianGauge
