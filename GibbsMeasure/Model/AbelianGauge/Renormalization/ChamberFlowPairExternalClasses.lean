/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTerminalRatio

/-!
# The classes of the levels of a fine external field

QED3.tex 31a47c5: an external connection is a fine field `a` with `a^{[j]} ∈ 𝔛_j` for every
`j ≤ k`, `a^{[j]}(b) = L^{j/2} a(L^j b)` (l.14051–14053); for the marked connections the print
derives the memberships of all levels from the bounds at the stop (l.17935–17943). Here: that
implication for every fine field on the top torus of the flow, and the stop density with one
nonzero factor at every fine field whose stop level lies in `𝔛_{k_*}`.

In `AbelianGauge`:

* `Extraction.rpow_neg_half_smul_mem_differenceDomain_of_le`.
* `forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop`.
* `exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower`.
* `exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_mem_stop`.

## References

* QED3.tex 31a47c5: l.8728–8731, l.13340, l.14051–14055, l.14140–14148, l.17935–17943.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The class of a rescaled field grows with the scale** (QED3.tex 31a47c5 l.17937–17940: the
rescaling to a lower level multiplies the sup norm by `L^{-i/2}` and the first differences by
`L^{-3i/2}`): at scale `n` the field `n^{-1/2} C` has the physical sup norm `n^{1/2} ‖C‖` and the
physical first differences `n^{3/2} ‖C(· + e_α) - C‖`, both increasing in `n`; so if
`n'^{-1/2} C` lies in `𝔛(t₁, t₂)` at scale `n'`, then `n^{-1/2} C` lies in `𝔛(t₁, t₂)` at every
scale `0 < n ≤ n'`, with the same thresholds. -/
theorem Extraction.rpow_neg_half_smul_mem_differenceDomain_of_le {ι : Type*} [LinearOrder ι]
    {m n n' : ℕ} (hn : 0 < n) (hnn' : n ≤ n') {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : ((((n' : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • C) ∈ differenceDomain n' t₁ t₂) :
    ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • C) ∈ differenceDomain n t₁ t₂ := by
  obtain ⟨t₁', h₁, t₂', h₂, hb₁, hb₂⟩ := h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0' : (0 : ℝ) < n' := Nat.cast_pos.2 (hn.trans_le hnn')
  have hle : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
  have key : ∀ x : ℝ, 0 < x → x * x ^ (-(1 / 2 : ℝ)) = √x := fun x hx ↦ by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.div_sqrt]
  have hc : ∀ x : ℝ, 0 < x → ‖(((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))‖ = x ^ (-(1 / 2 : ℝ)) :=
    fun x hx ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  refine ⟨t₁', h₁, t₂', h₂, fun y μ ↦ ?_, fun y α μ ↦ ?_⟩
  · have hy := hb₁ y μ
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc _ hn0'] at hy
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hc _ hn0]
    calc (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖C ⟨y, μ⟩‖) = √(n : ℝ) * ‖C ⟨y, μ⟩‖ := by
          rw [← mul_assoc, key _ hn0]
      _ ≤ √(n' : ℝ) * ‖C ⟨y, μ⟩‖ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)
      _ = (n' : ℝ) * ((n' : ℝ) ^ (-(1 / 2 : ℝ)) * ‖C ⟨y, μ⟩‖) := by
          rw [← mul_assoc, key _ hn0']
      _ ≤ t₁' := hy
  · have hy := hb₂ y α μ
    have e : ∀ c : ℂ, ∀ k : ℕ,
        (k : ℂ) * ((c • C) ⟨y + Pi.single α 1, μ⟩ - (c • C) ⟨y, μ⟩) =
          c * ((k : ℂ) * (C ⟨y + Pi.single α 1, μ⟩ - C ⟨y, μ⟩)) := fun c k ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, norm_mul, norm_mul, hc _ hn0', Complex.norm_natCast] at hy
    rw [e, norm_mul, norm_mul, hc _ hn0, Complex.norm_natCast]
    set D := ‖C ⟨y + Pi.single α 1, μ⟩ - C ⟨y, μ⟩‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    calc (n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * D)) = (n : ℝ) * √(n : ℝ) * D := by
          rw [← key _ hn0]
          ring
      _ ≤ (n' : ℝ) * √(n' : ℝ) * D := mul_le_mul_of_nonneg_right
          (mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) hn0'.le) hD0
      _ = (n' : ℝ) * ((n' : ℝ) ^ (-(1 / 2 : ℝ)) * ((n' : ℝ) * D)) := by
          rw [← key _ hn0']
          ring
      _ ≤ t₂' := hy

/-- For a GENERAL fine field: the marks' field `a(t)` of eq:interacting-marked-connections
(l.17154–17158) and its bound `|a(t)|_ext < e_*^{-1+3ε}` (l.17932–17934) are not objects here.

**The class of the stop level gives the class of every level** (QED3.tex 31a47c5 l.17935–17943,
for one fine field): for a fine field `a` on the top torus of the flow and `j + 1 ≤ K`, if
`a^{[j+1]} = (L^{j+1})^{-1/2} a` lies in `𝔛_{j+1}` (l.8728–8731) at the scale `L^{j+1}` and the
stop charge `e_* = exp(-v̂_{K-(j+1)})`, then for every `i < j + 1` the level `a^{[i+1]}`, read on
the native torus of level `i`, lies in `𝔛_{i+1}` at the scale `L L^i` and the charge
`L^{1/2} e_i`: the hypothesis on `a` of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower`, for
`ε ≤ 1/3`. The sizes grow with the level
(`Extraction.rpow_neg_half_smul_mem_differenceDomain_of_le`) and the thresholds do not decrease
toward the lower levels: `L^{1/2} e_i ≤ e_*` (eq:rgfl-physical-scales l.13340,
`exp_neg_depthLogCharge_succ_mul_sqrt`, `exp_neg_depthLogCharge_le`) and the exponents
`-1 + 2ε`, `-1 + 3ε` are not positive. -/
theorem forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop {L : ℕ} [NeZero L]
    {m T K : ℕ} {vK ε : ℝ} (hε : ε ≤ 1 / 3) {j : ℕ} (hjK : j + 1 ≤ K)
    (a : LatticeLink (Fin 3 → ZMod
      (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ)
    (ha : ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
      differenceDomain (ι := Fin 3) (L ^ (j + 1))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε))) :
    ∀ i, i < j + 1 → ∀ h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
        towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1),
      ((((L : ℝ) ^ (i + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
          (fun l ↦ a (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) ∈
        differenceDomain (ι := Fin 3) (L * L ^ i)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) := by
  intro i hi h
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := hL0
  have hcast : ∀ {M M' : ℕ} (e : M = M') (c : ℂ)
      (C : LatticeLink (Fin 3 → ZMod M') (Fin 3) → ℂ) {n : ℕ} {t₁ t₂ : ℝ},
      c • C ∈ differenceDomain (ι := Fin 3) n t₁ t₂ →
        (c • fun l ↦ C (LatticeLink.congr (siteCast (ι := Fin 3) e) (Equiv.refl (Fin 3)) l)) ∈
          differenceDomain (ι := Fin 3) n t₁ t₂ := by
    intro M M' e c C n t₁ t₂ hC
    subst e
    convert hC using 2
    funext l
    exact congrArg C ((Equiv.symm_apply_eq _).1 (linkCongr_siteCast_symm_rfl l)).symm
  have hn : L * L ^ i ≤ L ^ (j + 1) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hL0 (by omega)
  have ha' : ((((L ^ (j + 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
      differenceDomain (ι := Fin 3) (L ^ (j + 1))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) := by
    rw [Nat.cast_pow]
    exact ha
  have h1 := Extraction.rpow_neg_half_smul_mem_differenceDomain_of_le
    (Nat.mul_pos hL0 (pow_pos hL0 i)) hn ha'
  have hq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i)) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hL0) _) (Real.exp_pos _)
  have hle : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i)) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have hs : K - i = K - (i + 1) + 1 := by omega
    rw [hs, mul_comm ((L : ℝ) ^ (1 / 2 : ℝ)), ← Real.sqrt_eq_rpow,
      exp_neg_depthLogCharge_succ_mul_sqrt hL0]
    exact exp_neg_depthLogCharge_le hL1 (by omega)
  have h2 := differenceDomain_mono (Real.rpow_le_rpow_of_nonpos hq hle (by linarith))
    (Real.rpow_le_rpow_of_nonpos hq hle (by linarith)) h1
  have hc : ((L * L ^ i : ℕ) : ℝ) = (L : ℝ) ^ (i + 1) := by
    push_cast
    ring
  rw [hc] at h2
  exact hcast h _ a h2

/-- REDUCTION on the stop identity at external connections, named first: `S_tower`, for every
external scalar family `𝔓'` with `𝔓'_0 = 0` and every external family `a'`, `a'_F` with the
hypotheses of `exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`, at
every `A ∈ Dom_{k_*}` the terminal density of level `k_*` with the stop activity `E_s`, the terminal
vacuum `v_*` and the terminal mass `m_*` at `(A, a'_{k_*})` is `c` times the tower fine density from
the initial pair `(m_t, ε^v)` at the external field `a'_F + A_χ` (QED3.tex 31a47c5 thm:term-density,
eq:term-iterated-density l.14140–14148 at `𝒞_* = a^{[k]}`). THE STATEMENT THAT FOLLOWS THIS ONE,
with the stop given by its tower identity: `E_s`, `v_*`, `m_*`, `m_t`, `ε^v` are binders in the
place of the pair activity along the tuned masses, the terminal vacuum `0`, the terminal mass `0`
and the tuned initial pair `chamberTunedFlowPair`; the hypotheses that only the tuning of that
statement reads (`c` with `(c + 2) e_*^ε ≤ (1 - L^{-ε/2})/16` and `61 c_X K_pol ≤ c`, `15 ≤ v_K`, `1
≤ p₀`, the window of `κ_d`, `1 - ε < α`, `ρ < 1`, the reflection eigenbasis) are not hypotheses here
(`1 ≤ v_K` is), and the statement is at every `m`. No proof reads the terminal mass or vacuum: it
holds at `m_* ≠ 0`, as at the print's reference stop (eq:rgfl-reference-terminal-input
l.13807–13812). The statement that follows is its instance at the tuned flow. Proof: that of the
statement that follows, with the twin
`exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_stopTower` in the place of the
tuned-flow statement it applies. -/
theorem exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower
    {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ p0 : ℝ, ∀ m : ℕ, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (Es : chamberFlowPairSpace L m T K vK ε α κd (j + 1)) (vstop mstop : ℂ) (mt εv : ℝ),
      (∀ 𝔓' : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓' 0 X C = 0) →
      ∀ (a' : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF' : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a' (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a' i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓' (i + 1) X (a' (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓' i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF' = fun l ↦ a' 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓' (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a' (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF' + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A)) →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ,
      ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
          differenceDomain (ι := Fin 3) (L ^ (j + 1))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            a (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (a + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd ε hε hεbar p0 m p
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj Es vstop mstop mt εv
    HS ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj
    Es vstop mstop mt εv HS
  have hjK : j + 1 ≤ K := by
    rw [hj, (stopLevel_eq hL1 (by linarith) hscale hT hK).1]
    omega
  exact ⟨c₀, hc₀, fun a ha ↦ Hc a
    (forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop (by linarith) hjK a ha)⟩

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower` (the data and
the frame, the factor bound by an existential, the continuity clause not stated), with its
hypothesis on the levels of `a` replaced by the class of the stop level,
`(L^{k_*})^{-1/2} a ∈ 𝔛_{k_*}` at the scale `L^{k_*}` and the charge `e_{k_*}`; the marks' field
and its bound (l.17932–17934) are not stated. APPLICATION of that statement and of
`forall_lt_rpow_neg_half_smul_mem_differenceDomain_of_stop` (`k_* ≤ K` by `stopLevel_eq`).

**One nonzero factor between the stop density of every fine field in the stop class and its
iterated box density** (QED3.tex 31a47c5 thm:term-density at `𝒞_* = a^{[k]}`, l.14051–14055,
the memberships of the levels as in l.17935–17943; eq:term-iterated-density l.14140–14148).
Lean proof: the instance at the tuned flow of the statement above (the same at a stop
given by its tower identity), its premise by
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`. -/
theorem exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_mem_stop
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ,
      ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
          differenceDomain (ι := Fin 3) (L ^ (j + 1))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            a (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (a + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj ↦ ?_⟩
  exact H2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    j hj _ 0 0 _ _ fun 𝔓' h𝔓' ↦ H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
      hmbar (hstop.trans (min_le_left _ _)) 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower


end AbelianGauge
