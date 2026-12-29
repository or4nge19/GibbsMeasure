/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMarkedField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration

/-!
# The stop identity at the antiperiodic base in the binder form of the reference error

QED3.tex 31a47c5 eq:interacting-terminal-ratio (l.18095–18098) evaluates the stop density at the
ungauged field `A + c_θ` and at the marked connection `𝒞(t) = ∑_c t_c ĉ_c` (l.17154–17159);
thm:term-density (l.14140–14152) writes it as one nonzero factor times the iterated box density
at the antiperiodic base `a(t) + A_χ`. Here that identity in the binder form of the stop premise
of the reference error: marks indexed by the cells of `F`, the external connection written with
the coefficients `ĉ_c`, the levels `(v + (i + 1) log L / 2)^{p_0}`, the twist written with the
curvature scale `c_k`, and the polydisc of a radius `t_x` with `t_x √h C_β ≤ e_*^{3ε}`
(eq:interacting-mark-radii l.17920–17925).

* `AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family`
* `AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair`
* `AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower`
* `AbelianGauge.exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`

## References

* QED3.tex 31a47c5: l.14140–14152, l.17154–17159, l.17920–17928, l.18095–18098.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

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
`exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower` in the place of
the tuned-flow statement it applies. -/
theorem exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
    {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ p₀ : ℕ, ∀ m : ℕ, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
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
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ))
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF' + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A)) →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * ((L ^ (j + 1) : ℕ) : ℝ) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (j + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) η
          (referenceCellForm pc η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ ej mj : ℕ → ℝ, ej 0 = Real.exp (-depthLogCharge L vK K) → mj 0 = depthMass L mbar K →
      ∀ vt : ℝ, vt = depthLogCharge L vK (K - (j + 1)) →
      ∀ tx : ℝ, tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      (∃ c : (Fin 3 → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) →
          ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) pt,
          dirMean A = 0 →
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
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
        mt ((fun l : LatticeLink
        (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
          ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))) := by
  intro κd ε hε hεbar p₀ m p
  have hL1 : 1 < L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar (p₀ : ℝ) m p
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj Es vstop mstop mt εv
    HS ↦ ?_⟩
  have hsl := stopLevel_eq hL1 (by linarith) hscale hT hK
  have hkK : j + 1 ≤ K := by
    rw [hj, hsl.1]
    omega
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj
    Es vstop mstop mt εv HS
  intro pc η e B rβ h β z v F hpc hη hη1 he hB hrβ hβ hβz hB₁ hB₂ hah hadm hF hesh ĉ hĉ ej mj
    hej0 hmj0 vt hvt tx htx pt hpt0 hpt
  refine ⟨fun _ _ ↦ c₀, fun _ _ ↦ hc₀, fun t ht θ A hA hA0 ↦ ?_⟩
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 (pow_pos (NeZero.pos L) _))) hah
  have hX : 0 < √h * (2 * √h * (1 + h + 3 * h ^ 2) * B) :=
    mul_pos (Real.sqrt_pos.2 hh) (mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB)
  let t' : (Fin 3 → ℕ) → ℂ := fun u ↦ if hu : u ∈ F then t ⟨u, hu⟩ else 0
  have ht'u : ∀ u : ↥F, t' u = t u := fun u ↦ by
    change (if hu : (u : Fin 3 → ℕ) ∈ F then t ⟨u, hu⟩ else 0) = t u
    exact dite_eq_left u.2
  have ht' : ∀ u ∈ F, ‖t' u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) := by
    intro u hu
    have h1 : t' u = t ⟨u, hu⟩ := by
      change (if hu' : u ∈ F then t ⟨u, hu'⟩ else 0) = t ⟨u, hu⟩
      exact dite_eq_left hu
    rw [h1]
    exact (mul_lt_mul_of_pos_right (ht ⟨u, hu⟩) hX).trans_le htx
  have H := Hc pc η e B rβ h β z v F ((towerSize_eq (j + 1)).trans hpc) hη hη1 he hB hrβ hβ
    hβz hB₁ hB₂ (by exact_mod_cast hah) hadm hF hesh t' ht' pt hpt0 hpt θ A hA hA0
  have hcs : Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h1 := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK)
      (Nat.sub_le K (j + 1))
    rwa [Nat.sub_sub_self hkK] at h1
  have hcs2 : towerCurlScale L (Fin 3) (j + 1) = ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) := by
    rw [towerCurlScale_fin_three, Real.sqrt_eq_rpow, Real.rpow_pow_comm (Nat.cast_nonneg L)]
  have hlev : (fun i : Fin (j + 1) ↦
        depthLogCharge L vK (K - (j + 1 - 1 - (i : ℕ))) ^ (p₀ : ℝ)) =
      fun i : Fin (j + 1) ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ := by
    funext i
    rw [Real.rpow_natCast, hvt]
    congr 1
    have hi := i.2
    have hn : K - (j + 1 - 1 - (i : ℕ)) = K - (j + 1) + ((i : ℕ) + 1) := by omega
    rw [hn]
    simp only [depthLogCharge]
    push_cast
    ring
  have hext : (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink
      (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
      (fun l' : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, t' u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l') : ℝ) : ℂ))
        (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
          (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
          (Equiv.refl (Fin 3)) l)) =
      fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ) := by
    rw [rpow_neg_half_smul_linkCongr_markedField_eq_sum v F t']
    funext l
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hĉ, ht'u u]
  have hmarks : (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
      ∑ u ∈ F, t' u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
      fun l ↦ ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [ht'u u]
  have hR : towerFineDensity L chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ))
      εv
      (Real.exp (-depthLogCharge L vK K))
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K)
      mt
      ((fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u ∈ F, t' u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
      (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
        (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) =
      towerFineDensity L chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
      εv (ej 0)
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
      mt
      ((fun l : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
          (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
          (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
      (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
        ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
    rw [hej0, hmj0, hcs, hcs2, hlev, hmarks]
  rw [hext] at H
  exact H.trans (congrArg (fun x ↦ c₀ * x) hR)

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks` (the data
and the frame, one existential ceiling `ē`, the continuity clause not stated, the probe data),
with the level exponent `p_0` a natural number and the polydisc `|t_c| < t_x` for a radius with
`t_x √h C_β ≤ e_*^{3ε}` in place of `𝔻(t_x^+)` (the print's `t_x = e_*^{3ε}/(1 + √h C_β)`
satisfies it, eq:interacting-mark-radii l.17920–17925); the fine charge `e_0`, the fine mass
and the log charge `v` of the levels are given by equations.
**The stop identity at the antiperiodic base in the binder form of the reference error**
(QED3.tex 31a47c5 eq:interacting-terminal-ratio l.18095–18098 at `A + c_θ` and
`𝒞(t) = ∑_{c ∈ F} t_c ĉ_c`, l.17154–17159; thm:term-density l.14140–14152): at the stop level
`k = j + 1 = k_*`, for marks `t : F → ℂ` on the polydisc of radius `t_x`, every `θ` and every
field `A` of the small set of radius `p_t ≤ v̂_{K-k}^p` with zero directional mean,
`Y_*(A + c_θ; ∑_c t_c ĉ_c) = c(θ, A) Y(c_k (A + θ/(e_0 c_k N)))`, `Y` the iterated box density
at the levels `(v + (i + 1) log L / 2)^{p_0}`, `i < k`, `v = v̂_{K-k}`, at the fine charge
`e_0 = e^{-v̂_K}` and at the antiperiodic base `a(t) + A_χ`, `α_χ = π/e_0`; the factor is one
nonzero constant. APPLICATION of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower_marks` at the zero
extension of the marks, with `rpow_neg_half_smul_linkCongr_markedField_eq_sum`,
`towerCurlScale_fin_three` and `exp_neg_depthLogCharge_mul_towerCurlScale`. BINDER ORDER: as
that statement up to the flow data; `j` with `j + 1 = k_*`; the probe data with their
hypotheses; `ĉ`; `e_j, m_j` with their equations at `0`; `v`; `t_x`; `p_t`; then `∃ c`.
Lean proof: the instance at the tuned flow of the statement above (the same at a stop
given by its tower identity), its premise by
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`. -/
theorem exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks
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
      ∀ p₀ : ℕ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * ((L ^ (j + 1) : ℕ) : ℝ) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (j + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) η
          (referenceCellForm pc η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ ej mj : ℕ → ℝ, ej 0 = Real.exp (-depthLogCharge L vK K) → mj 0 = depthMass L mbar K →
      ∀ vt : ℝ, vt = depthLogCharge L vK (K - (j + 1)) →
      ∀ tx : ℝ, tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      (∃ c : (Fin 3 → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) →
          ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) pt,
          dirMean A = 0 →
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
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1 ((fun l : LatticeLink
        (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
          ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p₀
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p₀ m p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar cf hc hvK hr hscale h31 hT hK hcX hp0
    hmbar hstop j hj ↦ ?_⟩
  exact H2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    j hj _ 0 0 _ _ fun 𝔓' h𝔓' ↦ H1 r T K vK mbar cf hc hvK hr hscale h31 hT hK hcX
      (Nat.one_le_cast.2 hp0) hmbar (hstop.trans (min_le_left _ _)) 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower

/-- info:
'AbelianGauge.exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks


/-- REDUCTION on the photon fluctuation family and the mass window, named first: the member of `Z`
at each level `i < k_*` is a weakened photon fluctuation family at the radii of the step (the
premise of the family twins of the external chain), and the masses produced at `Z` from `m_in`
satisfy `|m_i| ≤ e_i^{3/4-8ε}` below the stop. **The stop identity at the antiperiodic base along
the trajectory at a sequence of photon fluctuation families** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18098 at `A + c_θ` and `𝒞(t) = ∑_c t_c ĉ_c`, l.17154–17159;
thm:term-density l.14140–14152 for the trajectory's own terminal data): the statement of
`exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower` with the stop
activity, the terminal vacuum and the terminal mass those produced at `Z` from `(m_in, ε_in^v)`
(`chamberFlowPairActivityOf`, `chamberFlowPairVacuumOf`, `chamberFlowPairProducedOf` at `k_*`) and
the initial pair `(m_in, ε_in^v)`; the terminal mass `m_*` is the produced one, `0` nowhere asked.
Frame: the threshold on `m` of the family tower identity, then the ceiling. Proof:
`exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower` with its
premise `S_tower` by `exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external`. NARROWER
THAN THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family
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
      ∀ p₀ : ℕ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ (p₀ : ℝ))
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * ((L ^ (j + 1) : ℕ) : ℝ) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (j + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) η
          (referenceCellForm pc η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ ej mj : ℕ → ℝ, ej 0 = Real.exp (-depthLogCharge L vK K) → mj 0 = depthMass L mbar K →
      ∀ vt : ℝ, vt = depthLogCharge L vK (K - (j + 1)) →
      ∀ tx : ℝ, tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      (∃ c : (Fin 3 → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) →
          ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) pt,
          dirMean A = 0 →
        chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn (j + 1)).1 : ℂ)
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
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        εIn (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
        mIn ((fun l : LatticeLink
        (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
          ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p₀
  refine (exists_chargeCeiling_flowPairNativeOf_stop_eq_mul_tower_of_external
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).mono fun m Hb ↦ ?_
  intro p
  refine Hb.elim fun ē₁ H1 ↦
      (exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_stopTower
    hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p₀ m p).elim fun ē₂ H2 ↦
    ⟨min ē₁ ē₂, lt_min H1.1 H2.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ mIn εIn
      hμ j hj ↦ ?_⟩
  exact H2.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _)) j hj
    _ _ _ mIn εIn fun 𝔓' h𝔓' ↦ H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
      (hstop.trans (min_le_left _ _)) Z hZ mIn εIn hμ 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family

/-- REDUCTION on the mass window at the projected sequence, named first: the masses produced at the
flow's projected photon family `chamberFlowProjectedFamily` on the side `T` from the TOP tuned pair
`chamberTunedFlowPair L m (T + 1) …` satisfy `|m_i| ≤ e_i^{3/4-8ε}` below the stop (at the leaf's
data: the mass clause of eq:rgfl-common-bounds l.13756–13762, which
`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree` concludes from the agreement
`hagree`, itself the conclusion of `eventually_exists_chargeCeiling_projectedAgree_of_step` on row
5's step comparison `hstep`). **The stop identity at the antiperiodic base of the reference torus
run from the top tuned pair** (QED3.tex 31a47c5 eq:interacting-terminal-ratio l.18095–18098,
thm:term-density l.14140–14152, on the reference torus run at the projection of the top system
l.13494–13500 from `P_N(e)`, thm:rgfl-common-pair l.13749–13793): the premise `S_hstop` of the
generalised reference-root frame at `m_t, ε^v` the top tuned pair and `Y_*` the terminal density of
the reference trajectory at its produced terminal vacuum and mass `m_*` (no tuning on the reference
torus: `m_* ≠ 0` in general, the print's bound `|m_*| ≤ e_*^{3/4-8ε}/8`, l.13807–13812, is not read
here). Proof: `exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family` at
the projected family, its family premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily` (one more
ceiling). NARROWER THAN THE PRINT: the photon fluctuation family only. No mass gap is claimed. -/
theorem exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair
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
      ∀ p₀ : ℕ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      let Z := chamberFlowProjectedFamily L hL m T K bE
      let mIn := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
      let εIn := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2
      (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (pc : ℕ) (η e B rβ h : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z v : ProbeSpace)
        (F : Finset (Fin 3 → ℕ)),
      L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) = L * pc →
      0 < η → η ≤ 1 → 0 < e → 0 < B → 0 ≤ rβ → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) →
      (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ rβ) →
      (∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B) →
      (∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B) →
      η * ((L ^ (j + 1) : ℕ) : ℝ) ≤ h →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ rβ + 2 →
        ∀ μ, (pc : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((pc : ℝ) * (η / 2)) / 8) →
      (∀ u ∈ F, ∀ μ, u μ < 2 * L) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ e * √h →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))))
          (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (j + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) η
          (referenceCellForm pc η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ ej mj : ℕ → ℝ, ej 0 = Real.exp (-depthLogCharge L vK K) → mj 0 = depthMass L mbar K →
      ∀ vt : ℝ, vt = depthLogCharge L vK (K - (j + 1)) →
      ∀ tx : ℝ, tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (3 * ε) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      (∃ c : (Fin 3 → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) →
          ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) pt,
          dirMean A = 0 →
        chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn (j + 1)).1 : ℂ)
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
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ) Z mIn n).1)
            (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (fun i ↦ (vt + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        εIn (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0)
        mIn ((fun l : LatticeLink
        (Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
          (Fin 3) ↦
        ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) η
        (referenceCellForm pc η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
          fun _ ↦ Real.pi / ej 0)
        (towerCurlScale L (Fin 3) (j + 1) • (A + fun lt ↦ θ lt.dir /
          ((ej 0) * towerCurlScale L (Fin 3) (j + 1) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))) := by
  have hL13 : 13 ≤ L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα p₀
  refine ((exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_family
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p₀).and
    (exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily hL hL13
      hα0 hα1 bE hε)).mono fun m Hm p ↦ ?_
  refine (Hm.1 p).elim fun ē₁ H1 ↦ (Hm.2 (p₀ : ℝ)).elim fun ē₂ H2 ↦
    ⟨min ē₁ ē₂, lt_min H1.1 H2.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop hμ j hj ↦
        ?_⟩
  exact H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (chamberFlowProjectedFamily L hL m T K bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    _ _ hμ j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair

end AbelianGauge
