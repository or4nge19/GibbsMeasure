/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedErrors
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFreePartition

/-!
# The common partition comparison from the partition-free bound at both stops

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) at the carrier objects, as a REDUCTION
on eq:term-density-remainder (`hrem`, prop:term-remainder) and eq:term-penalty-twist-bound
(`hpen`, prop:term-block-twist) at both stops, in the normalisation of record (the antiperiodic
determinant, `c_ap` explicit in `hrem`).

* Weaker than the print, first: `hrem` and `hpen` are premises at both stops (for the iterated
  box density `towerFineDensity`; its identification with `Y_*` is owed with `hrem`); the twist
  densities `R₁`, `R₂` are abstract, so their integrability stays a named premise (ruling 4);
  the stop data (eq:term-stop-conditions, the terminal vacuum `|V_k| ≤ e_*^α`, l.15119–15124) and
  the zero-flux and [TP1] threshold data are those of
  `abs_log_matterPartition_sub_log_freeMatterPartition_le_printed`.
* `abs_log_matterPartition_sub_log_freeMatterPartition_side_congr`: the partition-free quantity
  depends on the side only through its value (the two tori are `L^{k₂} N₂ = L · L^{k₁} N₁`).
* `exists_matterDefect_matterPartition_le_of_remainder_twist`: eq:term-matter-comparison,
  `|D_mat| ≤ C_mat = (L³ + 1)(ε₅(1/L) + 1)` with `ε₅(x) = C log (1 - e^{-κ x})⁻¹`, uniform in the
  sides, with the same real mass and vacuum density on both tori.

## References

* QED3.tex 31a47c5 thm:term-common-partition l.15103–15149, prop:term-partition-bounds
  l.15031–15091.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

universe u v

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The partition-free quantity depends on the side only through its value**: for `a = b`,
`|log z_{r,a} - log z^free_a - ε^v a³ + V| = |log z_{r,b} - log z^free_b - ε^v b³ + V|`, with
`z^free` at the antiperiodic background `e^{iπ/a}` (the side transport of
thm:term-common-partition, l.15125–15131). -/
theorem abs_log_matterPartition_sub_log_freeMatterPartition_side_congr {a b : ℕ} [NeZero a]
    [NeZero b] (h : a = b) (q : ℝ) (σ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ M M' εv V : ℝ) :
    |Real.log (matterPartition a q σ w ρ M) -
        Real.log (freeMatterPartition a (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M'
          (constantLink fun _ ↦ Real.pi / (a : ℝ))) - εv * (a : ℝ) ^ 3 + V| =
      |Real.log (matterPartition b q σ w ρ M) -
        Real.log (freeMatterPartition b (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M'
          (constantLink fun _ ↦ Real.pi / (b : ℝ))) - εv * (b : ℝ) ^ 3 + V| := by
  subst h
  rfl

/-- NARROWER THAN ITS LABEL (review RV124 finding 2, coordinator ruling 48 item 3): both towers
share `v` and `p`, while the print reads `v_*` and `p_* = v_*^p` at each stop (l.13354,
l.13434–13453; the form with `(v₁, p₁)`, `(v₂, p₂)` is
`exists_matterDefect_matterPartition_le_of_remainder_twist_perStop`); three of the six inequalities
of eq:term-stop-conditions are hypotheses; "R > 0" and "R integrable" are not printed hypotheses
(l.15076–15077).
**thm:term-common-partition at the carrier objects** (QED3.tex 31a47c5 l.15103–15149,
eq:term-matter-comparison): REDUCTION, NOT the source statement. Weaker than the print, first:
the premises `hrem` = eq:term-density-remainder (prop:term-remainder, for the iterated box density
`towerFineDensity` with the prefactor `c_ap e^{-V_k} R_θ`; its identification with `Y_*` is owed)
and `hpen` = eq:term-penalty-twist-bound (prop:term-block-twist) at BOTH stops; the twist
densities `R₁`, `R₂` are abstract, positive and integrable (named premises); the stop data are
premises: eq:term-stop-conditions (l.14831–14840) at both stops, the terminal vacuum
`|V_k| ≤ e_*^α` (l.15119–15124) at both, with one `ε` (so one `α = 1/4 - 9ε`), and the zero-flux
and [TP1] threshold data of `abs_log_matterPartition_sub_log_freeMatterPartition_le_printed`.
For doubled Hermitian Clifford spins, positive balanced weights and `0 < ρ < 1` there are
`κ > 0`, `C ≥ 0` such that for the two tori `n₁ = L^{k₁} N₁` and `n₂ = L^{k₂} N₂ = L n₁` with the
same real mass `M₀ + m_c` (`M₀ = m + ρ/2 Σ w`, free lattice mass `0 < m ≤ 1`,
`m n₁ = μ̂_d L^{T+d} = m̄ R_*`, l.13471) and the same vacuum density `ε^v`,
`|D_mat| ≤ (L³ + 1)(ε₅(1/L) + 1)`, `ε₅(x) = C log (1 - e^{-κ x})⁻¹`, and `D_mat` is at most
the same (the shape of `hmat`). The free average errors at both tori are discharged
(`exists_matterDefect_matterPartition_le_of_partitionFreeBound`). -/
theorem exists_matterDefect_matterPartition_le_of_remainder_twist {σ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw : ∀ i, 0 < w i) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v C₀ Cs γs p ε e₁ e₂ V₁ V₂ mbar : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) → 1 ≤ v → 28 ≤ p₀ * v ^ (p₀ - 1) → 1 ≤ C₀ → 0 ≤ p →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
          k₁ N₁ (fun j : Fin k₁ ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, w i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
          k₂ N₂ (fun j : Fin k₂ ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, w i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, |Real.log (R₁ θ) -
        Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
            ((constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)) *
              constantLink fun μ ↦ θ μ / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
          (det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re)| ≤
        Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁))) →
      (∀ θ : Fin 3 → ℝ, |Real.log (R₂ θ) -
        Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
            ((constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)) *
              constantLink fun μ ↦ θ μ / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
          (det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
            (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re)| ≤
        Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂))) →
      (∀ θ, 0 < R₁ θ) → (∀ θ, 0 < R₂ θ) →
      Integrable R₁ (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) →
      Integrable R₂ (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q σ w ρ ((m + ρ / 2 * ∑ i, w i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q σ w ρ ((m + ρ / 2 * ∑ i, w i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q σ w ρ ((m + ρ / 2 * ∑ i, w i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q σ w ρ ((m + ρ / 2 * ∑ i, w i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, h⟩ :=
    exists_matterDefect_matterPartition_le_of_partitionFreeBound hσ hσσ hwb hρ hw
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v C₀ Cs γs p ε
    e₁ e₂ V₁ V₂ mbar p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv h28 hC₀ hp hε hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hpen₁ hpen₂ hR₁ hR₂ hRi₁ hRi₂ hV₁ hV₂ h₁₂ hm
    hm1 hmbar hmn
  have hρa : |ρ| < 1 := by
    rw [abs_of_pos hρ]
    exact hρ1
  have hM₀ : 0 < (m + ρ / 2 * ∑ i, w i) - ρ / 2 * ∑ i, w i := by
    rw [add_sub_cancel_right]
    exact hm
  have hL1 : 1 < L := by omega
  have P₁ := abs_log_matterPartition_sub_log_freeMatterPartition_le_printed hL hL2 k₁ N₁ hq hσ
    hσσ hw hρ.le hρa (m + ρ / 2 * ∑ i, w i) mc εv hM₀ f₁ hf₁ b hdl hdl3 hm₁ hv h28 rfl hC₀ hp
    he₁ hε hε200 rfl rfl rfl rfl hs₃₁ hs₅₁ hs₆₁ hrem₁ hpen₁ hR₁ hRi₁
  have P₂ := abs_log_matterPartition_sub_log_freeMatterPartition_le_printed hL hL2 k₂ N₂ hq hσ
    hσσ hw hρ.le hρa (m + ρ / 2 * ∑ i, w i) mc εv hM₀ f₂ hf₂ b hdl hdl3 hm₂ hv h28 rfl hC₀ hp
    he₂ hε hε200 rfl rfl rfl rfl hs₃₂ hs₅₂ hs₆₂ hrem₂ hpen₂ hR₂ hRi₂
  have hPF₂ := (abs_log_matterPartition_sub_log_freeMatterPartition_side_congr h₁₂ q σ w ρ
    ((m + ρ / 2 * ∑ i, w i) + mc) (m + ρ / 2 * ∑ i, w i) εv V₂).symm.trans_le
    (P₂.1.trans P₂.2)
  exact h (L := L) (towerSize L N₁ k₁) q ((m + ρ / 2 * ∑ i, w i) + mc)
    (fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ))
    (fun _ ↦ Real.pi / ((L * towerSize L N₁ k₁ : ℕ) : ℝ)) T d (P₁.1.trans P₁.2) hPF₂ hV₁ hV₂
    hs₃₁ hs₃₂ hL1 hm hm1 hmbar hmn

end AbelianGauge
