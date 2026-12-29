/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBound

/-!
# The common partition comparison with a log-charge and a curvature threshold per stop

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) compares the tori of `R_* = R_top/L`
and `R_top`. Their stops lie at the depths `s_*(R_top) ∈ {0, 1}` and `s_*(R_top/L) ∈ {1, 2}`
(l.13448–13453, with `R = R_top/L^p`, `p ∈ {0, 1}`, l.13434), so the stop log-charge
`v_* = v_K + (s_*/2) log L` (l.13436) and the curvature threshold `p_* = v_*^p` (l.13354) are read
at each stop and never agree: s_*(R_top / L) ≥ s_*(R_top) + 1 (l.13438, l.13445). The
carrier statements
`exists_matterDefect_matterPartition_le_of_remainder_twist`,
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput` and
`exists_matterDefect_matterPartition_le_of_remainder` bind ONE `v` and ONE `p` for both stops
(review RV124 finding 2, coordinator ruling 48 item 3). This file adds their forms with
`(v₁, p₁)`, `(v₂, p₂)`, by the same proofs.

The letters the two stops still share, each with the print line that shares it: the exponent
`p₀` (the fixed integers `r, p, p₀`, l.13354–13357); `C₀` ("the same `C_0`", l.14823);
`C_s = C_Σ`, `γ_s = γ_Σ` (fixed, independent of the charge, mesh and side, l.14735–14736); `ε`
and `α = 1/4 - 9ε` (l.15126); the vacuum density `ε^v` (`ε^v_{0,N}(e)` at the common mesh,
l.15126–15129); the masses `m`, `m_c`, `m̄` (the same real mass, l.15105; `m̄η` identical on
both tori, l.15134); the charge `q`, the basis `b` and the zero-flux data `dl` of the common mesh
(both tori at one `e` and one mesh `η`, l.15104–15105). The terminal errors `e_i`, vacua `V_i`
and twist densities `R_i` are per stop, as before.

* `exists_matterDefect_matterPartition_le_of_remainder_twist_perStop`;
* `exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop`;
* `exists_matterDefect_matterPartition_le_of_remainder_perStop`.

## References

* QED3.tex 31a47c5: l.13354–13357, l.13434–13453, l.14735–14736, l.14823–14840,
  l.15076–15077, l.15103–15149.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac
open scoped ComplexOrder

universe u v

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **thm:term-common-partition at the carrier objects, a log-charge and a curvature threshold
per stop** (QED3.tex 31a47c5 l.15103–15149, eq:term-matter-comparison): REDUCTION, NOT the source
statement. Weaker than the print, first: the premises `hrem` = eq:term-density-remainder
(prop:term-remainder) and `hpen` = eq:term-penalty-twist-bound (prop:term-block-twist) at both
stops; the twist densities `R₁`, `R₂` are abstract, and `R_i > 0`, `R_i` integrable are premises
that the print does not state (it derives the positivity, l.15076–15077); of the six inequalities
of eq:term-stop-conditions (l.14831–14840) three are hypotheses at each stop
(`e_*^{1/4-9ε} ≤ 1/8`, `12 ℓ_*³ (e^{-p_{0,*}/2} + e^{-p_*²/(2C₀²)}) ≤ e_*`,
`C_Σ ℓ_*² e^{-γ_Σ ℓ_*} ≤ e_*`); the terminal vacuum `|V_i| ≤ e_i^α` (l.15119–15124) and the
zero-flux and [TP1] threshold data at both stops are premises. The form of
`exists_matterDefect_matterPartition_le_of_remainder_twist` with `(v₁, p₁)` at the first stop
and `(v₂, p₂)` at the second (`p_{0,*} = v_*^{p₀}`, `p_* = v_*^p`, l.13354); the letters still
shared are those of the module header, each with its print line. Same proof. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_twist_perStop {σ : Fin 3 → Matrix s s ℂ}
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
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) → 1 ≤ C₀ →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
          k₁ N₁ (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, w i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ (m + ρ / 2 * ∑ i, w i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
          k₂ N₂ (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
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
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂
    ε e₁ e₂ V₁ V₂ mbar p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁ hp₂
    hε hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hpen₁ hpen₂ hR₁ hR₂ hRi₁ hRi₂ hV₁ hV₂
    h₁₂ hm hm1 hmbar hmn
  have hρa : |ρ| < 1 := by
    rw [abs_of_pos hρ]
    exact hρ1
  have hM₀ : 0 < (m + ρ / 2 * ∑ i, w i) - ρ / 2 * ∑ i, w i := by
    rw [add_sub_cancel_right]
    exact hm
  have hL1 : 1 < L := by omega
  have P₁ := abs_log_matterPartition_sub_log_freeMatterPartition_le_printed hL hL2 k₁ N₁ hq hσ
    hσσ hw hρ.le hρa (m + ρ / 2 * ∑ i, w i) mc εv hM₀ f₁ hf₁ b hdl hdl3 hm₁ hv₁ h28₁ rfl hC₀ hp₁
    he₁ hε hε200 rfl rfl rfl rfl hs₃₁ hs₅₁ hs₆₁ hrem₁ hpen₁ hR₁ hRi₁
  have P₂ := abs_log_matterPartition_sub_log_freeMatterPartition_le_printed hL hL2 k₂ N₂ hq hσ
    hσσ hw hρ.le hρa (m + ρ / 2 * ∑ i, w i) mc εv hM₀ f₂ hf₂ b hdl hdl3 hm₂ hv₂ h28₂ rfl hC₀ hp₂
    he₂ hε hε200 rfl rfl rfl rfl hs₃₂ hs₅₂ hs₆₂ hrem₂ hpen₂ hR₂ hRi₂
  have hPF₂ := (abs_log_matterPartition_sub_log_freeMatterPartition_side_congr h₁₂ q σ w ρ
    ((m + ρ / 2 * ∑ i, w i) + mc) (m + ρ / 2 * ∑ i, w i) εv V₂).symm.trans_le
    (P₂.1.trans P₂.2)
  exact h (L := L) (towerSize L N₁ k₁) q ((m + ρ / 2 * ∑ i, w i) + mc)
    (fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ))
    (fun _ ↦ Real.pi / ((L * towerSize L N₁ k₁ : ℕ) : ℝ)) T d (P₁.1.trans P₁.2) hPF₂ hV₁ hV₂
    hs₃₁ hs₃₂ hL1 hm hm1 hmbar hmn

/-- **thm:term-common-partition at the source's chamber data, a log-charge and a curvature
threshold per stop** (QED3.tex 31a47c5 l.15103–15149): REDUCTION, NOT the source statement.
Weaker than the print, first: the premises `hrem` (prop:term-remainder) with the antiperiodic
coarse ratio as `R_i`, and the terminal input `hS` at the real twists (eq:interacting-terminal-input
l.17409–17413), at both stops; three of the six stop conditions, the terminal vacuum and the
threshold data are premises; the coarse constant of `C_Σ` is `2C_D`. The form of
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput` with `(v₁, p₁)`, `(v₂, p₂)`;
`μ₋`, `C^F`, `γ^F` stay shared (the terminal input's constants are fixed, l.17382–17386; `μ₋` is
one lower mass bound, l.17309). Discharged as there: `hpen`, `R_i > 0`, `R_i` integrable. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm CF γF : ℝ} {p₀ T d
        : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) → 1 ≤ C₀ →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₁ N₁ (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₂ N₂ (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 → 0 < γF → γF ≤ 1 →
      1 ≤ responseScaleConst CF γF →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₁), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₁ * N₁)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₁) N₁ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₁) N₁ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k₁) N₁)
          ((L ^ k₁ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₁ * N₁ : ℕ) : ℂ))
          (twistBlockPhase L k₁ N₁ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₂), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₂ * N₂)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₂) N₂ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₂) N₂ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k₂) N₂)
          ((L ^ k₂ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₂ * N₂ : ℕ) : ℂ))
          (twistBlockPhase L k₂ N₂ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, hcp⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_twist_perStop
    isHermitian_pauli pauli_mul_add_pauli_mul sum_smul_bondDirection_standard standardWeights_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨κ', hκ', C', hC', htw⟩ := exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂
    ε e₁ e₂ V₁ V₂ mbar μm CF γF p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂
    hC₀ hp₁ hp₂ hε hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂
    hμ₂ hγF hγF1 h𝒮 hS₁ hS₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  subst hR₁ hR₂ hCs hγs
  have hL1 : 1 < L := by omega
  have T₁ := htw (L := L) (k := k₁) (J := N₁) (ZMod.torusCast (L ^ k₁ * N₁))
    (towerSize L N₁ k₁) hL1 hL hk₁ (fun ν ↦ ZMod.torusCast_single _ ν) hμm hμm₁ hμ₁ hγF hγF1 h𝒮
    hS₁ hm hm1 (mul_towerSize_eq_mul_pow_mul L N₁ k₁ m)
  have T₂ := htw (L := L) (k := k₂) (J := N₂) (ZMod.torusCast (L ^ k₂ * N₂))
    (towerSize L N₂ k₂) hL1 hL hk₂ (fun ν ↦ ZMod.torusCast_single _ ν) hμm hμm₂ hμ₂ hγF hγF1 h𝒮
    hS₂ hm hm1 (mul_towerSize_eq_mul_pow_mul L N₂ k₂ m)
  have hμ0₁ : 0 ≤ m * (L : ℝ) ^ k₁ := hμm.le.trans hμm₁
  have hμ0₂ : 0 ≤ m * (L : ℝ) ^ k₂ := hμm.le.trans hμm₂
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁ hp₂ hε
    hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ (fun θ ↦ (T₁ θ).2.2.2.2)
    (fun θ ↦ (T₂ θ).2.2.2.2) (fun θ ↦ (T₁ θ).2.2.1) (fun θ ↦ (T₂ θ).2.2.1)
    (integrable_twistCoarseRatio_antiperiodic _ hL1 hk₁ (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₁)
    (integrable_twistCoarseRatio_antiperiodic _ hL1 hk₂ (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₂)
    hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

/-- **thm:term-common-partition at the source's chamber data with the terminal input discharged,
a log-charge and a curvature threshold per stop** (QED3.tex 31a47c5 l.15103–15149): REDUCTION,
NOT the source statement. Weaker than the print, first: the premise `hrem` (prop:term-remainder,
C9/C9-B) at both stops with `R_i = R^tw`, and the stop data (three of the six inequalities of
eq:term-stop-conditions with the tails at `C_s = C_Σ`, `γ_s = γ_Σ`; the terminal vacuum) are
premises; the coarse constant of `C_Σ` is `2C_D` at existential `C^F`, `γ^F`. The form of
`exists_matterDefect_matterPartition_le_of_remainder` with `(v₁, p₁)`, `(v₂, p₂)`. Discharged as
there: the penalty twist bound, the terminal input at the real twists, `R_i > 0`, `R_i`
integrable. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_perStop :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧ ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) → 1 ≤ C₀ →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₁ N₁ (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₂ N₂ (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', hcp⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂
    ε e₁ e₂ V₁ V₂ mbar μm p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁
    hp₂ hε hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hR₁
    hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  have hL1 : 1 < L := by omega
  obtain ⟨hb₁, hb₁'⟩ := half_le_runningPenalty_and_le_one hL1 hk₁
  obtain ⟨hb₂, hb₂'⟩ := half_le_runningPenalty_and_le_one hL1 hk₂
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁ hp₂ hε
    hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hγF hγF1 h𝒮
    (fun θ y y' ↦ (hT L k₁ N₁ (ZMod.torusCast (L ^ k₁ * N₁)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₁) hμ₁ hb₁ hb₁' θ).2 y y')
    (fun θ y y' ↦ (hT L k₂ N₂ (ZMod.torusCast (L ^ k₂ * N₂)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₂) hμ₂ hb₂ hb₂' θ).2 y y')
    hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

end AbelianGauge
