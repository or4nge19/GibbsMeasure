/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFreePartition
public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeRatio
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter

/-!
# The free twist-averaged partition at the lattice background

The matter factor `z_{r,n} = matterPartition n` of the lattice side is formed with the
antiperiodic background `cubicBackground` (the seam background). The free twist-averaged
partition `z^free = freeMatterPartition` takes its background `τ` as a binder; its free average
error (`exists_abs_log_freeMatterPartition_sub_le`) is stated at every constant background. The
seam background is gauge equivalent to the constant background `e^{iπ/N}`
(`AffineSignedPerm.cubicBackground_mul_gaugeLinkField`) and the chamber determinant is gauge
invariant (`AffineSignedPerm.det_chamberDirac_mul_gaugeLinkField`), so:

* `det_chamberDirac_cubicBackground_mul_constantLink`: at every twist the free determinant at the
  seam background is the one at `constantLink (π/N)` (the print's antiperiodic `D^ch`,
  QED3.tex 31a47c5 l.14568–14570);
* `freeMatterPartition_cubicBackground`: `z^free` at the seam background is `z^free` at
  `constantLink (π/N)`;
* `exists_abs_log_freeMatterPartition_cubicBackground_sub_le`: eq:term-free-average-error at the
  seam background (prop:term-free-pressure, l.14537–14565, with the constants of
  `exists_abs_log_det_chamberDirac_sub_le`: weaker than the print's `C₆ = C₆(ρ)`);
* `freeMatterPartition_cubicBackground_pauli_pos`: the witness (Pauli spins, standard weights);
* `exists_matterDefect_matterPartition_le_of_partitionFreeBound_cubicBackground`: the REDUCTION of
  thm:term-common-partition in the shape of `hmat` with `z^free` at the background of
  `matterPartition` (NOT the source statement; premises as in
  `exists_matterDefect_matterPartition_le_of_partitionFreeBound`).

## References

* QED3.tex 31a47c5 prop:term-free-pressure l.14537–14583, thm:term-common-partition
  l.15103–15149.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCell AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The seam background and the constant background `e^{iπ/N}` give the same free chamber
determinant at every twist**: `det 𝒟[τ_seam · e^{iθ/N}] = det 𝒟[e^{iπ/N} · e^{iθ/N}]`. -/
theorem det_chamberDirac_cubicBackground_mul_constantLink (N : ℕ) [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (θ : Fin (n + 1) → ℝ) :
    det (chamberDirac (ZMod.torusCast N) γ w ρ M
        (cubicBackground (fun _ : Fin (n + 1) ↦ N) 1 * constantLink fun μ ↦ θ μ / N)) =
      det (chamberDirac (ZMod.torusCast N) γ w ρ M
        ((constantLink fun _ ↦ Real.pi / N) * constantLink fun μ ↦ θ μ / N)) := by
  rw [torusCast_eq_cubicProjHom, ← cubicBackground_mul_gaugeLinkField, mul_right_comm,
    det_chamberDirac_mul_gaugeLinkField]

/-- **`z^free` at the seam background is `z^free` at the antiperiodic constant background**
`constantLink (π/N)`. -/
theorem freeMatterPartition_cubicBackground (N : ℕ) [NeZero N] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) :
    freeMatterPartition N γ w ρ M (cubicBackground (fun _ : Fin (n + 1) ↦ N) 1) =
      freeMatterPartition N γ w ρ M (constantLink fun _ ↦ Real.pi / N) := by
  unfold freeMatterPartition
  simp_rw [det_chamberDirac_cubicBackground_mul_constantLink]

/-- **eq:term-free-average-error at the seam background** (QED3.tex 31a47c5 l.14537–14565): for
the doubled spins of Hermitian `σ` with the Clifford relations, balanced positive weights and
`ρ > 0` there are `κ > 0`, `C ≥ 0` with `z^free > 0` and
`|log z^free - N^{n+1} p⁰(m)| ≤ C (-log (1 - e^{-κ m N}))` at the background `cubicBackground` of
the matter factor, every `0 < m ≤ 1` and every `N`. The constants are those of
`exists_abs_log_det_chamberDirac_sub_le` (weaker than the print's `C₆ = C₆(ρ)`). -/
theorem exists_abs_log_freeMatterPartition_cubicBackground_sub_le
    {σ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hn : 1 ≤ n)
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ (N : ℕ) [NeZero N],
      0 < freeMatterPartition N (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i) (cubicBackground (fun _ : Fin (n + 1) ↦ N) 1) ∧
        |Real.log (freeMatterPartition N (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
            (m + ρ / 2 * ∑ i, w i) (cubicBackground (fun _ : Fin (n + 1) ↦ N) 1)) -
          (N : ℝ) ^ (n + 1) * freeChamberPressure (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ m| ≤
          C * -Real.log (1 - Real.exp (-(κ * m * N))) := by
  obtain ⟨κ, hκ, C, hC, hb⟩ := exists_abs_log_freeMatterPartition_sub_le hn hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, C, hC, fun m hm hm1 N _ ↦ ?_⟩
  rw [freeMatterPartition_cubicBackground]
  exact hb m hm hm1 N fun _ ↦ Real.pi / N

/-- **Witness of `exists_abs_log_freeMatterPartition_cubicBackground_sub_le`**: its hypotheses
hold for the Pauli matrices, the standard weights `(6, 6√2, 6√2, 6)` and `ρ = 1`, so `z^free > 0`
at lattice mass `1` and the seam background on every cubic torus. -/
theorem freeMatterPartition_cubicBackground_pauli_pos (N : ℕ) [NeZero N] :
    0 < freeMatterPartition N (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] 1
      (1 + 1 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (cubicBackground (fun _ : Fin 3 ↦ N) 1) := by
  rw [freeMatterPartition_cubicBackground]
  exact freeMatterPartition_pauli_pos N _

/-- **thm:term-common-partition in the shape of `hmat` with `z^free` at the seam background**
(QED3.tex 31a47c5 l.15103–15149): REDUCTION, NOT the source statement. As
`exists_matterDefect_matterPartition_le_of_partitionFreeBound`, with the free partition of
eq:term-partition-free-bound formed at the background `cubicBackground` of `matterPartition`
on both tori: the premises, first, eq:term-partition-free-bound at both stops, the terminal
vacuum `|V_k| ≤ e_*^α` and the stop condition `e_*^α ≤ 1/8` at both, with `m n = μ̂_s L^{T+s}`,
give `|D_mat| ≤ C_mat = (L³ + 1)(ε₅(1/L) + 1)` and `hmat` at `C_mat`. -/
theorem exists_matterDefect_matterPartition_le_of_partitionFreeBound_cubicBackground
    {σ : Fin 3 → Matrix s s ℂ} {wt : Fin 4 → ℝ} {ρ : ℝ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, wt i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < wt i) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : ℕ} (n : ℕ) [NeZero L] [NeZero n] (q M : ℝ)
      {m mbar v V₁ V₂ e₁ e₂ α : ℝ} (T d : ℕ),
      |Real.log (matterPartition n q σ wt ρ M) -
          Real.log (freeMatterPartition n (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρ
            (m + ρ / 2 * ∑ i, wt i) (cubicBackground (fun _ : Fin 3 ↦ n) 1)) -
          v * (n : ℝ) ^ 3 + V₁| ≤ 2 * e₁ ^ α →
      |Real.log (matterPartition (L * n) q σ wt ρ M) -
          Real.log (freeMatterPartition (L * n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) wt ρ
            (m + ρ / 2 * ∑ i, wt i) (cubicBackground (fun _ : Fin 3 ↦ L * n) 1)) -
          v * ((L * n : ℕ) : ℝ) ^ 3 + V₂| ≤ 2 * e₂ ^ α →
      |V₁| ≤ e₁ ^ α → |V₂| ≤ e₂ ^ α → e₁ ^ α ≤ 1 / 8 → e₂ ^ α ≤ 1 / 8 →
      1 < L → 0 < m → m ≤ 1 → 0 < mbar → m * n = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M)| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition n q σ wt ρ M) (matterPartition (L * n) q σ wt ρ M) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, h⟩ :=
    exists_matterDefect_matterPartition_le_of_partitionFreeBound hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L n _ _ q M m mbar v V₁ V₂ e₁ e₂ α T d hPF₁ hPF₂
  rw [freeMatterPartition_cubicBackground] at hPF₁ hPF₂
  exact h n q M _ _ T d hPF₁ hPF₂

end AbelianGauge
