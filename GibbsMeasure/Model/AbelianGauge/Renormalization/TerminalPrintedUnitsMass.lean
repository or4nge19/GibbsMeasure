/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedErrors
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservableUnits

/-!
# The terminal remainder and the small-field mass in printed units

QED3.tex 31a47c5 eq:term-density-remainder (prop:term-remainder, l.14955–14969), the second half
of eq:term-complement-bound (l.14438–14441) and eq:term-small-field-mass (l.15019–15025) in the
printed units of eq:term-Borel-observable (`A_* = c_k⁻¹ A_*^car`, `c_k = L^{k/2}`, threshold
`p_*` of `‖dA‖_∞`, `c_θ = θ/(e_* ℓ_*)` with `e_* = q c_k`, `ℓ_* = N`;
`setIntegral_towerGood_fineWeight_eq_printedUnits`), with the printed `ε₄`.

* Weaker than the print, first: the density is the iterated box density `towerFineDensity` (its
  identification with `Y_*` is owed, eq:term-iterated-density); the small-field mass is a
  REDUCTION on eq:term-density-remainder (prop:term-remainder); the masses are real parts.
* `dirMean_smul`, `forall_terminalSmall_smul_iff`, `exists_remainder_printedUnits_iff`: the
  premise eq:term-density-remainder in printed units is EQUIVALENT to its lattice-unit form
  (the map `A ↦ c_k A` is a bijection of the small mean-zero fields).
* `measureReal_compl_terminalSmall_le_printed`: `m_*(χ_* = 0) ≤ ε₄ = 6 ℓ_*³ e^{-p_*²/(2C₀²)}`
  at the printed `m_* = (c_k⁻¹ •)_* m_*^car`, for `C₀ ≥ 1`.
* `smallFieldMass_antiperiodic_bounds_printedUnits`: eq:term-small-field-mass at the print's
  `ν^θ` (normalisation of record) with the printed-units remainder and the printed `ε₄`.
* `abs_log_matterPartition_sub_log_freeMatterPartition_le_printedUnits`:
  eq:term-partition-free-bound (both inequalities, printed errors) with the remainder premise in
  printed units.

## References

* QED3.tex 31a47c5 l.13852–13858, l.14039–14042, l.14140–14162, l.14415–14496, l.14955–15095.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder

namespace LatticeGauge.Abelian

/-- **The directional mean is homogeneous**: `dirMean (c • A) = c • dirMean A`. -/
theorem dirMean_smul {ι : Type*} [Fintype ι] [LinearOrder ι] {M : ℕ} [NeZero M] (c : ℝ)
    (A : LatticeLink (ι → ZMod M) ι → ℝ) : dirMean (c • A) = c • dirMean A := by
  funext μ
  simp only [dirMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

end LatticeGauge.Abelian

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The small mean-zero fields scale**: for `c > 0`, a statement about `A + c h` for every
`A` with `‖dA‖_∞ ≤ c t` and mean zero is the same as the statement about `c (A + h)` for every
`A` with `‖dA‖_∞ ≤ t` and mean zero. -/
theorem forall_terminalSmall_smul_iff (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 < c) (t : ℝ)
    (h : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (Q : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → Prop) :
    (∀ A ∈ terminalSmall (Fin 3) N (c * t), dirMean A = 0 → Q (A + c • h)) ↔
      ∀ A ∈ terminalSmall (Fin 3) N t, dirMean A = 0 → Q (c • (A + h)) := by
  constructor
  · intro H A hA hA0
    rw [smul_add]
    refine H (c • A) ?_ ?_
    · rw [← inv_smul_mem_terminalSmall_iff hc, inv_smul_smul₀ hc.ne']
      exact hA
    · rw [dirMean_smul, hA0, smul_zero]
  · intro H A hA hA0
    have h1 : A + c • h = c • (c⁻¹ • A + h) := by rw [smul_add, smul_inv_smul₀ hc.ne']
    rw [h1]
    exact H _ ((inv_smul_mem_terminalSmall_iff hc t A).2 hA) (by rw [dirMean_smul, hA0, smul_zero])

/-- **eq:term-density-remainder in printed units is its lattice-unit form** (QED3.tex 31a47c5
l.14964–14969 with the units of l.13852–13858 and l.14039–14042): for `c = c_k > 0`, the remainder
bound `Y(A + θ/(qN)) = P (1 + r)`, `‖r‖ ≤ ε₁`, for every mean-zero lattice field with
`‖dA‖_∞ ≤ c p` is equivalent to `Y(c (A + c_θ)) = P (1 + r)`, `‖r‖ ≤ ε₁`, for every mean-zero
printed field with `‖dA‖_∞ ≤ p`, `c_θ = θ/(q c N)` (the print's `θ/(e_* ℓ_*)`). -/
theorem exists_remainder_printedUnits_iff (N : ℕ) [NeZero N] {c : ℝ} (hc : 0 < c) (p q : ℝ)
    (θ : Fin 3 → ℝ) (Y : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ) (P : ℂ) (ε₁ : ℝ) :
    (∀ A ∈ terminalSmall (Fin 3) N (c * p), dirMean A = 0 →
      ∃ r : ℂ, Y (A + fun l ↦ θ l.dir / (q * N)) = P * (1 + r) ∧ ‖r‖ ≤ ε₁) ↔
      ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
        ∃ r : ℂ, Y (c • (A + fun l ↦ θ l.dir / (q * c * N))) = P * (1 + r) ∧ ‖r‖ ≤ ε₁ := by
  have htw : (c • fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * c * N)) =
      fun l ↦ θ l.dir / (q * N) := by
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc', show q * c * (N : ℝ) = c * (q * N) by ring,
      mul_div_mul_left _ _ hc.ne']
  have h := forall_terminalSmall_smul_iff N hc p (fun l ↦ θ l.dir / (q * c * N))
    fun B ↦ ∃ r : ℂ, Y B = P * (1 + r) ∧ ‖r‖ ≤ ε₁
  rw [htw] at h
  exact h

section Tower

variable {L : ℕ} [NeZero L]

/-- **The second half of eq:term-complement-bound in printed units** (QED3.tex 31a47c5
l.14438–14441, eq:term-complement-errors l.14432, proof l.14485–14491): at the print's terminal
law `m_* = (A ↦ c_k⁻¹ A)_* m_*^car` and threshold `p_* ≥ 0`, for `C₀ ≥ 1`:
`m_*(χ_* = 0) ≤ ε₄ = 6 ℓ_*³ e^{-p_*²/(2C₀²)}`, `ℓ_* = N`. -/
theorem measureReal_compl_terminalSmall_le_printed (hL : Odd L) (k N : ℕ) [NeZero N] {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 0 ≤ p) :
    ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A).real
        (terminalSmall (Fin 3) N p)ᶜ ≤
      6 * (N : ℝ) ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)) := by
  have hc := towerCurlScale_pos (L := L) (ι := Fin 3) k
  have hmeas : Measurable fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • A := measurable_const_smul _
  have hS : MeasurableSet (terminalSmall (Fin 3) N p) :=
    (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hpre : (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • A) ⁻¹' terminalSmall (Fin 3) N p =
      terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) :=
    Set.ext fun A ↦ inv_smul_mem_terminalSmall_iff hc p A
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  rw [measureReal_compl hS, probReal_univ, measureReal_def, Measure.map_apply hmeas hS, hpre,
    ← measureReal_def]
  have h1 := one_sub_le_measureReal_terminalSmall (ι := Fin 3) k N hL hp
  have h2 := card_latticePlaquette_mul_two_mul_exp_le N hC₀ p
  linarith

/-- **eq:term-small-field-mass in printed units, IN THE NORMALISATION OF RECORD** (QED3.tex
31a47c5 l.15019–15025, proof l.15040–15054; the remainder eq:term-density-remainder l.14964–14969
in the units of eq:term-Borel-observable; rulings 39, 40): REDUCTION on eq:term-density-remainder,
NOT the source statement. Weaker than the print, first: the premise is the remainder for the
iterated box density `towerFineDensity` (its identification with `Y_*` is owed); the bounds are
for the real part. Premise, first: `hrem` in PRINTED units, for every mean-zero `A` with
`‖dA‖_∞ ≤ p_*`, `Y(c_k (A + c_θ)) = c_ap e^{-V_k} R_θ (1 + r)`, `‖r‖ ≤ ε₁`, `c_θ = θ/(e_* ℓ_*)`,
`e_* = q c_k`. Conclusion at the print's `ν^θ(𝔊) = G_θ` (as in `smallFieldMass_antiperiodic_bounds`)
with the PRINTED `ε₄ = 6 ℓ_*³ e^{-p_*²/(2C₀²)}`, `C₀ ≥ 1`:
`e^{-V_k} R_θ (1 - ε₁)(1 - ε₄) ≤ ν^θ(𝔊) ≤ e^{-V_k} R_θ (1 + ε₁)`. -/
theorem smallFieldMass_antiperiodic_bounds_printedUnits (hL : Odd L) (k N : ℕ) [NeZero N]
    {q : ℝ} {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (M₀ m εv : ℝ) (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (qb : Fin k → ℝ) {C₀ p : ℝ} (hC₀ : 1 ≤ C₀) (hp : 0 ≤ p) {Vk Rθ ε₁ ε₄ Gθ : ℝ}
    (θ : Fin 3 → ℝ) (hR : 0 < Rθ) (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1)
    (h₄ : ε₄ = 6 * (N : ℝ) ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))
    (hrem : ∀ A ∈ terminalSmall (Fin 3) N p, dirMean A = 0 →
      ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M₀ m
        (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (towerCurlScale L (Fin 3) k •
          (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * Rθ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hG : Gθ = (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re /
      (det (chamberDirac (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
        (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re *
      (∫ G, (((towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * p)).indicator 1 G :
          ℝ) : ℂ) *
        fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          εv q M₀ m (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
            (θ + fun _ ↦ Real.pi : Fin 3 → ℝ) l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).re) :
    Real.exp (-Vk) * Rθ * (1 - ε₁) * (1 - ε₄) ≤ Gθ ∧
      Gθ ≤ Real.exp (-Vk) * Rθ * (1 + ε₁) := by
  have h := smallFieldMass_antiperiodic_bounds hL k N hσ hw hρ0 M₀ m εv hM₀ b qb hp θ hR hε₁ hε₁'
    ((exists_remainder_printedUnits_iff N (towerCurlScale_pos (L := L) (ι := Fin 3) k) p q θ
      _ _ ε₁).2 hrem) hG
  have h4 := card_latticePlaquette_mul_two_mul_exp_le N hC₀ p
  have hP : 0 ≤ Real.exp (-Vk) * Rθ * (1 - ε₁) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hR.le) (by linarith)
  refine ⟨le_trans ?_ h.1, h.2⟩
  rw [h₄]
  exact mul_le_mul_of_nonneg_left (by linarith) hP

/-- **eq:term-partition-free-bound, both inequalities, printed errors, remainder in printed
units** (QED3.tex 31a47c5 l.15031–15037, proof l.15040–15091; rulings 39, 40): REDUCTION, NOT the
source statement, on eq:term-density-remainder IN PRINTED UNITS (`hrem`: for every mean-zero `A`
with `‖dA‖_∞ ≤ p_*`, `Y(c_k (A + c_θ)) = c_ap e^{-V_k} R_θ (1 + r)`, `‖r‖ ≤ ε₁`, at the iterated box
density `towerFineDensity`, whose identification with `Y_*` is owed) and eq:term-penalty-twist-bound
(`hpen`, prop:term-block-twist). Otherwise as
`abs_log_matterPartition_sub_log_freeMatterPartition_le_printed` (from which it follows by
`exists_remainder_printedUnits_iff`):
`|log z_{r,n} - log z^free_{r,n} - ε^v n³ + V_k| ≤ 2ε₁ + ε₂ + 2ε₃ + 2ε₄ ≤ 2 e_*^{1/4-9ε}`. -/
theorem abs_log_matterPartition_sub_log_freeMatterPartition_le_printedUnits (hL : Odd L)
    (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q) {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : |ρ| < 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {qb : Fin k → ℝ}
    (hqb : qb = fun j : Fin k ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
    {C₀ Cs γs p e ε Vk ε₁ ε₂ ε₃ ε₄ : ℝ} (hC₀ : 1 ≤ C₀) (hp : 0 ≤ p) (he : 0 < e) (hε : 0 ≤ ε)
    (hε200 : ε ≤ 1 / 200) (h₁ : ε₁ = 1 / 2 * e ^ (1 / 4 - 9 * ε))
    (h₂ : ε₂ = Cs * (N : ℝ) ^ 2 * Real.exp (-(γs * N)))
    (h₃ : ε₃ = 6 * (N : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))))
    (h₄ : ε₄ = 6 * (N : ℝ) ^ 3 * Real.exp (-p ^ 2 / (2 * C₀ ^ 2)))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hs₅ : 12 * (N : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e)
    (hs₆ : Cs * (N : ℝ) ^ 2 * Real.exp (-(γs * N)) ≤ e) {R : (Fin 3 → ℝ) → ℝ}
    (hrem : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N p,
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k
        N qb εv q M₀ m (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
        (towerCurlScale L (Fin 3) k •
          (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀ 1)).re *
          (Real.exp (-Vk) * R θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ ε₁)
    (hpen : ∀ θ : Fin 3 → ℝ, |Real.log (R θ) -
      Real.log ((det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          ((constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)) *
            constantLink fun μ ↦ θ μ / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M₀
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re)| ≤ ε₂)
    (hR : ∀ θ, 0 < R θ)
    (hRi : Integrable R (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi])) :
    |Real.log (matterPartition (towerSize L N k) q σ w ρ (M₀ + m)) -
        Real.log (freeMatterPartition (towerSize L N k) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w
          ρ M₀ (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ))) -
        εv * ((towerSize L N k : ℕ) : ℝ) ^ 3 + Vk| ≤ 2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ∧
      2 * ε₁ + ε₂ + 2 * ε₃ + 2 * ε₄ ≤ 2 * e ^ (1 / 4 - 9 * ε) := by
  refine abs_log_matterPartition_sub_log_freeMatterPartition_le_printed hL hL2 k N hq hσ hσσ hw
    hρ0 hρ1 M₀ m εv hM₀ f hf b hl hk hm hv h28 hqb hC₀ hp he hε hε200 h₁ h₂ h₃ h₄ hs₃ hs₅ hs₆
    (fun θ ↦ ?_) hpen hR hRi
  exact (exists_remainder_printedUnits_iff N (towerCurlScale_pos (L := L) (ι := Fin 3) k) p q θ
    _ _ ε₁).2 (hrem θ)

end Tower

end AbelianGauge
