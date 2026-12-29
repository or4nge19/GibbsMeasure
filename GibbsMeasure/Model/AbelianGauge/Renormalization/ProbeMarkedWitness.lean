/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement
public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeRatio
public import GibbsMeasure.Model.AbelianGauge.ReferenceTranslatedWick
public import GibbsMeasure.Model.AbelianGauge.ReferenceHalfCell

/-!
# A witness of the probe gain at the stop at the marked field of two cells

Every hypothesis of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_admittedPlacement` (the probe
gain at the stop at the marked field `𝒞(t) = ∑_c t_c ĉ_c` of QED3.tex 31a47c5 l.17154–17158, at
an admitted placement, l.17133–17138) holds jointly at the cells `0` and `2e_0` of
`{0, …, 2L - 1}³`, with both cell copies nonzero, both marks `1`, a nonzero marked stop probe and
a nonzero complex mark, at every stop level `k`.

* `exists_periodizedSource_translateForm_ne_zero`: a lattice translate of a two-form with a
  nonzero periodized source has a nonzero periodized source.
* `exists_probeGain_stop_markedField_witness`: the witness.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section MarkedWitness

/-- **A lattice translate of a two-form with a nonzero periodized source has a nonzero periodized
source** (the translation compatibility `periodizedSource_translateForm`): if the periodized
source of `g` on `(ℤ/n)³` is not zero, the periodized source of `τ_{ηw} g` is nonzero on some
link. -/
theorem exists_periodizedSource_translateForm_ne_zero {n : ℕ} {η : ℝ}
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} (w : ProbeLattice)
    (hg : periodizedSource (fun _ ↦ n) η g ≠ 0) :
    ∃ l : LatticeLink (Fin 3 → ZMod n) (Fin 3),
      periodizedSource (fun _ ↦ n) η (translateForm (latticePoint η w) g)
        (LatticeLink.equivCubicalCell l) ≠ 0 := by
  have hinj : Function.Injective
      (cellTranslate (ι := Fin 3) (k := 1) (cubicProjHom (fun _ : Fin 3 ↦ n) w)) :=
    fun c c' h ↦ by
      simpa only [cellTranslate_neg_cellTranslate] using
        congrArg (cellTranslate (-(cubicProjHom (fun _ : Fin 3 ↦ n) w))) h
  have hne : periodizedSource (fun _ ↦ n) η (translateForm (latticePoint η w) g) ≠ 0 := by
    rw [periodizedSource_translateForm]
    intro h0
    exact hg (Finsupp.mapDomain_injective hinj (h0.trans Finsupp.mapDomain_zero.symm))
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hne
  refine ⟨LatticeLink.equivCubicalCell.symm b, ?_⟩
  rw [Equiv.apply_symm_apply]
  simpa using hb

/-- Label RV133-e. WITNESS OF JOINT SATISFIABILITY, NOT AN APPLICATION. An existence statement: at
every stop level k (K = k + 1, T = m + 3, η = 1/(L·L^k), h = 1, a_* = 1/L) a bump source, a lattice
placement admitted in the sense of l.17135–17138, the two cells 0 and 2e_0 (an even cell: a lattice
translate, no reflection), marks u = 1, both copies not zero, ĉ ≠ 0, t ≠ 0 and D = nη satisfy the
hypothesis list of the admitted-placement form, typed here a second time; no compiled statement
applies that form at this datum. The statement does not say which masses and characters it uses (the
proof takes those of the stop-source witness: m_j = 0, α_χ = 0). NOT WITNESSED: the bare mass and
the antiperiodic character of the flow; a reflected (odd) cell; marks of different moduli or phases;
another source; the size of either side.

**Every hypothesis of the probe gain at the marked field holds jointly at two nonzero cell
copies** (witness of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_admittedPlacement`; QED3.tex
31a47c5 l.17144–17158, l.17133–17138): for odd `L ≥ 5`, EVERY stop level `k`, threshold constant
`a`, rate `κ`, ceiling `ē₀ > 0` and exponent `ε`, at the frame data of
`exists_probeGain_stop_source_witness` (`C^F = 32 a e^{27(κ+2)}`, `γ_w = 0`, `T = m + 3`,
`K = k + 1`, `η = 1/(L L^k)`, `h = 1`, `a_* = 1/L`, `e = min 1 ē₀`, the printed
`C_β = 2 √h (1 + h + 3h²) B` at `h = 1`), the smooth bump source `g` of
`exists_smoothForm_periodizedSource_ne_zero` (`r = η/4`), the cell side `p = n / L`
(`ℓ_c = p η / 2 = L^{m+2}/2`), a lattice placement `v ∈ ηℤ³` with `|v + z - (ℓ_c/2)(1,1,1)|_∞ ≤
η/2` (`exists_placement`; admitted: `v + Q_β ⊂ [ℓ_c/8, 7ℓ_c/8]³`), the cells `F = {0, 2e_0}`, the
marks `u = 1`, `D = n η`, a mark `t ≠ 0` and the level family of `t ĉ`: every hypothesis holds,
both cell copies are nonzero (the copy in `2e_0` is the lattice translate of the placed bump by
`p e_0`, `referenceCellForm_two_mul_cell`), and the marked stop probe `ĉ` is nonzero (at a link
where the first copy is nonzero the second vanishes, by the separation of distinct copies). NOT
shown: anything about the size of the two sides of the bound (no lower bound); that the print's
frame implies the existential constants; marks of different moduli or phases; cells at odd
indices (reflected copies); a source other than this bump. -/
theorem exists_probeGain_stop_markedField_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (k : ℕ) (a κ ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ CF γw : ℝ, 0 ≤ γw ∧ 32 * a * Real.exp (27 * (κ + 2)) ≤ CF ∧
    ∃ m T K : ℕ, K = k + 1 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) ∧
      k ≤ K ∧ m + 1 ≤ T + (K - k) ∧
      ∃ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ∧
      ∃ (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), g 0 1 z ≠ 0 ∧
        0 < η ∧ 0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (g μ ν)) ∧
        (∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧ (∀ i μ ν y, |partialDeriv i (g μ ν) y| ≤ B) ∧
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (g μ ν)) y| ≤ B) ∧ η ≤ 1 ∧
      ∃ (p : ℕ) (v : ProbeSpace), L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧
        (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
          ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      ∃ (F : Finset (Fin 3 → ℕ)) (u : (Fin 3 → ℕ) → ℝ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧
        (∀ c ∈ F, |u c| ≤ 1) ∧ 0 ∈ F ∧ (∃ c ∈ F, c ≠ 0) ∧ (∀ c ∈ F, u c ≠ 0) ∧
        (∀ c ∈ F, ∃ l, periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          η (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l) ≠ 0) ∧
      ∃ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (as es h Cβ D e : ℝ) (t : ℂ), ĉ ≠ 0 ∧ t ≠ 0 ∧ 0 < h ∧ 0 < e ∧
        (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * ∑ c ∈ F, u c *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l)) ∧
        η * ((L ^ k : ℕ) : ℝ) = as ∧ (as = h / L ∨ as = h / L ^ 2) ∧ es = e * √as ∧ es ≤ 1 ∧
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B ∧
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η ≤ D ∧
        ‖t‖ * (√h * Cβ) < es ^ (3 * ε) ∧
        ∃ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (aj : ℕ → ℝ),
        (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
          ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
        (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
          ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
        ∃ A : ∀ j, LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ,
        (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2)))
                (Equiv.refl (Fin 3)) l)), 0)).1) ∧
        A k = fun l ↦ t * (ĉ l : ℂ) := by
  obtain ⟨m, hm, hthr⟩ := exists_two_le_le_pow (by omega : 2 ≤ L)
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2))
  obtain ⟨h1, h2, h3, -, -, -, -, -⟩ := probeGain_flowSide_data_of_two_le hL hL5 k hm
  have hL0 : 0 < L := NeZero.pos L
  have hlev : ∀ j, j < k → j + 1 ≤ k + 1 ∧ m + 2 ≤ m + 3 + (k + 1 - (j + 1)) :=
    fun j hj ↦ ⟨by omega, by omega⟩
  have hK3 : chamberFlowSide L m (m + 3) (k + 1) k = L ^ 3 := by
    unfold chamberFlowSide
    have h : m + 3 + (k + 1 - k) - m - 1 = 3 := by omega
    rw [h]
  have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hside8 : 31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m (m + 3) (k + 1) k : ℕ) : ℝ) := by
    rw [hK3]
    have h125 : (L : ℝ) * 5 ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h5 3) (by linarith)
    push_cast
    nlinarith
  have hside : 0 < chamberFlowSide L m (m + 3) (k + 1) k := by
    rw [hK3]
    exact pow_pos hL0 3
  have hm6 : 6 ≤ L ^ m := by linarith
  have hn6 : 6 ≤ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) :=
    calc 6 ≤ L ^ m := hm6
      _ ≤ L ^ m * chamberFlowSide L m (m + 3) (k + 1) k := Nat.le_mul_of_pos_right _ hside
      _ ≤ L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k) := Nat.le_mul_of_pos_left _ hL0
      _ ≤ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) :=
        Nat.le_mul_of_pos_left _ (pow_pos hL0 k)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hL0 k
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = 1 / L / ((L ^ k : ℕ) : ℝ) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηd]
    exact div_pos (one_div_pos.2 hLr) hLk
  have hηas : η * ((L ^ k : ℕ) : ℝ) = 1 / L := by
    rw [hηd, div_mul_cancel₀ _ hLk.ne']
  have has1 : (1 : ℝ) / L ≤ 1 := (div_le_one hLr).2 hL1
  have hη1 : η ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hL0
    calc η ≤ η * ((L ^ k : ℕ) : ℝ) := le_mul_of_one_le_right hη.le hk1
      _ = 1 / L := hηas
      _ ≤ 1 := has1
  obtain ⟨g, z, hg, hgz, hgz0, hS⟩ := exists_smoothForm_periodizedSource_ne_zero
    (n := L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)))
    (le_trans (by norm_num) hn6) hη
  have hgc : ∀ μ ν, ContDiff ℝ ∞ (g μ ν) ∧ HasCompactSupport (g μ ν) := fun μ ν ↦
    ⟨hg μ ν, hasCompactSupport_of_norm_sub_le (hgz μ ν)⟩
  obtain ⟨B₁, hB₁⟩ := exists_abs_partialDeriv_le hgc
  obtain ⟨B₂, hB₂⟩ := exists_abs_partialDeriv_partialDeriv_le hgc
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = max (max B₁ B₂) 1 := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [hBd]
    exact lt_max_of_lt_right one_pos
  have hB₁' : ∀ i μ ν y, |partialDeriv i (g μ ν) y| ≤ B := fun i μ ν y ↦ by
    rw [hBd]
    exact (hB₁ i μ ν y).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB₂' : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (g μ ν)) y| ≤ B :=
    fun i i' μ ν y ↦ by
      rw [hBd]
      exact (hB₂ i i' μ ν y).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- the cell side and the admitted placement
  obtain ⟨p, hpd⟩ : ∃ p : ℕ, p = L ^ k * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k) :=
    ⟨_, rfl⟩
  have hp : L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) = L * p := by
    rw [hpd]
    ring
  have hηL : η * ((L : ℝ) * (L : ℝ) ^ k) = 1 := by
    have e : η * ((L : ℝ) * (L : ℝ) ^ k) = (L : ℝ) * (η * ((L ^ k : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [e, hηas, mul_one_div_cancel hLr.ne']
  have hpη : (p : ℝ) * η = (L : ℝ) ^ m * (L : ℝ) ^ 2 := by
    rw [hpd, hK3]
    push_cast
    calc _ = (L : ℝ) ^ m * (L : ℝ) ^ 2 * (η * ((L : ℝ) * (L : ℝ) ^ k)) := by ring
      _ = _ := by rw [hηL, mul_one]
  have hLm : (6 : ℝ) ≤ (L : ℝ) ^ m := by exact_mod_cast hm6
  have hL2 : (25 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hℓ : 8 ≤ (p : ℝ) * (η / 2) := by
    have e : (p : ℝ) * (η / 2) = (L : ℝ) ^ m * (L : ℝ) ^ 2 / 2 := by
      rw [← hpη]
      ring
    rw [e]
    nlinarith [mul_le_mul hLm hL2 (by norm_num) (by positivity)]
  obtain ⟨c0, hc0⟩ : ∃ c0 : ProbeSpace, c0 = fun _ ↦ (p : ℝ) * (η / 2) / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := exists_placement z c0 hη
  have hr : (0 : ℝ) ≤ η / 4 := by linarith
  have hadm : ∀ y : ProbeSpace, ‖y - (z + latticePoint η x)‖ ≤ η / 4 + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 := by
    intro y hy μ
    have hyμ := (norm_le_pi_norm (y - (z + latticePoint η x)) μ).trans hy
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply] at hyμ
    have hxμ := hx μ
    have hc0μ : c0 μ = (p : ℝ) * (η / 2) / 2 := by rw [hc0]
    rw [hc0μ] at hxμ
    obtain ⟨a1, a2⟩ := abs_le.1 hyμ
    obtain ⟨b1, b2⟩ := abs_le.1 hxμ
    constructor <;> linarith
  -- the cells, the marks, the nonzero copies
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin 3 → ℕ,
      c1 = fun i ↦ 2 * (Pi.single (0 : Fin 3) 1 : Fin 3 → ℕ) i := ⟨_, rfl⟩
  have hc1ne : c1 ≠ 0 := fun h0 ↦ by
    have h' := congrFun (hc1.symm.trans h0) 0
    simp at h'
  have hc1L : ∀ μ, c1 μ < 2 * L := fun μ ↦ by
    simp only [hc1, Pi.single_apply]
    split_ifs <;> omega
  have h0F : (0 : Fin 3 → ℕ) ∈ ({0, c1} : Finset (Fin 3 → ℕ)) := Finset.mem_insert_self _ _
  have hc1F : c1 ∈ ({0, c1} : Finset (Fin 3 → ℕ)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hF : ∀ c ∈ ({0, c1} : Finset (Fin 3 → ℕ)), ∀ μ, c μ < 2 * L := by
    intro c hc μ
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact Nat.mul_pos two_pos hL0
    · rw [Finset.mem_singleton.1 hc]
      exact hc1L μ
  obtain ⟨u, hu⟩ : ∃ u : (Fin 3 → ℕ) → ℝ, u = fun _ ↦ 1 := ⟨_, rfl⟩
  have hu1 : ∀ c, u c = 1 := fun c ↦ by rw [hu]
  have hSne : periodizedSource
      (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k))) η g ≠ 0 :=
    fun h0 ↦ hS (by simp [h0])
  have hcopy : ∀ c ∈ ({0, c1} : Finset (Fin 3 → ℕ)), ∃ l,
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k))) η
        (referenceCellForm p η (latticePoint η x) g c) (LatticeLink.equivCubicalCell l) ≠ 0 := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · rw [referenceCellForm_zero]
      exact exists_periodizedSource_translateForm_ne_zero x hSne
    · rw [Finset.mem_singleton.1 hc, hc1, referenceCellForm_two_mul_cell, ← latticePoint_add]
      exact exists_periodizedSource_translateForm_ne_zero _ hSne
  obtain ⟨l0, hl0⟩ := hcopy 0 h0F
  have hl1 : periodizedSource
      (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k))) η
      (referenceCellForm p η (latticePoint η x) g c1) (LatticeLink.equivCubicalCell l0) = 0 := by
    by_contra hne
    exact hc1ne (eq_of_periodizedSource_referenceCellForm_ne_zero_of_admittedPlacement hp hη hη1
      hr hgz (latticePoint η x) hadm (hF 0 h0F) (hF c1 hc1F) 0 (fun i ↦ by simp)
      (fun i ↦ by simp) hl0 hne).symm
  -- the charges, the marked stop probe, the mark
  obtain ⟨e, he, he1, hee₀⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ē₀ :=
    ⟨min 1 ē₀, lt_min one_pos hē₀, min_le_left _ _, min_le_right _ _⟩
  have has : (0 : ℝ) < 1 / L := one_div_pos.2 hLr
  have hsq1 : √((1 : ℝ) / L) ≤ 1 := (Real.sqrt_le_sqrt has1).trans_eq Real.sqrt_one
  obtain ⟨es, hesd⟩ : ∃ es : ℝ, es = e * √((1 : ℝ) / L) := ⟨_, rfl⟩
  have hes : 0 < es := by
    rw [hesd]
    exact mul_pos he (Real.sqrt_pos.2 has)
  have hese : es ≤ e := by
    rw [hesd]
    exact mul_le_of_le_one_right he.le hsq1
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, Cβ = 2 * √1 * (1 + 1 + 3 * 1 ^ 2) * B := ⟨_, rfl⟩
  have hpow : 0 < es ^ (3 * ε) := Real.rpow_pos_of_pos hes _
  have hX : 0 ≤ √1 * Cβ := by
    rw [hCβ]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hB.le)
  obtain ⟨tr, htr⟩ : ∃ tr : ℝ, tr = es ^ (3 * ε) / (2 * (√1 * Cβ + 1)) := ⟨_, rfl⟩
  have htv : 0 < tr := by
    rw [htr]
    exact div_pos hpow (by linarith)
  have ht : ‖(tr : ℂ)‖ * (√1 * Cβ) < es ^ (3 * ε) := by
    rw [Complex.norm_real, Real.norm_of_nonneg htv.le, htr, div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hpow (by linarith : (0 : ℝ) < √1 * Cβ + 2)]
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * ∑ c ∈ ({0, c1} : Finset (Fin 3 → ℕ)), u c *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k))) η
          (referenceCellForm p η (latticePoint η x) g c) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hĉl0 : ĉ l0 = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k))) η
      (referenceCellForm p η (latticePoint η x) g 0) (LatticeLink.equivCubicalCell l0) := by
    rw [hĉ, Finset.sum_pair hc1ne.symm, hl1, hu1, hu1]
    ring
  have hĉ0 : ĉ ≠ 0 := fun h0 ↦ by
    have h' := congrFun h0 l0
    rw [Pi.zero_apply, hĉl0] at h'
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h'
  have hP : ∀ j : ℕ, 1 ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) := fun j ↦
    Real.one_le_rpow hL1 (by positivity)
  obtain ⟨A, hA, hAk⟩ := exists_levelFamily_eq_rpow_mul L m (m + 3) (k + 1) k hlev
    (fun l ↦ (tr : ℂ) * (ĉ l : ℂ))
  refine ⟨32 * a * Real.exp (27 * (κ + 2)), 0, le_rfl, le_rfl, m, m + 3, k + 1, rfl, h1, h2, h3,
    hthr, Nat.le_succ k, by omega, hlev, hside8, g, z, η, η / 4, B, hgz0, hη, hr, hB,
    hg, hgz, hB₁', hB₂', hη1, p, latticePoint η x, hp, hadm, {0, c1}, u, hF,
    fun c _ ↦ by rw [hu1, abs_one], h0F, ⟨c1, hc1F, hc1ne⟩,
    fun c _ ↦ by rw [hu1]; exact one_ne_zero, hcopy, ĉ, 1 / L, es, 1, Cβ,
    ((L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 3) (k + 1) k)) : ℕ) : ℝ) * η, e, tr, hĉ0,
    Complex.ofReal_ne_zero.2 htv.ne', one_pos, he, hĉ, hηas, Or.inl rfl, hesd, hese.trans he1,
    hCβ, le_rfl, ht, fun _ ↦ 0, fun j ↦ es / (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2), fun _ _ ↦ 0,
    fun j ↦ 1 / L / (L : ℝ) ^ (k - j), fun j _ ↦ ⟨le_rfl, by dsimp only; positivity,
      div_pos hes (lt_of_lt_of_le one_pos (hP j)),
      (div_le_self hes.le (hP j)).trans (hese.trans hee₀), fun I ↦ by simp⟩,
    fun j _ ↦ ⟨div_pos has (pow_pos hLr _), div_mul_cancel₀ _ (pow_ne_zero _ hLr.ne'),
      div_mul_cancel₀ _ (lt_of_lt_of_le one_pos (hP j)).ne'⟩, A, hA, ?_⟩
  funext l
  rw [hAk k rfl l]
  simp only [linkCongr_siteCast_rfl, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one,
    one_mul]

end MarkedWitness

end AbelianGauge
