/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputNestedPhase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.BoxPoincare
public import GibbsMeasure.Mathlib.Data.ZMod.Basic

/-!
# The terminal input at the twist of the step data

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413), the entry `|S_*| ≤ C^F E`, at
the twist `B_t = c_θ + C + A_χ` of the step data: the real constant connection `c_θ` of
eq:terminal-common-gauge (l.14871–14875), the external connection `C` (l.14903) and the seam
`A_χ` of the carrier's periodic-plus-seam representation (l.6428–6431, l.12927–12929). This is
the bound of the block rows of `K_C = D_k(c_θ + C)^{-1}` (l.14912–14913) that the step-data
reduction of lem:terminal-common-perturbation takes as its premise `hS`; at `C = 0` it is the
twist of prop:term-remainder (l.14961–14971).

On the cube neighbourhood of every cube the constant and the seam are the gradient of a real
potential: the cumulative sum of the field along each coordinate from a cut placed at the corner
of the cube before the neighbourhood. So the closeness hypothesis of
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le` reduces to the closeness of
`C` alone.

WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ` existential (not the calibrated `C^F`,
`𝒮 = C^F (24/γ^F)³`, l.17382–17386, l.17440); the entry `S_*` only; the carrier's window for
l.17306–17307; `C` real and within `c_δ L^{-k}` of a gradient on every cube neighbourhood (the
print: `C ∈ 𝔛_k`, l.8728–8731, complex). Stronger: every real `α_χ`, not only the antiperiodic
character.

* `AbelianGauge.sum_range_val_sub_add_one_sub`, `AbelianGauge.sum_sum_range_val_sub_add_single_sub`:
  a profile along the coordinates is the gradient of its cumulative sums away from the cuts.
* `AbelianGauge.add_one_ne_cut_of_mem_cubeSites_cubeNeighbours`: no link of a cube neighbourhood
  ends at the cut.
* `AbelianGauge.seam_equivCubicalCell_mk`: the seam on a link.
* `AbelianGauge.exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`: the statement.

## References

* QED3.tex 31a47c5: l.6428–6431, l.8728–8731, l.12927–12929, l.14871–14875, l.14899–14913,
  l.17306–17307, l.17409–17413, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **A profile is the gradient of its cumulative sum away from the cut**: on `ℤ/T`, with
`Φ(y) = ∑_{t < (y - b).val} g(b + t)`, `Φ(y + 1) - Φ(y) = g(y)` whenever `y + 1 ≠ b`. -/
theorem sum_range_val_sub_add_one_sub {T : ℕ} [NeZero T] (g : ZMod T → ℝ) (b y : ZMod T)
    (h : y + 1 ≠ b) :
    ∑ t ∈ Finset.range (y + 1 - b).val, g (b + t) -
      ∑ t ∈ Finset.range (y - b).val, g (b + t) = g y := by
  have hz : y - b ≠ -1 := fun h' ↦ h (by linear_combination h')
  have hlt : (y - b).val + 1 < T := by
    rcases Nat.lt_or_ge ((y - b).val + 1) T with h1 | h1
    · exact h1
    · refine absurd ?_ hz
      have h3 : (y - b).val + 1 = T := by
        have := ZMod.val_lt (y - b)
        omega
      have h2 : (((y - b).val + 1 : ℕ) : ZMod T) = 0 := by rw [h3, ZMod.natCast_self]
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h2
      linear_combination h2
  have hv : (y + 1 - b).val = (y - b).val + 1 := by
    rw [show y + 1 - b = y - b + 1 by ring]
    exact ZMod.val_add_one_of_lt hlt
  have hb : b + (((y - b).val : ℕ) : ZMod T) = y := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hv, Finset.sum_range_succ, hb]
  ring

/-- **A profile along the coordinates is the gradient of its cumulative sums away from the
cuts**: for `Φ(x) = ∑_μ ∑_{t < (x_μ - b_μ).val} g_μ(b_μ + t)`, `Φ(x + e_ν) - Φ(x) = g_ν(x_ν)`
whenever `x_ν + 1 ≠ b_ν`. -/
theorem sum_sum_range_val_sub_add_single_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    [NeZero T] (g : ι → ZMod T → ℝ) (b x : ι → ZMod T) (ν : ι) (h : x ν + 1 ≠ b ν) :
    ∑ μ, ∑ t ∈ Finset.range ((x + Pi.single ν 1 : ι → ZMod T) μ - b μ).val, g μ (b μ + t) -
      ∑ μ, ∑ t ∈ Finset.range (x μ - b μ).val, g μ (b μ + t) = g ν (x ν) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact sum_range_val_sub_add_one_sub (g ν) (b ν) (x ν) h
  · intro μ _ hμ
    rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, sub_self]
  · intro h'
    exact absurd (Finset.mem_univ ν) h'

/-- **No link of a cube neighbourhood ends at its cut**: for the cubes of side `sc` of the torus
`(ℤ/T)^ι`, `sc K' = T`, `K' ≥ 4`, if `x` lies in the neighbourhood of the cube `j`, then `x_ν + 1`
is not the corner `sc (j_ν - 1)` of the first cube of the neighbourhood. -/
theorem add_one_ne_cut_of_mem_cubeSites_cubeNeighbours {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T sc K' : ℕ} [NeZero T] [NeZero K'] (hT : sc * K' = T) (hK : 3 < K') {j : ι → ZMod K'}
    {x : ι → ZMod T} (hx : x ∈ cubeSites sc K' (cubeNeighbours j)) (ν : ι) :
    x ν + 1 ≠ ((sc * (j ν - 1).val : ℕ) : ZMod T) := by
  intro heq
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne T (by rw [← hT, h0, zero_mul])
  have hmem : (((x ν).val / sc : ℕ) : ZMod K') ∈ ({j ν - 1, j ν, j ν + 1} : Finset (ZMod K')) :=
    Fintype.mem_piFinset.1 (show cubeIndex sc K' x ∈ cubeNeighbours j from hx) ν
  have h1 : (((x ν).val + 1 : ℕ) : ZMod T) = ((sc * (j ν - 1).val : ℕ) : ZMod T) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    exact heq
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  have hsa : sc * (j ν - 1).val < T := by
    rw [← hT]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hsc
  rw [Nat.mod_eq_of_lt hsa] at h2
  have hkey : (((x ν).val / sc : ℕ) : ZMod K') + 1 = j ν - 1 := by
    rcases Nat.lt_or_ge ((x ν).val + 1) T with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h2
      have hpos : (j ν - 1).val ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h2
        omega
      obtain ⟨a, ha⟩ : ∃ a, (j ν - 1).val = a + 1 := Nat.exists_eq_add_one_of_ne_zero hpos
      rw [ha] at h2
      have hdiv : (x ν).val / sc = a := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      rw [hdiv, ← ZMod.natCast_zmod_val (j ν - 1), ha, Nat.cast_add, Nat.cast_one]
    · have h4 : (x ν).val + 1 = T := by
        have := ZMod.val_lt (x ν)
        omega
      rw [h4, Nat.mod_self] at h2
      have ha0 : (j ν - 1).val = 0 := by
        rcases Nat.mul_eq_zero.1 h2.symm with h | h
        · omega
        · exact h
      obtain ⟨K'', hK''⟩ : ∃ K'', K' = K'' + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
      have hsK : sc * K' = sc * K'' + sc := by rw [hK'']; ring
      have hdiv : (x ν).val / sc = K'' := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      have h5 : ((K'' + 1 : ℕ) : ZMod K') = 0 := by rw [← hK'', ZMod.natCast_self]
      rw [hdiv, ← ZMod.natCast_zmod_val (j ν - 1), ha0, Nat.cast_zero]
      rw [Nat.cast_add, Nat.cast_one] at h5
      exact h5
  have hj : (((x ν).val / sc : ℕ) : ZMod K') = j ν - 2 := by linear_combination hkey
  rw [hj] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · have h5 : ((1 : ℕ) : ZMod K') = 0 := by
      rw [Nat.cast_one]
      linear_combination -h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h5)
    omega
  · have h5 : ((2 : ℕ) : ZMod K') = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h5)
    omega
  · have h5 : ((3 : ℕ) : ZMod K') = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h5)
    omega

/-- **The seam on a link** (QED3.tex 31a47c5 l.6428–6431): `seam α_χ` on the link `(x, ν)` is
`α_χ{ν}` if `x_ν = -1` (the links `-1 → 0` of direction `ν`) and zero otherwise. -/
theorem seam_equivCubicalCell_mk {T : ℕ} [NeZero T] (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (x : Fin 3 → ZMod T) (ν : Fin 3) :
    CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell ⟨x, ν⟩) =
      if x ν = -1 then αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) else 0 := by
  rw [CubicalCochain.seam_apply]
  by_cases h : x ν = -1
  · rw [ite_eq_left h]
    split
    · rfl
    · rename_i hc
      exact absurd (fun i hi ↦ by rw [(CubicalCochain.mem_dirs_linkEquiv x ν i).1 hi]; exact h) hc
  · rw [ite_eq_right h]
    split
    · rename_i hc
      exact absurd (hc ν ((CubicalCochain.mem_dirs_linkEquiv x ν ν).2 rfl)) h
    · rfl

/-- **eq:interacting-terminal-input at the twist of the step data** (QED3.tex 31a47c5
l.17409–17413 at `B_t = c_θ + C + A_χ`, l.14871–14875, l.14903, l.14912–14913; the seam
l.6428–6431). WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ` existential (not the calibrated
`C^F`, `𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; the carrier's window for
l.17306–17307; `C` real and within `δ ≤ c_δ L^{-k}` of a gradient `d g_j` on the cube
neighbourhood of every cube `j` (the print: `C ∈ 𝔛_k`, l.8728–8731). At the source's chamber data
with `ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N` and `T = L^k N`, mass `0 ≤ μ ≤ 1`, a window
`sc K' = L^k N` with `sc ≥ M₀ L^k`, every charge `q`, every real constant `c_θ`, every real `α_χ`
and every real `C` as above, at `R_t(l) = c_θ(dir l) + C(l) + seam α_χ (l)`: the blocked operator
`F_k(e^{i q R_t}, e^{i q τ_k R_t})` is invertible and both its `e^{(ϑ/2) d₁}`-weighted and its
unweighted block majorant norms of the inverse are at most `𝒮`; the last is the premise `hS` of
`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon`. The
constants are chosen before `L`, `k`, `N`, the mass, the window, the charge and the twist. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ hδ hδℓ hC ↦ ?_⟩
  subst hT
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hK : 3 < K' := by
    by_contra hK
    have h1 : sc * K' ≤ sc * 3 := Nat.mul_le_mul le_rfl (not_lt.1 hK)
    omega
  obtain ⟨cut, hcut⟩ : ∃ cut : (Fin 3 → ZMod K') → Fin 3 → ZMod (L ^ k * N),
      cut = fun j μ' ↦ ((sc * (j μ' - 1).val : ℕ) : ZMod (L ^ k * N)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ZMod (L ^ k * N) → ℝ, P = fun μ' y ↦
      cθ μ' + if y = -1 then αχ (Set.powersetCard.ofCard (Finset.card_singleton μ')) else 0 :=
    ⟨_, rfl⟩
  have hz : linkPhaseC q (fun l ↦ (Rt l : ℂ)) =
      expLinkC q (fun b ↦ ((Rt (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) := rfl
  have hψ : chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) =
      nestedPhase (ZMod.torusCast (L ^ k * N)) q
        (fun b ↦ ((Rt (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) := rfl
  rw [hz, hψ]
  refine H L hL hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun b ↦ Rt (LatticeLink.equivCubicalCell.symm b))
    (fun j x ↦ g j x + q * ∑ μ', ∑ t ∈ Finset.range (x μ' - cut j μ').val, P μ' (cut j μ' + t))
    δ hδ hδℓ (fun j x ν hx ↦ ?_)
  show |q * Rt (LatticeLink.equivCubicalCell.symm (linkEquiv (x, ν))) - _| ≤ δ
  have hl : LatticeLink.equivCubicalCell.symm (linkEquiv (x, ν)) =
      (⟨x, ν⟩ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) := by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  have hcx : x ν + 1 ≠ cut j ν := by
    rw [hcut]
    exact add_one_ne_cut_of_mem_cubeSites_cubeNeighbours hNK hK hx ν
  have hpot := sum_sum_range_val_sub_add_single_sub P (cut j) x ν hcx
  have hR : Rt ⟨x, ν⟩ = P ν (x ν) + C ⟨x, ν⟩ := by
    rw [hRt, seam_equivCubicalCell_mk, hP]
    dsimp only
    ring
  rw [hl, hR]
  exact (congrArg abs (by linear_combination (-q) * hpot)).trans_le (hC j x ν hx)

end AbelianGauge
