/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityRecursion

/-!
# The iterated box density in the units of the step

The iterated box density `towerFineDensity` (QED3.tex 31a47c5 eq:term-iterated-density,
l.14142–14148, right side) is written in the lattice units of the fixed fine torus: there the
level-`j` block field is `(L^j)^{1/2}` times the printed one (the printed block fields
`A_j = (𝐐^{(j)} A_0)^{[j]}`, `B^{[j]}(b) = L^{j/2} B(L^j b)`, l.13851–13856). The step of the
renormalisation group is written in the printed units (`chamberBlockField`,
eq:rg-step-photon-fields l.10574–10576). This file is the bridge between the two at the level of
the densities; the bridge of the fields is `rpow_smul_chamberBlockField`: the fluctuation
coordinates `ζ` are not rescaled.

* `towerFineDensity_zero`: the density of zero levels is the fine weight,
  `Y_{0, N}(A) = w_N(A + a)` (the start of the iteration, l.14193).
* `towerFineDensity_succ_rpow_smul`: the one-step recursion of the iterated density in the
  printed units, `Y_{k+1, N}((L^{k+1})^{1/2} A') = ∫_{Box} Y_{k, L N}((L^k)^{1/2} A_k(ζ)) dμ_I`,
  `A_k(ζ) = A_k^min(A') + Sq_k ζ` (the displayed step of the proof of thm:term-density,
  l.14175–14181, on the right side).
* `connectionScale_fst_rpow_smul`: the external field in link variables. At level `j` the
  printed external `a^{[j]}` is the link field `η_j a^{[j]} = (L^j)^{-1/2} a` on the fine torus
  (`η_j = L^{-j}`; the link convention of `chamberInputDensity`), and the scaling `𝒞 ↦ 𝒞_L`
  of the step (`Extraction.connectionScale`, eq:rg-connection-scaling l.9503–9505) carries the
  level-`(j+1)` field to the level-`j` field: `(a^{[j+1]})_L = a^{[j]}` (l.14182–14184).

## References

* QED3.tex 31a47c5 §subsec:term-photon-tower l.13831–13931, thm:term-density l.14140–14244.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

section ZeroLevels

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))

/-- **The iterated density of zero levels is the fine weight** (QED3.tex 31a47c5 l.14193: the
iteration starts from `y_0^x(A_0; a) = w_N(A_0 + a)`): `Y_{0, N}(A) = w_N(A + a)`; the product of
zero boxes is the one-point probability space. -/
theorem towerFineDensity_zero (N : ℕ) [NeZero N] (qb : Fin 0 → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) :
    towerFineDensity L γ w ρ b 0 N qb εv q M m a A =
      fineWeight (ZMod.torusCast N) γ w ρ εv q M m ((fun l ↦ (A l : ℂ)) + a) := by
  have hbox : towerBox (Fin (n + 1)) L (κ := κ) 0 N qb = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_univ_pi.2 fun c ↦ Fin.elim0 c.1
  change ∫ _ in towerBox (Fin (n + 1)) L (κ := κ) 0 N qb,
      fineWeight (ZMod.torusCast N) γ w ρ εv q M m ((fun l ↦ (A l : ℂ)) + a)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = _
  rw [hbox, Measure.restrict_univ, integral_const]
  simp

end ZeroLevels

section Recursion

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
  (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))

/-- **The one-step recursion of the iterated density in the printed units** (QED3.tex 31a47c5,
proof of thm:term-density l.14175–14181, right side; units l.13851–13856): at the tower field
`(L^{k+1})^{1/2} A'` of a printed level-`(k+1)` block field `A'`,
`Y_{k+1, N}((L^{k+1})^{1/2} A') = ∫_{Box} Y_{k, L N}((L^k)^{1/2} A_k(ζ)) dμ_I(ζ)`, with the
printed step field `A_k(ζ) = A_k^min(A') + Sq_k ζ` (`chamberBlockField`), the same coordinates
`ζ` and the unnormalised standard Gaussian on the box. -/
theorem towerFineDensity_succ_rpow_smul (k N : ℕ) [NeZero N] (qb : Fin (k + 1) → ℝ)
    (εv q M m : ℝ) (a : LatticeLink (Fin 3 → ZMod (towerSize L N (k + 1))) (Fin 3) → ℂ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b (k + 1) N qb εv q M m a (((L : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) • A') =
      ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-qb 0) (qb 0),
        towerFineDensity L γ w ρ b k (L * N) (Fin.tail qb) εv q M m (towerSize_succ' k ▸ a)
          (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • chamberBlockField L N k b A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [towerFineDensity_succ]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun ζ _ ↦ ?_
  exact (congrArg (towerFineDensity L γ w ρ b k (L * N) (Fin.tail qb) εv q M m
    (towerSize_succ' k ▸ a)) (rpow_smul_chamberBlockField L N k b A' ζ)).symm

end Recursion

section External

variable {L : ℕ} [NeZero L]

/-- **The scaling of the external field in link variables** (QED3.tex 31a47c5 l.14182–14184:
`(a^{[j+1]})_L = a^{[j]}`, "directly from the two scaling factors"): the printed level-`(k+1)`
external field is the link field `(L^{k+1})^{-1/2} a` on the fine torus, and its scaling
`𝒞 ↦ 𝒞_L` (`Extraction.connectionScale`, `L^{1/2}` in link variables, eq:rg-connection-scaling
l.9503–9505) is the level-`k` link field `(L^k)^{-1/2} a`, read on the relabelled torus. -/
theorem connectionScale_fst_rpow_smul (k N' : ℕ)
    (a : LatticeLink (Fin 3 → ZMod (L * L ^ k * N')) (Fin 3) → ℂ) :
    (Extraction.connectionScale L (L ^ k) N'
        (((((L : ℝ) ^ (k + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a, 0)).1 =
      ((((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l ↦
        a ((LatticeLink.congr (siteCast (show L * L ^ k * N' = L ^ k * (L * N') by ring))
          (Equiv.refl (Fin 3))).symm l) := by
  have h0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h : (L : ℝ) ^ (1 / 2 : ℝ) * ((L : ℝ) ^ (k + 1)) ^ (-(1 / 2 : ℝ)) =
      ((L : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := by
    rw [pow_succ, Real.mul_rpow (pow_nonneg h0.le k) h0.le, mul_left_comm,
      ← Real.rpow_add h0]
    norm_num
  funext l
  simp only [Extraction.connectionScale, Pi.smul_apply, smul_eq_mul]
  rw [← h, Complex.ofReal_mul]
  ring

end External

end AbelianGauge
