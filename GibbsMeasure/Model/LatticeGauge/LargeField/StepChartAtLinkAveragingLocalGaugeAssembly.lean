/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingLocalGauge

/-!
# CMP 98 Proposition 5 in the form CMP 102b (72) with one gauge per cone of a retained row

AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD:
the print's regular backgrounds (CMP 99b (3.35)) are of this kind on each cube; the supply of the
gauge from (3.35) is owed. T. Bałaban, CMP 98 (1985) 17, §D, Proposition 5 (extract D l.329–379),
used as CMP 102 (1985) 277 (72), (73) (extract C l.169–201); CMP 99 (1985) 389, (3.35) (PDF
p. 396) and Corollary 3.6 (extract B l.383–387), where the print takes one gauge per cube. Here
every retained row `(j, c)` carries its own gauge `g j c`, its own link-small field `V j c` with
`U^{g j c} = V j c` on the fine links of the cone of `c`, and its own level fields `Y j c`; nothing
is compared on the overlaps of the cones (the chart of a row reads its cone only, and
`IsLayeredLinkAveraging` is a bound row by row); the plaquette bound `α_m` is one number per level.

* `IsStepChartAt.mono_r₀` — the bundle at a smaller background radius.
* `IsStepChartAt.isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge` — the assembly.
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_localGauge` — the instance at (0.4).
* `exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_localGauge` — the kernel input of (73).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The bundle at a smaller background radius** (AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE
BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35))
are of this kind on each cube; the supply of the gauge from (3.35) is owed — used there to take the
link-small radius below the radius of conjugation covariance of `log`): every field of
`IsStepChartAt` at the background radius `r₀` holds at every `r₀′ ∈ (0, r₀]`, its backgrounds being
those with `‖Y‖ ≤ r₀′`. -/
theorem mono_r₀
    {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) →
      (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
    (hS : IsStepChartAt L M₀ S r B r₀ C₁') {r₀' : ℝ} (h0 : 0 < r₀') (h : r₀' ≤ r₀) :
    IsStepChartAt L M₀ S r B r₀' C₁' where
  flat := hS.flat
  pos_r₀ := h0
  analyticOnNhd M _ hM Y hY hYr := hS.analyticOnNhd M hM Y hY (hYr.trans h)
  norm_le M _ hM Y hY hYr := hS.norm_le M hM Y hY (hYr.trans h)
  exp_localLog M _ hM Y hY hYr := hS.exp_localLog M hM Y hY (hYr.trans h)
  norm_fderiv_le M _ hM Y hY hYr := hS.norm_fderiv_le M hM Y hY (hYr.trans h)
  congr := hS.congr

/-- **The assembly with one gauge per cone of a retained row** (CMP 98 Proposition 5 in the form
CMP 102b (72), extract D l.329–379, extract C l.195; AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON
THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b
(3.35)) are of this kind on each cube; the supply of the gauge from (3.35) is owed). WEAKER THAN THE
PRINT: as `IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le_of_localGauge` at every retained row
`(j, c)` with ITS OWN gauge `g j c`, link-small field `V j c` (`U^{g j c} = V j c` on the fine links
of the cone of `c`) and level fields `Y j c` (`h0`, `hY`, `hp` at `V j c` on the cone); nothing is
compared on the overlaps of the cones; `α_m ≥ 0` one number per level; `log` commutes with
conjugation on the ball `ρc` (`hconj`) and `e^{2·2(d+1)L(2 P L ρT + r₀)} − 1 < ρc`; a contour
choice; uniformity in the depth through `Λ_j ≤ P L^{K-j}`; the constant `C₃ L P²`; the column form.
Under these premises the retained rows `structureNewCoordC F U (retainedBonds …)` of the composite
at `U` satisfy `IsLayeredLinkAveraging … ρT (C₃ L P²)` and are differentiable at every field of the
layered ball of radius `ρT`.

LABEL RV134-d (verbatim): "AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE
ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this kind on
each cube; the supply of the gauge from (3.35) is owed. THEOREMS, certified on their statements and
binders (the proofs were not read). The printed statement is CMP 98 Proposition 5 (PDF p. 42), the
bound (157) of `δ/δA_b C_k(U₀, A, c)` by `C₃ |A|`, in the form of (149) (PDF p. 40) and of CMP 102b
(72) (PDF p. 289). Its hypothesis on the background is the plaquette bound (52) (one step: (109));
no gauge and no link-smallness enter it. NOT THAT STATEMENT, said first: (i) the background
hypothesis is, for every retained row, a unitary gauge `g` with `U^g = V` on the fine links of the
cone and, at `V`, level backgrounds `exp (i Y_m)` with `Y_m` Hermitian and `‖Y_m‖ ≤ r₀` at every
level of the cone, the loops within `ρ′` (which gives `h0`) and the plaquettes within `α_m` with
`∑ α_m ≤ A₀`; that the print's backgrounds meet it is owed: the gauge on the cone, the level
backgrounds, the loops and the plaquettes of the gauge-transformed field; (ii) the field `z` is
measured in the layered curl norm of the whole torus (links and curls), on the ball and on the right
side, where (157) has `|A|` and (72) has `2 ε₃` of (51); (iii) the constants depend on `d`, `L`, the
algebra and `A₀` (the print: `d` and `L`); (iv) the bound (156) of the whole derivative and the
bound (147) of the linear part are not stated; (v) (72) in kernel form only, not (68)–(71), (73);
(vi) the new average is the carrier's reading: the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point. `hconj` is a hypothesis of
the row statement and of the class form; the instance and the consumer discharge it by
`exists_localLog_conj`. BINDERS of the instance and of the consumer: `r₀` after the dimension type,
the algebra and `L` only; then, for every `A₀`, `ρ`, `C` and `ϱ₀`; all before the separation, the
volume, the depth, the domains, the background, the gauges, the fields `V`, the loop ball, `Y` and
`α`. The transport is made on the links of the cone: conjugation by a gauge that is not constant is
not an isometry of the layered norm (the curl part). NOT WITNESSED by a compiled statement at a
background that is not itself link-small; by hand every pure gauge meets the premises with `V = 1`,
`Y = 0`, `α = 0`." -/
theorem isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (g : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
      unitary A)
    (V : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (m : ℕ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hα : ∀ m, 0 < m → m ≤ K → 0 ≤ α m)
    {P : ℝ} (hΛ : ∀ j, j ≤ K → ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      P * (L : ℝ) ^ (K - j))
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁) {ρc : ℝ}
    (hconj : ∀ a : A, ‖a - 1‖ < ρc → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (2 * P * L * ρT + r₀)) - 1 < ρc)
    (hV : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g j c) U l = V j c l)
    (h0 : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) ≤ m → m ≤ K →
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c'.site = c.1.site ∨
          towerIndex L N m j c'.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.1.site ∨
          towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      towerNewAverageUnits F (V j c) (Unitary.toUnits ∘ V j c) m c' =
        Unitary.toUnits (levelFieldN A L N K (V j c) m c'))
    (hY : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c.1.site ∨
          towerIndex L N m j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K (V j c) m l) = expField (Y j c m) l ∧
        star (Y j c m l) = Y j c m l ∧ ‖Y j c m l‖ ≤ r₀)
    (hp : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.1.site ∨
        towerIndex L N m j x = c.1.site + Pi.single c.1.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y j c m)) p : Aˣ) : A) - 1‖ ≤ α m) :
    IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρT (C₃ * L * P ^ 2) ∧
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρT,
        DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z := by
  have hrow := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT) ↦
    hS.norm_fderiv_sub_towerNewCoordC_row_le_of_localGauge hC hL hF hN hΩ hϱ U (g j c) (V j c)
      (Y j c) α hα hΛ hρ₁ hC₃ hρT0 hρT1 hρT2 hρT3 hρT4 hconj hlog (Nat.lt_succ_iff.1 j.2) c.1
      (mem_retainedBonds.1 c.2).1 (hV j c) (h0 j c) (hY j c) (hp j c) hz₀
  have hdiff : ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun z) j c) z₀ :=
    fun z₀ hz₀ j c ↦ (hrow j c z₀ hz₀).1
  have h00 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  refine ⟨fun z hz j c l u ↦ ?_, fun z hz ↦ differentiableAt_pi.2 fun j ↦
    differentiableAt_pi.2 fun c ↦ hdiff z (mem_ball_zero_iff.1 hz) j c⟩
  have hz' : ‖z‖ < ρT := mem_ball_zero_iff.1 hz
  rw [fderiv_apply_apply_of_differentiableAt (hdiff z hz'),
    fderiv_apply_apply_of_differentiableAt (hdiff 0 h00)]
  exact (hrow j c z hz').2 l u

end IsStepChartAt

variable (A) in
/-- **The assembly at the step of (0.4) with one gauge per cone, constants before the volume, the
depth, the background and the gauges** (CMP 98 Proposition 5 in the form CMP 102b (72), extract D
l.329–379, extract C l.195; the new average is the carrier's reading: the root average CMP 109 (0.4)
with the mean over its contour family, where CMP 98 has (15) and one contour per block point; AT
BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: the
print's regular backgrounds (CMP 99b (3.35)) are of this kind on each cube; the supply of the gauge
from (3.35) is owed). WEAKER THAN THE PRINT: every retained row `(j, c)` has its own gauge `g j c`
with `U^{g j c} = V j c` on the fine links of its cone, and at `V j c` the level backgrounds are
link-small (`Y j c`), the plaquettes within `α_m` and the loops within `ρ′` on the cone (the print:
(3.35), one gauge per cube with a bound on the fine field, PDF p. 396); `α_m ≥ 0` a free premise
with `∑_{m ≤ K} α_m ≤ A₀`; the constants depend on `d`, `L`, the algebra `A` and `A₀` (a READING of
"depend on d and L only"); `N ≥ 4` with `2 (R + 1) ≤ L N`. The radius `r₀` is the smaller of the
bundle's and of `x₀ / 2`, `x₀` with `e^{2·2(d+1)L x₀} − 1` below the radius of conjugation
covariance of `log` (`exists_localLog_conj`). BINDERS: `r₀` is chosen first; then for every `A₀ ≥ 0`
the radius `ρ`, the constant `C` and the separation `ϱ₀`; then the domain sequence, `N`, `K`, the
background `U`, the gauges `g`, the link-small fields `V`, the loop ball, the level fields `Y` and
`α`: `ρ`, `C`, `ϱ₀` do not depend on `N`, `K`, `Ω`, `U` or the gauges. Conclusion: the retained rows
of the composite at `U` satisfy `IsLayeredLinkAveraging … ρ C` and are differentiable on the layered
ball of radius `ρ`.

LABEL RV134-d (verbatim): "AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE
ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this kind on
each cube; the supply of the gauge from (3.35) is owed. THEOREMS, certified on their statements and
binders (the proofs were not read). The printed statement is CMP 98 Proposition 5 (PDF p. 42), the
bound (157) of `δ/δA_b C_k(U₀, A, c)` by `C₃ |A|`, in the form of (149) (PDF p. 40) and of CMP 102b
(72) (PDF p. 289). Its hypothesis on the background is the plaquette bound (52) (one step: (109));
no gauge and no link-smallness enter it. NOT THAT STATEMENT, said first: (i) the background
hypothesis is, for every retained row, a unitary gauge `g` with `U^g = V` on the fine links of the
cone and, at `V`, level backgrounds `exp (i Y_m)` with `Y_m` Hermitian and `‖Y_m‖ ≤ r₀` at every
level of the cone, the loops within `ρ′` (which gives `h0`) and the plaquettes within `α_m` with
`∑ α_m ≤ A₀`; that the print's backgrounds meet it is owed: the gauge on the cone, the level
backgrounds, the loops and the plaquettes of the gauge-transformed field; (ii) the field `z` is
measured in the layered curl norm of the whole torus (links and curls), on the ball and on the right
side, where (157) has `|A|` and (72) has `2 ε₃` of (51); (iii) the constants depend on `d`, `L`, the
algebra and `A₀` (the print: `d` and `L`); (iv) the bound (156) of the whole derivative and the
bound (147) of the linear part are not stated; (v) (72) in kernel form only, not (68)–(71), (73);
(vi) the new average is the carrier's reading: the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point. `hconj` is a hypothesis of
the row statement and of the class form; the instance and the consumer discharge it by
`exists_localLog_conj`. BINDERS of the instance and of the consumer: `r₀` after the dimension type,
the algebra and `L` only; then, for every `A₀`, `ρ`, `C` and `ϱ₀`; all before the separation, the
volume, the depth, the domains, the background, the gauges, the fields `V`, the loop ball, `Y` and
`α`. The transport is made on the links of the cone: conjugation by a gauge that is not constant is
not an isometry of the layered norm (the curl part). NOT WITNESSED by a compiled statement at a
background that is not itself link-small; by hand every pure gauge meets the premises with `V = 1`,
`Y = 0`, `α = 0`." -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_localGauge [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∀ A₀ : ℝ, 0 ≤ A₀ → ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (g : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
          unitary A)
        (V : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g j c) U l =
          V j c l) →
      ∀ (ρ' : ℝ), 0 < ρ' →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ' →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (i : ℕ), (j : ℕ) ≤ i → i < K →
        ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c'.site = c.1.site ∨
            towerIndex L N i j c'.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c.1.site ∨
            towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (V j c) (i + 1))
          (torusBlockCenter L (towerSize L N i) c'.site)
          (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ') →
      ∀ (Y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (m : ℕ) →
          LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, 0 < m → m ≤ K → 0 ≤ α m) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j l.site = c.1.site ∨
            towerIndex L N m j l.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
        Unitary.toUnits (levelFieldN A L N K (V j c) m l) = expField (Y j c m) l ∧
          star (Y j c m l) = Y j c m l ∧ ‖Y j c m l‖ ≤ r₀) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.1.site ∨
          towerIndex L N m j x = c.1.site + Pi.single c.1.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y j c m)) p : Aˣ) : A) - 1‖ ≤
          α m) →
      ∑ l ∈ range K, α (l + 1) ≤ A₀ →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρc, hρc, _Cc, -, hlogc⟩ := exists_localLog_conj A
  have hconj : ∀ a : A, ‖a - 1‖ < ρc → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A) :=
    fun a ha u hu ↦ (hlogc a ha).2.2 u hu
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * x) - 1) (by fun_prop)
    (by simp) hρc
  have hx₀ρ' : Real.exp (2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * x₀) - 1 < ρc := hx₀ρ
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  refine ⟨min r₀ (x₀ / 2), lt_min hr₀ (half_pos hx₀), fun A₀ hA₀ ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (2 * Fintype.card ι * (C₁' * A₀) / L) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_exp (div_nonneg (by positivity) hL0.le)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) (by
      rw [← hK₂]; exact hK₂0)) (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ, ρT = min (min (1 / (8 * K₂ * P + 1)) (r / (8 * P * L + 1)))
      (min (1 / (C₃ * P * L + 1)) (ρ₁ / L)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by linarith
  have hPL : 0 ≤ P * L := mul_nonneg hP0 hL0.le
  have hpos1 : 0 < 8 * K₂ * P + 1 := by nlinarith [mul_nonneg hK₂0 hP0]
  have hpos2 : 0 < 8 * P * L + 1 := by nlinarith
  have hpos3 : 0 < C₃ * P * L + 1 := by nlinarith [mul_nonneg (mul_nonneg hC₃0 hP0) hL0.le]
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (one_div_pos.2 hpos1) (div_pos hr hpos2))
      (lt_min (one_div_pos.2 hpos3) (div_pos hρ₁ hL0))
  have hρT1 : 8 * K₂ * P * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (8 * K₂ * P + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ hpos1).1 h
    nlinarith
  have hρT2 : 8 * P * L * ρT ≤ r := by
    have h : ρT ≤ r / (8 * P * L + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ hpos2).1 h
    nlinarith
  have hρT3 : C₃ * P * L * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (C₃ * P * L + 1) := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ hpos3).1 h
    nlinarith
  have hρT4 : L * ρT ≤ ρ₁ := by
    have h : ρT ≤ ρ₁ / L := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ hL0).1 h
    linarith
  obtain ⟨ρT', hρT'⟩ : ∃ ρT' : ℝ, ρT' = min ρT (x₀ / (4 * P * L + 1)) := ⟨_, rfl⟩
  have hpos4 : 0 < 4 * P * L + 1 := by nlinarith
  have hρT'0 : 0 < ρT' := by
    rw [hρT']
    exact lt_min hρT0 (div_pos hx₀ hpos4)
  have hρT'le : ρT' ≤ ρT := by
    rw [hρT']
    exact min_le_left _ _
  have hρT'x : 2 * P * L * ρT' ≤ x₀ / 2 := by
    have h : ρT' ≤ x₀ / (4 * P * L + 1) := by
      rw [hρT']
      exact min_le_right _ _
    have h' := (le_div_iff₀ hpos4).1 h
    nlinarith
  have hρT'1 : 8 * K₂ * P * ρT' ≤ 1 :=
    (mul_le_mul_of_nonneg_left hρT'le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂0) hP0)).trans hρT1
  have hρT'2 : 8 * P * L * ρT' ≤ r :=
    (mul_le_mul_of_nonneg_left hρT'le
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hP0) hL0.le)).trans hρT2
  have hρT'3 : C₃ * P * L * ρT' ≤ 1 :=
    (mul_le_mul_of_nonneg_left hρT'le (mul_nonneg (mul_nonneg hC₃0 hP0) hL0.le)).trans hρT3
  have hρT'4 : L * ρT' ≤ ρ₁ := (mul_le_mul_of_nonneg_left hρT'le hL0.le).trans hρT4
  refine ⟨ρT', hρT'0, C₃ * L * P ^ 2, mul_nonneg (mul_nonneg hC₃0 hL0.le) (sq_nonneg P),
    ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L,
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 U g V hV ρ hρ harg hloops Y α hα hY hp hsum ↦ ?_⟩
  have h0 := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) ↦
    (H N hN hN4).towerNewAverageUnits_toUnits_apply_of_cone le_rfl (V j c) hρ harg c.1
      (hloops j c)
  have hΛ : ∀ j, j ≤ K →
      ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        P * (L : ℝ) ^ (K - j) := by
    intro j hj
    have hnn : ∀ l ∈ Ico j K, 0 ≤ 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) :=
      fun l hl ↦ mul_nonneg (by positivity)
        (mul_nonneg hC₁' (hα (l + 1) (by omega) (by have := (mem_Ico.1 hl).2; omega)))
    have h1 := prod_add_le_pow_card_mul_exp (Ico j K) hL0 hnn
    rw [Nat.card_Ico] at h1
    have hsum : ∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) ≤
        2 * Fintype.card ι * (C₁' * A₀) := by
      rw [← mul_sum, ← mul_sum]
      have hsub : ∑ l ∈ Ico j K, α (l + 1) ≤ ∑ l ∈ range K, α (l + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ ↦
          hα (l + 1) (by omega) (by have := mem_range.1 hl; omega)
        intro l hl
        exact mem_range.2 (mem_Ico.1 hl).2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub.trans hsum) hC₁')
        (by positivity)
    have hexp : Real.exp ((∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) ≤
        P := by
      rw [hP]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsum hL0.le)
    calc ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))
        ≤ (L : ℝ) ^ (K - j) *
            Real.exp ((∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) := h1
      _ ≤ (L : ℝ) ^ (K - j) * P := mul_le_mul_of_nonneg_left hexp (pow_nonneg hL0.le _)
      _ = P * (L : ℝ) ^ (K - j) := mul_comm _ _
  have hρT1' : 8 * (8 * B / r ^ 2) * P * ρT' ≤ 1 := by
    rw [← hK₂]
    exact hρT'1
  have hlogT : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) *
      (2 * P * L * ρT' + min r₀ (x₀ / 2))) - 1 < ρc := by
    have hR0 : (0 : ℝ) ≤ 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) := by positivity
    have hle : 2 * P * L * ρT' + min r₀ (x₀ / 2) ≤ x₀ := by
      have := min_le_right r₀ (x₀ / 2)
      linarith
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hR0)
    linarith
  have hS' := (H N hN hN4).mono_r₀ (lt_min hr₀ (half_pos hx₀)) (min_le_left _ _)
  exact hS'.isLayeredLinkAveraging_structureNewCoordC_at_of_localGauge hC₁' hL
    isContourChoice_contourFamily le_rfl hΩ hϱ U g V Y α hα hΛ hlog' hC₃ hρT'0 hρT1' hρT'2 hρT'3
    hρT'4 hconj hlogT hV h0 hY hp

variable (A) in
/-- **The kernel input of CMP 102b (73) with one gauge per cone of a retained row** (extract C
l.169–201, with (72) at l.195 supplied; AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD
CONE OF THE ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this
kind on each cube; the supply of the gauge from (3.35) is owed). WEAKER THAN THE PRINT: as
`exists_isLayeredLinkAveraging_structureNewCoordC_of_localGauge` (per row a gauge `g j c`, a field
`V j c = U^{g j c}` on the cone, link-small with plaquettes within `α_m` and loops within `ρ′` on
the cone, `∑ α_m ≤ A₀` a premise, constants of `d`, `L`, `A`, `A₀`) and
`norm_fderiv_sub_structureNewCoordC_apply_le_at` ((72) in kernel form in layered units at these
backgrounds, not (68)–(71), (73); `‖z‖` the norm of CMP 102b (43)). It is that REDUCTION with its
premise (72) discharged by the instance, a THEOREM: every premise is a hypothesis on the background
`U`, the gauges and the level data. BINDERS: `r₀` first; then for every `A₀ ≥ 0`: `ρ`, `C`, `ϱ₀`;
then the separation, `N`, `K`, `Ω`, `U`, the gauges `g`, the fields `V`, the loop ball, `Y`, `α`,
the field `z` of the ball, `w` and the row. At every `z` of the layered ball of radius `ρ`, for
every field `w` and row `(j, c)`:
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, `q(l) = (2 d L^{(K-j) d})⁻¹` on the
cone of `c`, `0` off it, for the rows `Φ` of the composite at `U`. DOES NOT SHOW: (73) at a
background (`H(U₀)` is not stated); that `C₁′ > 0` is needed; a non-zero remainder; the gauges from
(3.35).

LABEL RV134-d (verbatim): "AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE
ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this kind on
each cube; the supply of the gauge from (3.35) is owed. THEOREMS, certified on their statements and
binders (the proofs were not read). The printed statement is CMP 98 Proposition 5 (PDF p. 42), the
bound (157) of `δ/δA_b C_k(U₀, A, c)` by `C₃ |A|`, in the form of (149) (PDF p. 40) and of CMP 102b
(72) (PDF p. 289). Its hypothesis on the background is the plaquette bound (52) (one step: (109));
no gauge and no link-smallness enter it. NOT THAT STATEMENT, said first: (i) the background
hypothesis is, for every retained row, a unitary gauge `g` with `U^g = V` on the fine links of the
cone and, at `V`, level backgrounds `exp (i Y_m)` with `Y_m` Hermitian and `‖Y_m‖ ≤ r₀` at every
level of the cone, the loops within `ρ′` (which gives `h0`) and the plaquettes within `α_m` with
`∑ α_m ≤ A₀`; that the print's backgrounds meet it is owed: the gauge on the cone, the level
backgrounds, the loops and the plaquettes of the gauge-transformed field; (ii) the field `z` is
measured in the layered curl norm of the whole torus (links and curls), on the ball and on the right
side, where (157) has `|A|` and (72) has `2 ε₃` of (51); (iii) the constants depend on `d`, `L`, the
algebra and `A₀` (the print: `d` and `L`); (iv) the bound (156) of the whole derivative and the
bound (147) of the linear part are not stated; (v) (72) in kernel form only, not (68)–(71), (73);
(vi) the new average is the carrier's reading: the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point. `hconj` is a hypothesis of
the row statement and of the class form; the instance and the consumer discharge it by
`exists_localLog_conj`. BINDERS of the instance and of the consumer: `r₀` after the dimension type,
the algebra and `L` only; then, for every `A₀`, `ρ`, `C` and `ϱ₀`; all before the separation, the
volume, the depth, the domains, the background, the gauges, the fields `V`, the loop ball, `Y` and
`α`. The transport is made on the links of the cone: conjugation by a gauge that is not constant is
not an isometry of the layered norm (the curl part). NOT WITNESSED by a compiled statement at a
background that is not itself link-small; by hand every pure gauge meets the premises with `V = 1`,
`Y = 0`, `α = 0`." -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_localGauge
    [FiniteDimensional ℂ A]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∀ A₀ : ℝ, 0 ≤ A₀ → ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (g : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (ι → ZMod (towerSize L N K)) →
          unitary A)
        (V : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (g j c) U l =
          V j c l) →
      ∀ (ρ' : ℝ), 0 < ρ' →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ' →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (i : ℕ), (j : ℕ) ≤ i → i < K →
        ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c'.site = c.1.site ∨
            towerIndex L N i j c'.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c.1.site ∨
            towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (V j c) (i + 1))
          (torusBlockCenter L (towerSize L N i) c'.site)
          (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ') →
      ∀ (Y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → (m : ℕ) →
          LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, 0 < m → m ≤ K → 0 ≤ α m) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j l.site = c.1.site ∨
            towerIndex L N m j l.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex L N m j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
        Unitary.toUnits (levelFieldN A L N K (V j c) m l) = expField (Y j c m) l ∧
          star (Y j c m l) = Y j c m l ∧ ‖Y j c m l‖ ≤ r₀) →
      (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) (m : ℕ), (j : ℕ) < m → m ≤ K →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.1.site ∨
          towerIndex L N m j x = c.1.site + Pi.single c.1.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y j c m)) p : Aˣ) : A) - 1‖ ≤
          α m) →
      ∑ l ∈ range K, α (l + 1) ≤ A₀ →
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
            (ScaledSup.ofFun _ fun l ↦
              (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
          2 * Fintype.card ι * L * C * ‖z‖ *
            ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                (towerIndex L N K j l.site = c.1.site ∨
                  towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                  towerIndex L N K j (l.site + Pi.single l.dir 1) =
                    c.1.site + Pi.single c.1.dir 1)) then
              (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
              ‖w l‖ := by
  obtain ⟨r₀, hr₀, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_localGauge (ι := ι) A hL
  refine ⟨r₀, hr₀, fun A₀ hA₀ ↦ ?_⟩
  obtain ⟨ρ, hρ, C, hC, ϱ₁, H'⟩ := H A₀ hA₀
  refine ⟨ρ, hρ, C, hC, max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 U g V hV ρ' hρ' harg hloops Y α hα hY hp hsum z hz w j
      c ↦ ?_⟩
  exact norm_fderiv_sub_structureNewCoordC_apply_le_at
    (H' ϱ (le_of_max_le_left hϱ) N K Mc Ω hΩ hN hN4 U g V hV ρ' hρ' harg hloops Y α hα hY hp
      hsum).1
    isContourChoice_contourFamily hΩ (le_of_max_le_right hϱ) hC hz w j c

end LatticeGauge
