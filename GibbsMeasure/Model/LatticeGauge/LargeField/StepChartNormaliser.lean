/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepChart

/-!
# The normaliser of (0.4) turns the linear part of (0.4) into the line sums

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (122), (124)–(125), at the flat background
(`U₀ = 1`), the §F use of CMP 102b; the regular-background form is owed. The new average of one step
is the raw average conjugated by the exponentials of the contour averages
`ν(y) = relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (exp (i z)) y` of the logarithms
of the contour variables, at the block centres of `c₋` and `c₊` (CMP 98 (62)/(105) with the mean
over the contour family of CMP 109 p. 252 in place of the single contour `Γ_{y,x}`: the carrier's
reading). The raw average (0.4) has linear part `linearAverageC` (line sums plus the coarse
difference of the mean contour potential); the normalised one has the line sums (CMP 98 (125)). This
file proves that the same normaliser does the same for EVERY germ with the linear part
`linearAverageC` in a direction, by comparison with (0.4) — no derivative of the normaliser is
computed.

* `analyticAt_relativeLogAverageUnits_one_expField` — `z ↦ ν(z)(y)` is analytic at `0`, `ν(0) = 0`.
* `fderiv_stepChart_stepNewAverageUnits_one` — the chart of the new average of one step of (0.4)
  has the line sums as linear part on EVERY torus (no threshold; the (s2) part of
  `isStepChart_stepNewAverageUnits`).
* `eventually_stepChart_stepNewAverageUnits_one_eq` — near `0` that chart is
  `-i log (exp (-ν(c₋)) exp (i coarseLogC z c) exp (ν(c₊)))`.
* `fderiv_coarseLogC_zero` — the derivative of `coarseLogC` at `0` is `linearAverageC` in every
  complex direction.
* `fderiv_normalised_apply_eq_lineSum` — **the normalising theorem**: for every `g` differentiable
  at `0` with `g 0 = 0` and `g′(0) w = linearAverageC w`, the derivative at `0` of
  `z ↦ -i log (exp (-ν(z)(c₋)) exp (i g z c) exp (ν(z)(c₊)))` in the direction `w` is the line sums
  `L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The contour average of the logarithms is analytic at the flat field** (CMP 98 (105) at
`V₀ = 1`, with the mean over the contour family of CMP 109 p. 252 in place of the single contour
`Γ_{y,x}`): `z ↦ ν(z)(y)`, the contour average of `log` of the contour variables of `exp (i z)` from
`y`, is analytic at `0` and vanishes there. -/
theorem analyticAt_relativeLogAverageUnits_one_expField (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {M : ℕ} [NeZero M] (y : ι → ZMod (L * M)) :
    AnalyticAt ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦
      relativeLogAverageUnits (Pi.single · 1) F L 1 (expField z) y) 0 ∧
    relativeLogAverageUnits (Pi.single · 1) F L 1
      (expField (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) y = 0 := by
  have hG : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      AnalyticAt ℂ (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (expField z l : A)) 0 := by
    intro l
    simp only [coe_expField]
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ A)
        l).analyticAt 0).fun_const_smul rfl
  have hrel : ∀ z : LatticeLink (ι → ZMod (L * M)) ι → A,
      relativeLogAverageUnits (Pi.single · 1) F L 1 (expField z) y =
        contourAverage F L fun _ Γ ↦
          localLog ℂ A ((pathHolonomy (Pi.single · 1) (expField z) y Γ : Aˣ) : A) := by
    intro z
    simp only [relativeLogAverageUnits, pathHolonomy_one, inv_one, mul_one]
  refine ⟨?_, by rw [expField_zero, relativeLogAverageUnits_self]⟩
  simp only [hrel]
  refine analyticAt_contourAverage fun n _ Γ _ ↦ ?_
  have h1 : ((pathHolonomy (Pi.single · 1)
      (expField (0 : LatticeLink (ι → ZMod (L * M)) ι → A)) y Γ : Aˣ) : A) = 1 := by
    simp [expField_zero]
  exact (localLog_spec ℂ A).1.comp_of_eq
    (analyticAt_coe_pathHolonomy_units (Pi.single · 1) hG y Γ) h1

/-- **The linear part of the new average of one step of (0.4) is the line sums on every torus**
(CMP 98 (122), (124)–(125) at `V₀ = 1`; `fderiv_towerNewCoordC_one` and
`towerBlockSumAverage_one_realPart_add_imaginaryPart` at depth `1`): no threshold on the torus. -/
theorem fderiv_stepChart_stepNewAverageUnits_one {M : ℕ} [NeZero M]
    (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (fun (w : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField w) c' : A))) 0 z c =
      ((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, z ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  rw [stepChart_stepNewAverageUnits_eq_towerNewCoordC (A := A) contourFamily M]
  refine (congrFun (fderiv_towerNewCoordC_one (A := A) contourFamily M 1 (Nat.zero_le 1) z)
    c).trans ?_
  refine (towerBlockSumAverage_one_realPart_add_imaginaryPart (Nat.zero_le 1) z c).trans ?_
  congr 1
  · push_cast
    simp
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : towerIndex L M 1 0 x = torusBlockIndex L M x :=
      towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := M) 0 x
    have hiff : Multiscale.blockCorner L (1 - 0) x = towerCorner L M 1 0 c.site ↔
        torusBlockIndex L M x = c.site := by
      rw [blockCorner_eq_towerCorner_towerIndex (Nat.zero_le 1) x]
      exact ((towerCorner_injective (ι := ι) (L := L) (N := M) (K := 1)
        (Nat.zero_le 1)).eq_iff).trans (Iff.of_eq (congrArg (· = c.site) hx))
    by_cases h : torusBlockIndex L M x = c.site
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
      exact Finset.sum_congr (by simp) fun t _ ↦ rfl
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- **Near the flat field the chart of one step of (0.4) is the normalised `coarseLogC`** (CMP 98
(63), (89) at `V₀ = 1`): `-i log` of the new average at `exp (i z)` is
`-i log (exp (-ν(c₋)) exp (i coarseLogC z c) exp (ν(c₊)))` (`eventually_exp_coarseLogC`). -/
theorem eventually_stepChart_stepNewAverageUnits_one_eq {M : ℕ} [NeZero M] :
    (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) ↦
      -(I • localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField z) c : A))) =ᶠ[nhds 0]
    fun z c ↦ -(I • localLog ℂ A
      (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField z)
          (torusBlockCenter L M c.site)) *
        NormedSpace.exp (I • coarseLogC L M z c) *
        NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1 (expField z)
          (torusBlockCenter L M (c.target (Pi.single · 1)))))) := by
  filter_upwards [eventually_exp_coarseLogC (A := A) (ι := ι) (L := L) (N := M)] with z hz
  funext c
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit, coe_unitBlockAverage_expField,
    ← hz c]

/-- **The linear part of `coarseLogC` in every complex direction** (CMP 109 (0.4), (0.12)): the
derivative at `0` is `linearAverageC` (analyticity at `0` and the real line,
`hasDerivAt_coarseLogC_smul_zero`). -/
theorem fderiv_coarseLogC_zero {M : ℕ} [NeZero M] (w : LatticeLink (ι → ZMod (L * M)) ι → A) :
    fderiv ℂ (coarseLogC (A := A) L M) 0 w = linearAverageC L M w :=
  fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := M)).differentiableAt
    (by simpa using hasDerivAt_coarseLogC_smul_zero (A := A) (L := L) (N := M) w)

/-- **The normalising theorem** (CMP 98 (63), (89), (122), (125) at `V₀ = 1`; review RV90 F6 (i)):
for every `g` on the fine fields of a torus `M`, differentiable at `0` with `g 0 = 0` and with the
linear part `linearAverageC` of (0.4) in the direction `w`, the normalised chart
`z ↦ -i log (exp (-ν(z)(c₋)) exp (i g z c) exp (ν(z)(c₊)))`, `ν` the contour average of the
logarithms of the contour variables at the block centres, has in the direction `w` the line sums
`L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} w(x + t e_μ, μ)` as derivative at `0`. Proof: the chart is
`Ψ (z, g z)` with `Ψ` differentiable at `(0, 0)`; by the chain rule its derivative in the direction
`w` depends on `g` only through `g′(0) w`; for `g = coarseLogC` it is the chart of (0.4)
near `0` (`eventually_stepChart_stepNewAverageUnits_one_eq`), whose linear part is the line sums
(`fderiv_stepChart_stepNewAverageUnits_one`). -/
theorem fderiv_normalised_apply_eq_lineSum {M : ℕ} [NeZero M]
    {g : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A}
    (hg : DifferentiableAt ℂ g 0) (hg0 : g 0 = 0) {w : LatticeLink (ι → ZMod (L * M)) ι → A}
    (hw : fderiv ℂ g 0 w = linearAverageC L M w) (c : LatticeLink (ι → ZMod M) ι) :
    fderiv ℂ (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A
          (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M c'.site)) *
            NormedSpace.exp (I • g z c') *
            NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
              (expField z) (torusBlockCenter L M (c'.target (Pi.single · 1))))))) 0 w c =
      ((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  set Ψ : (LatticeLink (ι → ZMod (L * M)) ι → A) × (LatticeLink (ι → ZMod M) ι → A) →
      LatticeLink (ι → ZMod M) ι → A := fun p c' ↦ -(I • localLog ℂ A
        (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
            (expField p.1) (torusBlockCenter L M c'.site)) *
          NormedSpace.exp (I • p.2 c') *
          NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
            (expField p.1) (torusBlockCenter L M (c'.target (Pi.single · 1)))))) with hΨ
  have hΨa : AnalyticAt ℂ Ψ 0 := by
    refine analyticAt_pi_iff.2 fun c' ↦ ?_
    have ha : AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod M) ι → A) ↦ relativeLogAverageUnits (Pi.single · 1) contourFamily
          L 1 (expField p.1) (torusBlockCenter L M c'.site)) 0 :=
      (analyticAt_relativeLogAverageUnits_one_expField (A := A) (ι := ι) (L := L) (M := M)
        contourFamily (torusBlockCenter L M c'.site)).1.comp_of_eq analyticAt_fst rfl
    have hb : AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod M) ι → A) ↦ relativeLogAverageUnits (Pi.single · 1) contourFamily
          L 1 (expField p.1) (torusBlockCenter L M (c'.target (Pi.single · 1)))) 0 :=
      (analyticAt_relativeLogAverageUnits_one_expField (A := A) (ι := ι) (L := L) (M := M)
        contourFamily (torusBlockCenter L M (c'.target (Pi.single · 1)))).1.comp_of_eq
        analyticAt_fst rfl
    have hm : AnalyticAt ℂ (fun p : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
        (LatticeLink (ι → ZMod M) ι → A) ↦ p.2 c') 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod M) ι ↦ A)
        c').analyticAt _).comp_of_eq analyticAt_snd rfl
    exact (analyticAt_localLog_exp_neg_mul_exp_mul_exp ha hm hb
      (analyticAt_relativeLogAverageUnits_one_expField (A := A) (ι := ι) (L := L) (M := M)
        contourFamily (torusBlockCenter L M c'.site)).2 rfl
      (analyticAt_relativeLogAverageUnits_one_expField (A := A) (ι := ι) (L := L) (M := M)
        contourFamily (torusBlockCenter L M (c'.target (Pi.single · 1)))).2).1
  have hchain : ∀ g' : (LatticeLink (ι → ZMod (L * M)) ι → A) → LatticeLink (ι → ZMod M) ι → A,
      DifferentiableAt ℂ g' 0 → g' 0 = 0 →
        fderiv ℂ (fun z ↦ Ψ (z, g' z)) 0 w = fderiv ℂ Ψ 0 (w, fderiv ℂ g' 0 w) := by
    intro g' hg' hg'0
    have hpair : HasFDerivAt (fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (z, g' z))
        ((ContinuousLinearMap.id ℂ _).prod (fderiv ℂ g' 0)) 0 :=
      (hasFDerivAt_id 0).prodMk hg'.hasFDerivAt
    have hΨ' : HasFDerivAt Ψ (fderiv ℂ Ψ 0)
        ((fun z : LatticeLink (ι → ZMod (L * M)) ι → A ↦ (z, g' z)) 0) := by
      simp only [hg'0]
      exact hΨa.differentiableAt.hasFDerivAt
    have h := hΨ'.comp 0 hpair
    rw [show (fun z ↦ Ψ (z, g' z)) = Ψ ∘ fun z ↦ (z, g' z) from rfl, h.fderiv]
    rfl
  have h1 := hchain g hg hg0
  have h2 := hchain (coarseLogC L M)
    (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := M)).differentiableAt
    coarseLogC_zero
  rw [hw] at h1
  rw [fderiv_coarseLogC_zero] at h2
  change fderiv ℂ (fun z ↦ Ψ (z, g z)) 0 w c = _
  rw [h1, ← h2]
  have hev : (fun z ↦ Ψ (z, coarseLogC L M z)) =ᶠ[nhds 0]
      (fun (z : LatticeLink (ι → ZMod (L * M)) ι → A) (c' : LatticeLink (ι → ZMod M) ι) ↦
        -(I • localLog ℂ A (stepNewAverageUnits contourFamily L M 1 (expField z) c' : A))) :=
    (eventually_stepChart_stepNewAverageUnits_one_eq (A := A) (L := L) (M := M)).mono
      fun z hz ↦ hz.symm
  rw [hev.fderiv_eq]
  exact fderiv_stepChart_stepNewAverageUnits_one w c

end LatticeGauge
