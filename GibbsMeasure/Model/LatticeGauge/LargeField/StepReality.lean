/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzExponent
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean

/-!
# The real structure of the complex branch: `Θ`-equivariance of the contour means and loops

YM3_main.tex (upstream `5d883a6`), L59285–59286: "The real logarithm series and the real pivot
value give reality" — the reality of the normalizer forms `𝖠_Y(P₀)` ((II-45-65)). The carrier's
real structure is the involution `Θ` of `Reality.lean`: `u ↦ (u⋆)⁻¹` on the units
(`unitsConjHom`, a group homomorphism) and the adjoint on the Lie-algebra forms. On the algebra
`Θ a = (Ring.inverse a)⋆`; on the units it is `unitsConjHom` (`coe_unitsConjHom`), an involution
(`unitsConjHom_unitsConjHom`, `star_ringInverse_star_ringInverse`), multiplicative
(`star_ringInverse_mul`) and compatible with inverses (`star_ringInverse_ringInverse`).

* `NormedSpace.IsExpBarycenter.isUnit`: a barycenter of a family of units is a unit;
  `NormedSpace.isUnit_lieExpMean_top`: the mean at `⊤` of a family of units is a unit;
* `NormedSpace.lieExpMean_top_star_ringInverse`: **the mean at `⊤` is `Θ`-equivariant** on the
  families of units (`IsExpBarycenter.star_ringInverse` and the uniqueness of the barycenter,
  transported by the involution; off the domain both sides are `1`);
* `complexContourMean_unitsConjHom`, `complexBlockLoop_unitsConjHom`: the averaged contour
  variables (I-3-48) and the loops `W_x` (I-3-41) of the complex branch are `Θ`-equivariant:
  `W_x(ΘU) = Θ (W_x(U))`; `isUnit_complexBlockLoop`: the loops are units;
* `unitsConjHom_expUnit`: `Θ (exp a) = exp (-a⋆)`; `seriesLog_coe_unitsConjHom`: the series
  logarithm of `Θ u` is `-(log u)⋆` where `‖u - 1‖ < 1` and `‖log u‖ < log 2` (`seriesLog_star`,
  `seriesLog_units_inv`);
* `complexBlockAverage_unitsConjHom`: **the complex branch of the block average (I-3-53) is
  `Θ`-equivariant**, `𝓜(ΘU)(c) = Θ (𝓜(U)(c))`, at every field whose loops `W_x` of the block of
  `c` satisfy `‖W_x - 1‖ < 1` and `‖log W_x‖ < log 2`; witness: the flat field
  (`complexBlockLoop_logDisc_one`); the forms near the flat field are `StepRealityChart`'s.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- **On the units `Θ` is `unitsConjHom`**: `((u⋆)⁻¹ : A) = (Ring.inverse u)⋆`. -/
theorem coe_unitsConjHom (u : Aˣ) :
    ((unitsConjHom u : Aˣ) : A) = star (Ring.inverse (u : A)) := by
  rw [unitsConjHom_apply, Ring.inverse_unit, ← Units.coe_star, star_inv]

/-- **`Θ` is an involution of the units.** -/
theorem unitsConjHom_unitsConjHom (u : Aˣ) : unitsConjHom (unitsConjHom u) = u := by
  rw [unitsConjHom_apply, unitsConjHom_apply, star_inv, star_star, inv_inv]

/-- **`Θ` is an involution on the units of the algebra.** -/
theorem star_ringInverse_star_ringInverse {a : A} (ha : IsUnit a) :
    star (Ring.inverse (star (Ring.inverse a))) = a := by
  obtain ⟨u, rfl⟩ := ha
  rw [← coe_unitsConjHom, ← coe_unitsConjHom, unitsConjHom_unitsConjHom]

/-- `Θ` maps units to units. -/
theorem isUnit_star_ringInverse {a : A} (ha : IsUnit a) : IsUnit (star (Ring.inverse a)) := by
  obtain ⟨u, rfl⟩ := ha
  rw [← coe_unitsConjHom]
  exact Units.isUnit _

/-- **`Θ` is multiplicative on the units.** -/
theorem star_ringInverse_mul {a b : A} (ha : IsUnit a) (hb : IsUnit b) :
    star (Ring.inverse (a * b)) = star (Ring.inverse a) * star (Ring.inverse b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  rw [← Units.val_mul, ← coe_unitsConjHom, ← coe_unitsConjHom, ← coe_unitsConjHom, map_mul,
    Units.val_mul]

/-- **`Θ` commutes with the inverse on the units.** -/
theorem star_ringInverse_ringInverse {a : A} (ha : IsUnit a) :
    star (Ring.inverse (Ring.inverse a)) = Ring.inverse (star (Ring.inverse a)) := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit, ← coe_unitsConjHom, ← Ring.inverse_unit u, ← coe_unitsConjHom,
    Ring.inverse_unit, ← map_inv]

/-- **A barycenter of a family of units is a unit**: `V = (exp X_j)⁻¹ U_j`. -/
theorem _root_.NormedSpace.IsExpBarycenter.isUnit {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ}
    {U : ι → A} {V : A} (h : IsExpBarycenter r U V) (hU : ∀ j, IsUnit (U j)) : IsUnit V := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨X, -, hUV, -⟩ := h
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨u, hu⟩ := isUnit_exp (X j)
  have hV : V = ↑u⁻¹ * U j := by
    rw [hUV j, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hV]
  exact (Units.isUnit _).mul (hU j)

/-- **The mean at `⊤` of a family of units is a unit** (a barycenter on the domain, `1` off it). -/
theorem _root_.NormedSpace.isUnit_lieExpMean_top {ι : Type*} [Fintype ι] [Nonempty ι] {U : ι → A}
    (hU : ∀ j, IsUnit (U j)) : IsUnit (lieExpMean (⊤ : Submodule ℂ A) U) := by
  by_cases hdom : U ∈ lieExpMeanDomain (⊤ : Submodule ℂ A)
  · obtain ⟨r, h, -⟩ := isLieExpBarycenter_lieExpMean hdom
    exact (isLieExpBarycenter_top.1 h).isUnit hU
  · simp only [lieExpMean, hdom, ↓reduceDIte, isUnit_one]

/-- **The mean at `⊤` is `Θ`-equivariant on the families of units**: `av(ΘU) = Θ (av U)`. On the
domain, `Θ (av U)` is a barycenter of `ΘU` (`IsExpBarycenter.star_ringInverse`) and the only one
within its radius (any other is carried back by the involution to a barycenter of `U`); the
domains correspond under `Θ`; off them both sides are `1`. -/
theorem _root_.NormedSpace.lieExpMean_top_star_ringInverse {ι : Type*} [Fintype ι] [Nonempty ι]
    {U : ι → A} (hU : ∀ j, IsUnit (U j)) :
    lieExpMean (⊤ : Submodule ℂ A) (fun j ↦ star (Ring.inverse (U j))) =
      star (Ring.inverse (lieExpMean (⊤ : Submodule ℂ A) U)) := by
  have hΘU : ∀ j, IsUnit (star (Ring.inverse (U j))) := fun j ↦ isUnit_star_ringInverse (hU j)
  have hΘΘ : (fun j ↦ star (Ring.inverse (star (Ring.inverse (U j))))) = U :=
    funext fun j ↦ star_ringInverse_star_ringInverse (hU j)
  by_cases hdom : U ∈ lieExpMeanDomain (⊤ : Submodule ℂ A)
  · obtain ⟨r, h, hu⟩ := isLieExpBarycenter_lieExpMean hdom
    have h₀ := isLieExpBarycenter_top.1 h
    have hV : IsUnit (lieExpMean (⊤ : Submodule ℂ A) U) := h₀.isUnit hU
    refine lieExpMean_eq_of_unique (isLieExpBarycenter_top.2 (h₀.star_ringInverse hV))
      fun W hW ↦ ?_
    have hW₀ := isLieExpBarycenter_top.1 hW
    have hWu : IsUnit W := hW₀.isUnit hΘU
    have h2 := hW₀.star_ringInverse hWu
    rw [hΘΘ] at h2
    have h3 := hu _ (isLieExpBarycenter_top.2 h2)
    rw [← h3, star_ringInverse_star_ringInverse hWu]
  · have hdom' : (fun j ↦ star (Ring.inverse (U j))) ∉ lieExpMeanDomain (⊤ : Submodule ℂ A) := by
      rintro ⟨r, V, h, hu⟩
      have h₀ := isLieExpBarycenter_top.1 h
      have hV : IsUnit V := h₀.isUnit hΘU
      have h1 := h₀.star_ringInverse hV
      rw [hΘΘ] at h1
      refine hdom ⟨r, _, isLieExpBarycenter_top.2 h1, fun W hW ↦ ?_⟩
      have hW₀ := isLieExpBarycenter_top.1 hW
      have hWu : IsUnit W := hW₀.isUnit hU
      have h2 := hu _ (isLieExpBarycenter_top.2 (hW₀.star_ringInverse hWu))
      rw [← h2, star_ringInverse_star_ringInverse hWu]
    simp only [lieExpMean, hdom, hdom', ↓reduceDIte, Ring.inverse_one, star_one]

section Contour

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **The transports of `ΘU` are the `Θ`-images of the transports of `U`.** -/
theorem coe_pathHolonomy_unitsConjHom [AddGroup X] (e : ι → X) (U : LatticeLink X ι → Aˣ)
    (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (fun l ↦ unitsConjHom (U l)) x w : Aˣ) : A) =
      star (Ring.inverse ((pathHolonomy e U x w : Aˣ) : A)) := by
  have h := map_pathHolonomy (e := e) U unitsConjHom x w
  rw [Function.comp_def] at h
  rw [← h, coe_unitsConjHom]

/-- **The averaged contour variables of the complex branch are `Θ`-equivariant** (I-3-48 at `ΘU`):
`(ΘU)(y, x) = Θ (U(y, x))`. -/
theorem complexContourMean_unitsConjHom [AddGroup X] (e : ι → X) (U : LatticeLink X ι → Aˣ)
    (y : X) (m : ι → ℤ) :
    complexContourMean e (fun l ↦ unitsConjHom (U l)) y m =
      star (Ring.inverse (complexContourMean e U y m)) := by
  have : Nonempty (contourFamily m) := ⟨⟨_, axialWord_mem_contourFamily m⟩⟩
  unfold complexContourMean
  simp_rw [coe_pathHolonomy_unitsConjHom]
  exact lieExpMean_top_star_ringInverse fun Γ ↦ Units.isUnit _

/-- **The averaged contour variable of a complex field is a unit, unconditionally**: the mean at
`⊤` of a family of units is a barycenter (a unit) on its domain and `1` off it
(`isUnit_lieExpMean_top`). It replaces `MeanDomain`'s former instance at the printed diameter
(retired, W118 r132). -/
theorem isUnit_complexContourMean_of_units [AddGroup X] (e : ι → X) (U : LatticeLink X ι → Aˣ)
    (y : X) (m : ι → ℤ) : IsUnit (complexContourMean e U y m) := by
  have : Nonempty (contourFamily m) := ⟨⟨_, axialWord_mem_contourFamily m⟩⟩
  exact isUnit_lieExpMean_top fun Γ ↦ Units.isUnit _

/-- **The loops `W_x` of the complex branch are `Θ`-equivariant** (I-3-41, (I-3-53) at `ΘU`):
`W_x(ΘU) = Θ (W_x(U))`, `Θ` being multiplicative on the units and compatible with the inverse. -/
theorem complexBlockLoop_unitsConjHom [AddCommGroup X] (e : ι → X) (L : ℕ)
    (U : LatticeLink X ι → Aˣ) (y : X) (μ : ι) (m : ι → ℤ) :
    complexBlockLoop e L (fun l ↦ unitsConjHom (U l)) y μ m =
      star (Ring.inverse (complexBlockLoop e L U y μ m)) := by
  have hM₁ := isUnit_complexContourMean_of_units e U y m
  have hM₂ := isUnit_complexContourMean_of_units e U (y + L • e μ) m
  have hP : IsUnit ((pathHolonomy e U (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true)) : Aˣ) :
    A) := Units.isUnit _
  have hQ : IsUnit (((pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) :=
    Units.isUnit _
  have hC : IsUnit (Ring.inverse (complexContourMean e U (y + L • e μ) m)) := by
    obtain ⟨v, hv⟩ := hM₂
    rw [← hv, Ring.inverse_unit]
    exact Units.isUnit _
  have hinv : ((pathHolonomy e (fun l ↦ unitsConjHom (U l)) y (List.replicate L (μ, true)))⁻¹ :
      Aˣ) = unitsConjHom (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ := by
    have h := map_pathHolonomy (e := e) U unitsConjHom y (List.replicate L (μ, true))
    rw [Function.comp_def] at h
    rw [← h, map_inv]
  unfold complexBlockLoop
  rw [star_ringInverse_mul ((hM₁.mul hP).mul hC) hQ, star_ringInverse_mul (hM₁.mul hP) hC,
    star_ringInverse_mul hM₁ hP, complexContourMean_unitsConjHom, complexContourMean_unitsConjHom,
    coe_pathHolonomy_unitsConjHom, hinv, coe_unitsConjHom, ← star_ringInverse_ringInverse hM₂]

omit [Fintype ι] [DecidableEq ι] in
/-- The transports of `ΘU` are the `Θ`-images of the transports of `U` (units). -/
theorem pathHolonomy_unitsConjHom [AddGroup X] (e : ι → X) (U : LatticeLink X ι → Aˣ) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ unitsConjHom (U l)) x w = unitsConjHom (pathHolonomy e U x w) := by
  have h := map_pathHolonomy (e := e) U unitsConjHom x w
  rw [Function.comp_def] at h
  exact h.symm

/-- **The loop `W_x` of a complex field is a unit** (a product of units and true inverses). -/
theorem isUnit_complexBlockLoop [AddCommGroup X] (e : ι → X) (L : ℕ) (U : LatticeLink X ι → Aˣ)
    (y : X) (μ : ι) (m : ι → ℤ) : IsUnit (complexBlockLoop e L U y μ m) :=
  (((isUnit_complexContourMean_of_units e U y m).mul (Units.isUnit _)).mul
    (isUnit_complexContourMean_of_units e U _ m).ringInverse).mul (Units.isUnit _)

end Contour

/-- **`Θ (exp a) = exp (-a⋆)`.** -/
theorem unitsConjHom_expUnit (a : A) : unitsConjHom (expUnit a) = expUnit (-star a) := by
  ext1
  rw [unitsConjHom_apply, Units.coe_star_inv, coe_expUnit_inv, NormedSpace.star_exp, star_neg,
    coe_expUnit]

/-- **The series logarithm of `Θ u` is `-(log u)⋆`** on the disc of the logarithm:
`log ((u⋆)⁻¹) = (log u⁻¹)⋆ = -(log u)⋆` (`seriesLog_star`, `seriesLog_units_inv`). -/
theorem seriesLog_coe_unitsConjHom [Nontrivial A] {u : Aˣ} (h1 : ‖(u : A) - 1‖ < 1)
    (h2 : ‖seriesLog ℂ (u : A)‖ < Real.log 2) :
    seriesLog ℂ ((unitsConjHom u : Aˣ) : A) = -star (seriesLog ℂ (u : A)) := by
  rw [unitsConjHom_apply, Units.coe_star_inv, seriesLog_star, seriesLog_units_inv h1 h2,
    star_neg]

section Average

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **The complex branch of the block average is `Θ`-equivariant** (I-3-53 at `ΘU`):
`𝓜(ΘU)(c) = Θ (𝓜(U)(c))` whenever every loop `W_x` of the block of `c` satisfies
`‖W_x - 1‖ < 1` and `‖log W_x‖ < log 2`: the loops of `ΘU` are `Θ W_x`
(`complexBlockLoop_unitsConjHom`), their logarithms `-(log W_x)⋆` (`seriesLog_coe_unitsConjHom`;
the second bound makes `log (W_x⁻¹) = -log W_x`), the real coefficient `L^{-d}` commutes with the
adjoint, and `exp (-X⋆) = Θ (exp X)`. Witness of the hypothesis: `complexBlockLoop_logDisc_one`. -/
theorem complexBlockAverage_unitsConjHom [Nontrivial A]
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hW : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir
          m)‖ < Real.log 2) :
    complexBlockAverage L N (fun l ↦ unitsConjHom (U l)) c =
      unitsConjHom (complexBlockAverage L N U c) := by
  have hlog : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (fun l ↦ unitsConjHom (U l))
        (torusBlockCenter L N c.site) c.dir m) =
      -star (seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site)
        c.dir m)) := by
    intro m hm
    obtain ⟨u, hu⟩ := isUnit_complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site)
      c.dir m
    rw [complexBlockLoop_unitsConjHom, ← hu, ← coe_unitsConjHom]
    exact seriesLog_coe_unitsConjHom (by rw [hu]; exact (hW m hm).1)
      (by rw [hu]; exact (hW m hm).2)
  unfold complexBlockAverage
  rw [Finset.sum_congr rfl hlog, Finset.sum_neg_distrib, ← star_sum, smul_neg,
    pathHolonomy_unitsConjHom, map_mul, unitsConjHom_expUnit]
  congr 3
  rw [← Complex.coe_smul, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- **Witness of the hypothesis of `complexBlockAverage_unitsConjHom`: the flat field**, whose
loops are `1` (`‖1 - 1‖ = 0 < 1`, `log 1 = 0`). -/
theorem complexBlockLoop_logDisc_one (c : LatticeLink (ι → ZMod N) ι) :
    ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
          (torusBlockCenter L N c.site) c.dir m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L
          (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (torusBlockCenter L N c.site) c.dir m)‖ <
          Real.log 2 := fun m _ ↦ by
  rw [complexBlockLoop_one, sub_self, norm_zero, seriesLog_one, norm_zero]
  exact ⟨one_pos, Real.log_pos one_lt_two⟩

end Average

end LatticeGauge
