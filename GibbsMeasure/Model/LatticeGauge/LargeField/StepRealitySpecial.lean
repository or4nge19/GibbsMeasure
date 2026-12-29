/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepReality
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SeriesLogDetOne
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityPivot
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageStep

/-!
# The real structure of the complex block average of special `2 × 2` fields

YM3_main.tex (upstream `5d883a6`), the complex branch (I-3-53) of the block average on its domain
`𝒪′_c` (L1101–1125) for `Gᶜ = SL(2, ℂ)`-valued fields (L1226–1230), under the involution
`Θ u = (u⋆)⁻¹` (`unitsConjHom`). `StepReality`'s `complexBlockAverage_unitsConjHom` needs, besides
`‖W_x - 1‖ < 1`, the bound `‖log W_x‖ < log 2` on every loop (it makes `log W_x⁻¹ = -log W_x`).
For special `2 × 2` matrices that identity holds with no condition
(`Matrix.seriesLog_inv_of_det_eq_one`), so on `SL(2, ℂ)`-valued fields the source domain `𝒪′_c`
alone suffices:

* `seriesLog_coe_unitsConjHom_of_det_eq_one`: `log (Θ u) = -(log u)⋆` for `det u = 1`;
* `complexBlockAverage_unitsConjHom_of_seriesLog`: `𝓜(Θ U)(c) = Θ 𝓜(U)(c)` whenever every loop
  satisfies `log (Θ W_x) = -(log W_x)⋆` (the step shared with `complexBlockAverage_unitsConjHom`);
* `complexBlockAverage_unitsConjHom_of_mem_domain`: **`𝓜(Θ U)(c) = Θ 𝓜(U)(c)` for every special
  field `U` on `𝒪′_c`** (the loops are special there, `det_complexBlockLoop_eq_one`);
* `complexLevelAverage_unitsConjHom_of_det`: **`𝓜^k(Θ U)(c) = Θ 𝓜^k(U)(c)` for every special
  field `U` in the recursive source domain `complexLevelAverageDefined`** (L1219–1230), with no
  logarithm-disc condition (replaces `complexLevelAverageLogDisc` at `SU(2)`).

The one-step chart at `SU(2)` (L31347–31349, L38829–38831), with no logarithm-disc condition:

* `det_coe_expUnit_I_smul_mul`: the twist `e^{iB} V` of a special field by a traceless form is
  special; `det_coe_complexBlockAverage_eq_one_of_readLinks`: `𝓜(U)(c)` is special where `U` is
  special on the read links `blockAverageReadLinks L N c`;
* `tendsto_pathHolonomy_mul_inv_twist`, `eventually_expUnit_mul_mem_complexBlockAverageDomain`:
  **`𝒪′_c` is open along the twist** (`e^{iB} V ∈ 𝒪′_c` for `B` near `0` if `V ∈ 𝒪′_c`);
* `oneStepConstraint_congr_readLinks`: the chart at `c` reads `V` only on the read links of `c`;
* `eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det`: **`f_{ΘV}(B⋆)(c) = f_V(B)(c)⋆`
  near `0` for every `V ∈ 𝒪′_c` special on the read links of `c`** (the `SU(2)` form of
  `eventually_oneStepConstraint_unitsConjHom_formStar`, without its `‖log W_x‖ < log 2` premise).

The pivot terms at `SU(2)` (L38529–38531), on the local one-step objects of YM3-C r18:
`pivotNormalizerTerm_congr_readLinks` (`z_c(V)` reads `V` on the read links of `c` only),
`pivotNormalizerTerm_unitsConjHom_of_det` (`z_c(Θ V) = conj z_c(V)`) and
`pairPivotTerm_configPairConj_of_det` (`z_c(Θ Q) = conj z_c(Q)` for a special pair `Q`, with the
source domain of the iterate at the coarse links under the read links of `c`, `𝒪′_c` and the branch
cut at `c` only).
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The logarithm of `Θ u` for a special `2 × 2` unit** is `-(log u)⋆`, with no condition on
`u`: `log ((u⋆)⁻¹) = (log u⁻¹)⋆ = -(log u)⋆` (`seriesLog_star`,
`Matrix.seriesLog_inv_of_det_eq_one`). -/
theorem seriesLog_coe_unitsConjHom_of_det_eq_one {u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hdet : (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    seriesLog ℂ ((unitsConjHom u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      -star (seriesLog ℂ (u : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [unitsConjHom_apply, Units.coe_star_inv, seriesLog_star, Matrix.coe_units_inv,
    Matrix.seriesLog_inv_of_det_eq_one hdet, star_neg]

section Average

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **The complex branch of the block average is `Θ`-equivariant where the loop logarithms are**
(I-3-53 at `Θ U`): if `log (Θ W_x) = -(log W_x)⋆` for every loop of the block of `c`, then
`𝓜(Θ U)(c) = Θ 𝓜(U)(c)` (the loops of `Θ U` are `Θ W_x`, `complexBlockLoop_unitsConjHom`; the
real coefficient `L^{-d}` commutes with the adjoint; `exp (-X⋆) = Θ (exp X)`). -/
theorem complexBlockAverage_unitsConjHom_of_seriesLog
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod N) ι)
    (hW : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L (fun l ↦ unitsConjHom (U l))
        (torusBlockCenter L N c.site) c.dir m) =
      -star (seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site)
        c.dir m))) :
    complexBlockAverage L N (fun l ↦ unitsConjHom (U l)) c =
      unitsConjHom (complexBlockAverage L N U c) := by
  unfold complexBlockAverage
  rw [Finset.sum_congr rfl hW, Finset.sum_neg_distrib, ← star_sum, smul_neg,
    pathHolonomy_unitsConjHom, map_mul, unitsConjHom_expUnit]
  congr 3
  rw [← Complex.coe_smul, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- The global form of `complexBlockAverage_unitsConjHom_of_mem_domain`. -/
theorem complexBlockAverage_unitsConjHom_of_mem_domain_of_forall
    (U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hU : ∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) (c : LatticeLink (ι → ZMod N) ι)
    (hc : U ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c) :
    complexBlockAverage L N (fun l ↦ unitsConjHom (U l)) c =
      unitsConjHom (complexBlockAverage L N U c) := by
  refine complexBlockAverage_unitsConjHom_of_seriesLog U c fun m hm ↦ ?_
  obtain ⟨u, hu⟩ := isUnit_complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site)
    c.dir m
  have hdet : (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [hu]
    refine det_complexBlockLoop_eq_one _ L hU _ c.dir m (fun z hz ↦ ?_) (by simp)
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact fun Γ hΓ Γ' hΓ' ↦ ((hc m hm).1 Γ hΓ Γ' hΓ').le
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fun Γ hΓ Γ' hΓ' ↦ ((hc m hm).2.1 Γ hΓ Γ' hΓ').le
  rw [complexBlockLoop_unitsConjHom, ← hu, ← coe_unitsConjHom]
  exact seriesLog_coe_unitsConjHom_of_det_eq_one hdet

/-- **The complex branch of the block average of a special `2 × 2` field is `Θ`-equivariant on
its domain** (I-3-53 at `Θ U`, L1101–1125, L1226–1230): `𝓜(Θ U)(c) = Θ 𝓜(U)(c)` for every field
`U ∈ 𝒪′_c` that is `SL(2, ℂ)`-valued on the links read by `𝓜(·)(c)` (`blockAverageReadLinks`),
with no further condition on the loops: the loops are special (`det_complexBlockLoop_eq_one`), so
`log (Θ W_x) = -(log W_x)⋆` (`seriesLog_coe_unitsConjHom_of_det_eq_one`); the field is replaced by
`1` off the read links (`complexBlockAverage_congr_of_readLinks`). -/
theorem complexBlockAverage_unitsConjHom_of_mem_domain
    (U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι)
    (hU : ∀ l ∈ blockAverageReadLinks L N c, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hc : U ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c) :
    complexBlockAverage L N (fun l ↦ unitsConjHom (U l)) c =
      unitsConjHom (complexBlockAverage L N U c) := by
  classical
  let U' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    fun l ↦ if l ∈ blockAverageReadLinks L N c then U l else 1
  have hUU' : ∀ l ∈ blockAverageReadLinks L N c, U' l = U l := fun l hl ↦ by simp [U', hl]
  have hU' : ∀ l, (U' l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · rw [hUU' l hl]
      exact hU l hl
    · simp [U', hl]
  have hc' : U' ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c :=
    (mem_complexBlockAverageDomain_congr_of_readLinks hUU').2 hc
  have h₁ : complexBlockAverage L N (fun l ↦ unitsConjHom (U' l)) c =
      complexBlockAverage L N (fun l ↦ unitsConjHom (U l)) c :=
    complexBlockAverage_congr_of_readLinks fun l hl ↦ congrArg (fun u ↦ unitsConjHom u) (hUU' l hl)
  have h₂ : complexBlockAverage L N U' c = complexBlockAverage L N U c :=
    complexBlockAverage_congr_of_readLinks hUU'
  rw [← h₁, ← h₂]
  exact complexBlockAverage_unitsConjHom_of_mem_domain_of_forall U' hU' c hc'

end Average

section Iterate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The complex iterate of a special `2 × 2` field is `Θ`-equivariant on its source domain**
(I-3-53 at every step; L1189, L1219–1230): `𝓜^k(Θ U)(c) = Θ 𝓜^k(U)(c)` for every
`SL(2, ℂ)`-valued field `U` in the recursive domain `complexLevelAverageDefined`, with no condition
on the loop logarithms: `complexBlockAverage_unitsConjHom_of_mem_domain` at each step; the
one-step averages are special on `𝖣_k(c)` (`det_coe_complexBlockAverage_eq_one`) and the iterate
reads them only there (`complexLevelAverage_congr`). -/
theorem complexLevelAverage_unitsConjHom_of_det (m : ℕ) :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι),
      (∀ l, (U l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) →
      complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N m k U c →
      complexLevelAverage L N m k (fun l ↦ unitsConjHom (U l)) c =
        unitsConjHom (complexLevelAverage L N m k U c)
  | 0, _, _, _, _ => rfl
  | k + 1, U, c, hU, ⟨h1, h2⟩ => by
    classical
    let V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      fun l ↦ if l ∈ determiningLinks L N m k c then
        complexBlockAverage L (towerSize L N (m + k)) U l else 1
    have hVW : ∀ l ∈ determiningLinks L N m k c,
        V l = complexBlockAverage L (towerSize L N (m + k)) U l := fun l hl ↦ by
      simp [V, hl]
    have hV : ∀ l, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l ↦ by
      by_cases hl : l ∈ determiningLinks L N m k c
      · rw [hVW l hl]
        exact det_coe_complexBlockAverage_eq_one hU (h1 l hl) (by simp)
      · simp [V, hl]
    have hc1 := complexLevelAverage_congr (A := Matrix (Fin 2) (Fin 2) ℂ) m k (c := c) hVW
    have hc2 := complexLevelAverage_congr (A := Matrix (Fin 2) (Fin 2) ℂ) m k (c := c)
      (U := fun l ↦ unitsConjHom (V l))
      (U' := fun l ↦ unitsConjHom (complexBlockAverage L (towerSize L N (m + k)) U l))
      fun l hl ↦ congrArg (fun u ↦ unitsConjHom u) (hVW l hl)
    have hc3 := complexLevelAverage_congr (A := Matrix (Fin 2) (Fin 2) ℂ) m k (c := c)
      (U := complexBlockAverage L (towerSize L N (m + k)) fun l ↦ unitsConjHom (U l))
      (U' := fun l ↦ unitsConjHom (complexBlockAverage L (towerSize L N (m + k)) U l))
      fun l hl ↦ complexBlockAverage_unitsConjHom_of_mem_domain U l (fun l' _ ↦ hU l')
        (h1 l hl)
    rw [complexLevelAverage_succ, complexLevelAverage_succ]
    exact hc3.1.trans (hc2.1.symm.trans
      ((complexLevelAverage_unitsConjHom_of_det m k V c hV (hc1.2.2 h2)).trans
        (congrArg (fun u ↦ unitsConjHom u) hc1.1)))

end Iterate

end LatticeGauge

namespace LatticeGauge.LargeField

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

section Twist

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- **The twist of a special field by a traceless form is special**: `det (e^{iB(l)} V(l)) = 1`
where `det V(l) = 1`, as `tr (i B(l)) = 0`. -/
theorem det_coe_expUnit_I_smul_mul (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (B : Form ι n (ι → ZMod (L * N))) (l : LatticeLink (ι → ZMod (L * N)) ι)
    (hV : (V l : Matrix n n ℂ).det = 1) :
    ((expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ).det = 1 := by
  have htr : (B l : Matrix n n ℂ).trace = 0 := LinearMap.mem_ker.1 (B l).2
  rw [Units.val_mul, coe_expUnit, Matrix.det_mul, Matrix.det_exp_l2Op, Matrix.trace_smul, htr,
    smul_zero, Complex.exp_zero, one_mul, hV]

variable [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The contour quotients of `e^{iB} V` tend to those of `V`** as `B → 0` (the transports are
holomorphic in `B`, `analyticAt_coe_pathHolonomy_units`, and so is the inverse at a unit). -/
theorem tendsto_pathHolonomy_mul_inv_twist [Finite ι]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (z : ι → ZMod (L * N))
    (Γ Γ' : List (ι × Bool)) :
    Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦
      ((pathHolonomy (Pi.single · 1) (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l)
          z Γ * (pathHolonomy (Pi.single · 1)
            (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) z Γ')⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) (𝓝 0)
      (𝓝 ((pathHolonomy (Pi.single · 1) V z Γ * (pathHolonomy (Pi.single · 1) V z Γ')⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
  have := Fintype.ofFinite ι
  have h1 := analyticAt_coe_pathHolonomy_units (Pi.single · 1)
    (G := fun B : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (p₀ := 0)
    (fun l ↦ analyticAt_coe_expUnit_mul V l 0) z Γ
  have h2 := analyticAt_coe_pathHolonomy_units (Pi.single · 1)
    (G := fun B : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (p₀ := 0)
    (fun l ↦ analyticAt_coe_expUnit_mul V l 0) z Γ'
  have h3 := (analyticAt_inverse (𝕜 := ℂ) (pathHolonomy (Pi.single · 1)
    (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) * V l) z Γ')).comp_of_eq h2 rfl
  convert h1.continuousAt.tendsto.mul h3.continuousAt.tendsto using 2
  · simp only [Function.comp_apply, Units.val_mul, Ring.inverse_unit]
  · simp only [Function.comp_apply, Units.val_mul, Ring.inverse_unit, expUnit_smul_zero_form_mul]

/-- **`𝒪′_c` is open along the twist**: if `V ∈ 𝒪′_c`, then `e^{iB} V ∈ 𝒪′_c` for `B` near `0`
(the strict contour-diameter bounds by `tendsto_pathHolonomy_mul_inv_twist`, the strict loop bound
by W118's holomorphy of the loops, `analyticAt_complexBlockLoop`). -/
theorem eventually_expUnit_mul_mem_complexBlockAverageDomain [Nonempty n]
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) {c : LatticeLink (ι → ZMod N) ι}
    (hV : V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) :
    ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  have hd (z : ι → ZMod (L * N)) (Γ Γ' : List (ι × Bool))
      (h : ‖((pathHolonomy (Pi.single · 1) V z Γ * (pathHolonomy (Pi.single · 1) V z Γ')⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) :
      ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        ‖((pathHolonomy (Pi.single · 1)
            (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) z Γ *
          (pathHolonomy (Pi.single · 1)
            (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) z Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40 :=
    ((tendsto_pathHolonomy_mul_inv_twist V z Γ Γ').sub_const 1).norm.eventually (gt_mem_nhds h)
  simp only [complexBlockAverageDomain, Set.mem_ofPred_eq]
  rw [eventually_all_finset]
  intro m hm
  obtain ⟨h1, h2, h3⟩ := hV m hm
  have hA := analyticAt_complexBlockLoop (Pi.single · 1) L
    (fun B : Form ι n (ι → ZMod (L * N)) ↦
      fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (p := 0)
    (fun l ↦ analyticAt_coe_expUnit_mul V l 0) (torusBlockCenter L N c.site) c.dir m
    (fun z hz Γ hΓ Γ' hΓ' ↦ by
      rw [expUnit_smul_zero_form_mul]
      rcases Set.mem_insert_iff.1 hz with rfl | hz
      · exact h1 Γ hΓ Γ' hΓ'
      · rw [Set.mem_singleton_iff] at hz
        subst z
        exact h2 Γ hΓ Γ' hΓ')
  have hc : Tendsto (fun B : Form ι n (ι → ZMod (L * N)) ↦ complexBlockLoop (Pi.single · 1) L
      (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) (torusBlockCenter L N c.site)
      c.dir m) (𝓝 0)
      (𝓝 (complexBlockLoop (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir m)) := by
    have h := hA.continuousAt
    unfold ContinuousAt at h
    beta_reduce at h
    rwa [expUnit_smul_zero_form_mul] at h
  refine ((eventually_all_finset _).2 fun Γ hΓ ↦ (eventually_all_finset _).2 fun Γ' hΓ' ↦
    hd _ Γ Γ' (h1 Γ hΓ Γ' hΓ')).and (((eventually_all_finset _).2 fun Γ hΓ ↦
      (eventually_all_finset _).2 fun Γ' hΓ' ↦ hd _ Γ Γ' (h2 Γ hΓ Γ' hΓ')).and ?_)
  exact ((hc.sub_const 1).norm).eventually (gt_mem_nhds h3)

omit [NeZero L] [NeZero N] in
/-- **The complex branch is special where the field is special on its read links** (L1226–1230;
at most three colours): `det_coe_complexBlockAverage_eq_one` with the field replaced by `1` off
`blockAverageReadLinks L N c`. -/
theorem det_coe_complexBlockAverage_eq_one_of_readLinks
    {U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (hU : ∀ l ∈ blockAverageReadLinks L N c, (U l : Matrix n n ℂ).det = 1)
    (hc : U ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c) (hn : Fintype.card n < 4) :
    ((complexBlockAverage L N U c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  classical
  let U' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun l ↦ if l ∈ blockAverageReadLinks L N c then U l else 1
  have hUU' : ∀ l ∈ blockAverageReadLinks L N c, U' l = U l := fun l hl ↦ by simp [U', hl]
  have hU' : ∀ l, (U' l : Matrix n n ℂ).det = 1 := fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · rw [hUU' l hl]
      exact hU l hl
    · simp [U', hl]
  rw [← complexBlockAverage_congr_of_readLinks hUU']
  exact det_coe_complexBlockAverage_eq_one hU'
    ((mem_complexBlockAverageDomain_congr_of_readLinks hUU').2 hc) hn

omit [NeZero L] [NeZero N] in
/-- **The chart at `c` reads the field only on the links read by `𝓜(·)(c)`**
(`complexBlockAverage_congr_of_readLinks` at `e^{iB} V` and at `V`). -/
theorem oneStepConstraint_congr_readLinks
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, V l = V' l) (B : Form ι n (ι → ZMod (L * N))) :
    oneStepConstraint L N V B c = oneStepConstraint L N V' B c := by
  have h₁ : complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V l) c =
      complexBlockAverage L N (fun l ↦ expUnit (Complex.I • (B l : Matrix n n ℂ)) * V' l) c :=
    complexBlockAverage_congr_of_readLinks fun l hl ↦ by rw [h l hl]
  rw [oneStepConstraint_apply, oneStepConstraint_apply, oneStepRatio, oneStepRatio, h₁,
    complexBlockAverage_congr_of_readLinks h]

/-- **At `SU(2)` the chart of `Θ V` at `c` is the adjoint of the chart of `V` near `0`**
(L31347–31349, L38829–38831): `f_{ΘV}(B⋆)(c) = f_V(B)(c)⋆` for `B` near `0`, for every field
`V ∈ 𝒪′_c` that is `SL(2, ℂ)`-valued on the links read by `𝓜(·)(c)`, with no condition on the
logarithms of the loops or of the relative average: `e^{iB⋆} Θ V = Θ (e^{iB} V)`, `e^{iB} V ∈ 𝒪′_c`
near `0` (`eventually_expUnit_mul_mem_complexBlockAverageDomain`), `𝓜(Θ U)(c) = Θ 𝓜(U)(c)` at
both fields (`complexBlockAverage_unitsConjHom_of_mem_domain`), and the relative average is
special, so `log (Θ W) = -(log W)⋆` (`seriesLog_coe_unitsConjHom_of_det_eq_one`). -/
theorem eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    {c : LatticeLink (ι → ZMod N) ι}
    (hdet : ∀ l ∈ blockAverageReadLinks L N c, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hV : V ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c) :
    ∀ᶠ B : Form ι (Fin 2) (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N (fun l ↦ unitsConjHom (V l)) (formStar (Fin 2) _ B) c =
        slStar (Fin 2) (oneStepConstraint L N V B c) := by
  filter_upwards [eventually_expUnit_mul_mem_complexBlockAverageDomain V hV] with B hB
  have hdetB : ∀ l ∈ blockAverageReadLinks L N c,
      ((expUnit (Complex.I • (B l : Matrix (Fin 2) (Fin 2) ℂ)) * V l :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    fun l hl ↦ det_coe_expUnit_I_smul_mul V B l (hdet l hl)
  have hratio : oneStepRatio L N (fun l ↦ unitsConjHom (V l)) (formStar (Fin 2) _ B) c =
      unitsConjHom (oneStepRatio L N V B c) := by
    rw [oneStepRatio, oneStepRatio, expUnit_smul_formStar_mul_unitsConjHom,
      complexBlockAverage_unitsConjHom_of_mem_domain _ c hdetB hB,
      complexBlockAverage_unitsConjHom_of_mem_domain V c hdet hV, map_mul, map_inv]
  have hdetR : ((oneStepRatio L N V B c : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [oneStepRatio, Units.val_mul, Matrix.det_mul,
      det_coe_complexBlockAverage_eq_one_of_readLinks hdetB hB (by simp),
      det_coe_inv_eq_one (det_coe_complexBlockAverage_eq_one_of_readLinks hdet hV (by simp)),
      one_mul]
  rw [oneStepConstraint_apply, oneStepConstraint_apply, hratio,
    seriesLog_coe_unitsConjHom_of_det_eq_one hdetR, ← toTraceless_star]
  congr 1
  rw [smul_neg, neg_smul, neg_neg, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]

end Twist

section PivotTerm

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The pivot term at `c` reads the field only on the read links of `c`** (L38529–38531):
`z_c(V) = -Log det (L m_c(V))` with `m_c(V)` the derivative at `0` of the `c`-component of the chart
(`pivotCoefficient_eq_fderiv`), which reads `V` on `blockAverageReadLinks L N c` only
(`oneStepConstraint_congr_readLinks`). -/
theorem pivotNormalizerTerm_congr_readLinks {n : Type*} [Fintype n] [DecidableEq n]
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, V l = V' l) :
    pivotNormalizerTerm L N V c = pivotNormalizerTerm L N V' c := by
  have hf : (fun B ↦ oneStepConstraint L N V B c) = fun B ↦ oneStepConstraint L N V' B c :=
    funext (oneStepConstraint_congr_readLinks h)
  unfold pivotNormalizerTerm
  rw [pivotCoefficient_eq_fderiv, pivotCoefficient_eq_fderiv, hf]

/-- **At `SU(2)` the pivot term of `Θ V` at `c` is the conjugate pivot term** (L38529–38531): for
`V ∈ 𝒪′_c` special on the read links of `c`, off the branch cut of `Log` at `det (L m_c(V))`, with
no logarithm-disc condition (`pivotNormalizerTerm_conj_of_eventually` at the chart semiconjugation
`eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det`). -/
theorem pivotNormalizerTerm_unitsConjHom_of_det
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    {c : LatticeLink (ι → ZMod N) ι}
    (hdet : ∀ l ∈ blockAverageReadLinks L N c, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hV : V ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c)
    (harg : (LinearMap.det ((L : ℂ) • (pivotCoefficient L N V c :
      Module.End ℂ (tracelessSubmodule (Fin 2))))).arg ≠ Real.pi) :
    pivotNormalizerTerm L N (fun l ↦ unitsConjHom (V l)) c = conj (pivotNormalizerTerm L N V c) :=
  pivotNormalizerTerm_conj_of_eventually c
    (eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det V hdet hV) harg

/-- **At `SU(2)` the pivot term of the conjugate pair at `c` is the conjugate pivot term**
(L38529–38531 at a general pair, `z_c(Q) = -Log det (L m_c(𝓜^k 𝐔))`): if the field `𝐔` of `Q` is
special (for the pair of a triple: `det_coe_triplePair_fst`, YM3-C), the iterate `𝓜^k 𝐔` is in its
source domain `complexLevelAverageDefined` at the coarse links under the read links of `c`, the
block field `V = 𝓜^k 𝐔` lies in `𝒪′_c` and `det (L m_c(V))` is off the branch cut of `Log` —
premises at `c` only, with no logarithm-disc condition (`complexLevelAverage_unitsConjHom_of_det`,
`det_coe_complexLevelAverage_eq_one`, `pivotNormalizerTerm_congr_readLinks`). -/
theorem pairPivotTerm_configPairConj_of_det {K : ℕ} (k : ℕ)
    (Q : Pair ι (Fin 2) (BareSite ι L N K))
    (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι)
    (hit : ∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
      complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
        (fun l ↦ Q.1 (castLink _ _ l)) (castLink _ _ l))
    (hV : stepField L N K k (complexLevelAverage L N (K - k) k
      fun l ↦ Q.1 (castLink _ _ l)) ∈
        complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c)
    (harg : (LinearMap.det ((L : ℂ) • (pivotCoefficient L _ (stepField L N K k
      (complexLevelAverage L N (K - k) k fun l ↦ Q.1 (castLink _ _ l))) c :
        Module.End ℂ (tracelessSubmodule (Fin 2))))).arg ≠ Real.pi) :
    pairPivotTerm L N K k (configPairConj Q) c = conj (pairPivotTerm L N K k Q c) := by
  have hW : ∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
      stepField L N K k (complexLevelAverage L N (K - k) k
        fun l ↦ (configPairConj Q).1 (castLink _ _ l)) l =
      unitsConjHom (stepField L N K k (complexLevelAverage L N (K - k) k
        fun l ↦ Q.1 (castLink _ _ l)) l) := fun l hl ↦
    complexLevelAverage_unitsConjHom_of_det (K - k) k (fun l' ↦ Q.1 (castLink _ _ l'))
      (castLink _ _ l) (fun l' ↦ hQ _) (hit l hl)
  have hdet : ∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
      ((stepField L N K k (complexLevelAverage L N (K - k) k
        fun l ↦ Q.1 (castLink _ _ l)) l : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
          Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l hl ↦
    det_coe_complexLevelAverage_eq_one (by simp) (K - k) k (fun l' ↦ hQ _) (hit l hl)
  unfold pairPivotTerm
  rw [pivotNormalizerTerm_congr_readLinks hW]
  exact pivotNormalizerTerm_unitsConjHom_of_det _ hdet hV harg

end PivotTerm

end LatticeGauge.LargeField
