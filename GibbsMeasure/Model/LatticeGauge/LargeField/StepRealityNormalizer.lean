/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionalForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityBackground

/-!
# The normalizer forms are real at the flat pair and conjugate at special pairs

YM3_main.tex (upstream `5d883a6`), L59285–59286 (the reality clause of (II-45-65)): "The real
logarithm series and the real pivot value give reality" — its form-level input: **the forms
`𝖠_Y(P₀)` of every step are conjugation real at `P₀ = (𝟏, 0)`** (the passage to the constants
`𝗇^{(k+1)}` is lgt's `normalizerConstant_conj`). The carrier's `𝖠_Y` is `normalizerForm`
(RegionalForm): the kernel, in a real colour basis, of the fluctuation form
`T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` of the maximal tower over `Y` at the level-`k` reading of the
pair. At `P₀` the block field is
`V = 𝓜^k 𝟏 = 𝟏`, the background system is Schwarz-symmetric
(`backgroundSystemIn_isSchwarz_one_zero`) and the one-step operators intertwine the adjoint
(`StepRealityChart`), so `T_Y` is conjugated by the pointwise adjoint and its kernel in a
self-adjoint basis is real.

* `secondMeanCorrection_formStar`, `fluctuationCorrection_formStar`: `𝖤^{(2)}[j₁]` (any system,
  adjoint-fixed `j₁`) and `Δ_k = 𝖩ᵀ (Q 𝖦₁ Qᵀ)⁻¹ 𝖩 - 1 - 𝖤^{(2)}[j_{1*}]` (a Schwarz-symmetric
  system) intertwine the adjoint, for adjoint-intertwining `𝖩` and `𝖣^{(2)}`;
* `fluctuationFormOn_one_formStar`: `T(B₁⋆, B₂⋆) = conj T(B₁, B₂)` at `V = 𝟏` and an
  adjoint-intertwining `Δ`;
* `pairStepField_one_zero` (`𝓜^k 𝟏 = 𝟏`), `topRowExtension_formStar`,
  `restrictedSecondCorrection_one_formStar`, `regionalCorrection_one_zero_formStar`,
  `regionalForm_one_zero_formStar`, `regionalFormMatrix_one_zero_map_conj` (the kernel in a
  real colour basis is a real matrix), `pairAtPreviousLevel_one_zero` (`(𝟏, L^{-d} 0) = (𝟏, 0)`);
* `normalizerForm_one_zero_map_conj`: **`conj 𝖠_Y(P₀) = 𝖠_Y(P₀)`** for every construction data,
  torus, depth, real colour basis, level and coarse region (L59285–59286), and its instance
  `normalizerForm_pauliTracelessBasis_one_zero_map_conj` at `d = 3`, `SU(2)`, the Pauli basis and
  the tori `2 L^m` — the reality input of II-192-21 as the lgt leaf
  `exists_constructionData_historyDecomposition_coefficientBound` states it.

At a general pair (`Gᶜ = SL(2, ℂ)`, L1226–1230; "These definitions are made wherever the local
maps exist", L19288–19290):

* `secondMeanCorrection_formStar`, `fluctuationCorrection_formStar` hold for adjoint-conjugate
  systems (`IsSchwarzPair`); `fluctuationFormOn_formStar_of_eventually`,
  `restrictedSecondCorrection_formStar_of_eventually`: the fluctuation form and `𝖣^{(2)}` of two
  charts semiconjugate near `0` at the coarse links they read are conjugate;
* `eventually_contourLog_unitsConjHom_formStar_of_det` (`_of_readLinks`): the contour logarithms
  of `Θ V` are the adjoints near `0` on `𝒪′_c`; `pairStepField_configPairConj_apply`,
  `eventually_oneStepConstraint_pairStepField_configPairConj`,
  `eventually_contourLog_pairStepField_configPairConj`: the block fields of `Q` and `Θ Q`;
* `regionalCorrection_configPairConj_of_det`, `regionalForm_configPairConj_of_det`,
  `regionalFormMatrix_configPairConj_of_det`, `normalizerForm_configPairConj_of_det`:
  **`𝖠_Y(Θ Q) = conj 𝖠_Y(Q)`** where the local maps of the maximal tower over `Y` exist (the
  complex iterates at its tops, its physical constraint near `0`, and the iterate and `𝒪′_c` at
  the coarse links of the step that the regional form reads).
-/

@[expose] public section

open Finset Filter Topology
open scoped ComplexConjugate

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### The fluctuation part -/

section Correction

variable {n σ β τ ρ χ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ] [Fintype χ]

omit [Fintype σ] [Fintype β] [Fintype τ] in
/-- **`𝖤^{(2)}[j₁]` at adjoint-conjugate data is adjoint-conjugate** (only the real row weights of
the systems enter): for systems with the same row weights, an adjoint-intertwining extension `𝖩`,
adjoint-conjugate `𝖣^{(2)}`, `𝖣′^{(2)}` and `j₁′ = j₁⋆`,
`𝖤′^{(2)}[j₁′](f⋆) = (𝖤^{(2)}[j₁] f)⋆` (for `S′ = S`, `𝖣′ = 𝖣`: intertwines the adjoint). -/
theorem secondMeanCorrection_formStar {S S' : BackgroundSystem n σ β τ ρ}
    (hw : S'.rowWeight = S.rowWeight)
    {J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n}
    (hJ : ∀ f, J (formStar n χ f) = formStar n ρ (J f))
    {D2 D2' : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n}
    (hD : ∀ f g, D2' (formStar n χ f) (formStar n χ g) = formStar n χ (D2 f g))
    {j j' : ρ → tracelessSubmodule n} (hj : j' = formStar n ρ j) (f : χ → tracelessSubmodule n) :
    secondMeanCorrection S' J D2' j' (formStar n χ f) =
      formStar n χ (secondMeanCorrection S J D2 j f) := by
  subst hj
  refine pairingOperator_formStar _ (fun f g ↦ ?_) f
  simp only [LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, hD, hJ, hw,
    smul_eq_mul, map_mul, map_ofNat]
  exact congrArg (2 * ·) (weightedPairing_formStar S.rowWeight (J (D2 f g)) j)

/-- **The fluctuation parts of adjoint-conjugate systems are adjoint-conjugate** (eq:cv-form):
`Δ′(f⋆) = (Δ f)⋆` for `S.IsSchwarzPair S′`, an adjoint-intertwining `𝖩` and adjoint-conjugate
`𝖣^{(2)}`, `𝖣′^{(2)}` (at a Schwarz-symmetric system, `S′ = S`: `Δ` intertwines the adjoint). -/
theorem fluctuationCorrection_formStar {S S' : BackgroundSystem n σ β τ ρ}
    (hS : S.IsSchwarzPair S')
    {J : (χ → tracelessSubmodule n) →ₗ[ℂ] ρ → tracelessSubmodule n}
    (hJ : ∀ f, J (formStar n χ f) = formStar n ρ (J f))
    {D2 D2' : (χ → tracelessSubmodule n) →ₗ[ℂ] (χ → tracelessSubmodule n) →ₗ[ℂ]
      χ → tracelessSubmodule n}
    (hD : ∀ f g, D2' (formStar n χ f) (formStar n χ g) = formStar n χ (D2 f g))
    (f : χ → tracelessSubmodule n) :
    fluctuationCorrection S' J D2' (formStar n χ f) =
      formStar n χ (fluctuationCorrection S J D2 f) := by
  have hG : ∀ g, (S'.physicalMean ∘ₗ S'.physicalInverseOne ∘ₗ S'.physicalMeanTranspose)
      (formStar n ρ g) = formStar n ρ
        ((S.physicalMean ∘ₗ S.physicalInverseOne ∘ₗ S.physicalMeanTranspose) g) := fun g ↦ by
    simp only [LinearMap.comp_apply, hS.physicalMeanTranspose, hS.physicalInverseOne,
      hS.physicalMean]
  simp only [fluctuationCorrection, LinearMap.sub_apply, LinearMap.comp_apply,
    Module.End.one_apply, hJ, ringInverse_apply_formStar hG, hS.rowWeight,
    pairingTranspose_formStar _ _ hJ,
    secondMeanCorrection_formStar hS.rowWeight hJ hD hS.rowCurrentOne, map_sub]

end Correction

/-! ### The fluctuation form at the flat block field -/

section Form

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The extension by zero from a finite set of coordinates intertwines the adjoint. -/
theorem pi_dite_proj_formStar {α : Type*} [DecidableEq α] (s : Finset α)
    (B : ↥s → tracelessSubmodule n) :
    (LinearMap.pi fun b ↦ if h : b ∈ s then
        LinearMap.proj (R := ℂ) (φ := fun _ : ↥s ↦ tracelessSubmodule n) ⟨b, h⟩ else 0)
      (formStar n _ B) =
      formStar n α ((LinearMap.pi fun b ↦ if h : b ∈ s then
        LinearMap.proj (R := ℂ) (φ := fun _ : ↥s ↦ tracelessSubmodule n) ⟨b, h⟩ else 0) B) := by
  funext b
  simp only [LinearMap.pi_apply, formStar_apply]
  split_ifs
  · rfl
  · simp

/-- **The fluctuation forms of semiconjugate charts are conjugate** (L31394–31400): for
adjoint-conjugate `Δ`, `Δ′`, `T′(B₁⋆, B₂⋆) = conj T(B₁, B₂)`, where the `c`-components of the
charts of `V` and `V′` are semiconjugate near `0` at every coarse link `c` whose double block
`𝖯_c` contains a bond of `Y` (`pivotElimination_formStar_of_eventually`), and their contour
logarithms at every coarse site of `Θ` (`contourGaugeForm_formStar_of_eventually`). -/
theorem fluctuationFormOn_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} (Θ : Finset (ι → ZMod N))
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι))
    {Δ Δ' : Module.End ℂ (↥χ → tracelessSubmodule n)}
    (hΔ : ∀ f, Δ' (formStar n _ f) = formStar n _ (Δ f))
    (Y : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (hf : ∀ c, (∃ b ∈ Y, b.1 ∈ doubleBlockLinks L N c) →
      ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (hz : ∀ y ∈ Θ, ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)).erase 0,
      ∀ᶠ 𝒜 : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
        contourLog L N V' (formStar n _ 𝒜) y m = star (contourLog L N V 𝒜 y m))
    (B₁ B₂ : ↥Y → tracelessSubmodule n) :
    fluctuationFormOn L N V' Θ χ Δ' Y (formStar n _ B₁) (formStar n _ B₂) =
      conj (fluctuationFormOn L N V Θ χ Δ Y B₁ B₂) := by
  have hR (F : Form ι n (ι → ZMod (L * N))) :
      (LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1)
        (formStar n _ F) =
      formStar n _ ((LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1) F) :=
    rfl
  have hC (B : ↥Y → tracelessSubmodule n) :
      pivotElimination L N V' (formStar n _ ((LinearMap.pi fun b ↦ if h : b ∈ Y then
        LinearMap.proj (R := ℂ) (φ := fun _ : ↥Y ↦ tracelessSubmodule n) ⟨b, h⟩ else 0) B)) =
      formStar n _ (pivotElimination L N V ((LinearMap.pi fun b ↦ if h : b ∈ Y then
        LinearMap.proj (R := ℂ) (φ := fun _ : ↥Y ↦ tracelessSubmodule n) ⟨b, h⟩ else 0) B)) := by
    refine pivotElimination_formStar_of_eventually fun c ⟨l, hl, hne⟩ ↦ hf c ?_
    by_cases hp : l ∈ pivotLinks L N
    · exact absurd (by simp [extendNonpivot, hp]) hne
    · by_cases hY : (⟨l, hp⟩ : {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N}) ∈ Y
      · exact ⟨⟨l, hp⟩, hY, hl⟩
      · exact absurd (by simp [extendNonpivot, hp, hY]) hne
  simp only [fluctuationFormOn, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, pi_dite_proj_formStar, hC, hR, hΔ,
    contourGaugeForm_formStar_of_eventually Θ hz, weightedPairing_formStar, map_add]

/-- **The fluctuation form at `V = 𝟏` is conjugated by the adjoint**: for an adjoint-intertwining
`Δ`, `T(B₁⋆, B₂⋆) = conj T(B₁, B₂)` (L31394–31400: `𝖢_𝟏` intertwines the adjoint, `G_𝟏^{(2)}` and
the counting pairing are conjugated by it). -/
theorem fluctuationFormOn_one_formStar (Θ : Finset (ι → ZMod N))
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι))
    {Δ : Module.End ℂ (↥χ → tracelessSubmodule n)}
    (hΔ : ∀ f, Δ (formStar n _ f) = formStar n _ (Δ f))
    (Y : Finset {b : LatticeLink (ι → ZMod (L * N)) ι // b ∉ pivotLinks L N})
    (B₁ B₂ : ↥Y → tracelessSubmodule n) :
    fluctuationFormOn L N 1 Θ χ Δ Y (formStar n _ B₁) (formStar n _ B₂) =
      conj (fluctuationFormOn L N 1 Θ χ Δ Y B₁ B₂) := by
  have hR (F : Form ι n (ι → ZMod (L * N))) :
      (LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1)
        (formStar n _ F) =
      formStar n _ ((LinearMap.pi fun b : ↥χ ↦ LinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ tracelessSubmodule n) b.1) F) :=
    rfl
  simp only [fluctuationFormOn, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, pi_dite_proj_formStar,
    pivotElimination_one_formStar, hR, hΔ, contourGaugeForm_one_formStar,
    weightedPairing_formStar, map_add]

end Form

/-! ### The regional forms and the normalizer forms at the flat pair -/

section Regional

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- The extension `𝖩` to the top rows intertwines the adjoint. -/
theorem topRowExtension_formStar {L' N' K' a : ℕ} (R : RowFamily ι L' N' K')
    (χ : Finset (LatticeLink (ι → ZMod a) ι)) (B : ↥χ → tracelessSubmodule n) :
    topRowExtension n R χ (formStar n _ B) = formStar n _ (topRowExtension n R χ B) := by
  funext c
  rw [topRowExtension_apply, formStar_apply, topRowExtension_apply]
  split_ifs
  · rfl
  · simp

/-- **`𝖣_𝟏^{(2)}` read on `χ` intertwines the adjoint.** -/
theorem restrictedSecondCorrection_one_formStar
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι)) (B₁ B₂ : ↥χ → tracelessSubmodule n) :
    restrictedSecondCorrection L N 1 χ (formStar n _ B₁) (formStar n _ B₂) =
      formStar n _ (restrictedSecondCorrection L N 1 χ B₁ B₂) := by
  simp only [restrictedSecondCorrection, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    pi_dite_proj_formStar, pivotSecondCorrection_one_formStar]
  rfl

/-- **`𝖣^{(2)}` of semiconjugate charts read on `χ` are adjoint-conjugate** (L31379–31385) where
the charts are semiconjugate near `0` at every coarse link `c` with pivot `b₀(c) ∈ χ`
(`pivotSecondCorrection_formStar_apply_of_eventually`). -/
theorem restrictedSecondCorrection_formStar_of_eventually
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι))
    (hf : ∀ c, pivotLink L N c ∈ χ → ∀ᶠ B : Form ι n (ι → ZMod (L * N)) in 𝓝 0,
      oneStepConstraint L N V' (formStar n _ B) c = slStar n (oneStepConstraint L N V B c))
    (B₁ B₂ : ↥χ → tracelessSubmodule n) :
    restrictedSecondCorrection L N V' χ (formStar n _ B₁) (formStar n _ B₂) =
      formStar n _ (restrictedSecondCorrection L N V χ B₁ B₂) := by
  funext b
  simp only [restrictedSecondCorrection, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, pi_dite_proj_formStar,
    LinearMap.funLeft_apply, formStar_apply]
  exact pivotSecondCorrection_formStar_apply_of_eventually
    (fun c hc ↦ hf c (by rw [hc]; exact b.2)) _ _

variable (L N K)

omit [NeZero L] [NeZero N] in
/-- **The block field of the flat pair is flat**: `𝓜^k 𝟏 = 𝟏` on the fine torus of the step. -/
theorem pairStepField_one_zero (k : ℕ) :
    pairStepField L N K k ((1, 0) : Pair ι n (BareSite ι L N K)) = 1 := by
  unfold pairStepField
  rw [show (fun l ↦ ((1, 0) : Pair ι n (BareSite ι L N K)).1 (castLink _ _ l)) =
    (1 : LatticeLink (ι → ZMod (towerSize L N (K - k + k))) ι → (Matrix n n ℂ)ˣ) from rfl,
    complexLevelAverage_one]
  rfl

/-- **The fluctuation part of the regional tower at `P₀` intertwines the adjoint.** -/
theorem regionalCorrection_one_zero_formStar (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    (f : ↥(blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) → tracelessSubmodule n) :
    regionalCorrection L N K k 𝔐 R₁ Ξ (1, 0) (formStar n _ f) =
      formStar n _ (regionalCorrection L N K k 𝔐 R₁ Ξ (1, 0) f) := by
  unfold regionalCorrection
  rw [pairStepField_one_zero]
  have hP : ((fun l ↦ ((1, 0) : Pair ι n (BareSite ι L N K)).1 (castLink _ _ l),
      fun l ↦ ((1, 0) : Pair ι n (BareSite ι L N K)).2 (castLink _ _ l)) :
        Pair ι n (BareSite ι L (towerSize L N (K - k)) k)) = (1, 0) := rfl
  rw [hP]
  have hS := backgroundSystemIn_isSchwarz_one_zero L (towerSize L N (K - k)) k
    (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
    (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0) (n := n)
  exact fluctuationCorrection_formStar hS
    (topRowExtension_formStar (reducedRows L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))) _)
    (restrictedSecondCorrection_one_formStar (L := L) (N := towerSize L N (K - (k + 1))) _) f

/-- **The regional fluctuation form at `P₀` is conjugated by the adjoint**:
`T_Y(B₁⋆, B₂⋆) = conj T_Y(B₁, B₂)` (L31394–31400 at the flat pair). -/
theorem regionalForm_one_zero_formStar (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    (B₁ B₂ : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) →
        tracelessSubmodule n) :
    regionalForm L N K k 𝔐 R₁ Ξ (1, 0) (formStar n _ B₁) (formStar n _ B₂) =
      conj (regionalForm L N K k 𝔐 R₁ Ξ (1, 0) B₁ B₂) := by
  unfold regionalForm
  simp only [pairStepField_one_zero]
  have h := fluctuationFormOn_one_formStar (L := L) (N := towerSize L N (K - (k + 1)))
    (regionalCoarseSites L N K k 𝔐 R₁ Ξ)
    (blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ))
    (Δ := regionalCorrection L N K k 𝔐 R₁ Ξ (1, 0))
    (regionalCorrection_one_zero_formStar L N K k 𝔐 R₁ Ξ)
    ((blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _))
    B₁ B₂
  convert h using 5

/-- **The kernel of the regional form at `P₀` in a real colour basis is a real matrix**
(L37460–37462: the colour vectors `t_a` are self-adjoint, so every entry is fixed by the
conjugation). -/
theorem regionalFormMatrix_one_zero_map_conj {κ : Type*}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k 𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) :
    (regionalFormMatrix L N K β k 𝔐 R₁ Ξ (1, 0)).map (starRingEnd ℂ) =
      regionalFormMatrix L N K β k 𝔐 R₁ Ξ (1, 0) := by
  ext i j
  rw [Matrix.map_apply]
  have hv (i : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) :
      formStar n _ (fun y : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) ↦
          if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0) =
        fun y ↦ if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0 := by
    funext y
    rw [formStar_apply]
    split_ifs
    · exact Subtype.ext (β i.2).2.1.star_eq
    · simp
  unfold regionalFormMatrix
  conv_rhs => rw [← hv i, ← hv j]
  rw [regionalForm_one_zero_formStar]

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The level-`k` reading of the flat pair is the flat pair: `(𝟏, L^{-d} 0) = (𝟏, 0)`. -/
theorem pairAtPreviousLevel_one_zero {X : Type*} (L' : ℕ) :
    pairAtPreviousLevel L' ((1, 0) : Pair ι n X) = (1, 0) := by
  simp [pairAtPreviousLevel]

end Regional

/-! ### The charts and contour logarithms of a special field and of `Θ` of it -/

section SpecialChart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The contour logarithm at a coarse site reads the field on the read links** of a coarse link
from it (L38833; `mem_blockAverageReadLinks_of_mem_contourFamily`). -/
theorem contourLog_congr_readLinks {n : Type*} [Fintype n] [DecidableEq n]
    {V V' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {c : LatticeLink (ι → ZMod N) ι}
    (h : ∀ l ∈ blockAverageReadLinks L N c, V l = V' l) (𝒜 : Form ι n (ι → ZMod (L * N)))
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    contourLog L N V 𝒜 c.site m = contourLog L N V' 𝒜 c.site m := by
  have e₁ : complexContourMean (Pi.single · 1) V (torusBlockCenter L N c.site) m =
      complexContourMean (Pi.single · 1) V' (torusBlockCenter L N c.site) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)
  have e₂ : complexContourMean (Pi.single · 1)
      (fun l ↦ expUnit (Complex.I • (𝒜 l : Matrix n n ℂ)) * V l)
        (torusBlockCenter L N c.site) m =
      complexContourMean (Pi.single · 1)
        (fun l ↦ expUnit (Complex.I • (𝒜 l : Matrix n n ℂ)) * V' l)
        (torusBlockCenter L N c.site) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦ by
      rw [h l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)]
  simp only [contourLog, contourRatio, e₁, e₂]

/-- **The contour logarithm of `Θ V` is the adjoint near `0`** for a special field in `𝒪′_c`
(L38833; `Gᶜ = SL(2, ℂ)`, L1226–1230): `x_{ΘV}(𝒜⋆)(c₋, x) = x_V(𝒜)(c₋, x)⋆` for `𝒜` near `0`, with
no logarithm-disc condition (`e^{i𝒜} V ∈ 𝒪′_c` near `0`,
`eventually_expUnit_mul_mem_complexBlockAverageDomain`; the contour means are special,
`det_complexContourMean_eq_one`; `x_V(𝒜) = ζ(V, 𝒜)`,
`straighteningAngle_unitsConjHom_formStar_of_det`). -/
theorem eventually_contourLog_unitsConjHom_formStar_of_det
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    (hdet : ∀ l, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1) {c : LatticeLink (ι → ZMod N) ι}
    (hV : V ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ∀ᶠ 𝒜 : Form ι (Fin 2) (ι → ZMod (L * N)) in 𝓝 0,
      contourLog L N (fun l ↦ unitsConjHom (V l)) (formStar (Fin 2) _ 𝒜) c.site m =
        star (contourLog L N V 𝒜 c.site m) := by
  filter_upwards [eventually_expUnit_mul_mem_complexBlockAverageDomain V hV] with 𝒜 h𝒜
  have hdet' (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ((expField (fun l ↦ (𝒜 l : Matrix (Fin 2) (Fin 2) ℂ)) * V) l :
        Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    det_coe_expUnit_I_smul_mul V 𝒜 l (hdet l)
  exact straighteningAngle_unitsConjHom_formStar_of_det V 𝒜 c.site m
    (det_complexContourMean_eq_one _ hdet' _ m
      (fun Γ hΓ Γ' hΓ' ↦ ((h𝒜 m hm).1 Γ hΓ Γ' hΓ').le) (by simp))
    (det_complexContourMean_eq_one _ hdet _ m
      (fun Γ hΓ Γ' hΓ' ↦ ((hV m hm).1 Γ hΓ Γ' hΓ').le) (by simp))

/-- **The contour logarithm of `Θ V` is the adjoint near `0`** for a field in `𝒪′_c` that is
special on the read links of `c` only (the field is replaced by `1` off them,
`contourLog_congr_readLinks`, `mem_complexBlockAverageDomain_congr_of_readLinks`). -/
theorem eventually_contourLog_unitsConjHom_formStar_of_readLinks
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
    {c : LatticeLink (ι → ZMod N) ι}
    (hdet : ∀ l ∈ blockAverageReadLinks L N c, (V l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (hV : V ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c) {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ∀ᶠ 𝒜 : Form ι (Fin 2) (ι → ZMod (L * N)) in 𝓝 0,
      contourLog L N (fun l ↦ unitsConjHom (V l)) (formStar (Fin 2) _ 𝒜) c.site m =
        star (contourLog L N V 𝒜 c.site m) := by
  classical
  let V₁ : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    fun l ↦ if l ∈ blockAverageReadLinks L N c then V l else 1
  have hVV₁ : ∀ l ∈ blockAverageReadLinks L N c, V₁ l = V l := fun l hl ↦ by simp [V₁, hl]
  have hdet₁ : ∀ l, (V₁ l : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := fun l ↦ by
    by_cases hl : l ∈ blockAverageReadLinks L N c
    · rw [hVV₁ l hl]
      exact hdet l hl
    · simp [V₁, hl]
  have hV₁ : V₁ ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L N c :=
    (mem_complexBlockAverageDomain_congr_of_readLinks hVV₁).2 hV
  filter_upwards [eventually_contourLog_unitsConjHom_formStar_of_det V₁ hdet₁ hV₁ hm] with 𝒜 h
  rw [contourLog_congr_readLinks (V' := fun l ↦ unitsConjHom (V₁ l))
      (fun l hl ↦ by rw [hVV₁ l hl]) _ hm, h, contourLog_congr_readLinks hVV₁ _ hm]

end SpecialChart

/-! ### The regional forms at a special pair and at `Θ` of it -/

section SpecialRegional

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The block field of `Θ Q` is `Θ` of the block field where the iterate exists** (`V = 𝓜^k 𝐔`,
L31335–31336; `complexLevelAverage_unitsConjHom_of_det`), for an `SL(2, ℂ)`-valued
configuration. -/
theorem pairStepField_configPairConj_apply (k : ℕ) {Q : Pair ι (Fin 2) (BareSite ι L N K)}
    (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι}
    (hit : complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
      (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) :
    pairStepField L N K k (configPairConj Q) l = unitsConjHom (pairStepField L N K k Q l) :=
  complexLevelAverage_unitsConjHom_of_det (K - k) k (fun l' ↦ Q.1 (castLink _ _ l'))
    (castLink _ _ l) (fun _ ↦ hQ _) hit

/-- **The block field is special where the iterate exists**
(`det_coe_complexLevelAverage_eq_one`). -/
theorem det_coe_pairStepField_eq_one (k : ℕ) {Q : Pair ι (Fin 2) (BareSite ι L N K)}
    (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι}
    (hit : complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
      (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) :
    ((pairStepField L N K k Q l : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det =
      1 :=
  det_coe_complexLevelAverage_eq_one (by simp) (K - k) k (fun _ ↦ hQ _) hit

/-- **The charts of the block fields of `Q` and `Θ Q` are semiconjugate at a coarse link `c`**
near `0` (L31347–31349, L38829–38831) where the iterate exists at the read links of `c` and the
block field lies in `𝒪′_c` (`eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det`,
`oneStepConstraint_congr_readLinks`). -/
theorem eventually_oneStepConstraint_pairStepField_configPairConj (k : ℕ)
    {Q : Pair ι (Fin 2) (BareSite ι L N K)} (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι}
    (hit : ∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
      complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l))
    (hV : pairStepField L N K k Q ∈
      complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c) :
    ∀ᶠ B : Form ι (Fin 2) (ι → ZMod (L * towerSize L N (K - (k + 1)))) in 𝓝 0,
      oneStepConstraint L _ (pairStepField L N K k (configPairConj Q)) (formStar (Fin 2) _ B) c =
        slStar (Fin 2) (oneStepConstraint L _ (pairStepField L N K k Q) B c) := by
  filter_upwards [eventually_oneStepConstraint_unitsConjHom_formStar_apply_of_det _
    (fun l hl ↦ det_coe_pairStepField_eq_one k hQ (hit l hl)) hV] with B hB
  rw [oneStepConstraint_congr_readLinks
    (fun l hl ↦ pairStepField_configPairConj_apply k hQ (hit l hl)), hB]

/-- **The contour logarithms of the block fields of `Q` and `Θ Q` are adjoint near `0`** at the
coarse site of `c` (L38833), on the premises of
`eventually_oneStepConstraint_pairStepField_configPairConj`. -/
theorem eventually_contourLog_pairStepField_configPairConj (k : ℕ)
    {Q : Pair ι (Fin 2) (BareSite ι L N K)} (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    {c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι}
    (hit : ∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
      complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l))
    (hV : pairStepField L N K k Q ∈
      complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c)
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
    ∀ᶠ 𝒜 : Form ι (Fin 2) (ι → ZMod (L * towerSize L N (K - (k + 1)))) in 𝓝 0,
      contourLog L _ (pairStepField L N K k (configPairConj Q)) (formStar (Fin 2) _ 𝒜) c.site m =
        star (contourLog L _ (pairStepField L N K k Q) 𝒜 c.site m) := by
  filter_upwards [eventually_contourLog_unitsConjHom_formStar_of_readLinks _
    (fun l hl ↦ det_coe_pairStepField_eq_one k hQ (hit l hl)) hV hm] with 𝒜 h
  rw [contourLog_congr_readLinks
    (fun l hl ↦ pairStepField_configPairConj_apply k hQ (hit l hl)) _ hm, h]

/-- **The fluctuation parts of the regional tower at a special pair `Q` and at `Θ Q` are
adjoint-conjugate** (eq:cv-form, L31387–31393) where the local maps exist: the complex iterates of
the regional tower at its tops (`htop`) and its physical constraint near `0` (`hphys`) — the first
two clauses of `regionalFormDefined` — and, at every coarse link whose pivot is a bond of
`χ = 𝔛(Θ)`, the iterate at the read links and `𝒪′_c` for the block field (`hloc`, local; the third
clause of `regionalFormDefined` asks this at every link of the step). The background systems are
adjoint-conjugate (`backgroundSystemIn_isSchwarzPair_of_det`), `𝖩` intertwines the adjoint and
`𝖣^{(2)}` is adjoint-conjugate (`restrictedSecondCorrection_formStar_of_eventually`). -/
theorem regionalCorrection_configPairConj_of_det (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    {Q : Pair ι (Fin 2) (BareSite ι L N K)} (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (htop : ∀ y : TopIndex ι L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
      finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩)
    (hphys : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
          tracelessSubmodule (Fin 2)),
      physicalConstraintDefined L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) A)
    (hloc : ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι,
      pivotLink L _ c ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
        (regionalCoarseSites L N K k 𝔐 R₁ Ξ) →
      (∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
          (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) ∧
      pairStepField L N K k Q ∈
        complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c)
    (f : ↥(blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) → tracelessSubmodule (Fin 2)) :
    regionalCorrection L N K k 𝔐 R₁ Ξ (configPairConj Q) (formStar (Fin 2) _ f) =
      formStar (Fin 2) _ (regionalCorrection L N K k 𝔐 R₁ Ξ Q f) := by
  unfold regionalCorrection
  have hS := backgroundSystemIn_isSchwarzPair_of_det L (towerSize L N (K - k)) k
    (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
    (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)
    (fun l ↦ Q.1 (castLink _ (towerSize L N K) l), fun l ↦ Q.2 (castLink _ (towerSize L N K) l))
    (fun _ ↦ hQ _) htop hphys
  exact fluctuationCorrection_formStar hS
    (topRowExtension_formStar (reducedRows L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))) _)
    (restrictedSecondCorrection_formStar_of_eventually (L := L)
      (N := towerSize L N (K - (k + 1))) _ fun c hc ↦
        eventually_oneStepConstraint_pairStepField_configPairConj k hQ (hloc c hc).1
          (hloc c hc).2) f

/-- **The regional fluctuation forms at a special pair `Q` and at `Θ Q` are conjugate**
(L31394–31400): `T_Y(Θ Q)(B₁⋆, B₂⋆) = conj T_Y(Q)(B₁, B₂)` where the local maps exist — the
first two clauses of `regionalFormDefined` (`htop`, `hphys`) and, at every coarse link `c` whose
double block meets `χ = 𝔛(Θ)`, whose pivot lies in `χ` or whose site lies in `Θ′`, the iterate at
the read links of `c` and `𝒪′_c` for the block field (`hloc`, local)
(`regionalCorrection_configPairConj_of_det`, `fluctuationFormOn_formStar_of_eventually`). -/
theorem regionalForm_configPairConj_of_det [Nonempty ι] (k 𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K))
    {Q : Pair ι (Fin 2) (BareSite ι L N K)} (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (htop : ∀ y : TopIndex ι L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
      finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩)
    (hphys : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
          tracelessSubmodule (Fin 2)),
      physicalConstraintDefined L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) A)
    (hloc : ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι,
      ((∃ l ∈ doubleBlockLinks L _ c, l ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) ∨
        pivotLink L _ c ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ) ∨
        c.site ∈ regionalCoarseSites L N K k 𝔐 R₁ Ξ) →
      (∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
          (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) ∧
      pairStepField L N K k Q ∈
        complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c)
    (B₁ B₂ : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) →
        tracelessSubmodule (Fin 2)) :
    regionalForm L N K k 𝔐 R₁ Ξ (configPairConj Q) (formStar (Fin 2) _ B₁)
        (formStar (Fin 2) _ B₂) =
      conj (regionalForm L N K k 𝔐 R₁ Ξ Q B₁ B₂) := by
  unfold regionalForm
  have h := fluctuationFormOn_formStar_of_eventually (L := L) (N := towerSize L N (K - (k + 1)))
    (V := pairStepField L N K k Q) (V' := pairStepField L N K k (configPairConj Q))
    (regionalCoarseSites L N K k 𝔐 R₁ Ξ)
    (blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ))
    (regionalCorrection_configPairConj_of_det k 𝔐 R₁ Ξ hQ htop hphys
      fun c hc ↦ hloc c (Or.inr (Or.inl hc)))
    ((blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _))
    (fun c hc ↦ eventually_oneStepConstraint_pairStepField_configPairConj k hQ
      (hloc c (Or.inl (hc.elim fun b hb ↦ ⟨b.1, hb.2, Finset.mem_subtype.1 hb.1⟩))).1
      (hloc c (Or.inl (hc.elim fun b hb ↦ ⟨b.1, hb.2, Finset.mem_subtype.1 hb.1⟩))).2)
    (fun y hy _ hm ↦ eventually_contourLog_pairStepField_configPairConj k hQ
      (c := ⟨y, Classical.arbitrary ι⟩)
      (hloc ⟨y, Classical.arbitrary ι⟩ (Or.inr (Or.inr hy))).1
      (hloc ⟨y, Classical.arbitrary ι⟩ (Or.inr (Or.inr hy))).2 (Finset.mem_of_mem_erase hm))
    B₁ B₂
  convert h using 5

/-- **The kernels of the regional forms at a special pair `Q` and at `Θ Q` are conjugate** in a
real colour basis (L37460–37462; the colour vectors are self-adjoint), on the premises of
`regionalForm_configPairConj_of_det`. -/
theorem regionalFormMatrix_configPairConj_of_det [Nonempty ι] {κ : Type*}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2))) (k 𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K))
    {Q : Pair ι (Fin 2) (BareSite ι L N K)} (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (htop : ∀ y : TopIndex ι L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)), ∃ μ : ι,
      finestComplexAverageDefined L (towerSize L N (K - k)) k y.1
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) ⟨y.2.1, μ⟩)
    (hphys : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0)) →
          tracelessSubmodule (Fin 2)),
      physicalConstraintDefined L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
        (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) A)
    (hloc : ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι,
      ((∃ l ∈ doubleBlockLinks L _ c, l ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) ∨
        pivotLink L _ c ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ) ∨
        c.site ∈ regionalCoarseSites L N K k 𝔐 R₁ Ξ) →
      (∀ l ∈ blockAverageReadLinks L (towerSize L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) L N (K - k) k
          (fun l ↦ Q.1 (castLink _ (towerSize L N K) l)) (castLink _ (towerSize L N (K - k)) l)) ∧
      pairStepField L N K k Q ∈
        complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) L (towerSize L N (K - (k + 1))) c) :
    regionalFormMatrix L N K β k 𝔐 R₁ Ξ (configPairConj Q) =
      (regionalFormMatrix L N K β k 𝔐 R₁ Ξ Q).map (starRingEnd ℂ) := by
  ext i j
  rw [Matrix.map_apply]
  have hv (i : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) :
      formStar (Fin 2) _ (fun y : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
          (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) ↦
          if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0) =
        fun y ↦ if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0 := by
    funext y
    rw [formStar_apply]
    split_ifs
    · exact Subtype.ext (β i.2).2.1.star_eq
    · simp
  unfold regionalFormMatrix
  conv_lhs => rw [← hv i, ← hv j]
  exact regionalForm_configPairConj_of_det k 𝔐 R₁ Ξ hQ htop hphys hloc _ _

end SpecialRegional

/-! ### The normalizer forms -/

section Normalizer

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- **The normalizer forms are conjugation real at `P₀ = (𝟏, 0)`** — the form-level input of the
reality clause of (II-45-65) (YM3_main L59285–59286, "The real logarithm series and the real pivot
value give reality"; lgt's `normalizerConstant_conj` derives `𝗇^{(k+1)}(X, b) ∈ ℝ` from it):
`conj 𝖠_Y(P₀) = 𝖠_Y(P₀)` for every construction data `D`, torus `N`, depth `K`, real colour basis
`β`, level `k` and coarse region `Y` of level `k + 1`. The block field of `P₀` is flat, the
background system of the maximal tower over `Y` at `P₀` is Schwarz-symmetric, every one-step
operator at the flat field intertwines the adjoint, and the colour vectors are self-adjoint. -/
theorem normalizerForm_one_zero_map_conj (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ)
    [NeZero N] (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (Y : Region ι D.L N K D.M (k + 1)) :
    (normalizerForm D N K β k (1, 0) Y).map (starRingEnd ℂ) =
      normalizerForm D N K β k (1, 0) Y := by
  unfold normalizerForm
  rw [pairAtPreviousLevel_one_zero]
  exact regionalFormMatrix_one_zero_map_conj _ _ _ _ _ _ _ _

/-- **The normalizer-form conjunct of the lgt leaf
`exists_constructionData_historyDecomposition_coefficientBound`, verbatim** (the reality input of
II-192-21, L59285–59286, at `d = 3`, `G = SU(2)`, the Pauli basis and the tori `2 L^m`): for every
construction data and every step `j`, every normalizer form `𝖠_Y(P₀)` is conjugation real. -/
theorem normalizerForm_pauliTracelessBasis_one_zero_map_conj
    (D : ConstructionData (Fin 3) (Fin 2)) (m K j : ℕ) [NeZero D.L] [NeZero (2 * D.L ^ m)] :
    ∀ Y : Finset (Fin 3 → ZMod (cubeCount (towerSize D.L (2 * D.L ^ m) K) D.M D.L (j + 1))),
      (normalizerForm D (2 * D.L ^ m) K Matrix.pauliTracelessBasis j (1, 0) Y).map
          (starRingEnd ℂ) =
        normalizerForm D (2 * D.L ^ m) K Matrix.pauliTracelessBasis j (1, 0) Y :=
  fun Y ↦ normalizerForm_one_zero_map_conj D _ K _ j Y

omit [LinearOrder ι] [Fintype κ] [DecidableEq κ] in
/-- The level-`k` reading commutes with `Θ` (it scales the current by the real `L^{-d}`). -/
theorem pairAtPreviousLevel_configPairConj {X : Type*} (L' : ℕ) (Q : Pair ι n X) :
    pairAtPreviousLevel L' (configPairConj Q) = configPairConj (pairAtPreviousLevel L' Q) := by
  refine Prod.ext rfl (funext fun l ↦ ?_)
  simp [pairAtPreviousLevel, configPairConj, star_smul]

omit [Fintype κ] [DecidableEq κ] in
open Classical in
/-- **The normalizer forms at a special pair `Q` and at `Θ Q` are conjugate** (II-44,
L38433–38444, the forms whose bond terms II-44-37 makes conjugation real, L38453–38457):
`𝖠_Y(Θ Q) = conj 𝖠_Y(Q)` for an `SL(2, ℂ)`-valued configuration where the local maps of the
maximal tower over `Y` exist (L19288–19290): the premises of
`regionalFormMatrix_configPairConj_of_det` at `Ξ = Ω₀(Y)`, the construction's `𝔐` and
`R₁ = L^{r₁'}` (they read only the configuration, which the level-`k` reading
`pairAtPreviousLevel` keeps, `pairAtPreviousLevel_configPairConj`). -/
theorem normalizerForm_configPairConj_of_det [Nonempty ι] (D : ConstructionData ι (Fin 2))
    [NeZero D.L] (N K : ℕ) [NeZero N] (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    (k : ℕ) (Y : Region ι D.L N K D.M (k + 1)) {Q : Pair ι (Fin 2) (BareSite ι D.L N K)}
    (hQ : ∀ l, (Q.1 l : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (htop : ∀ y : TopIndex ι D.L (towerSize D.L N (K - k)) k
        (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
          (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))), ∃ μ : ι,
      finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k y.1
        (fun l ↦ Q.1 (castLink _ (towerSize D.L N K) l)) ⟨y.2.1, μ⟩)
    (hphys : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
        (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
          (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
          tracelessSubmodule (Fin 2)),
      physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
        (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
          (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
        (fun l ↦ Q.1 (castLink _ (towerSize D.L N K) l)) A)
    (hloc : ∀ c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι,
      ((∃ l ∈ doubleBlockLinks D.L _ c, l ∈ blockIncidentLinks D.L (towerSize D.L N (K - (k + 1)))
          (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))) ∨
        pivotLink D.L _ c ∈ blockIncidentLinks D.L (towerSize D.L N (K - (k + 1)))
          (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
            (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) ∨
        c.site ∈ regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
          (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) →
      (∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
          (fun l ↦ Q.1 (castLink _ (towerSize D.L N K) l))
          (castLink _ (towerSize D.L N (K - k)) l)) ∧
      pairStepField D.L N K k Q ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ) D.L
        (towerSize D.L N (K - (k + 1))) c) :
    normalizerForm D N K β k (configPairConj Q) Y =
      (normalizerForm D N K β k Q Y).map (starRingEnd ℂ) := by
  unfold normalizerForm
  rw [pairAtPreviousLevel_configPairConj]
  exact regionalFormMatrix_configPairConj_of_det β k D.𝔐 (D.L ^ D.r₁') _
    (Q := pairAtPreviousLevel D.L Q) hQ htop hphys hloc

end Normalizer

end LatticeGauge.LargeField
