/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisSlabInsertion
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctionalGrowth
public import GibbsMeasure.Model.AbelianGauge.MirrorChessboard

/-!
# The truncations of the admissible products

For an open set `U` with finitely many plaquettes and `F ∈ 𝒜_Γ(U)` ([QED3,
eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565), the truncation at height `R`

  `F^{(R)}(Â) = 1{|dÂ_σ| ≤ R, σ ∈ U^{(2)}} F(Â)` (`curvatureTrunc`)

stays in `𝒜_Γ(U)` (`curvatureTrunc_mem_admissible`): the indicator is a bounded Borel function of
the finitely many curvatures at the plaquettes of `U`, and `𝒜_Γ(U)` is a module over these
multipliers (`curvature_smul_mem_admissible`). The truncations agree with `F` at every potential
for large `R` (`eventually_curvatureTrunc_eq`). On a quotient `p : ℤⁿ⁺¹ → X` the evaluation of
the truncation is the truncation of the evaluation in the field strength
(`quotRead_curvatureTrunc`); for bounded `U` the evaluation has measurable coefficients
(`measurable_repr_quotRead_of_mem_admissible`, at the Borel lift of a cube containing `U`) and the
growth of its box factors ([QED3, eq:slab-box-growth], L1484–1487:
`exists_weightedCoeffNorm_quotRead_le_of_mem_admissible`), so the truncations have bounded
coefficients on the quotient (`exists_norm_repr_quotRead_curvatureTrunc_le`).

**Dominated convergence for products** (`tendsto_chamberFunctional_prod_of_growth`): even
insertions `Y_{R,i}` of one growth `C e^{(1/2 - ε) ∑_{σ ∈ W_i} F_σ²}` on pairwise disjoint sets of
plaquettes `W_i`, eventually equal to `Y_i` at every configuration, have
`Z_𝕋[∏_i Y_{R,i}] → Z_𝕋[∏_i Y_i]`. For admissible products of sets `U_i` whose plaquettes the
quotient carries injectively onto disjoint images (the open cells of a torus), the truncations
converge (`tendsto_chamberFunctional_prod_quotRead_curvatureTrunc`): the limit lemma by which the
statements proved for the truncated products, with bounded coefficients, pass to `𝒜(Q_κ)`.

**The bridge to the bounded local class** (`isLocalIns_quotRead_curvatureTrunc`): for `F ∈ 𝒜_Γ(U)`
with the cells of `U` in a box of a separating frame, the evaluation of `F^{(R)}` is a local even
insertion (`AffineSignedPerm.IsLocalIns`: bounded measurable coefficients) on the torus image of
the box, the class of the chessboard estimates of the diagonal frame
(`diagTorusCellLocal_shiftAut_of_isLocalIns`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), §`subsec:slab-local`.
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Filter Topology CubicalCochain CubicalCell Set ExteriorAlgebra

namespace AbelianGauge

/-! ### The truncation on the covering lattice -/

section Cover

variable {n : ℕ} {s : Type*} [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The truncation at height `R` on the plaquettes `P`**: `1{|dÂ_σ| ≤ R, σ ∈ P} F(Â)`. -/
def curvatureTrunc {E : Type*} [Zero E]
    (P : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))) (R : ℝ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) → E) :
    (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) → E :=
  {Â | ∀ σ ∈ P, |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R}.indicator F

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
theorem curvatureTrunc_eq_smul
    (P : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))) (R : ℝ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    curvatureTrunc P R F = fun Â ↦
      ({F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ |
        ∀ σ ∈ P, |F' σ| ≤ R}.indicator (fun _ ↦ (1 : ℂ))
          (coboundary (fun i ↦ Pi.single i 1) 1 Â)) • F Â := by
  funext Â
  by_cases h : ∀ σ ∈ P, |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R
  · rw [curvatureTrunc, indicator_of_mem (show Â ∈ {Â | ∀ σ ∈ P,
      |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R} from h), indicator_of_mem (show
        coboundary (fun i ↦ Pi.single i 1) 1 Â ∈ {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1))
          (1 + 1) → ℝ | ∀ σ ∈ P, |F' σ| ≤ R} from h), one_smul]
  · rw [curvatureTrunc, indicator_of_notMem (show Â ∉ {Â | ∀ σ ∈ P,
      |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R} from h), indicator_of_notMem (show
        coboundary (fun i ↦ Pi.single i 1) 1 Â ∉ {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1))
          (1 + 1) → ℝ | ∀ σ ∈ P, |F' σ| ≤ R} from h), zero_smul]

/-- **The admissible products are a module over the curvature multipliers**: for a bounded Borel
function `Φ'` of the curvatures at finitely many plaquettes of `U`, `Â ↦ Φ'(dÂ) F(Â)` is in
`𝒜_Γ(U)` with `F` ([QED3, eq:slab-admissible-product]: the product of the bosonic factors is one
bosonic factor). -/
theorem curvature_smul_mem_admissible {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    {Φ' : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ}
    {P' : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))}
    (hP' : ∀ σ ∈ P', cellSet σ ⊆ U) (hΦ' : ∀ F F', (∀ σ ∈ P', F σ = F' σ) → Φ' F = Φ' F')
    (hm' : Measurable Φ') (hb' : ∃ K, ∀ F, ‖Φ' F‖ ≤ K) :
    (fun Â ↦ Φ' (coboundary (fun i ↦ Pi.single i 1) 1 Â) • F Â) ∈ admissible s r Γ U := by
  classical
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, ⟨K, hK⟩, rfl⟩ := hF
    obtain ⟨K', hK'⟩ := hb'
    refine Submodule.subset_span ⟨k, y, ρ, G, fun F ↦ Φ' F * Φ F, P' ∪ P, hBU, hE, hG,
      fun σ hσ ↦ ?_, fun F F' h ↦ ?_, hm'.mul hm, ⟨K' * K, fun F ↦ ?_⟩, ?_⟩
    · rcases Finset.mem_union.1 hσ with h | h
      exacts [hP' σ h, hP σ h]
    · dsimp only
      rw [hΦ' F F' fun σ hσ ↦ h σ (Finset.mem_union_left _ hσ),
        hΦ F F' fun σ hσ ↦ h σ (Finset.mem_union_right _ hσ)]
    · rw [norm_mul]
      exact mul_le_mul (hK' F) (hK F) (norm_nonneg _) ((norm_nonneg _).trans (hK' F))
    · funext Â
      simp only [smul_smul]
  | zero =>
    convert (admissible s r Γ U).zero_mem using 1
    funext Â
    simp
  | add F F' _ _ h h' =>
    convert add_mem h h' using 1
    funext Â
    simp only [Pi.add_apply, smul_add]
  | smul a F _ h =>
    convert Submodule.smul_mem _ a h using 1
    funext Â
    simp only [Pi.smul_apply, smul_comm a]

/-- **The truncations of an admissible product are admissible** ([QED3,
eq:slab-admissible-product]): for `U` with finitely many plaquettes, `1{|dÂ_σ| ≤ R, σ ∈ U^{(2)}}` is
a bounded Borel function of finitely many curvatures at plaquettes contained in `U`. -/
theorem curvatureTrunc_mem_admissible {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} (hU : (cellsIn U (1 + 1)).Finite)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U) (R : ℝ) :
    curvatureTrunc (cellsIn U (1 + 1)) R F ∈ admissible s r Γ U := by
  rw [curvatureTrunc_eq_smul]
  have hS : MeasurableSet {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ |
      ∀ σ ∈ cellsIn U (1 + 1), |F' σ| ≤ R} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun σ ↦ ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply σ)) measurable_const
  refine curvature_smul_mem_admissible hF (P' := hU.toFinset)
    (fun σ hσ ↦ (hU.mem_toFinset.1 hσ)) (fun F F' h ↦ ?_) (measurable_const.indicator hS)
    ⟨1, fun F ↦ ?_⟩
  · have hiff : F ∈ {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ |
        ∀ σ ∈ cellsIn U (1 + 1), |F' σ| ≤ R} ↔ F' ∈ {F' : CubicalCell (Fin (n + 1) → ℤ)
          (Fin (n + 1)) (1 + 1) → ℝ | ∀ σ ∈ cellsIn U (1 + 1), |F' σ| ≤ R} :=
      forall₂_congr fun σ hσ ↦ by rw [h σ (hU.mem_toFinset.2 hσ)]
    by_cases hF : F ∈ {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ |
        ∀ σ ∈ cellsIn U (1 + 1), |F' σ| ≤ R}
    · rw [indicator_of_mem hF, indicator_of_mem (hiff.1 hF)]
    · rw [indicator_of_notMem hF, indicator_of_notMem (mt hiff.2 hF)]
  · by_cases hF : F ∈ {F' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ |
        ∀ σ ∈ cellsIn U (1 + 1), |F' σ| ≤ R}
    · rw [indicator_of_mem hF, norm_one]
    · rw [indicator_of_notMem hF, norm_zero]
      exact zero_le_one

/-- **The truncations exhaust**: for finitely many plaquettes `P`, `F^{(R)}(Â) = F(Â)` for all
large `R`. -/
theorem eventually_curvatureTrunc_eq {E : Type*} [Zero E]
    {P : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))} (hP : P.Finite)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) → E)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    ∀ᶠ R : ℕ in atTop, curvatureTrunc P R F Â = F Â := by
  have := hP.to_subtype
  refine (eventually_forall_abs_le (fun Â (σ : P) ↦ coboundary (fun i ↦ Pi.single i 1) 1 Â σ)
    Â).mono fun R hR ↦ ?_
  exact indicator_of_mem (show Â ∈ {Â | ∀ σ ∈ P,
    |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ (R : ℝ)} from fun σ hσ ↦ hR ⟨σ, hσ⟩) F

end Cover

/-! ### The truncation on a quotient -/

section Quot

variable {n : ℕ} {s : Type*} [Fintype s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {X : Type*} [AddCommGroup X]
  [Fintype X]

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The evaluation of a truncation is the truncation of the evaluation**: on `p : ℤⁿ⁺¹ → X`,
`ι_p F^{(R)}(c) = 1{|F_{p σ}(c)| ≤ R, σ ∈ P} ι_p F(c)`. -/
theorem quotRead_curvatureTrunc (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}
    (P : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))) (R : ℝ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (curvatureTrunc P R F) c =
      {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
        ∀ σ ∈ P, |fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R}.indicator (quotRead p r F) c := by
  have hε : IsLiftOn p c univ univ (Classical.epsilon (IsLiftOn p c univ univ)) :=
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c)
  have hd : ∀ σ, coboundary (fun i ↦ Pi.single i 1) 1 (Classical.epsilon (IsLiftOn p c univ univ))
      σ = fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩ := fun σ ↦ hε.2 σ (mem_univ σ)
  change coverQuot p (curvatureTrunc P R F (Classical.epsilon (IsLiftOn p c univ univ))) = _
  by_cases h : ∀ σ ∈ P, |fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R
  · rw [indicator_of_mem (show c ∈ {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
      ∀ σ ∈ P, |fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R} from h), curvatureTrunc,
      indicator_of_mem (show Classical.epsilon (IsLiftOn p c univ univ) ∈ {Â | ∀ σ ∈ P,
        |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R} from fun σ hσ ↦ by
          rw [hd σ]
          exact h σ hσ)]
    rfl
  · rw [indicator_of_notMem (show c ∉ {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
      ∀ σ ∈ P, |fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R} from h), curvatureTrunc,
      indicator_of_notMem (show Classical.epsilon (IsLiftOn p c univ univ) ∉ {Â | ∀ σ ∈ P,
        |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R} from fun h' ↦ h fun σ hσ ↦ by
          rw [← hd σ]
          exact h' σ hσ), map_zero]

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The truncations of the evaluation exhaust**: `ι_p F^{(R)}(c) = ι_p F(c)` for large `R`. -/
theorem eventually_quotRead_curvatureTrunc_eq (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}
    {P : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))} (hP : P.Finite)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ∀ᶠ R : ℕ in atTop, quotRead p r (curvatureTrunc P R F) c = quotRead p r F c :=
  (eventually_curvatureTrunc_eq hP F (Classical.epsilon (IsLiftOn p c univ univ))).mono
    fun _ hR ↦ congrArg (coverQuot p) hR

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The evaluation of an admissible product of a bounded set has measurable coefficients**: it
is the value at the Borel lift of the data on a cube containing the set (`boxDataLift`,
`quotRead_eq_of_isLiftOn_cellsIn`). -/
theorem measurable_repr_quotRead_of_mem_admissible {r : ℝ} (hr : 0 < r)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    {y : Fin (n + 1) → ℝ} {δ : ℝ} (hU : U ⊆ cube y δ) (p : (Fin (n + 1) → ℤ) →+ X)
    (T : Finset (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)) :
    Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (quotRead p r F c) T := by
  have : Fact (0 < r) := ⟨hr⟩
  have h (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) : quotRead p r F c =
      coverQuot p (F (boxDataLift r p coordFrame (fun μ ↦ 2 * ⌈y μ - δ⌉ - 1)
        (fun μ ↦ 2 * ⌊y μ + δ⌋ + 1) (phase _ r 1 c, fieldStrength _ r 1 c))) :=
    quotRead_eq_of_isLiftOn_cellsIn hr.ne' hF p
      ((isLiftOn_boxDataLift (fun x i ↦ map_add p x _) _ _ _ c).mono (subset_univ _)
        ((cellsIn_mono hU (1 + 1)).trans (cellsIn_cube_eq_boxCells _ _ _).subset))
  simp only [h]
  exact (measurable_repr_apply_of_mem_admissible hF (coverQuot p) T).comp
    ((measurable_boxDataLift _ coordFrame_separates _ _).comp
      (measurable_phase.prodMk measurable_fieldStrength))

/-- **The growth of the evaluation of an admissible product** ([QED3, eq:slab-box-growth],
QED3.tex 31a47c5 L1484–1487, of the box factors, over the plaquettes of `U`): for `U` with
finitely many plaquettes, `‖ι_p F(c)‖₁ ≤ C e^{(1/2 - ε) ∑_{σ ∈ U^{(2)}} F_{p σ}(c)²}`. -/
theorem exists_weightedCoeffNorm_quotRead_le_of_mem_admissible {r : ℝ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (hU : (cellsIn U (1 + 1)).Finite) (p : (Fin (n + 1) → ℤ) →+ X) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (quotRead p r F c) ≤
          C * Real.exp ((1 / 2 - ε) * ∑ᶠ σ ∈ cellsIn U (1 + 1),
            fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩ ^ 2) := by
  obtain ⟨C, ε, hC, hε, hε', h⟩ :=
    exists_weightedCoeffNorm_apply_le_of_mem_admissible hF hU (coverQuot (s := s) p)
  refine ⟨C, ε, hC, hε, hε', fun c ↦ ?_⟩
  have hl : IsLiftOn p c univ univ (Classical.epsilon (IsLiftOn p c univ univ)) :=
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c)
  refine (h (Classical.epsilon (IsLiftOn p c univ univ))).trans_eq ?_
  refine congrArg (fun x ↦ C * Real.exp ((1 / 2 - ε) * x)) (finsum_mem_congr rfl fun σ _ ↦ ?_)
  rw [hl.2 σ (mem_univ σ)]

/-- **The truncations have bounded coefficients on the quotient**: for `U` with finitely many
plaquettes, `|(ι_p F^{(R)}(c))_S| ≤ K` for all configurations `c`. -/
theorem exists_norm_repr_quotRead_curvatureTrunc_le {r : ℝ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (hU : (cellsIn U (1 + 1)).Finite) (p : (Fin (n + 1) → ℤ) →+ X) (R : ℝ) :
    ∃ K, ∀ (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) S,
      ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
        (quotRead p r (curvatureTrunc (cellsIn U (1 + 1)) R F) c) S‖ ≤ K := by
  obtain ⟨C, ε, hC, -, hε', h⟩ := exists_weightedCoeffNorm_quotRead_le_of_mem_admissible hF hU p
  refine ⟨C * Real.exp ((1 / 2 - ε) * (hU.toFinset.card * R ^ 2)), fun c S ↦ ?_⟩
  rw [quotRead_curvatureTrunc, repr_indicator_apply]
  by_cases hc : c ∈ {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
      ∀ σ ∈ cellsIn U (1 + 1), |fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R}
  · rw [indicator_of_mem hc]
    refine (norm_repr_le_weightedCoeffNorm _ S).trans ((h c).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
        (by linarith))) hC))
    rw [finsum_mem_eq_finite_toFinset_sum _ hU]
    refine (Finset.sum_le_sum fun σ hσ ↦ sq_le_sq.2 ((hc σ (hU.mem_toFinset.1 hσ)).trans
      (le_abs_self _))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  · rw [indicator_of_notMem hc, norm_zero]
    exact mul_nonneg hC (Real.exp_pos _).le

end Quot

/-! ### Sums over disjoint and injective images -/

/-- **Disjoint indicators**: `∑_j ∑_y 1_{W_j}(y) f(y) ≤ ∑_y f(y)` for pairwise disjoint `W_j` and
`f ≥ 0`. -/
theorem sum_sum_indicator_le_of_pairwise_disjoint {κ Y : Type*} [Fintype Y] (t : Finset κ)
    {W : κ → Set Y} (hW : Pairwise fun j j' ↦ Disjoint (W j) (W j')) {f : Y → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∑ j ∈ t, ∑ y, (W j).indicator f y ≤ ∑ y, f y := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h : ∃ j ∈ t, y ∈ W j
  · obtain ⟨j, hj, hy⟩ := h
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ indicator_of_notMem
      (fun hy' ↦ Set.disjoint_left.1 (hW hj') hy' hy) f) (fun h ↦ absurd hj h),
      indicator_of_mem hy]
  · rw [Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hy ↦ h ⟨j, hj, hy⟩) f]
    exact hf y

/-- **A finite sum along an injective map** is the sum of the indicator of the image. -/
theorem finsum_mem_comp_eq_sum_indicator_image {α Y : Type*} [Fintype Y] {A : Set α}
    (hA : A.Finite) {π : α → Y} (hπ : InjOn π A) (f : Y → ℝ) :
    ∑ᶠ a ∈ A, f (π a) = ∑ y, (π '' A).indicator f y := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, ← Finset.sum_image fun a ha b hb h ↦
    hπ (hA.mem_toFinset.1 ha) (hA.mem_toFinset.1 hb) h,
    ← Finset.sum_indicator_subset f (Finset.subset_univ _), Finset.coe_image, hA.coe_toFinset]

/-- One positive constant below finitely many positive constants and `1/2`. -/
theorem exists_pos_le_half_forall_le {κ : Type*} [Finite κ] {ε : κ → ℝ} (h : ∀ j, 0 < ε j) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ j, ε₀ ≤ ε j := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨(insert (1 / 2) (Finset.univ.image ε)).min' (Finset.insert_nonempty _ _),
    (Finset.lt_min'_iff _ _).2 fun x hx ↦ ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun j ↦ Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ j)))⟩
  rcases Finset.mem_insert.1 hx with rfl | hx
  · norm_num
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact h j

end AbelianGauge


namespace AffineSignedPerm

/-! ### Dominated convergence for products on disjoint plaquettes -/

section Products

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **Dominated convergence for products of insertions on disjoint plaquettes**: for even
insertions `Y_{i,j}` with measurable coefficients of one growth
`‖Y_{i,j}(c)‖₁ ≤ C e^{(1/2 - ε) ∑_{σ ∈ W_j} F_σ(c)²}`, `0 < ε ≤ 1/2`, on pairwise disjoint sets
of plaquettes `W_j`, eventually equal to `Y_j` at every configuration along a countably
generated filter, `Z_𝕋[∏_j Y_{i,j}] → Z_𝕋[∏_j Y_j]`. -/
theorem tendsto_chamberFunctional_prod_of_growth (hr : 0 < r) {ι κ : Type*} [Fintype κ]
    {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → κ → ConfigEven s p r}
    {Y₀ : κ → ConfigEven s p r}
    (hm : ∀ᶠ i in l, ∀ j S, Measurable fun c ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (Y i j c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) S)
    {W : κ → Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    (hW : Pairwise fun j j' ↦ Disjoint (W j) (W j')) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2)
    (hb : ∀ᶠ i in l, ∀ j c, weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
      (Y i j c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ≤
        C * Real.exp ((1 / 2 - ε) *
          ∑ σ, (W j).indicator (fun σ ↦ AbelianGauge.fieldStrength _ r 1 c σ ^ 2) σ))
    (hlim : ∀ c j, ∀ᶠ i in l, Y i j c = Y₀ j c) :
    Tendsto (fun i ↦ AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦
        ((∏ j, Y i j) c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))))
      l (𝓝 (AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦
        ((∏ j, Y₀ j) c :
          ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))))) := by
  have hw : (0 : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℝ) ≤ fun _ ↦ 1 :=
    fun _ ↦ zero_le_one
  refine AbelianGauge.tendsto_chamberFunctional_of_tendsto_repr p γ w ρ M τ hr
    (C := C ^ Fintype.card κ) ?_ hε ?_ fun c S ↦ ?_
  · filter_upwards [hm] with i hi
    intro S
    simp only [Finset.prod_apply]
    exact measurable_repr_coe_prod Finset.univ (fun j c ↦ Y i j c) (fun j _ ↦ hi j) S
  · filter_upwards [hb] with i hi
    intro c S
    rw [Finset.prod_apply]
    refine (norm_repr_le_weightedCoeffNorm _ S).trans ((weightedCoeffNorm_coe_prod_le _ _).trans
      ((Finset.prod_le_prod₀ (fun j _ ↦ weightedCoeffNorm_nonneg hw _) fun j _ ↦ hi j c).trans ?_))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (AbelianGauge.sum_sum_indicator_le_of_pairwise_disjoint _ hW fun _ ↦ sq_nonneg _)
        (by linarith))) (pow_nonneg hC _)
  · refine tendsto_const_nhds.congr' ((eventually_all.2 fun j ↦ hlim c j).mono fun i hi ↦ ?_)
    simp only [Finset.prod_apply, hi]

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The truncations of admissible products converge in the functional**: the limit by which a
statement proved for the truncated products `F_j^{(R)}` (bounded coefficients) passes to
`F_j ∈ 𝒜_{Γ_j}(U_j)` ([QED3, eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565, box factors
of growth eq:slab-box-growth L1484–1487). For bounded `U_j` whose plaquettes `p` carries
injectively onto disjoint images (the open cells of a torus), and even insertions `Y_{R,j}`,
`Y_j` reading `ι_p F_j^{(R)}`, `ι_p F_j`: `Z_𝕋[∏_j Y_{R,j}] → Z_𝕋[∏_j Y_j]` as `R → ∞`. -/
theorem tendsto_chamberFunctional_prod_quotRead_curvatureTrunc (hr : 0 < r) {κ : Type*}
    [Fintype κ] {Γ : κ → AddSubgroup (Fin (n + 1) → ℤ)} {U : κ → Set (Fin (n + 1) → ℝ)}
    {F : κ → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (AbelianGauge.CoverGen n s →₀ ℂ)}
    (hF : ∀ j, F j ∈ AbelianGauge.admissible s r (Γ j) (U j)) {y : κ → Fin (n + 1) → ℝ}
    {δ : κ → ℝ} (hU : ∀ j, U j ⊆ cube (y j) (δ j))
    (hinj : InjOn (fun x : (_ : κ) × CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) ↦
      (⟨p x.2.site, x.2.dirs⟩ : CubicalCell X (Fin (n + 1)) (1 + 1)))
        {x | x.2 ∈ cellsIn (U x.1) (1 + 1)})
    {Y : ℕ → κ → ConfigEven s p r} (hY : ∀ R j c,
      (Y R j c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
        AbelianGauge.quotRead p r (AbelianGauge.curvatureTrunc (cellsIn (U j) (1 + 1)) R (F j)) c)
    {Y₀ : κ → ConfigEven s p r} (hY₀ : ∀ j c,
      (Y₀ j c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
        AbelianGauge.quotRead p r (F j) c) :
    Tendsto (fun R : ℕ ↦ AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦
        ((∏ j, Y R j) c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))))
      atTop (𝓝 (AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦
        ((∏ j, Y₀ j) c :
          ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))))) := by
  have hw : (0 : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℝ) ≤ fun _ ↦ 1 :=
    fun _ ↦ zero_le_one
  have hfin : ∀ j, (cellsIn (U j) (1 + 1)).Finite := fun j ↦
    (finite_boxCells_coordFrame _ _ _).subset
      ((cellsIn_mono (hU j) (1 + 1)).trans (cellsIn_cube_eq_boxCells _ _ _).subset)
  choose C ε hC hε hε' hb using fun j ↦
    AbelianGauge.exists_weightedCoeffNorm_quotRead_le_of_mem_admissible (r := r) (hF j) (hfin j) p
  obtain ⟨ε₀, hε₀, hε₀', hε₀j⟩ := AbelianGauge.exists_pos_le_half_forall_le hε
  have hπ : ∀ j, InjOn (fun σ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) ↦
      (⟨p σ.site, σ.dirs⟩ : CubicalCell X (Fin (n + 1)) (1 + 1))) (cellsIn (U j) (1 + 1)) :=
    fun j σ hσ σ' hσ' h ↦ eq_of_heq (Sigma.mk.inj_iff.1
      (hinj (show (⟨j, σ⟩ : (_ : κ) × CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)) ∈
        {x | x.2 ∈ cellsIn (U x.1) (1 + 1)} from hσ) (show (⟨j, σ'⟩ : (_ : κ) ×
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)) ∈
            {x | x.2 ∈ cellsIn (U x.1) (1 + 1)} from hσ') h)).2
  refine tendsto_chamberFunctional_prod_of_growth p γ w ρ M τ hr
    (W := fun j ↦ (fun σ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) ↦
      (⟨p σ.site, σ.dirs⟩ : CubicalCell X (Fin (n + 1)) (1 + 1))) '' cellsIn (U j) (1 + 1))
    (C := ∑ j, C j) (ε := ε₀) (Eventually.of_forall fun R j S ↦ ?_) (fun j j' hjj' ↦ ?_)
    (Finset.sum_nonneg fun j _ ↦ hC j) hε₀ hε₀' (Eventually.of_forall fun R j c ↦ ?_)
    fun c j ↦ ?_
  · simp only [hY]
    exact AbelianGauge.measurable_repr_quotRead_of_mem_admissible hr
      (AbelianGauge.curvatureTrunc_mem_admissible (hfin j) (hF j) R) (hU j) p S
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩ ⟨σ', hσ', h⟩
    exact hjj' (congrArg Sigma.fst (hinj (show (⟨j', σ'⟩ : (_ : κ) ×
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)) ∈ {x | x.2 ∈ cellsIn (U x.1) (1 + 1)}
        from hσ') (show (⟨j, σ⟩ : (_ : κ) × CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)) ∈
          {x | x.2 ∈ cellsIn (U x.1) (1 + 1)} from hσ) h)).symm
  · rw [hY, AbelianGauge.quotRead_curvatureTrunc]
    have h1 : weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1)
        ({c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
          ∀ σ ∈ cellsIn (U j) (1 + 1), |AbelianGauge.fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤
            R}.indicator (AbelianGauge.quotRead p r (F j)) c) ≤
        weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (AbelianGauge.quotRead p r (F j) c) := by
      by_cases h : c ∈ {c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 |
          ∀ σ ∈ cellsIn (U j) (1 + 1), |AbelianGauge.fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩| ≤ R}
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, weightedCoeffNorm_zero]
        exact weightedCoeffNorm_nonneg hw _
    have hsum := AbelianGauge.finsum_mem_comp_eq_sum_indicator_image (hfin j) (hπ j)
      (fun τ ↦ AbelianGauge.fieldStrength _ r 1 c τ ^ 2)
    refine h1.trans ((hb j c).trans ?_)
    rw [hsum]
    exact mul_le_mul (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ j))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [hε₀j j])
        (Finset.sum_nonneg fun σ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) σ)))
      (Real.exp_pos _).le (Finset.sum_nonneg fun j _ ↦ hC j)
  · exact (AbelianGauge.eventually_quotRead_curvatureTrunc_eq p (hfin j) (F j) c).mono
      fun R hR ↦ Subtype.ext ((hY R j c).trans (hR.trans (hY₀ j c).symm))

omit [DecidableEq X] [DecidableEq s] in
variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A truncated admissible product is a local insertion** (the bridge from `𝒜(U)` to the
bounded local class `IsLocalIns` of the reflection-positivity and chessboard chain): for
`F ∈ 𝒜_Γ(U)` ([QED3, eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565) whose cells lie
in a box `(lo, hi)` of a separating frame, the evaluation of the truncation `F^{(R)}` on
`p : ℤⁿ⁺¹ → X` is a function of the link phases and the field strength on the torus image of the
box, with fermion fields at the chamber sites over the points of the box, even, with measurable
and bounded coefficients. The witness reads `F^{(R)}` at the Borel lift of the data on the box
(`boxDataLift`), cut off to `0` off the links of the box; the bound is the box growth
(eq:slab-box-growth, L1484–1487) on `{|F_σ| ≤ R}`. -/
theorem isLocalIns_quotRead_curvatureTrunc (hr : 0 < r) {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (AbelianGauge.CoverGen n s →₀ ℂ)} (hF : F ∈ AbelianGauge.admissible s r Γ U)
    {α : Type*} [Finite α] {nf : α → Fin (n + 1) → ℤ}
    (hsep : ∀ x y : Fin (n + 1) → ℤ, (∀ a, dotInt (nf a) x = dotInt (nf a) y) → x = y)
    {lo hi : α → ℤ} (hU : ∀ k, cellsIn U k ⊆ boxCells nf lo hi k) (R : ℝ)
    {Y : ConfigEven s p r} (hY : ∀ c,
      (Y c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
        AbelianGauge.quotRead p r (AbelianGauge.curvatureTrunc (cellsIn U (1 + 1)) R F) c) :
    IsLocalIns (RandomField.torusCell p 1 '' boxCells nf lo hi 1)
      (RandomField.torusCell p (1 + 1) '' boxCells nf lo hi (1 + 1))
      {x | ∃ c ∈ boxCells nf lo hi 0, x.1 = p c.site} Y := by
  classical
  have : Fact (0 < r) := ⟨hr⟩
  have hw : (0 : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℝ) ≤ fun _ ↦ 1 :=
    fun _ ↦ zero_le_one
  have hfin : (cellsIn U (1 + 1)).Finite := (finite_boxCells hsep lo hi (1 + 1)).subset (hU _)
  have hT := AbelianGauge.curvatureTrunc_mem_admissible hfin hF R
  obtain ⟨L, hL⟩ : ∃ L : AbelianGauge.CellData n X r →
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ, ∀ q b, L q b =
        if b ∈ boxCells nf lo hi 1 then AbelianGauge.boxDataLift r p nf lo hi q b else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hLlift (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      AbelianGauge.IsLiftOn p c (cellsIn U 1) (cellsIn U (1 + 1))
        (L (AbelianGauge.cellData c)) := by
    have h0 := AbelianGauge.isLiftOn_boxDataLift (fun x i ↦ map_add p x _) nf lo hi c
    refine ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
    · simp only [hL, hU 1 hb, ↓reduceIte]
      exact h0.1 b (mem_univ b)
    · rw [← h0.2 σ (hU _ hσ)]
      exact coboundary_eq_of_eqOn_boxCells
        (fun b hb ↦ by simp only [hL, hb, ↓reduceIte, AbelianGauge.cellData]) (hU _ hσ)
  obtain ⟨C, ε, hC, -, hε', hb⟩ :=
    AbelianGauge.exists_weightedCoeffNorm_apply_le_of_mem_admissible hF hfin
      (AbelianGauge.coverQuot (s := s) p)
  refine ⟨fun q ↦ AbelianGauge.coverQuot p
      (AbelianGauge.curvatureTrunc (cellsIn U (1 + 1)) R F (L q)),
    fun c ↦ ?_, fun q q' h ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun S ↦ ?_,
    ⟨C * Real.exp ((1 / 2 - ε) * (hfin.toFinset.card * R ^ 2)), fun q S ↦ ?_⟩⟩
  · rw [hY, AbelianGauge.quotRead_eq_of_isLiftOn_cellsIn hr.ne' hT p (hLlift c)]
  · have hLq : L q = L q' := funext fun b ↦ by
      rw [hL, hL]
      split_ifs with hb
      · exact AbelianGauge.boxDataLift_eq_of_eqOn _ _ _ _ (fun b' hb' ↦ h.1 _ ⟨b', hb', rfl⟩)
          (fun σ hσ ↦ h.2 _ ⟨σ, hσ, rfl⟩) hb
      · rfl
    dsimp only
    rw [hLq]
  · refine AbelianGauge.apply_mem_supportAlg_of_mem_admissible hT (AbelianGauge.coverQuot p)
      (A := siteComps (s := s) {x | ∃ c ∈ boxCells nf lo hi 0, x.1 = p c.site}) (fun g hg ↦ ?_) _
    have hv : (vertexEquiv (ofLex g).1.1.1 : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0) ∈
        boxCells nf lo hi 0 := hU 0 fun x hx ↦ hg (by
      have : x = intVec (ofLex g).1.1.1 := funext fun i ↦ (hx i).2 (by simp)
      rw [this]
      intro i
      rw [sub_self, abs_zero]
      norm_num)
    have h1 : ι ℂ (Finsupp.single g (1 : ℂ)) =
        (Finsupp.basisSingleOne : Basis (AbelianGauge.CoverGen n s) ℂ _).ExteriorAlgebra {g} := by
      rw [← ι_eq_basis_singleton, Finsupp.coe_basisSingleOne]
    rw [h1]
    exact AbelianGauge.coverQuot_basis_mem_supportAlg p fun g' hg' ↦
      (Finset.mem_singleton.1 hg') ▸ ⟨_, hv, rfl⟩
  · exact ExteriorAlgebra.map_mem_even _ (AbelianGauge.apply_mem_even_of_mem_admissible hT _)
  · exact (AbelianGauge.measurable_repr_apply_of_mem_admissible hT (AbelianGauge.coverQuot p)
      S).comp
      (measurable_pi_iff.2 fun b ↦ by
        by_cases hb : b ∈ boxCells nf lo hi 1
        · simp only [hL, hb, ↓reduceIte]
          exact (measurable_pi_apply b).comp (AbelianGauge.measurable_boxDataLift _ hsep _ _)
        · simp only [hL, hb, ↓reduceIte]
          exact measurable_const)
  · dsimp only
    rw [AbelianGauge.curvatureTrunc]
    by_cases hq : L q ∈ {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ |
        ∀ σ ∈ cellsIn U (1 + 1), |coboundary (fun i ↦ Pi.single i 1) 1 Â σ| ≤ R}
    · rw [indicator_of_mem hq]
      refine (norm_repr_le_weightedCoeffNorm _ S).trans ((hb (L q)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_
          (by linarith))) hC))
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      refine (Finset.sum_le_sum fun σ hσ ↦ sq_le_sq.2 ((hq σ (hfin.mem_toFinset.1 hσ)).trans
        (le_abs_self _))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · rw [indicator_of_notMem hq, map_zero, map_zero, Finsupp.zero_apply, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le

end Products

end AffineSignedPerm
