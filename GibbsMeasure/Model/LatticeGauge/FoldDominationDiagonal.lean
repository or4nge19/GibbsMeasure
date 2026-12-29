/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldDomination

/-!
# Fold domination at the diagonal mirrors

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) at the diagonal mirrors, assembled from the split-torus half of
`GibbsMeasure.Model.LatticeGauge.FoldDomination`.

* `diagSplitLattice_mul_le_diagFoldPeriods`: the split tori `Γ_{M,J}` (L1011–1013) lie in the
  folded period group `Q_f` (L1002), which therefore has finite index;
* `diagFoldSum_comp_congr_addLeft_of_mem_diagFoldPeriods`: `S_f` is invariant under `Q_f`
  (L1031);
* `diagFoldLaw`: the lifted folded law of a split torus (L1029–1033, L1018–1019), a probability
  measure invariant under the translations of `Q_f` and under the mirror `x_τ − x_σ = k₀`, and
  reflection positive at it on the bonds of the closed positive half of height at most the half
  normal period (L1081–1087); it is the periodic-boundary Gibbs distribution of `Φ_W + tΨ_f`
  (L1089–1091) and dominates `ν(B)` up to an explicit `O(1/M)` error (L1065–1079,
  `integral_sub_le_integral_diagFoldLaw`, from the arithmetic `foldError_le`);
* `exists_mem_GP_add_smul_diagFoldPotential`, `exists_mem_GP_diagFold`: the limit at fixed `t`
  along the split tori `diagSplitLattice τ σ (4(k + 1)h₀)` and the limit `t → 0` (L1089–1105);
* `exists_shift_mem_diagSlab`: the shift `B = τ_b A`, `b = 2a e_τ ∈ 2ℤᵈ`, into the closed slab
  (L995–1000);
* `exists_foldDomination_single_sub_single`: **`lp:lem-fold-domination` at the mirrors
  `x_τ − x_σ = m`** (normal `e_τ − e_σ`, every `τ ≠ σ`, hence also `−n = e_σ − e_τ`), with the
  period upgrade `Q_f → 2ℤ^{d+1}` by link symmetry (L1106–1108).

The normals `±(e_τ + e_σ)` are the images of `e_τ − e_σ` under sign changes of coordinates:
`exists_foldDomination_single_add_single` in the module
`GibbsMeasure.Model.LatticeGauge.FoldDominationIsometry`.
NOT done here (owed, Divergences GIBBS-PERIODIC-LP): the coordinate normals `±e_μ` (site and bond
mirrors), which need the coordinate torus half (chessboard and finite reflection positivity on tori
split along `e_μ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix Filter Topology AffineSignedPerm
open scoped ENNReal

namespace LatticeGauge

/-! ### The split tori inside the folded periods -/

section SplitPeriods

variable {d : ℕ} {τ σ : Fin d}

/-- **The split tori are folded periods** (YM4/LP L1002, L1011–1013): for even `H`,
`diagSplitLattice τ σ (MH) ≤ Q_f = P_∥ ⊕ ℤ H (e_τ − e_σ)`. A period `x` with
`x_τ − x_σ = 2MHc` is `(x − z) + z`, `z = (Mc) H (e_τ − e_σ)`, and `x − z ∈ P_∥`. -/
theorem diagSplitLattice_mul_le_diagFoldPeriods (hτσ : τ ≠ σ) (M : ℕ) {H : ℕ} (hH : 2 ∣ H) :
    diagSplitLattice τ σ (M * H) ≤ diagFoldPeriods τ σ H := by
  intro x hx
  obtain ⟨hdiv, c, hc⟩ := mem_diagSplitLattice.1 hx
  set z : Fin d → ℤ := ((M : ℤ) * c) • ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) with hz
  have hzmem : z ∈ AddSubgroup.zmultiples
      ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ)) :=
    AddSubgroup.mem_zmultiples_iff.2 ⟨_, rfl⟩
  have h2H : (2 : ℤ) ∣ (H : ℤ) := by exact_mod_cast hH
  have h2MH : (2 : ℤ) ∣ ((M * H : ℕ) : ℤ) := by exact_mod_cast dvd_mul_of_dvd_right hH M
  have hp : x - z ∈ diagTangent τ σ := by
    refine mem_diagTangent.2 ⟨fun i ↦ ?_, ?_⟩
    · have hzi : (2 : ℤ) ∣ z i := by
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_right h2H _) _
      exact dvd_sub (h2MH.trans (hdiv i)) hzi
    · simp only [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hτσ, Pi.single_eq_of_ne hτσ.symm]
      push_cast at hc
      linear_combination hc
  rw [← sub_add_cancel x z]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hp) (AddSubgroup.mem_sup_right hzmem)

/-- **The folded period group has finite index** (it contains a split torus). -/
theorem finiteIndex_diagFoldPeriods (hτσ : τ ≠ σ) {H : ℕ} (hH0 : 0 < H) (hH : 2 ∣ H) :
    (diagFoldPeriods τ σ H).FiniteIndex := by
  have : NeZero (1 * H) := ⟨by omega⟩
  exact AddSubgroup.finiteIndex_of_le (diagSplitLattice_mul_le_diagFoldPeriods hτσ 1 hH)

/-- The split tori are periods of `2ℤᵈ`. -/
theorem diagSplitLattice_two_mul_le_piPeriods (L : ℕ) :
    diagSplitLattice τ σ (2 * L) ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ) := fun x hx ↦
  mem_piPeriods.2 fun i ↦ Int.mem_zmultiples_iff.2
    ((dvd_mul_right (2 : ℤ) L).trans (by exact_mod_cast (mem_diagSplitLattice.1 hx).1 i))

/-- The split tori are finite. -/
theorem finite_quotient_diagSplitLattice {L : ℕ} (hL : 0 < L) :
    Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ L) := by
  have : NeZero L := ⟨hL.ne'⟩
  infer_instance

end SplitPeriods

/-! ### The folded sum is invariant under the folded periods -/

section FoldPeriodsInv

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*}

/-- **`S_f` is invariant under the folded periods** (YM4/LP L1031: "invariant under `Q_f`"):
`v = p + jH (e_τ − e_σ)` with `p ∈ P_∥` is a tangential translation followed by a normal one. -/
theorem diagFoldSum_comp_congr_addLeft_of_mem_diagFoldPeriods (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ} {M H : ℕ} [NeZero M] (hmMH : m = M * H) (k₀ : ℤ)
    [Fintype ((Fin d → ℤ) ⧸ Γ)] (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    {v : Fin d → ℤ} (hv : v ∈ diagFoldPeriods τ σ H)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B)
        (U ∘ LatticeLink.congr (Equiv.addLeft (v : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))) =
      diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B) U := by
  obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hv
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  have e : ((p + j • ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) : Fin d → ℤ) :
      (Fin d → ℤ) ⧸ Γ) = (p : (Fin d → ℤ) ⧸ Γ) +
        (((j * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
    rw [QuotientAddGroup.mk_add, smul_smul]
  rw [e, ← comp_congr_addLeft_comp_congr_addLeft,
    diagFoldSum_comp_congr_addLeft_smul hτσ hmem hmMH k₀ _ j,
    diagFoldSum_comp_congr_addLeft_of_eq (mem_diagTangent.1 hp).2 k₀ H M _
      (fun U ↦ diagTangentSum_comp_congr_addLeft hp B U)]

end FoldPeriodsInv

/-! ### Arithmetic of the error term -/

/-- **The error of the lower tangent on a split torus is `O(1/M)`** (YM4/LP L1065–1079 with the
Van Hove counting L602–604): if the boundary layer has `a ≤ D (2R) Q P` sites, the plaquette tail is
`T ≤ c (2D² Q P)` and the tangential classes number `k ≥ P`, then
`2Ca/(2Mk) + 4|β|T/(βt 2Mk) ≤ (2CDRQ + 4cD²Q/t)/M`. -/
theorem foldError_le {C c T a k P β t M D R Q : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hβ : 0 < β)
    (ht : 0 < t) (hM : 0 < M) (hk : 0 < k) (hP : P ≤ k) (hD : 0 ≤ D) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (ha : a ≤ D * (2 * R) * (Q * P)) (hT : T ≤ c * (D * (2 * 1) * (Q * P) * D)) :
    2 * C * a / (2 * M * k) + 4 * |β| * T / (β * t * (2 * M * k)) ≤
      (2 * C * D * R * Q + 4 * c * D ^ 2 * Q / t) / M := by
  rw [abs_of_pos hβ, add_div]
  have ha' : a ≤ D * (2 * R) * Q * k := ha.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity))
  have hT' : T ≤ c * (D * (2 * 1) * Q * D) * k := hT.trans (by
    have : D * (2 * 1) * (Q * P) * D = D * (2 * 1) * Q * D * P := by ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity))
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) hM]
    have := mul_le_mul_of_nonneg_left ha' (by positivity : (0 : ℝ) ≤ 2 * C * M)
    nlinarith [this]
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hT' (by positivity : (0 : ℝ) ≤ 4 * β * (t * M))
    nlinarith [this]

/-! ### The lifted folded law of a split torus -/

section FoldLaw

variable {d : ℕ} {τ σ : Fin d} {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

variable (τ σ) in
/-- **The lifted folded law of a split torus** (YM4/LP's `μ_{Γ,t}`, L1029–1033, continued
periodically to `ℤᵈ`, L1018–1019): on the torus `ℤᵈ ⧸ diagSplitLattice τ σ (2L)` the Wilson law of
the plaquette energy `β (n − re tr ρ)` tilted by `t S_f`, `S_f` the folded sum of the tangential
source of `B` over the `2M` slabs of height `H` between the faces `x_τ − x_σ = k₀ + jH`, pushed
forward by the periodic continuation `U ↦ Ũ`. -/
def diagFoldLaw (L : ℕ) (hL : 0 < L) (M H : ℕ) [NeZero M] (ρ : G →* unitaryGroup n ℂ)
    (ν : Measure G) (β t : ℝ) (k₀ : ℤ) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) :
    Measure (LatticeLink (Fin d → ℤ) (Fin d) → G) :=
  letI : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  letI := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) :
      Fin d → (Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
    (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
      fun U ↦ t * diagFoldSum τ σ (comp_swap_mem_diagSplitLattice (2 * L)) k₀ H M
        (diagTangentSum (diagSplitLattice τ σ (2 * L)) τ σ B) U).map
    (linkQuotientPullback (diagSplitLattice τ σ (2 * L)))

/-- **The lifted folded law is a probability.** -/
theorem isProbabilityMeasure_diagFoldLaw (hτσ : τ ≠ σ) (ν : Measure G) [IsProbabilityMeasure ν]
    (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    (β t : ℝ) (k₀ : ℤ) {L : ℕ} (hL : 0 < L) {M H : ℕ} [NeZero M] (hH : 0 < H)
    (hmMH : 2 * L = M * H) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B)
    {C : ℝ} (hBC : ∀ F, |B F| ≤ C) :
    IsProbabilityMeasure (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B) := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have hφm : Measurable fun g : G ↦
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) :=
    (measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β
  have hφc : ∀ g : G, |β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))| ≤
      |β| * (2 * Fintype.card n) := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have := isProbabilityMeasure_wilsonMeasure (ν := ν) (P := Finset.univ)
    (e := (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) :
      Fin d → (Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))) hφm hφc
  have hSm := measurable_diagFoldSum_diagTangentSum (Γ := diagSplitLattice τ σ (2 * L))
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd
      (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
      (dvd_sub_of_mem_diagSplitLattice (2 * L)) hγ) hτσ
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) hH hmMH k₀ hB
  have hSc := abs_diagFoldSum_diagTangentSum_le (Γ := diagSplitLattice τ σ (2 * L))
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd
      (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
      (dvd_sub_of_mem_diagSplitLattice (2 * L)) hγ) hτσ
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) hH hmMH k₀ hBC
  unfold diagFoldLaw
  refine (Measure.isProbabilityMeasure_map_iff measurable_linkQuotientPullback.aemeasurable).2
    (isProbabilityMeasure_tilted (Integrable.of_bound
      (Real.measurable_exp.comp (hSm.const_mul t)).aestronglyMeasurable
      (Real.exp (|t| * ((diagFoldFinset (diagSplitLattice τ σ (2 * L)) τ σ H).card * (2 * C))))
      (Filter.Eventually.of_forall fun U ↦ ?_)))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hSc U) (abs_nonneg t)

/-- **The lifted folded law is the periodic-boundary Gibbs distribution of `Φ_W + tΨ_f`**
(YM4/LP L1089–1091, Georgii (4.20)(2)): on the events of the bonds of the centred box
`diagSplitBox τ L`, for every boundary condition `η`, the periodic-boundary Gibbs distribution of
the Wilson plaquette potential plus `t` times the folded interaction of `B` (reflection `θ` in the
mirror `x_τ − x_σ = k₀`) is the lifted folded law tilted by `β t S_f`. -/
theorem gibbsSpecification_apply_eq_diagFoldLaw [Inhabited (Fin d)] (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β t : ℝ) (k₀ : ℤ) {L : ℕ}
    (hL : 0 < L) {M H : ℕ} [NeZero M] (hH : 0 < H) (h2H : 2 ∣ H) (hmMH : 2 * L = M * H)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
        t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB H)
      (bondsOver (diagSplitBox τ L)) (bondReduction (diagSplitReduction τ σ L)) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
        t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB H)
      (bondsOver (diagSplitBox τ L)) (bondReduction (diagSplitReduction τ σ L)) linkLexAnchor)]
    (η : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver (diagSplitBox τ L) : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
        t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB H)
      (bondsOver (diagSplitBox τ L)) (bondReduction (diagSplitReduction τ σ L)) linkLexAnchor)
        ν β (bondsOver (diagSplitBox τ L)) η A =
      diagFoldLaw τ σ L hL M H ρ ν β (β * t) k₀ B A := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have hf : Measurable fun g : G ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))
  have hcf : ∀ g : G, |Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))| ≤
      2 * Fintype.card n := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hΓQ : diagSplitLattice τ σ (2 * L) ≤ diagFoldPeriods τ σ H := by
    rw [hmMH]
    exact diagSplitLattice_mul_le_diagFoldPeriods hτσ M h2H
  rw [gibbsSpecification_periodicModification_add_smul_diagFoldPotential_apply hτσ
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) hH hmMH k₀
    (isTorusReduction_diagSplitReduction hτσ hL) hΓQ
    (fun V ↦ toFun_mirrorReflection_linkQuotientPullback hτσ hn k₀ V) ν β t hf hcf hB hBC hΛ η hA]
  unfold diagFoldLaw
  rw [Measure.map_apply measurable_linkQuotientPullback
    (cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) _ hA)]

/-- **The lifted folded law is invariant under the folded periods** (YM4/LP L1031, L1093: "the
period `Q_f`"): the shift by `v ∈ Q_f` acts on the periodic continuations as the torus translation
by `[v]`, which preserves the torus Wilson law and `S_f`. -/
theorem measurePreserving_linkShift_diagFoldLaw (hτσ : τ ≠ σ) (ν : Measure G)
    [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β t : ℝ) (k₀ : ℤ) {L : ℕ}
    (hL : 0 < L) {M H : ℕ} [NeZero M] (hH : 0 < H) (hmMH : 2 * L = M * H)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B) {v : Fin d → ℤ}
    (hv : v ∈ diagFoldPeriods τ σ H) :
    MeasurePreserving (linkShift v) (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B)
      (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B) := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have hφm : Measurable fun g : G ↦
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) :=
    (measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β
  have hSm := measurable_diagFoldSum_diagTangentSum (Γ := diagSplitLattice τ σ (2 * L))
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd
      (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
      (dvd_sub_of_mem_diagSplitLattice (2 * L)) hγ) hτσ
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) hH hmMH k₀ hB
  have hpres := (measurePreserving_comp_congr_addLeft_wilsonMeasure ν hφm
    ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))).tilted (hSm.const_mul t)
      fun U ↦ by
        rw [diagFoldSum_comp_congr_addLeft_of_mem_diagFoldPeriods hτσ
          (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L)) hmMH k₀ B hv U]
  unfold diagFoldLaw
  exact measurePreserving_map_linkQuotientPullback hpres (measurable_linkShift v)
    fun U ↦ linkShift_linkQuotientPullback v U

/-- **The lifted folded law is invariant under the reflection in the mirror `x_τ − x_σ = k₀`**
(YM4/LP L1086–1087): the mirror acts on the periodic continuations as the torus reflection in the
face `k₀`, which preserves the folded law. -/
theorem measurePreserving_mirrorReflection_diagFoldLaw (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) (β t : ℝ) (k₀ : ℤ) {L : ℕ}
    (hL : 0 < L) {M H : ℕ} [NeZero M] (hmMH : 2 * L = M * H)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) {C : ℝ} (hBC : ∀ F, |B F| ≤ C) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun
      (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B) (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B) := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have : NeZero (2 * L) := ⟨by omega⟩
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  have hH' : H < 2 * (2 * L) := by rw [hmMH]; nlinarith
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have h0 := measurePreserving_comp_diagLinkRefl_tilted_diagFoldSum ν hτσ (by omega)
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) ρ hρ β k₀ hmMH
    (measurable_diagTangentSum (Γ := diagSplitLattice τ σ (2 * L)) (τ := τ) (σ := σ) hB)
    (dependsOn_diagTangentSum (hdvd := dvd_sub_of_mem_diagSplitLattice (2 * L)) hH' hBm hslab)
    (abs_diagTangentSum_le (Γ := diagSplitLattice τ σ (2 * L)) (τ := τ) (σ := σ) hBC) t 0
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
  unfold diagFoldLaw
  exact measurePreserving_map_linkQuotientPullback h0
    (latticeIsometry (R := ℤ) (G := G) _).measurable_toFun
    fun U ↦ toFun_mirrorReflection_linkQuotientPullback hτσ hn k₀ U

/-- **Reflection positivity of the lifted folded law** (YM4/LP L1081–1087 on the torus, lifted;
L1094–1097: "every continuous local test in the closed half-space eventually lies in the
corresponding torus half"): for `β ≥ 0`, on the bounded Borel observables of a finite set of bonds
of the closed positive half of the mirror `x_τ − x_σ = k₀` whose endpoints have height at most the
half normal period `2L`. -/
theorem isReflectionPositiveOn_diagFoldLaw (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ)
    (k₀ : ℤ) {L : ℕ} (hL : 0 < L) {M H : ℕ} [NeZero M] (hmMH : 2 * L = M * H)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    {Λ : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hΛ : (Λ : Set (LatticeLink (Fin d → ℤ) (Fin d))) ⊆
      mirrorHalfLinks (Pi.single τ 1 - Pi.single σ 1) k₀)
    (hle : ∀ l ∈ Λ, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      y τ - y σ - k₀ ≤ (2 * L : ℕ)) :
    RandomField.IsReflectionPositiveOn (diagFoldLaw τ σ L hL M H ρ ν β t k₀ B)
      (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun Λ := by
  classical
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have : NeZero (2 * L) := ⟨by omega⟩
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  have hH' : H < 2 * (2 * L) := by rw [hmMH]; nlinarith
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have h0 := isReflectionPositive_tilted_diagFoldSum (ν := ν) hτσ (by omega)
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) ρ hρ hβ k₀ hmMH
    (measurable_diagTangentSum (Γ := diagSplitLattice τ σ (2 * L)) (τ := τ) (σ := σ) hB)
    (dependsOn_diagTangentSum (hdvd := dvd_sub_of_mem_diagSplitLattice (2 * L)) hH' hBm hslab)
    (abs_diagTangentSum_le (Γ := diagSplitLattice τ σ (2 * L)) (τ := τ) (σ := σ) hBC) t 0
  simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
  unfold diagFoldLaw
  refine isReflectionPositiveOn_map_linkQuotientPullback
    (latticeIsometry (R := ℤ) (G := G) _).measurable_toFun
    (fun U ↦ toFun_mirrorReflection_linkQuotientPullback hτσ hn k₀ U)
    (Λ' := ((Λ.image fun l ↦ (⟨(l.site : (Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) (Fin d))) :
        Set (LatticeLink ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) (Fin d))))
    (h0 _ fun x hx ↦ ?_) fun l hl ↦ Finset.mem_coe.2 (Finset.mem_image_of_mem _ hl)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  exact mk_mem_diagPosLinks (hdvd := dvd_sub_of_mem_diagSplitLattice (2 * L)) hτσ (hΛ hl)
    (hle l hl)

/-- **The lower bound of the lifted folded law with an `O(1/M)` error** (YM4/LP
(lp:eq-fold-pressure), L1065–1079, with the Van Hove counting of L602–604 made explicit): for a
`2ℤᵈ`-invariant Wilson Gibbs measure `μ` at `β > 0`, a test `B` of the closed slab
`k₀ ≤ x_τ − x_σ ≤ k₀ + 4h₀` bounded by `C` whose bonds have sites in `[−R, R]ᵈ`, the split torus of
half normal period `2L = 4Mh₀`, and `t > 0`:
`μ(B) − (2CdR 4^{d−1} + 4c_Φ d² 4^{d−1}/t)/M ≤ L(B)`, `L` the lifted folded law tilted by `βt S_f`
and `c_Φ` the sum of the norms of the Wilson potential at the bonds from the origin. -/
theorem integral_sub_le_integral_diagFoldLaw [Inhabited (Fin d)] (hτσ : τ ≠ σ) (ν : Measure G)
    [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 < β) (k₀ : ℤ)
    {L : ℕ} (hL : 0 < L) {M h₀ : ℕ} [NeZero M] (hmMH : 2 * L = M * (4 * h₀))
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + (4 * h₀ : ℕ)) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    {R : ℕ} (hR : ∀ l ∈ ΛB, ∀ i, |l.site i| ≤ R)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β))
    (hμP : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) μ)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) -
        (2 * C * d * R * 4 ^ (d - 1) + 4 * (∑ i : Fin d, ((plaquettePotential
          (fun i : Fin d ↦ Pi.single i (1 : ℤ)) fun g ↦ Fintype.card n -
            RCLike.re (trace (ρ g : Matrix n n ℂ))).normAt ⟨0, i⟩).toReal) * d ^ 2 *
              4 ^ (d - 1) / t) / M ≤
      ∫ ω, B ω ∂diagFoldLaw τ σ L hL M (4 * h₀) ρ ν β (β * t) k₀ B := by
  have : Finite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L)) :=
    finite_quotient_diagSplitLattice (by omega)
  let _ := Fintype.ofFinite ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))
  have hcf : ∀ g : G, |Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))| ≤
      2 * Fintype.card n := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hH : (((4 * h₀ : ℕ)) : ℤ) = 2 * (2 * (h₀ : ℤ)) := by push_cast; ring
  have hDin : ∀ x ∈ diagSplitBoxInner τ L R, ∀ l ∈ ΛB, l.site + x ∈ diagSplitBox τ L :=
    fun x hx l hl ↦ by
      rw [add_comm]
      exact add_mem_diagSplitBox_of_mem_inner hx (hR l hl)
  have key := integral_sub_le_integral_map_tilted_diagFoldSum (ν := ν) hτσ (by omega)
    (smul_single_sub_single_mem_diagSplitLattice hτσ (2 * L))
    (dvd_sub_of_mem_diagSplitLattice (2 * L)) ρ hρ hβ.le k₀ hmMH hH (dvd_mul_right 2 _)
    (diagSplitLattice_two_mul_le_piPeriods L) (isTorusReduction_diagSplitReduction hτσ hL)
    hBm hslab hBC hDin hμ hμP (mul_pos hβ ht)
  unfold diagFoldLaw
  refine le_trans (sub_le_sub_left ?_ _) key
  have hT := pow_le_card_diagTangentFinset hτσ L
  have hA := card_diagSplitBox_sdiff_inner_le τ L R
  have hTail := tail_plaquettePotential_bondsOver_diagSplitBox_le hcf τ L
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBC fun _ ↦ 1)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hk : (0 : ℝ) < (diagTangentFinset (diagSplitLattice τ σ (2 * L)) τ σ).card := by
    exact_mod_cast Finset.card_pos.2
      ⟨0, mk_mem_diagTangentFinset (p := 0) (AddSubgroup.zero_mem _)⟩
  refine foldError_le hC0 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hβ ht hM hk
    (P := (L : ℝ) ^ (d - 1)) (by exact_mod_cast hT) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by positivity) ?_ ?_
  · have h : ((diagSplitBox τ L \ diagSplitBoxInner τ L R).card : ℝ) ≤
        ((d * (2 * R) * (4 * L) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hA
    push_cast at h
    rwa [mul_pow] at h
  · refine hTail.trans (le_of_eq ?_)
    push_cast
    rw [mul_pow]
    ring

end FoldLaw

/-! ### The limits at the split tori -/

section FoldLimit

variable {d : ℕ} {τ σ : Fin d} {G n : Type*} [Group G] [Fintype n] [DecidableEq n]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [TopologicalSpace G] [PolishSpace G]
  [BorelSpace G] [CompactSpace G] [TopologicalSpace.PseudoMetrizableSpace G] [IsTopologicalGroup G]

/-- **The fixed-`t` limit at the split tori** (YM4/LP L1089–1097): for a `2ℤᵈ`-invariant Wilson
Gibbs measure `μ` at `β > 0`, a bounded Borel test `B` of a nonempty finite set of bonds in the
closed slab `k₀ ≤ x_τ − x_σ ≤ k₀ + 4h₀`, and `t > 0`, some Gibbs measure `ρ'` of the Wilson
potential plus `t` times the folded interaction `Ψ_f` of `B` (a weak limit point of the lifted
folded laws of the split tori `diagSplitLattice τ σ (4(k + 1)h₀)`) is invariant under the
translations of `Q_f` and the reflection `θ` in the mirror `x_τ − x_σ = k₀`, reflection positive
at `θ` on the closed positive half, and `μ(B) ≤ ρ'(B)`. -/
theorem exists_mem_GP_add_smul_diagFoldPotential [Inhabited (Fin d)] (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 < β) (k₀ : ℤ)
    {h₀ : ℕ} (hh₀ : 0 < h₀) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + (4 * h₀ : ℕ)) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsPotential (diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀))]
    [IsAbsolutelySummable (diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀))]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β))
    (hμP : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) μ)
    {t : ℝ} (ht : 0 < t) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
          t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
            (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀)) ν β),
      (∀ v : diagFoldPeriods τ σ (4 * h₀), MeasurePreserving (linkShift (v : Fin d → ℤ))
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ') ∧
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ' ∧
      RandomField.IsReflectionPositive (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
        (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun
        (mirrorHalfLinks (Pi.single τ 1 - Pi.single σ 1) k₀) ∧
      ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ≤
        ∫ ω, B ω ∂(ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) := by
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hH : 0 < 4 * h₀ := by omega
  have h2H : 2 ∣ 4 * h₀ := ⟨2 * h₀, by ring⟩
  have hL : ∀ k : ℕ, 0 < 2 * (k + 1) * h₀ := fun k ↦ by positivity
  have hmMH : ∀ k : ℕ, 2 * (2 * (k + 1) * h₀) = (k + 1) * (4 * h₀) := fun k ↦ by ring
  have hΓQ : ∀ k : ℕ, diagSplitLattice τ σ (2 * (2 * (k + 1) * h₀)) ≤
      diagFoldPeriods τ σ (4 * h₀) := fun k ↦ by
    rw [hmMH k]
    exact diagSplitLattice_mul_le_diagFoldPeriods hτσ (k + 1) h2H
  have hπ : ∀ k : ℕ, IsTorusReduction ((diagSplitLattice τ σ (2 * (2 * (k + 1) * h₀))).addSubgroupOf
      (diagFoldPeriods τ σ (4 * h₀))) (bondsOver (diagSplitBox τ (2 * (k + 1) * h₀)))
      (bondReduction (diagSplitReduction τ σ (2 * (k + 1) * h₀))) := fun k ↦
    (isTorusReduction_bondReduction (isTorusReduction_diagSplitReduction hτσ (hL k))).addSubgroupOf
      _ (hΓQ k)
  have ha := (isEquivariantAnchor_linkLexAnchor (d := d) (ι := Fin d)).addSubgroup
    (diagFoldPeriods τ σ (4 * h₀))
  have hΦ : ∀ g : diagFoldPeriods τ σ (4 * h₀), Potential.map (actionShift G g)
      (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
          t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
            (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀)) =
      plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) +
          t • diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
            (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀) :=
    fun g ↦ map_add_smul_eq (map_actionShift_plaquettePotential _ _ (g : Fin d → ℤ))
      (map_actionShift_diagFoldPotential B g) t
  have hΔ : Tendsto (fun k : ℕ ↦ bondsOver (diagSplitBox τ (2 * (k + 1) * h₀))) atTop atTop := by
    have hf : Tendsto (fun k : ℕ ↦ 2 * (k + 1) * h₀ - 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by
        have : 2 * (k + 1) ≤ 2 * (k + 1) * h₀ := Nat.le_mul_of_pos_right _ hh₀
        omega⟩
    refine ((tendsto_bondsOver_diagSplitBox τ).comp hf).congr fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [Nat.sub_add_cancel (hL k)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ l ∈ ΛB, ∀ i, |l.site i| ≤ R := by
    obtain ⟨N, hN⟩ := (ΛB.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
      Finset.univ.sup fun i ↦ (l.site i).natAbs).exists_le
    refine ⟨N, fun l hl i ↦ ?_⟩
    have h1 : (l.site i).natAbs ≤ Finset.univ.sup fun i ↦ (l.site i).natAbs :=
      Finset.le_sup (f := fun i ↦ (l.site i).natAbs) (Finset.mem_univ i)
    have h2 := hN _ (Finset.mem_image_of_mem _ hl)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  refine Potential.exists_mem_GP_of_periodicLaws ν β hπ ha hΦ hΔ
    (fun k ↦ ⟨diagFoldLaw τ σ (2 * (k + 1) * h₀) (hL k) (k + 1) (4 * h₀) ρ ν β (β * t) k₀ B,
      isProbabilityMeasure_diagFoldLaw hτσ ν ρ hρ β (β * t) k₀ (hL k) hH (hmMH k) hB hBC⟩)
    (fun k η A hA ↦ ?_) (T := fun v : diagFoldPeriods τ σ (4 * h₀) ↦ linkShift (v : Fin d → ℤ))
    (fun v ↦ continuous_pi fun l ↦ continuous_apply _)
    (fun k v ↦ measurePreserving_linkShift_diagFoldLaw hτσ ν ρ hρ β (β * t) k₀ (hL k) hH
      (hmMH k) hB v.2)
    (continuous_toFun_latticeIsometry _)
    (fun k ↦ measurePreserving_mirrorReflection_diagFoldLaw hτσ hn ν ρ hρ β (β * t) k₀ (hL k)
      (hmMH k) hBm hslab hBC)
    (fun Λ hΛ ↦ ?_) hBm hBC
    (ε := fun k : ℕ ↦ (2 * C * d * R * 4 ^ (d - 1) + 4 * (∑ i : Fin d, ((plaquettePotential
          (fun i : Fin d ↦ Pi.single i (1 : ℤ)) fun g ↦ Fintype.card n -
            RCLike.re (trace (ρ g : Matrix n n ℂ))).normAt ⟨0, i⟩).toReal) * d ^ 2 *
              4 ^ (d - 1) / t) / ((k + 1 : ℕ) : ℝ))
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun k ↦ integral_sub_le_integral_diagFoldLaw hτσ ν ρ hρ hβ k₀ (hL k)
      (hmMH k) hBm hslab hBC hR hμ hμP ht)
  · have := isPotential_periodicModification_of_map_actionShift (hπ k) ha hΦ
    have := isAbsolutelySummable_periodicModification_of_map_actionShift (hπ k) ha hΦ
    exact gibbsSpecification_apply_eq_diagFoldLaw hτσ hn ν ρ hρ β t k₀ (hL k) hH h2H (hmMH k) hB
      hBC hΛ η hA
  · obtain ⟨N, hN⟩ := (Λ.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
      max (l.site τ - l.site σ - k₀)
      ((l.site + Pi.single l.dir 1 : Fin d → ℤ) τ - (l.site + Pi.single l.dir 1 : Fin d → ℤ) σ -
        k₀)).exists_le
    refine eventually_atTop.2 ⟨N.toNat, fun k hk ↦ isReflectionPositiveOn_diagFoldLaw hτσ hn ν
      ρ hρ hβ.le (β * t) k₀ (hL k) (hmMH k) hBm hslab hBC hΛ fun l hl y hy ↦ ?_⟩
    have hNl := hN _ (Finset.mem_image_of_mem _ hl)
    have hkL : k ≤ 2 * (2 * (k + 1) * h₀) := by
      have : 2 * (k + 1) ≤ 2 * (k + 1) * h₀ := Nat.le_mul_of_pos_right _ hh₀
      omega
    have hy' : y τ - y σ - k₀ ≤ N := by
      rcases hy with rfl | rfl
      · exact (le_max_left _ _).trans hNl
      · exact (le_max_right _ _).trans hNl
    have : (N.toNat : ℤ) ≤ ((2 * (2 * (k + 1) * h₀) : ℕ) : ℤ) := by exact_mod_cast hk.trans hkL
    omega

/-- **The `t → 0` limit at the split tori** (YM4/LP L1099–1105): under the hypotheses of
`exists_mem_GP_add_smul_diagFoldPotential`, some Wilson Gibbs measure `ρ'` (a weak limit point of
the perturbed limits at `t = 1/(i + 1)`) is invariant under the translations of `Q_f` and the
reflection `θ` in the mirror `x_τ − x_σ = k₀`, reflection positive at `θ` on the closed positive
half, and `μ(B) ≤ ρ'(B)`. -/
theorem exists_mem_GP_diagFold [Inhabited (Fin d)] (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (ν : Measure G) [IsProbabilityMeasure ν] (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 < β) (k₀ : ℤ)
    {h₀ : ℕ} (hh₀ : 0 < h₀) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hΛ : ΛB.Nonempty)
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + (4 * h₀ : ℕ)) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsPotential (diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀))]
    [IsAbsolutelySummable (diagFoldPotential τ σ (latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)) B ΛB (4 * h₀))]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β))
    (hμP : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) μ) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β),
      (∀ v : diagFoldPeriods τ σ (4 * h₀), MeasurePreserving (linkShift (v : Fin d → ℤ))
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ') ∧
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
        (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun
        (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ρ' ∧
      RandomField.IsReflectionPositive (ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
        (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k₀)).toFun
        (mirrorHalfLinks (Pi.single τ 1 - Pi.single σ 1) k₀) ∧
      ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ≤
        ∫ ω, B ω ∂(ρ' : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) := by
  have key := fun i : ℕ ↦ exists_mem_GP_add_smul_diagFoldPotential hτσ hn ν ρ hρ hβ k₀ hh₀ hΛ
    hBm hslab hBC hμ hμP (t := 1 / ((i : ℝ) + 1)) (by positivity)
  choose ρs hρs hT hθ hRP hb using key
  exact Potential.exists_mem_GP_of_add_smul ν β tendsto_one_div_add_atTop_nhds_zero_nat ρs hρs
    (T := fun v : diagFoldPeriods τ σ (4 * h₀) ↦ linkShift (v : Fin d → ℤ))
    (fun v ↦ continuous_pi fun l ↦ continuous_apply _) hT (continuous_toFun_latticeIsometry _) hθ
    hRP hBm hBC hb

end FoldLimit

/-! ### The shift into the slab -/

section Shift

variable {d : ℕ} {τ σ : Fin d}

/-- **A finite set of bonds is shifted by `2a e_τ` into a slab of height `4h₀` above any
height `k₀`** (YM4/LP L995–1000: "choose `b ∈ P` so that `B = τ_b A` depends only on bonds above the
mirror … choose an even `h` large enough"). -/
theorem exists_shift_mem_diagSlab (Λ : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (k₀ : ℤ) :
    ∃ a : ℤ, ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ l ∈ Λ,
      ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
        k₀ ≤ y τ - y σ + 2 * a ∧ y τ - y σ + 2 * a ≤ k₀ + (4 * h₀ : ℕ) := by
  obtain ⟨N, hN⟩ := (Λ.image fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
    max |l.site τ - l.site σ| |(l.site + Pi.single l.dir 1 : Fin d → ℤ) τ -
      (l.site + Pi.single l.dir 1 : Fin d → ℤ) σ|).exists_le
  refine ⟨N.natAbs + k₀.natAbs, N.natAbs + k₀.natAbs + 1, by omega, fun l hl y hy ↦ ?_⟩
  have hNl := hN _ (Finset.mem_image_of_mem _ hl)
  have hy' : |y τ - y σ| ≤ N := by
    rcases hy with rfl | rfl
    · exact (le_max_left _ _).trans hNl
    · exact (le_max_right _ _).trans hNl
  have h := abs_le.1 hy'
  have h1 := le_abs_self N
  have h2 := le_abs_self k₀
  have h3 := neg_abs_le k₀
  have h4 := abs_nonneg (y τ - y σ)
  constructor <;> push_cast <;> omega

end Shift

/-! ### Fold domination at the diagonal mirrors -/

section FoldDomination

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace.PseudoMetrizableSpace G]
  [PolishSpace G] {n : Type} [Fintype n]
  [DecidableEq n]

open scoped ComplexConjugate ComplexOrder BoundedContinuousFunction

/-- **YM4/LP Lemma `lp:lem-fold-domination` at the diagonal mirrors `x_τ − x_σ = m`**
(`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110): for `β > 0`, a compact metrizable group `G` with
a faithful continuous unitary representation `ρ` and its Haar probability, every bounded real Borel
function `A` of finitely many bonds of `ℤ^{d+1}` and every Wilson DLR state `μ` invariant under
`P = 2ℤ^{d+1}`, there is a Wilson DLR state `ρ'` invariant under `P` with `μ(A) ≤ ρ'(A)`,
invariant under the reflection `θ` in the mirror `x_τ − x_σ = m` and reflection positive at `θ` on
the continuous local functions of the bonds of the closed positive half. Proof (LP's): shift `A` by
`2a e_τ ∈ P` into the closed slab `m ≤ x_τ − x_σ ≤ m + 4h₀` (`exists_shift_mem_diagSlab`), take the
limits at the split tori and `t → 0` (`exists_mem_GP_diagFold`), upgrade the period `Q_f` (finite
index, `finiteIndex_diagFoldPeriods`) to `P` by link symmetry
(`measurePreserving_mirrorReflection_and_linkShift_of_mem_GP`), and shift back. -/
theorem exists_foldDomination_single_sub_single (ρ : G →ₜ* unitaryGroup n ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β) {τ σ : Fin (d + 1)} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin (d + 1) → ℤ) ⬝ᵥ
      (Pi.single τ 1 - Pi.single σ 1) ∣ 2) (m : ℤ)
    (A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ)
    (hA : ∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
      Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A)
    (hAb : ∃ C, ∀ F, |A F| ≤ C)
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn m)).toFun
        (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
      (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        (Λ : Set _) ⊆ mirrorHalfLinks (Pi.single τ 1 - Pi.single σ 1) m →
        ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn m)).toFun F))) *
            g (Λ.restrict F)
          ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
      ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
        ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  classical
  obtain ⟨ΛA, hAm⟩ := hA
  obtain ⟨C, hC⟩ := hAb
  have hAm' : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) ((insert (⟨0, τ⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA : Finset _) :
        Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A :=
    hAm.mono (cylinderEvents_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))) le_rfl
  have hAmeas : Measurable A := hAm.mono cylinderEvents_le_pi le_rfl
  obtain ⟨a, h₀, hh₀, hslabA⟩ := exists_shift_mem_diagSlab (τ := τ) (σ := σ)
    (insert (⟨0, τ⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA) m
  set v : Fin (d + 1) → ℤ := Pi.single τ (2 * a) with hvdef
  have hv : v ∈ piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ) := mem_piPeriods.2 fun i ↦ by
    rw [Int.mem_zmultiples_iff, hvdef]
    by_cases hi : i = τ
    · subst hi
      rw [Pi.single_eq_same]
      exact dvd_mul_right 2 a
    · rw [Pi.single_eq_of_ne hi]
      exact dvd_zero 2
  set ΛB := (insert (⟨0, τ⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA).image
    fun l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      (⟨l.site + v, l.dir⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) with hΛBdef
  have hshift : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))
      ↦ G) (ΛB : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))),
      cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
        ((insert (⟨0, τ⟩ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) ΛA : Finset _) :
          Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] (linkShift (G := G) v) :=
    measurable_cylinderEvents_iff.2 fun l hl ↦ measurable_cylinderEvent_apply
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hl)))
  have hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦
      G) (ΛB : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] fun ω ↦ A (linkShift v ω) :=
    hAm'.comp hshift
  have hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin (d + 1) → ℤ)),
      m ≤ y τ - y σ ∧ y τ - y σ ≤ m + (4 * h₀ : ℕ) := by
    intro l hl y hy
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
    have hvτ : v τ = 2 * a := by rw [hvdef, Pi.single_eq_same]
    have hvσ : v σ = 0 := by rw [hvdef, Pi.single_eq_of_ne hτσ.symm]
    rcases hy with rfl | rfl
    · have h := hslabA l' hl' l'.site (Set.mem_insert _ _)
      simp only [Pi.add_apply, hvτ, hvσ]
      constructor <;> linarith [h.1, h.2]
    · have h := hslabA l' hl' (l'.site + Pi.single l'.dir 1) (Set.mem_insert_of_mem _ rfl)
      simp only [Pi.add_apply, hvτ, hvσ] at h ⊢
      constructor <;> linarith [h.1, h.2]
  have hBC : ∀ F, |A (linkShift v F)| ≤ C := fun F ↦ hC _
  have hΛB : ΛB.Nonempty := (Finset.insert_nonempty _ _).image _
  have hρm : ∀ i j, Measurable fun x ↦ ((ρ : G →* unitaryGroup n ℂ) x : Matrix n n ℂ) i j :=
    fun i j ↦ ((continuous_subtype_val.comp ρ.continuous).matrix_elem i j).measurable
  have hf : Measurable fun g : G ↦ (Fintype.card n : ℝ) -
      RCLike.re (trace ((ρ : G →* unitaryGroup n ℂ) g : Matrix n n ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρm i i))
  have hcf : ∀ g : G, |(Fintype.card n : ℝ) -
      RCLike.re (trace ((ρ : G →* unitaryGroup n ℂ) g : Matrix n n ℂ))| ≤
        2 * Fintype.card n := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card ((ρ : G →* unitaryGroup n ℂ) g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have := isPotential_plaquettePotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) hf
  have := isAbsolutelySummable_plaquettePotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) hcf
  have := isPotential_diagFoldPotential (τ := τ) (σ := σ) (H := 4 * h₀)
    (B := fun ω ↦ A (linkShift v ω))
    (θ := latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn m))
    (hAmeas.comp (measurable_linkShift v)) hBm.dependsOn_of_cylinderEvents hΛB
  have := isAbsolutelySummable_diagFoldPotential (τ := τ) (σ := σ) (H := 4 * h₀)
    (B := fun ω ↦ A (linkShift v ω))
    (θ := latticeIsometry (R := ℤ) (G := G)
      (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn m)) (ΛB := ΛB) hBC
  obtain ⟨ρ', hρ'GP, hρ'Q, hρ'θ, hρ'RP, hρ'B⟩ := exists_mem_GP_diagFold hτσ hn ν
    (ρ : G →* unitaryGroup n ℂ) hρm hβ m hh₀ hΛB hBm hslab hBC hμ.1 fun w hw ↦ hμ.2 ⟨w, hw⟩
  have hper : IsLatticePeriodic (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
    ⟨diagFoldPeriods τ σ (4 * h₀), finiteIndex_diagFoldPeriods hτσ (by omega) ⟨2 * h₀, by ring⟩,
      fun w hw ↦ (hρ'Q ⟨w, hw⟩).map_eq⟩
  have h2 := (measurePreserving_mirrorReflection_and_linkShift_of_mem_GP ρ hρ ν hβ hρ'GP hper).2
  have eA : ∀ ν' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
      MeasurePreserving (linkShift v) ν' ν' → ∫ F, A F ∂ν' = ∫ F, A (linkShift v F) ∂ν' :=
    fun ν' hν' ↦ by
      conv_lhs => rw [← hν'.map_eq]
      exact integral_map hν'.measurable.aemeasurable hAmeas.aestronglyMeasurable
  refine ⟨ρ', ⟨hρ'GP, fun w ↦ h2 w w.2⟩, hρ'θ, fun Λ hΛ g ↦ hρ'RP Λ hΛ _ ?_
    ⟨‖g‖, fun F ↦ g.norm_coe_le_norm _⟩, ?_⟩
  · refine (g.continuous.measurable.comp (Finset.measurable_restrict Λ)).cylinderEvents_of_dependsOn
      fun F F' hFF' ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    funext l
    exact hFF' l l.2
  · rw [eA _ (hμ.2 ⟨v, hv⟩), eA _ (h2 v hv)]
    exact hρ'B

end FoldDomination

end LatticeGauge
