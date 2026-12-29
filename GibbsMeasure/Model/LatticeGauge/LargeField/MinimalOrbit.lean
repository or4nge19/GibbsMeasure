/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AverageLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower

/-!
# The minimal orbit of the variational problem on domains: the induction on the depth

T. Bałaban, *The variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`),
Theorem 1 (Intro.md:52): for data `V` on `𝔅_k` with small curvature (7), `ε₁ ≤ a₁`, there is a
minimal orbit of the action (5) in `𝔘_k({Ω_j}, B₃ε₁) ∩ 𝔙_k(𝔅_k, V)` (8), unique critical in (6)
for `B₃ε₁ ≤ ε₀ ≤ a₀`, with the regularity (9)–(10). This file owns the source's induction on the
depth `k` (§A, A.md:1–29) on the carrier objects: the depth-`k` problem is the action on `Ω₀`
(`domainWilsonAction`), the data the mixed data of the domains truncated after `k` steps
(`mixedData (truncatedDomains Ω k)`), (7) is `MixedCurvatureSmall`, `𝔘_k({Ω_j}, c)` is
`domainRegularSet (fun _ ↦ c) (fun _ ↦ c) Ω k Ω₀` with Bałaban's `D⋆ ∂U` as link observable
(`plaquetteDivergence (Pi.single · 1) 1`, CMP 102b (2)), the critical configurations of (5) in (6)
are `IsCriticalConfiguration` in the matrix coordinates of the links.

* `IsCriticalConfiguration`, `IsMinimalConfiguration.isCriticalConfiguration`: critical
  configurations (stationary along the differentiable curves in the class and the fibre); minimal
  ones are critical for an action differentiable in the coordinates
  (`exists_differentiable_domainWilsonAction`: the action (5) is).
* `norm_plaquetteDivergence_le_of_meets`: `‖D⋆ ∂U(l)‖ ≤ |ι| · 2δ` from the plaquettes through `l`.

* `exists_isMinimalConfiguration_of_step`: **reduction of the existence clause of [CMP 102b,
  Thm 1]** (a minimal configuration in (8) for every data with (7), at every depth `1 ≤ k ≤ K`,
  with constants `B₃`, `B₅` independent of `k`) to, at each depth, the source's
  * (11) corrected (A.md:4 is false at the same `ε₁`:
    `LargeField.not_forall_exists_mixedCurvatureSmall_preparation`, Divergences E0-INTERFACE): a
    tower of data of every lower depth with (7) at `Cε₁`, the fibre of each in the fibre of the next
    (rs31 (4.2), a fixed curvature loss `C`);
  * Proposition 7, second clause (E.md:207), from a `U₀` with (14) (A.md:27) at `C₁ = L³` on the
    intermediate depths and `C₁ = CL³` on the last: a minimal configuration in (6) at
    `ε₀ = B₅e` (`B₅ = O(1)C₁B₃`);
  * Proposition 8 (F.md:173) as printed: every critical configuration of (5) in (6) lies in (8),
    at `e = Cε₁` on the intermediate depths and at the original `ε₁` on the last;
  and the depth `0` (the case `k = 1` of A.md:30, `U₀ = V₀`) is proved: data with (7) at
  `ε₁ > 0` are the data of a field of `𝔘_0({Ω_j}, B₃ε₁)` for `B₃ ≥ 1`, `B₃ ≥ 4|ι|`
  (`exists_mem_preimage_domainRegularSet_zero`).
  The induction is the source's (12)–(13) on the prepared tower (rs31 §5.1): the minimal
  configuration of depth `r` at `Ψ r` is in `𝔘_r(B₃Cε₁)`, hence in `𝔘_{r+1}(L³B₃Cε₁)`
  (`domainRegularSet_const_subset_succ`, CMP 102b (13)) and in the fibre of `Ψ (r + 1)`: it is the
  `U₀` of (14). The constant is reset to `B₃` at every depth by Proposition 8, and to the original
  `ε₁` at the last; no one-step bound is iterated. The earlier reading of Proposition 8 on minimal
  configurations of the current class on the whole torus is false
  (`exists_isMinimalConfiguration_not_mem_domainRegularSet`, Divergences T1-H8-FORM).
* `exists_isMinimalConfiguration_of_step_of_separated`: the same reduction with the corrected (11)
  proved (`exists_preparedTower`, rs31 §4) at `C = 1 + 4 (1 + π) (2 (d + 1) L)²`, for the
  separation `L (d + 4) ≤ ϱ`: it is reduced to Propositions 7 (second clause) and 8 only.
* `exists_axial_of_isMinimalConfiguration`: every minimal configuration has a gauge
  transform in the axial gauge `Ax_k` of every level (A.md:63–66, CMP 99a (1.15)–(1.19)) which is
  minimal with the same data (`exists_axialGauge`, E4).

**Where the hypotheses are proved**, for `Ω₀` a large torus: Proposition 7, second clause, is
`exists_isDomainMinimiser_of_background_step`, and its first clause, the uniqueness of the critical
orbit, `exists_isCriticalConfiguration_iff_gaugeTransform` (`…LargeField.VariationalProblemTorus`);
Proposition 8 is `exists_mem_domainRegularSet_max_of_isCriticalConfiguration`
(`…LargeField.CriticalRegularityChart`) with the halving reset. The theorem on every domain sequence
is `exists_minimal_and_unique_critical_of_mixedCurvatureSmall` (`…LargeField.VariationalTheorem`).
**Owed**: the regularity (9)–(10) (F.md:181, (169)).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- A retained bond of the data of depth `0` has an end point in `Ω₀`. -/
theorem mem_or_mem_of_mem_retainedBonds_truncatedDomains_zero
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l ∈ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K)) :
    l.site ∈ Ω 0 ∨ l.target (Pi.single · 1) ∈ Ω 0 := by
  have h := (mem_retainedBonds.1 hl).1
  simp only [levelSites, Fin.val_last, Finset.mem_image, Finset.mem_filter,
    truncatedDomains, le_refl, ↓reduceIte] at h
  rcases h with ⟨x, ⟨hx, -⟩, hxl⟩ | ⟨x, ⟨hx, -⟩, hxl⟩
  · rw [towerIndex_self] at hxl
    exact Or.inl (hxl ▸ hx)
  · rw [towerIndex_self] at hxl
    exact Or.inr (hxl ▸ hx)

/-! ### Critical configurations -/

/-- **Critical configurations** (CMP 102b (5)–(6), Proposition 8, F.md:173: "a critical
configuration of (5) in the space (6)"): `U` lies in the class `R` and in the fibre `M U = V`,
and the action `S` is stationary along every curve `γ` through `U` which stays in `R` and in the
fibre near `0` and is differentiable at `0` in the ambient coordinates `j`: `(S ∘ γ)'(0) = 0`.
Minimal configurations of an action differentiable in the coordinates are critical
(`IsMinimalConfiguration.isCriticalConfiguration`). -/
def _root_.LatticeGauge.IsCriticalConfiguration {C D E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (j : C → E) (S : C → ℝ) (M : C → D) (R : Set C) (V : D) (U : C) :
    Prop :=
  U ∈ R ∧ M U = V ∧ ∀ γ : ℝ → C, γ 0 = U → (∀ᶠ t in 𝓝 0, γ t ∈ R ∧ M (γ t) = V) →
    DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 → HasDerivAt (fun t ↦ S (γ t)) 0 0

/-- **Minimal configurations are critical**, for an action which is a function of the coordinates
`j` differentiable at the configuration: along a curve in the class and the fibre, `S ∘ γ` has a
local minimum at `0` and is differentiable there. -/
theorem _root_.LatticeGauge.IsMinimalConfiguration.isCriticalConfiguration {C D E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C}
    {V : D} {U : C} {S' : E → ℝ} (hS : ∀ U, S U = S' (j U)) (hd : DifferentiableAt ℝ S' (j U))
    (h : IsMinimalConfiguration S M R V U) : IsCriticalConfiguration j S M R V U := by
  refine ⟨h.1, h.2.1, fun γ hγ hev hγd ↦ ?_⟩
  rw [← hγ] at hd
  have hc := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγd.hasDerivAt
  have hmin : IsLocalMin (S' ∘ fun t ↦ j (γ t)) 0 := by
    filter_upwards [hev] with t ht
    simp only [Function.comp_apply, ← hS, hγ]
    exact h.2.2 _ ht.1 ht.2
  rw [hmin.hasDerivAt_eq_zero hc] at hc
  simpa only [Function.comp_def, ← hS] using hc

/-- **Bałaban's `D⋆ ∂U` is bounded by the plaquettes through its link**: if the plaquettes with
both end points of `l` as corners are within `δ` of `1`, then `‖D⋆ ∂U(l)‖ ≤ |ι| · 2δ` at the unit
spacing (each term of `plaquetteDivergence_apply` is a difference of a conjugate of such a
plaquette and of such a plaquette, `norm_coe_unitary_inv_mul_mul_sub_one`). -/
theorem norm_plaquetteDivergence_le_of_meets {X A : Type*} [AddCommGroup X] [CStarAlgebra A]
    (e : ι → X) {δ : ℝ} (hδ : 0 ≤ δ) (W : LatticeLink X ι → unitary A) (l : LatticeLink X ι)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e {l.site} → p.Meets e {l.site + e l.dir} →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) :
    ‖plaquetteDivergence e 1 W l‖ ≤ Fintype.card ι * (2 * δ) := by
  have key (a b u : unitary A) (ha : ‖(a : A) - 1‖ ≤ δ) (hb : ‖(b : A) - 1‖ ≤ δ) :
      ‖((u⁻¹ * a * u : unitary A) : A) - (b : A)‖ ≤ 2 * δ := by
    calc ‖((u⁻¹ * a * u : unitary A) : A) - (b : A)‖
        = ‖(((u⁻¹ * a * u : unitary A) : A) - 1) - ((b : A) - 1)‖ := by congr 1; abel
      _ ≤ ‖((u⁻¹ * a * u : unitary A) : A) - 1‖ + ‖(b : A) - 1‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by rw [CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]; linarith
  rw [plaquetteDivergence_apply, inv_one, one_smul]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _ν : ι, 2 * δ := Finset.sum_le_sum fun ν _ ↦ ?_
    _ = _ := by simp
  split_ifs with h h'
  · refine key _ _ _ (hW ⟨l.site - e ν, ν, l.dir, h⟩ ?_ ?_) (hW ⟨l.site, ν, l.dir, h⟩ ?_ ?_)
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _)))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
    · exact Or.inl (Set.mem_singleton _)
    · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton _)))
  · rw [norm_neg]
    refine key _ _ _ (hW ⟨l.site - e ν, l.dir, ν, h'⟩ ?_ ?_) (hW ⟨l.site, l.dir, ν, h'⟩ ?_ ?_)
    · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _))))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
    · exact Or.inl (Set.mem_singleton _)
    · exact Or.inr (Or.inl (Set.mem_singleton _))
  · rw [norm_zero]
    linarith

omit [Fintype ι] in
/-- **The staple transports of a link are near `1` when the plaquettes through it are**: if the
plaquettes with both end points of `⟨x, μ⟩` as corners are within `ε` of `1`, so are the two
staple transports of `⟨x, μ⟩` along `±ν` (`pathHolonomy_stapleWord`; the hypothesis of
`norm_pathHolonomy_stapleWord_sub_one_le` reads every plaquette at `x` and `x - e ν`). -/
theorem norm_pathHolonomy_stapleWord_sub_one_le_of_meets {X A : Type*} [AddCommGroup X]
    [CStarAlgebra A] (e : ι → X) (W : LatticeLink X ι → unitary A) (x : X) (μ ν : ι) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e {x} → p.Meets e {x + e μ} →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) (b : Bool) :
    ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε := by
  have hsq (y : X) (hy : y = x ∨ y = x - e ν) :
      ‖((squareHolonomy e W y μ ν : unitary A) : A) - 1‖ ≤ ε := by
    rcases lt_trichotomy μ ν with h | rfl | h
    · refine hW ⟨y, μ, ν, h⟩ ?_ ?_ <;> rcases hy with rfl | rfl
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _))))
      · exact Or.inr (Or.inl (Set.mem_singleton _))
      · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
    · have h1 : squareHolonomy e W y μ μ = 1 := by simp [squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      exact hε
    · have h1 : squareHolonomy e W y μ ν = (squareHolonomy e W y ν μ)⁻¹ := by
        simp only [squareHolonomy]
        group
      rw [h1, CStarRing.norm_coe_unitary_inv_sub_one]
      refine hW ⟨y, ν, μ, h⟩ ?_ ?_ <;> rcases hy with rfl | rfl
      · exact Or.inl (Set.mem_singleton _)
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _)))
      · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton _)))
      · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
  obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e W x μ ν
  cases b
  · rw [hf, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
      CStarRing.norm_coe_unitary_inv_sub_one]
    exact hsq _ (Or.inr rfl)
  · rw [ht]
    exact hsq _ (Or.inl rfl)

omit [LinearOrder ι] in
/-- **The current with a projection is the projection of the current**:
`J_π = π J`, `J` the current with the identity (`current` is `ξ⁻³` times a sum of terms `π(Im W)`,
`π` linear). -/
theorem current_eq_apply_current_id {X A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)
    {Γ : Type*} [Group Γ] [MulAction Γ A] (proj : A →L[ℂ] A) (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (l : LatticeLink X ι) :
    current e proj ξ U l = proj (current e (ContinuousLinearMap.id ℂ A) ξ U l) := by
  simp only [current, ContinuousLinearMap.map_smul_of_tower, map_sum, ContinuousLinearMap.id_apply]

omit [Fintype ι] in
/-- **A plaquette with the site `x` as a corner has layer at least that of `x`.** -/
theorem layer_le_plaquetteLayer_of_meets {X : Type*} [AddCommGroup X] [DecidableEq X]
    (e : ι → X) (k : ℕ) (Ω : ℕ → Finset X) {x : X} {p : LatticePlaquette X ι}
    (h : p.Meets e {x}) : Multiscale.layer k Ω x ≤ plaquetteLayer e k Ω p := by
  simp only [plaquetteLayer, le_max_iff]
  rcases h with h | h | h | h <;> rw [Set.mem_singleton_iff] at h <;> rw [← h] <;> simp

/-- **The class with `D⋆ ∂U` is in the class with the current, at any projection** (the class
form of `mem_domainRegularSet_of_plaquetteDivergence`; T. Bałaban, CMP 99 (1985) 75, (1.9), and
CMP 109 (1987) 249, (1.2), (1.8)): on any region `Y` and for any domains, a field of the class
at the constant pair `(α₀, α₀)` with Bałaban's `D⋆ ∂U` (`plaquetteDivergence e 1`, CMP 102b (2))
has the current `π J` (`current e proj 1`) below `C α₀ (1 + |ι| α₀) L^{-3j}` on the links of
layer `j` meeting `Y`, for every `C ≥ ‖π‖`, `C > 0` (`C = 2` for the traceless part,
`Matrix.norm_tracelessPartCLM_le`): the staples of a link are the plaquettes through it, which
meet `Y` and have layer at least the link's (`norm_plaquetteDivergence_sub_le`). -/
theorem domainRegularSet_plaquetteDivergence_subset_current {X A : Type*} [AddCommGroup X]
    [DecidableEq X] [CStarAlgebra A] (e : ι → X) {k : ℕ} {Ω : ℕ → Finset X} {Y : Set X}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (proj : A →L[ℂ] A) {C : ℝ} (hC : ‖proj‖ ≤ C) (hC₀ : 0 < C) :
    domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω k Y ⊆
      domainRegularSet e (current e proj 1) L (fun _ ↦ α₀)
        (fun _ ↦ C * (α₀ * (1 + Fintype.card ι * α₀))) Ω k Y := by
  intro U hU
  refine ⟨hU.1, fun l hlY ↦ ?_⟩
  set q := levelSpacing L (linkLayer e k Ω l) with hq
  have hq0 : 0 < q := levelSpacing_pos (NeZero.pos L) _
  have hq1 : q ≤ 1 := by
    simpa [q, levelSpacing] using
      levelSpacing_anti (L := L) NeZero.one_le (Nat.zero_le (linkLayer e k Ω l))
  have hD : ‖plaquetteDivergence e 1 U l‖ < α₀ * q ^ 3 := hU.2 l hlY
  have hS : ∀ ν b, ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
      α₀ * q ^ 2 := fun ν b ↦ by
    refine norm_pathHolonomy_stapleWord_sub_one_le_of_meets e U l.site l.dir ν (by positivity)
      (fun p h₁ h₂ ↦ ?_) b
    have hpY : p.Meets e Y := by
      rcases hlY with h | h
      · exact h₁.mono (Set.singleton_subset_iff.2 h)
      · exact h₂.mono (Set.singleton_subset_iff.2 h)
    have hle : linkLayer e k Ω l ≤ plaquetteLayer e k Ω p :=
      max_le (layer_le_plaquetteLayer_of_meets e k Ω h₁) (layer_le_plaquetteLayer_of_meets e k Ω h₂)
    refine (hU.1 p hpY).le.trans ?_
    exact antitone_const_mul_levelSpacing_pow NeZero.one_le hα₀ 2 hle
  have hb := norm_plaquetteDivergence_sub_le e one_pos U l hS
  rw [one_pow, one_smul, inv_one, one_mul] at hb
  set J := current e (ContinuousLinearMap.id ℂ A) 1 U l
  set D := plaquetteDivergence e 1 U l
  have hIJ : ‖Complex.I • J‖ = ‖J‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have htri : ‖J‖ ≤ ‖D‖ + Fintype.card ι * (α₀ * q ^ 2) ^ 2 := by
    rw [← hIJ]
    have := norm_sub_le D (D - Complex.I • J)
    rw [sub_sub_cancel] at this
    linarith
  have hq3 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
  have hd : (0 : ℝ) ≤ Fintype.card ι * α₀ ^ 2 := by positivity
  have hJ : ‖J‖ < α₀ * (1 + Fintype.card ι * α₀) * q ^ 3 := by
    have e₁ : (Fintype.card ι : ℝ) * (α₀ * q ^ 2) ^ 2 = Fintype.card ι * α₀ ^ 2 * q ^ 4 := by
      ring
    have e₂ : α₀ * (1 + Fintype.card ι * α₀) * q ^ 3 =
        α₀ * q ^ 3 + Fintype.card ι * α₀ ^ 2 * q ^ 3 := by ring
    rw [e₂]
    linarith [mul_le_mul_of_nonneg_left hq3 hd]
  change ‖current e proj 1 U l‖ < C * (α₀ * (1 + Fintype.card ι * α₀)) * q ^ 3
  rw [current_eq_apply_current_id]
  calc ‖proj J‖ ≤ ‖proj‖ * ‖J‖ := proj.le_opNorm J
    _ ≤ C * ‖J‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
    _ < C * (α₀ * (1 + Fintype.card ι * α₀) * q ^ 3) := mul_lt_mul_of_pos_left hJ hC₀
    _ = C * (α₀ * (1 + Fintype.card ι * α₀)) * q ^ 3 := by ring

/-- **The minimisers of the region problem with `D⋆ ∂U` lie in the class of the step**: the
bridge from CMP 102b Theorem 1 (minimisers in the class (8), `𝔘_k({Ω_j}, B₃ε₁)` with
Bałaban's `D⋆ ∂U`, CMP 102b (2)) to the class of the step, which reads the current
`J = D⋆ η⁻² π Im ∂U` of CMP 109 (1987) 249, p. 261, (1.8) (`IsDomainStepCritical`,
`domainStepCritical`; the space `𝔘_k(ε₀)` of CMP 109 p. 260, (1.2), and p. 265, on the
domains): a minimiser in the class with `D⋆ ∂U` at the constant threshold `c ≥ 0` (`c = B₃ε₁`,
the conclusion of `exists_isMinimalConfiguration_of_step`) lies in the class with the current
and the traceless projection at the constant threshold `ε₀`, for every `ε₀ ≥ 2c(1 + |ι|c)`
(`domainRegularSet_plaquetteDivergence_subset_current` at `C = 2`). CMP 109 p. 260 composes the
two at `c = ε₀` ("implied by the condition on `V`, with `2ε₀` replaced by `B₃⁻¹ε₀`, see
Theorem 1 [15]"); the comparison of `D⋆ ∂U` with `J` costs the factor `‖π‖(1 + |ι|c)`, and
the composition proved here takes `ε₁` with `2B₃ε₁(1 + |ι|B₃ε₁) ≤ ε₀` (Divergences
T1-J-BRIDGE). Membership only: the minimality is among the fields of the class with `D⋆ ∂U`. -/
theorem mem_domainRegularSet_current_of_isDomainMinimiser
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {X : Set (ι → ZMod (towerSize L N K))} {Φ : MixedField ι n L N K Ω}
    {U : LevelField ι n L N K} {c ε₀ : ℝ} (hc : 0 ≤ c)
    (hε₀ : 2 * (c * (1 + Fintype.card ι * c)) ≤ ε₀)
    (hU : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ c) (fun _ ↦ c) Ω k X Φ U) :
    toUnitaryLevelField U ∈ domainRegularSet (Pi.single · 1)
      (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      Ω k X := by
  have hcε : c ≤ ε₀ := by
    have : 0 ≤ Fintype.card ι * c := mul_nonneg (Nat.cast_nonneg _) hc
    nlinarith
  exact domainRegularSet_mono (fun _ ↦ hcε) (fun _ ↦ hε₀) X
    (domainRegularSet_plaquetteDivergence_subset_current (Pi.single · 1) hc
      (Matrix.tracelessPartCLM n) (Matrix.norm_tracelessPartCLM_le n) two_pos hU.1)

/-- **The action on a domain is a differentiable function of the matrices of the links** (CMP
102b (5)): it is `W ↦ ∑_{p ⊂ Ω₀} (1 - Re tr (W(b₁) W(b₂) W(b₃)⋆ W(b₄)⋆) / n)` at the matrices
`W(b) = U(b)`, the inverse of a unitary being its adjoint. -/
theorem exists_differentiable_domainWilsonAction {m : ℕ}
    (Ω₀ : Set (ι → ZMod (towerSize L N m))) :
    ∃ S : (LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ) → ℝ,
      Differentiable ℝ S ∧ ∀ U : LevelField ι n L N m,
        domainWilsonAction Ω₀ U = S fun l ↦ (U l : Matrix n n ℂ) := by
  classical
  have hT : Differentiable ℝ (fun X : Matrix n n ℂ ↦ X.trace) :=
    (LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)).differentiable
  refine ⟨fun W ↦ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
    if p.corners (Pi.single · 1) ⊆ Ω₀ then 1 - ((Fintype.card n : ℂ)⁻¹ *
      (W ⟨p.site, p.dir1⟩ * W ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ *
        star (W ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) * star (W ⟨p.site, p.dir2⟩)).trace).re
    else 0, ?_, fun U ↦ ?_⟩
  · refine Differentiable.fun_sum fun p _ ↦ ?_
    split_ifs
    · fun_prop
    · fun_prop
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · simp only [normalizedWilsonEnergy, plaquetteHolonomy, squareHolonomy,
        toUnitaryLevelField, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star,
        Matrix.specialUnitaryGroup.coe_toUnitary]
    · rfl

/-- **The depth `0` of [CMP 102b, Thm 1]** (A.md:30, the case `k = 1`: `U₀ = V₀`): data of depth
`0` with (7) at `ε₁ > 0` are the data of a field of `𝔘_0({Ω_j}, B₃ε₁)` on every region `X`, for
`B₃ ≥ 1` and `B₃ ≥ 4|ι|`, for a link observable `S` bounded by `4|ι|` times the defects of the
plaquettes through the link (the current `current e (Matrix.tracelessPartCLM n) 1`:
`norm_current_le_of_meets`, `|π| ≤ 2`; Bałaban's `D⋆ ∂U`: `norm_plaquetteDivergence_le_of_meets`):
the data extended by `1` (`mixedLink` at the finest level). Its plaquettes are those of the data on
the plaquettes of `Ω₀` (bounded by (7)) and `1` elsewhere. -/
theorem exists_mem_preimage_domainRegularSet_zero
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    (hS : ∀ W l {δ : ℝ}, 0 ≤ δ → (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.Meets (Pi.single · 1) {l.site} → p.Meets (Pi.single · 1) {l.site + Pi.single l.dir 1} →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          δ) → ‖S W l‖ ≤ 4 * Fintype.card ι * δ)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (X : Set (ι → ZMod (towerSize L N K))) {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₁ : 1 ≤ B₃)
    (hB : 4 * Fintype.card ι ≤ B₃) (Φ : MixedField ι n L N K (truncatedDomains Ω 0))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω 0) ε₁ Φ) :
    ∃ U ∈ ((domainRegularSet (Pi.single · 1) S L (fun _ ↦ B₃ * ε₁)
        (fun _ ↦ B₃ * ε₁) Ω 0 X).preimage toUnitaryLevelField),
      mixedData (truncatedDomains Ω 0) U = Φ := by
  obtain ⟨U, hU⟩ : ∃ U : LevelField ι n L N K,
      mixedLink (truncatedDomains Ω 0) Φ (Fin.last K) = U := ⟨_, rfl⟩
  have hU1 (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl : l.site ∉ Ω 0)
      (hl' : l.target (Pi.single · 1) ∉ Ω 0) : U l = 1 := by
    rw [← hU]
    have hr : l ∉ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K) := fun h ↦
      (mem_or_mem_of_mem_retainedBonds_truncatedDomains_zero h).elim hl hl'
    simp only [mixedLink, hr, Fin.val_last, Nat.not_succ_le_self,
      ↓reduceDIte]
  have hhol (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < ε₁ := by
    have heq := coe_plaquetteHolonomy_toUnitary U p (Pi.single · 1)
    change ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦
      Matrix.specialUnitaryGroup.toUnitary (U l)) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ < ε₁
    rw [heq]
    by_cases hp : IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p
    · rw [← hU]
      exact hΦ (Fin.last K) p hp
    · have hc : ∀ y ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _), y ∉ Ω 0 := by
        intro y hy hy0
        refine hp ⟨?_, Or.inr ?_⟩
        · simp only [Fin.val_last, Nat.sub_self, truncatedDomains, le_refl, ↓reduceIte]
          have hm : y ∈ (Ω 0).image (towerIndex L N K K) :=
            Finset.mem_image.2 ⟨y, hy0, towerIndex_self y⟩
          rcases hy with rfl | rfl | rfl | rfl <;> simp only [hm, true_or, or_true]
        · simp [truncatedDomains]
      have h1 : plaquetteHolonomy (Pi.single · 1) U p = 1 := by
        rw [plaquetteHolonomy_congr_of_links (V' := 1) fun l hl ↦ ?_]
        · simp [plaquetteHolonomy, squareHolonomy]
        have hcl : l.site ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
            p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _) ∧
            l.target (Pi.single · 1) ∈ ({p.site, p.site + Pi.single p.dir1 1,
              p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
              Set _) := by
          rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
            simp [LatticeLink.target, add_right_comm]
        exact hU1 l (hc _ hcl.1) (hc _ hcl.2)
      rw [h1]
      simpa using hε₁
  obtain ⟨δ, hδ0, hδ, hle⟩ : ∃ δ, 0 ≤ δ ∧ δ < ε₁ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := by
    rcases isEmpty_or_nonempty (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) with h | h
    · exact ⟨0, le_rfl, hε₁, fun p ↦ (IsEmpty.false p).elim⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_max
        fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
      exact ⟨_, norm_nonneg _, hhol p₀, hp₀⟩
  have hB0 : 0 < B₃ := by linarith
  refine ⟨U, ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩, ?_⟩
  · rw [Nat.le_zero.1 (plaquetteLayer_le _ 0 Ω p), levelSpacing, pow_zero, inv_one, one_pow,
      mul_one]
    exact (hhol p).trans_le (by nlinarith)
  · rw [Nat.le_zero.1 (linkLayer_le _ 0 Ω l)]
    have hs : levelSpacing L 0 = 1 := by simp [levelSpacing]
    rw [hs, one_pow, mul_one]
    refine (hS (toUnitaryLevelField U) l hδ0 fun p _ _ ↦ hle p).trans_lt ?_
    calc 4 * Fintype.card ι * δ ≤ B₃ * δ := mul_le_mul_of_nonneg_right hB hδ0
      _ < B₃ * ε₁ := mul_lt_mul_of_pos_left hδ hB0
  · funext i b
    have hi : K ≤ (i : ℕ) := le_of_mem_retainedBonds le_rfl (fun j hj ↦ by
      simp only [truncatedDomains, ite_eq_right_iff]
      intro h
      omega) b.2
    obtain rfl : i = Fin.last K := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) hi)
    change finestAverage L N K U b.1 = _
    rw [finestAverage_self_apply, ← hU]
    simp only [mixedLink, b.2, ↓reduceDIte]

/-- **Reduction of the existence clause of [CMP 102b, Thm 1] to a prepared data tower and
Propositions 7 (second clause) and 8 at each depth** (Divergences E2-ROUTE, E0-INTERFACE,
T1-H8-FORM; for `Ω₀` a large torus the hypotheses are theorems, see the header; the depth `0` is
`exists_mem_preimage_domainRegularSet_zero`). The classes are the printed `𝔘_k({Ω_j}, c)` of CMP
102b (2): the plaquettes and the links meeting `Ω_j` at the threshold of their layer, the link
observable Bałaban's `D⋆ ∂U` at the unit spacing (`plaquetteDivergence (Pi.single · 1) 1`),
region `Ω₀`; the minimisers are `IsDomainMinimiser` on the domains truncated after the depth,
whose class is that of `Ω` (`domainRegularSet_truncatedDomains_self`). The source's (11) at the
same `ε₁` (A.md:4) is false (`not_forall_exists_mixedCurvatureSmall_preparation`, Divergences
E0-INTERFACE); its correction is a tower of
data of every depth with a fixed curvature loss `C` (rs31 §4: `C = 1 + 4(1 + π)(2(d + 1)L)²`),
used as in rs31 §5.1: the intermediate depths run at `e = Cε₁`, the last at the original `ε₁`.
For a domain sequence `Ω`, `ε₁ > 0`, `C > 0` and constants `B₃ ≥ max 1 (4|ι|)`, `B₅ ≥ B₃`: if
* (`hT`, rs31 (4.2), the corrected (11)) every data `Φ` of depth `k ≤ K` with (7) at `ε₁` are the
  top of data `Ψ r` of every depth `r ≤ k` with (7) at `Cε₁`, every field with the data `Ψ r` of
  depth `r < k` having the data `Ψ (r + 1)`;
* (`h₇`, Proposition 7 from (14)) at depth `k + 1 ≤ K`, at `(e, C₁) = (Cε₁, L³)` and
  `(e, C₁) = (ε₁, CL³)`: for data `Φ` with (7) at `e` and a field `U₀ ∈ 𝔘_{k+1}({Ω_j}, C₁B₃e)`
  with the data `Φ`, the action (5) on `Ω₀` has a minimal configuration of
  `𝔘_{k+1}({Ω_j}, B₅e)` with the data `Φ`;
* (`h₈`, Proposition 8 as printed, F.md:173, at `ε₀ = B₅e`) at depth `k + 1 ≤ K` and
  `e ∈ {Cε₁, ε₁}`: every critical configuration of (5) in the space (6) at `ε₀ = B₅e`
  (`IsCriticalConfiguration` in the matrix coordinates of the links) with data `Φ` satisfying (7)
  at `e` lies in the space (8) at `B₃e`; the source's `ε₀ ≤ a₅` is `B₅Cε₁ ≤ a₅`;

then at every depth `1 ≤ k ≤ K` every data with (7) at `ε₁` have a minimal configuration of the
action on `Ω₀` among the fields of `𝔘_k({Ω_j}, B₃ε₁)` (CMP 102b (8)) with these data. Minimal
configurations are critical (`IsMinimalConfiguration.isCriticalConfiguration`,
`exists_differentiable_domainWilsonAction`). The earlier reading of `h₈` on minimal configurations
of the current class on the whole torus is false
(`exists_isMinimalConfiguration_not_mem_domainRegularSet`, Divergences T1-H8-FORM). -/
theorem exists_isMinimalConfiguration_of_step {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {ε₁ C B₃ B₅ : ℝ} (hε₁ : 0 < ε₁) (hC : 0 < C)
    (hB₁ : 1 ≤ B₃) (hB₄ : 4 * Fintype.card ι ≤ B₃) (hB : B₃ ≤ B₅)
    (hT : ∀ k ≤ K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω k),
      MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ →
      ∃ Ψ : (r : ℕ) → MixedField ι n L N K (truncatedDomains Ω r), Ψ k = Φ ∧
        (∀ r ≤ k, MixedCurvatureSmall (truncatedDomains Ω r) (C * ε₁) (Ψ r)) ∧
        ∀ r < k, ∀ U : LevelField ι n L N K, mixedData (truncatedDomains Ω r) U = Ψ r →
          mixedData (truncatedDomains Ω (r + 1)) U = Ψ (r + 1))
    (h₇ : ∀ e C₁ : ℝ, e = C * ε₁ ∧ C₁ = (L : ℝ) ^ 3 ∨ e = ε₁ ∧ C₁ = C * (L : ℝ) ^ 3 →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ →
      ∀ U₀ ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ C₁ * (B₃ * e)) (fun _ ↦ C₁ * (B₃ * e)) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField),
        mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ →
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) (truncatedDomains Ω (k + 1)) (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U)
    (h₈ : ∀ e : ℝ, e = C * ε₁ ∨ e = ε₁ →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ → ∀ U : LevelField ι n L N K,
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω (k + 1)))
          (((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) Ω (k + 1)
            (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) Φ U →
        U ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ B₃ * e) (fun _ ↦ B₃ * e) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) :
    ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω (k + 1)) (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U := by
  intro k hk Φ hΦ
  obtain ⟨Ψ, hΨk, hΨ, hfib⟩ := hT (k + 1) hk Φ hΦ
  have he : 0 < C * ε₁ := mul_pos hC hε₁
  obtain ⟨A, hAd, hA⟩ :=
    exists_differentiable_domainWilsonAction (n := n) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
  have hS : ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) l
      {δ : ℝ}, 0 ≤ δ → (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) {l.site} → p.Meets (Pi.single · 1) {l.site + Pi.single l.dir 1} →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
            1‖ ≤ δ) → ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ 4 * Fintype.card ι * δ :=
    fun W l δ hδ hW ↦ (norm_plaquetteDivergence_le_of_meets _ hδ W l hW).trans (by
      have : (0 : ℝ) ≤ Fintype.card ι * δ := mul_nonneg (Nat.cast_nonneg _) hδ
      linarith)
  -- the fields of the prepared depths `r ≤ k` in `𝔘_r(B₃Cε₁)` (CMP 102b (12)–(14), rs31 §5.1)
  have hE : ∀ r ≤ k, ∃ U ∈ ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ B₃ * (C * ε₁))
      (fun _ ↦ B₃ * (C * ε₁)) Ω r (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage
        toUnitaryLevelField), mixedData (truncatedDomains Ω r) U = Ψ r := by
    intro r
    induction r with
    | zero =>
      intro _
      exact exists_mem_preimage_domainRegularSet_zero hS _ he hB₁ hB₄ (Ψ 0)
        (hΨ 0 (Nat.zero_le _))
    | succ r ih =>
      intro hr
      obtain ⟨U₀, hU₀, hU₀Ψ⟩ := ih (by omega)
      obtain ⟨U, hU⟩ := h₇ (C * ε₁) ((L : ℝ) ^ 3) (Or.inl ⟨rfl, rfl⟩) r (by omega) (Ψ (r + 1))
        (hΨ (r + 1) (by omega)) U₀
        (Set.preimage_mono (domainRegularSet_const_subset_succ NeZero.one_le
          (mul_pos (by linarith) he).le (hΩ.antitone r (by omega)) _) hU₀)
        (hfib r (by omega) U₀ hU₀Ψ)
      unfold IsDomainMinimiser at hU
      rw [domainRegularSet_truncatedDomains_self,
        truncatedDomains_of_le (Nat.zero_le _)] at hU
      exact ⟨U, h₈ (C * ε₁) (Or.inl rfl) r (by omega) (Ψ (r + 1)) (hΨ (r + 1) (by omega)) U
        (hU.isCriticalConfiguration hA hAd.differentiableAt), hU.2.1⟩
  -- the last step at the original `ε₁`, from the reference at `C₁ = CL³` (rs31 (5.2))
  obtain ⟨U₀, hU₀, hU₀Ψ⟩ := hE k le_rfl
  have hc : (fun _ : ℕ ↦ (L : ℝ) ^ 3 * (B₃ * (C * ε₁))) = fun _ ↦ C * (L : ℝ) ^ 3 * (B₃ * ε₁) :=
    funext fun _ ↦ by ring
  have hU₀' := Set.preimage_mono (domainRegularSet_const_subset_succ NeZero.one_le
    (mul_pos (by linarith) he).le (hΩ.antitone k hk) _) hU₀
  rw [hc] at hU₀'
  obtain ⟨U, hU⟩ := h₇ ε₁ (C * (L : ℝ) ^ 3) (Or.inr ⟨rfl, rfl⟩) k hk Φ hΦ U₀ hU₀'
    (hΨk ▸ hfib k (Nat.lt_succ_self k) U₀ hU₀Ψ)
  unfold IsDomainMinimiser at hU
  rw [domainRegularSet_truncatedDomains_self,
    truncatedDomains_of_le (Nat.zero_le _)] at hU
  refine ⟨U, ?_⟩
  unfold IsDomainMinimiser
  rw [domainRegularSet_truncatedDomains_self,
    truncatedDomains_of_le (Nat.zero_le _)]
  exact ⟨h₈ ε₁ (Or.inr rfl) k hk Φ hΦ U (hU.isCriticalConfiguration hA hAd.differentiableAt),
    hU.2.1, fun U' hU' hM' ↦ hU.2.2 U' (Set.preimage_mono (domainRegularSet_mono
      (fun _ ↦ mul_le_mul_of_nonneg_right hB hε₁.le)
      (fun _ ↦ mul_le_mul_of_nonneg_right hB hε₁.le) _) hU') hM'⟩

/-- **Reduction of the existence clause of [CMP 102b, Thm 1] to Propositions 7 (second clause)
and 8 at each depth, the data tower proved** (Divergences E0-INTERFACE, E2-ROUTE, T1-H8-FORM;
for `h₇`, `h₈` see the header): `exists_isMinimalConfiguration_of_step` with its hypothesis `hT`
discharged by `exists_preparedTower` (rs31 §4, the corrected (11)) at the curvature loss
`C = 1 + 4 (1 + π) (2 (d + 1) L)²`, for the separation `L (d + 4) ≤ ϱ` of the domains (the
source's fixed constants with `R₁ M₁ ≥ L (d + 4)`, rs31 (4.1)). -/
theorem exists_isMinimalConfiguration_of_step_of_separated {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) * (Fintype.card ι + 4) ≤ ϱ) {ε₁ B₃ B₅ : ℝ} (hε₁ : 0 < ε₁)
    (hB₁ : 1 ≤ B₃) (hB₄ : 4 * Fintype.card ι ≤ B₃) (hB : B₃ ≤ B₅)
    (h₇ : ∀ e C₁ : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∧
          C₁ = (L : ℝ) ^ 3 ∨
        e = ε₁ ∧ C₁ = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) *
          (L : ℝ) ^ 3 →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ →
      ∀ U₀ ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ C₁ * (B₃ * e)) (fun _ ↦ C₁ * (B₃ * e)) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField),
        mixedData (truncatedDomains Ω (k + 1)) U₀ = Φ →
        ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) (truncatedDomains Ω (k + 1)) (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U)
    (h₈ : ∀ e : ℝ,
      e = (1 + 4 * (1 + Real.pi) * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) * ε₁ ∨ e = ε₁ →
      ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) e Φ → ∀ U : LevelField ι n L N K,
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω (k + 1)))
          (((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ B₅ * e) (fun _ ↦ B₅ * e) Ω (k + 1)
            (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) Φ U →
        U ∈ ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ B₃ * e) (fun _ ↦ B₃ * e) Ω (k + 1)
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField)) :
    ∀ k < K, ∀ Φ : MixedField ι n L N K (truncatedDomains Ω (k + 1)),
      MixedCurvatureSmall (truncatedDomains Ω (k + 1)) ε₁ Φ →
      ∃ U, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
        (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω (k + 1)) (k + 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U :=
  exists_isMinimalConfiguration_of_step hΩ hε₁ (by positivity) hB₁ hB₄ hB
    (exists_preparedTower hΩ hϱ) h₇ h₈

/-- **Minimal configurations in the axial gauge** (CMP 102b A.md:63–66: the axial gauge
`Ax_k(𝔅_k, U₀)` of CMP 99a (1.15)–(1.19), fixed by the gauge transformations (4)): uniformly in
the depth `K`, for every domain
sequence `Ω`, depth `k`, region `X` and thresholds `ε`, `εl`, a minimiser on the domains truncated
after `k` steps (`IsDomainMinimiser`, link observable `D⋆ ∂U` of CMP 102b (2), the class of
`exists_isMinimalConfiguration_of_step` and of `IsDomainStepCritical`) has a gauge transform
which is a minimiser
with the same data whose averaged contour variables are `1` at the non-centre sites of the blocks
of the domains of every level (`exists_axialGauge` at the truncated domains, E4). -/
theorem exists_axial_of_isMinimalConfiguration :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (k : ℕ) (ε₀ εl : ℕ → ℝ) (X : Set (ι → ZMod (towerSize L N K)))
        (Φ : MixedField ι n L N K (truncatedDomains Ω k)) (U : LevelField ι n L N K),
        IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) ε₀ εl
          (truncatedDomains Ω k) k X Φ U →
        ∃ W, IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) ε₀ εl
            (truncatedDomains Ω k) k X Φ W ∧
          ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites (truncatedDomains Ω k) m →
            levelContourVariable L N m (finestAverage L N (m + 1) W) x = 1 := by
  intro K M ϱ Ω hΩ k ε₀ εl X Φ U hU
  obtain ⟨u, hu, hc⟩ := exists_axialGauge (ι := ι) (n := n) (L := L) (N := N) K M ϱ
    (truncatedDomains Ω k) (isDomainSequence_truncatedDomains hΩ k) U
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U,
    ⟨(gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) u U).2 hU.1, hu.trans hU.2.1,
      fun W' hW' hM' ↦ ?_⟩, hc⟩
  rw [domainWilsonAction_gaugeTransform]
  exact hU.2.2 W' hW' hM'

end LatticeGauge.LargeField
