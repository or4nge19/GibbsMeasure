/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverDescent
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChartCurved
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitTorusConfigurationZeroWitness

/-!
# At most one critical orbit of the variational problem on domains

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), §E, E.md:55–61: by Propositions 2, 5 and 6 the action
(5) has at most one critical orbit in the space (6).

* `isCriticalConfiguration_gaugeTransform`, `isCriticalConfiguration_gaugeTransform_iff_of_forall`:
  gauge transformations keeping the problem keep its critical configurations;
* `isCriticalConfiguration_gaugeTransform_iff`: a gauge transformation equal to `1` at the finest
  lifts of the end points of the retained bonds keeps the critical configurations of (5) in (6);
  `isCriticalConfiguration_gaugeTransform_iff_of_towerLift`: at the torus root, the group (4);
* `IsCriticalConfiguration.eq_of_chart_of_fixedPoint`: Propositions 5 and 6 give at most one
  critical chart point;
* `exists_gaugeTransform_eq_of_normaliser`: the orbit clause from the normalised chart of
  Theorems 8.1–8.2 at `U₀ := U` and the uniqueness of critical chart points (a reduction);
* `le_radius_and_eight_mul_radius_le`: the radii (122).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **A gauge transform of a critical configuration is critical** when the inverse
transformation keeps the action, the class and the fibre of the data, and keeps differentiable
coordinates (`IsCriticalConfiguration.of_comp` along the inverse transformation). -/
theorem isCriticalConfiguration_gaugeTransform {Lk X G D E : Type*} [Group G] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {j : (Lk → G) → E} {S : (Lk → G) → ℝ} {M : (Lk → G) → D}
    {R : Set (Lk → G)} {V : D} (src tgt : Lk → X) (v : X → G) {W : Lk → G}
    (hW : IsCriticalConfiguration j S M R V W) (hR : gaugeTransform src tgt v W ∈ R)
    (hM : M (gaugeTransform src tgt v W) = V)
    (hS : ∀ W', S (gaugeTransform src tgt v⁻¹ W') = S W')
    (hRM : ∀ W', W' ∈ R → M W' = V →
      gaugeTransform src tgt v⁻¹ W' ∈ R ∧ M (gaugeTransform src tgt v⁻¹ W') = V)
    (hj : ∀ γ : ℝ → Lk → G, DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j (gaugeTransform src tgt v⁻¹ (γ t))) 0) :
    IsCriticalConfiguration j S M R V (gaugeTransform src tgt v W) := by
  refine IsCriticalConfiguration.of_comp (j' := j) (S' := S) (M' := M) (R' := R) (V' := V)
    (F := gaugeTransform src tgt v⁻¹) ?_ hR hM one_ne_zero (fun W' ↦ by rw [hS, one_mul]) hRM hj
  rw [gaugeTransform_inv_gaugeTransform]
  exact hW

/-- **Gauge transformations of a group keep the critical configurations** when every member of
the group keeps the action, the class and the data and keeps differentiable coordinates, and the
group is closed under inverses. -/
theorem isCriticalConfiguration_gaugeTransform_iff_of_forall {Lk X G D E : Type*} [Group G]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {j : (Lk → G) → E} {S : (Lk → G) → ℝ}
    {M : (Lk → G) → D} {R : Set (Lk → G)} {V : D} (src tgt : Lk → X) {P : (X → G) → Prop}
    (hP : ∀ v, P v → P v⁻¹) (hS : ∀ v W, P v → S (gaugeTransform src tgt v W) = S W)
    (hR : ∀ v W, P v → (gaugeTransform src tgt v W ∈ R ↔ W ∈ R))
    (hM : ∀ v W, P v → M (gaugeTransform src tgt v W) = M W)
    (hj : ∀ v (γ : ℝ → Lk → G), P v → DifferentiableAt ℝ (fun t ↦ j (γ t)) 0 →
      DifferentiableAt ℝ (fun t ↦ j (gaugeTransform src tgt v (γ t))) 0)
    {v : X → G} (hv : P v) (W : Lk → G) :
    IsCriticalConfiguration j S M R V (gaugeTransform src tgt v W) ↔
      IsCriticalConfiguration j S M R V W := by
  have hv' := hP v hv
  have hv'' : P v⁻¹⁻¹ := by rw [inv_inv]; exact hv
  refine ⟨fun h ↦ ?_, fun h ↦ isCriticalConfiguration_gaugeTransform src tgt v h
    ((hR v W hv).2 h.1) ((hM v W hv).trans h.2.1) (fun W' ↦ hS _ W' hv')
    (fun W' hW' hM' ↦ ⟨(hR _ W' hv').2 hW', (hM _ W' hv').trans hM'⟩)
    (fun γ hγ ↦ hj _ γ hv' hγ)⟩
  have e := gaugeTransform_inv_gaugeTransform src tgt v W
  have h2 := isCriticalConfiguration_gaugeTransform src tgt v⁻¹ h
    (by rw [e]; exact (hR v W hv).1 h.1) (by rw [e, ← hM v W hv]; exact h.2.1)
    (fun W' ↦ hS _ W' hv'') (fun W' hW' hM' ↦ ⟨(hR _ W' hv'').2 hW', (hM _ W' hv'').trans hM'⟩)
    (fun γ hγ ↦ hj _ γ hv'' hγ)
  rwa [e] at h2

/-- **At most one critical point on a chart whose constrained gradient is a fixed point residual**
(CMP 102b E.md:55, "by Propositions 5 and 6"): let the chart `Ψ` carry the affine fibre
`{T x = b}` near every point of `B` into the class `R` and the data fibre `M = V`, with
differentiable coordinates along the fibre; let the derivative `φ x` of `S ∘ Ψ` be
`δ ↦ β δ (x - F x)` on `ker T`, with `x - F x ∈ ker T` and `β` nondegenerate on `ker T`
(Proposition 5: a critical chart point solves `x = F x`, the equation (111)); and let `F` have at
most one fixed point in `B` on the fibre (Proposition 6). Then two chart points of `B` on the
fibre whose images are critical are equal. -/
theorem IsCriticalConfiguration.eq_of_chart_of_fixedPoint {C D E X Y : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : C → E} {S : C → ℝ} {M : C → D}
    {R : Set C} {V : D} {Ψ : X → C} (T : X →L[ℝ] Y) {B : Set X} {b : Y}
    {φ : X → X →L[ℝ] ℝ} {β : X → X → ℝ} {F : X → X}
    (hfib : ∀ x ∈ B, T x = b → ∀ᶠ x' in 𝓝 x, T x' = T x → Ψ x' ∈ R ∧ M (Ψ x') = V)
    (hj : ∀ x ∈ B, ∀ δ, T δ = 0 → DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (x + t • δ))) 0)
    (hS : ∀ x ∈ B, HasFDerivAt (fun x ↦ S (Ψ x)) (φ x) x)
    (hφ : ∀ x ∈ B, T x = b → ∀ δ, T δ = 0 → φ x δ = β δ (x - F x))
    (hker : ∀ x ∈ B, T x = b → T (x - F x) = 0)
    (hβ : ∀ w, T w = 0 → (∀ δ, T δ = 0 → β δ w = 0) → w = 0)
    (hfix : ∀ x ∈ B, ∀ y ∈ B, T x = b → T y = b → F x = x → F y = y → x = y)
    {x y : X} (hx : x ∈ B) (hy : y ∈ B) (hTx : T x = b) (hTy : T y = b)
    (hcx : IsCriticalConfiguration j S M R V (Ψ x))
    (hcy : IsCriticalConfiguration j S M R V (Ψ y)) : x = y := by
  have hF : ∀ z ∈ B, T z = b → IsCriticalConfiguration j S M R V (Ψ z) → F z = z := by
    intro z hz hTz hc
    have h0 := hc.apply_eq_zero_of_chart (Ψ := Ψ) (x₀ := z) rfl T (hfib z hz hTz) (hj z hz)
      (hS z hz)
    have h1 : z - F z = 0 := hβ _ (hker z hz hTz) fun δ hδ ↦ by
      rw [← hφ z hz hTz δ hδ]
      exact h0 δ hδ
    exact (sub_eq_zero.1 h1).symm
  exact hfix x hx y hy hTx hTy (hF x hx hTx hcx) (hF y hy hTy hcy)

/-- **A curved witness of `IsCriticalConfiguration.eq_of_chart_of_fixedPoint`** on `ℝ × ℝ`.
Exercises: (iii) non-degeneracy. The action `S (a, s) = s²/2 + s⁴/40` is not quadratic, the
constraint is `a = 0`, the chart is the identity, `β (δ, w) = δ₂ w₂`, and `F (a, s) = (0, -s³/10)`
is nonlinear and not `0`; every hypothesis is discharged in the proof, `0` is critical and every
critical point of the fibre is `0`. -/
theorem eq_of_chart_of_fixedPoint_witness :
    IsCriticalConfiguration id (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + p.2 ^ 4 / 40)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) Set.univ (0 : ℝ) (0 : ℝ × ℝ) ∧
      (∀ x : ℝ × ℝ, IsCriticalConfiguration id (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + p.2 ^ 4 / 40)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) Set.univ (0 : ℝ) x → x = 0) ∧
      (fun p : ℝ × ℝ ↦ ((0 : ℝ), -p.2 ^ 3 / 10)) (0, 1) ≠ 0 := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + s ^ 4 / 40) (s + s ^ 3 / 10) s :=
    fun s ↦ by
      have h := ((hasDerivAt_pow 2 s).div_const 2).add ((hasDerivAt_pow 4 s).div_const 40)
      convert h using 1
      norm_num
      ring
  have hS : ∀ x : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + p.2 ^ 4 / 40)
      ((x.2 + x.2 ^ 3 / 10) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := fun x ↦ by
    have h := (hg x.2).hasFDerivAt.comp x (hasFDerivAt_snd (p := x))
    exact h.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [mul_comm])
  have hfix0 : ∀ z : ℝ × ℝ, ((0 : ℝ), -z.2 ^ 3 / 10) = z → z = 0 := fun z hz ↦ by
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only at h1 h2
    have h3 : z.2 * (10 + z.2 ^ 2) = 0 := by linear_combination (-10 : ℝ) * h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Prod.ext h1.symm h4
    · nlinarith [sq_nonneg z.2]
  have hcrit0 : IsCriticalConfiguration id (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + p.2 ^ 4 / 40)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) Set.univ (0 : ℝ) (0 : ℝ × ℝ) :=
    (isCriticalConfiguration_id_iff_forall_apply_eq_zero (hS 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (R := Set.univ) Filter.univ_mem).2 fun δ _ ↦ by simp
  refine ⟨hcrit0, fun x hx ↦ ?_, by norm_num [Prod.ext_iff]⟩
  refine IsCriticalConfiguration.eq_of_chart_of_fixedPoint (j := id) (Ψ := id)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (B := Set.univ) (b := 0)
    (φ := fun x ↦ (x.2 + x.2 ^ 3 / 10) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (β := fun δ w ↦ δ.2 * w.2) (F := fun p ↦ ((0 : ℝ), -p.2 ^ 3 / 10))
    (fun x _ hx ↦ Filter.Eventually.of_forall fun x' hx' ↦ ⟨Set.mem_univ _, hx'.trans hx⟩)
    (fun x _ δ _ ↦ by fun_prop) (fun x _ ↦ hS x) (fun x _ _ δ _ ↦ by simp; ring)
    (fun x _ hx ↦ by simpa using hx) (fun w hw h ↦ ?_)
    (fun x _ y _ _ _ hx hy ↦ by rw [hfix0 x hx, hfix0 y hy]) (Set.mem_univ x) (Set.mem_univ 0)
    hx.2.1 rfl hx hcrit0
  have h1 := h (0, 1) (by simp)
  simp only [one_mul] at h1
  exact Prod.ext (by simpa using hw) h1

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **Gauge transformations of the data group keep the critical configurations** of the action
(5) on `Ω₀` in a regular class with the data `Φ`: `u` is `1` at the finest lifts of both end
points of every retained bond, so it keeps the data (`mixedData_gaugeTransform_eq`), the action
and the class, and acts on the link matrices by constant matrices. -/
theorem isCriticalConfiguration_gaugeTransform_iff {K m : ℕ}
    {Ω₀ Y : Set (ι → ZMod (towerSize L N K))} {Ωt Ωr : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {ε εl : ℕ → ℝ} {Φ : MixedField ι n L N K Ωt}
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (hu : ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      b ∈ retainedBonds L N K Ωt i →
        u (towerLift L N K i b.site) = 1 ∧ u (towerLift L N K i (b.target (Pi.single · 1))) = 1)
    (U : LevelField ι n L N K) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ↔
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ U := by
  refine isCriticalConfiguration_gaugeTransform_iff_of_forall LatticeLink.site
    (LatticeLink.target (Pi.single · 1))
    (P := fun v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ ↦
      ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        b ∈ retainedBonds L N K Ωt i →
          v (towerLift L N K i b.site) = 1 ∧ v (towerLift L N K i (b.target (Pi.single · 1))) = 1)
    (fun v hv i b hb ↦ ⟨by rw [Pi.inv_apply, (hv i b hb).1, inv_one],
      by rw [Pi.inv_apply, (hv i b hb).2, inv_one]⟩)
    (fun v W _ ↦ domainWilsonAction_gaugeTransform _ v W)
    (fun v W _ ↦ gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) v W)
    (fun v W hv ↦ mixedData_gaugeTransform_eq v W hv)
    (fun v γ _ hγ ↦ differentiableAt_coe_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v hγ) hu U

/-- **The print's gauge group keeps the critical configurations at the torus root** (CMP 102b
(4): `u = 1` at the finest lifts of the sites of `𝔅_k`): on a domain sequence whose first domain
is the torus, separated by `ϱ ≥ 2 d L`, such a `u` keeps the data
(`mixedData_gaugeTransform_eq_of_towerLift_eq_one`), the action and the class. -/
theorem isCriticalConfiguration_gaugeTransform_iff_of_towerLift {K m M : ℕ} {ϱ : ℝ}
    {Ω₀ Y : Set (ι → ZMod (towerSize L N K))} {Ωt Ωr : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {ε εl : ℕ → ℝ} {Φ : MixedField ι n L N K Ωt} (hΩ : IsDomainSequence L N K M ϱ Ωt)
    (hroot : Ωt 0 = Finset.univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ωt i, u (towerLift L N K i z) = 1)
    (U : LevelField ι n L N K) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ↔
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ U :=
  isCriticalConfiguration_gaugeTransform_iff_of_forall LatticeLink.site
    (LatticeLink.target (Pi.single · 1))
    (P := fun v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ ↦
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ωt i, v (towerLift L N K i z) = 1)
    (fun v hv i hi z hz ↦ by rw [Pi.inv_apply, hv i hi z hz, inv_one])
    (fun v W _ ↦ domainWilsonAction_gaugeTransform _ v W)
    (fun v W _ ↦ gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_plaquetteDivergence_gaugeTransform _ 1) v W)
    (fun v W hv ↦ mixedData_gaugeTransform_eq_of_towerLift_eq_one hΩ hroot hϱ v W hv)
    (fun v γ _ hγ ↦ differentiableAt_coe_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) v hγ) hu U

/-- **Reduction of the uniqueness clause of [CMP 102b, Theorem 1]** (at most one critical orbit
in (6), E.md:55–61) to the normalised chart of Theorems 8.1–8.2 (at `U₀ := U`) and
the uniqueness of critical chart points (Propositions 5 and 6). Premises: every critical
configuration of (5) in (6) at `ε₀` with the data `Φ` is `v · W x`, `x ∈ B`, with the normaliser
condition (NC) `v(ŷ) a(W x)(y) = 1` at the lifts of `𝔅_k` (`a` the normaliser, e.g.
`towerNewNormalizer`); two critical configurations over chart points of `B` lie over the same
field. Conclusion: every critical configuration is `u · U` with `u = 1` at the lifts of `𝔅_k`
(the group (4)), on every link. -/
theorem exists_gaugeTransform_eq_of_normaliser {K k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₀ : ℝ}
    {Φ : MixedField ι n L N K (truncatedDomains Ω k)} {X : Type*}
    (W : X → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (a : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary (Matrix n n ℂ)) (B : Set X)
    (hrep : ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
      ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ, ∃ x ∈ B,
        toUnitaryLevelField U' =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Matrix.specialUnitaryGroup.toUnitary ∘ v) (W x) ∧
        ∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
          Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) * a (W x) i z = 1)
    (huniq : ∀ x ∈ B, ∀ x' ∈ B, ∀ (U₁ U₂ : LevelField ι n L N K)
        (v₁ v₂ : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ),
      toUnitaryLevelField U₁ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₁) (W x) →
      toUnitaryLevelField U₂ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₂) (W x') →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U₁ →
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U₂ → W x = W x')
    {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U) :
    ∀ U' : LevelField ι n L N K,
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω k))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω k) k
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
          u (towerLift L N K i z) = 1) ∧
        U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U := by
  intro U' hU'
  obtain ⟨v₀, x₀, hx₀, he₀, hn₀⟩ := hrep U hU
  obtain ⟨v₁, x₁, hx₁, he₁, hn₁⟩ := hrep U' hU'
  have hW : W x₀ = W x₁ := huniq x₀ hx₀ x₁ hx₁ U U' v₀ v₁ he₀ he₁ hU hU'
  refine ⟨v₁ * v₀⁻¹, fun i hi z hz ↦ ?_, ?_⟩
  · have h0 := hn₀ i hi z hz
    have h1 := hn₁ i hi z hz
    rw [hW] at h0
    have h3 : v₁ (towerLift L N K i z) = v₀ (towerLift L N K i z) :=
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
        (mul_right_cancel (h1.trans h0.symm))
    simp only [Pi.mul_apply, Pi.inv_apply, h3, mul_inv_cancel]
  · have hcomp : (Matrix.specialUnitaryGroup.toUnitary ∘ (v₁ * v₀⁻¹)) =
        (Matrix.specialUnitaryGroup.toUnitary ∘ v₁) *
          (Matrix.specialUnitaryGroup.toUnitary ∘ v₀)⁻¹ := by
      funext x
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
    have key : toUnitaryLevelField U' =
        toUnitaryLevelField
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v₁ * v₀⁻¹) U) := by
      rw [toUnitaryLevelField_gaugeTransform, he₀, he₁, hW, hcomp, gaugeTransform_mul,
        gaugeTransform_inv_gaugeTransform]
    funext l
    exact Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun key l)

/-- **The radii of CMP 102b (122)** (E.md:57–61): with `B₁ = 5 d L B₀` and
`ε₂ = B₁ ε₀ + 5 d L B₀ C₁ B₃ ε₁`, if `1 ≤ d L`, `0 ≤ B₀`, `1 ≤ C₁`, `1 ≤ B₃`, `0 ≤ ε₁` and
`B₃ ε₁ ≤ ε₀`, then `ε₂` meets (113), `B₁ (ε₀ + C₁ ε₁) ≤ ε₂`, Proposition 6 applies at
`ε₄ = 8 ε₂` (`2 B₀ C₁ B₃ ε₁ ≤ 8 ε₂`), and `8 ε₂ ≤ 16 B₁ C₁ ε₀`. -/
theorem le_radius_and_eight_mul_radius_le {d L B₀ C₁ B₃ ε₀ ε₁ : ℝ} (hdL : 1 ≤ d * L)
    (hB₀ : 0 ≤ B₀) (hC₁ : 1 ≤ C₁) (hB₃ : 1 ≤ B₃) (hε₁ : 0 ≤ ε₁) (h : B₃ * ε₁ ≤ ε₀) :
    5 * d * L * B₀ * (ε₀ + C₁ * ε₁) ≤ 5 * d * L * B₀ * ε₀ + 5 * d * L * B₀ * C₁ * B₃ * ε₁ ∧
      2 * B₀ * C₁ * B₃ * ε₁ ≤ 8 * (5 * d * L * B₀ * ε₀ + 5 * d * L * B₀ * C₁ * B₃ * ε₁) ∧
      8 * (5 * d * L * B₀ * ε₀ + 5 * d * L * B₀ * C₁ * B₃ * ε₁) ≤
        16 * (5 * d * L * B₀) * C₁ * ε₀ := by
  have hP : 0 ≤ d * L * B₀ := mul_nonneg (by linarith) hB₀
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by linarith) hε₁).trans h
  have hX : 0 ≤ C₁ * (B₃ * ε₁) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hε₁)
  have h1 : d * L * B₀ * (C₁ * ε₁) ≤ d * L * B₀ * (C₁ * (B₃ * ε₁)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₁ hB₃) (by linarith)) hP
  have h2 : B₀ * (C₁ * (B₃ * ε₁)) ≤ d * L * B₀ * (C₁ * (B₃ * ε₁)) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB₀ hdL) hX
  have h3 : 0 ≤ B₀ * (C₁ * (B₃ * ε₁)) := mul_nonneg hB₀ hX
  have h4 : 0 ≤ d * L * B₀ * ε₀ := mul_nonneg hP hε₀
  have h5 : d * L * B₀ * ε₀ ≤ d * L * B₀ * (C₁ * ε₀) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hC₁) hP
  have h6 : d * L * B₀ * (C₁ * (B₃ * ε₁)) ≤ d * L * B₀ * (C₁ * ε₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by linarith)) hP
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **A joint witness of `exists_gaugeTransform_eq_of_normaliser` at depth `0`**, at the curved
`SU(2)` field of `exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness` on `(ℤ/4)²`
(`L = N = 2`, `K = 1`, the domains the torus). Exercises: (i) premise satisfiability, with the
curvature conjunct of (iii): the critical `U` has a plaquette holonomy `≠ 1`. At depth `0` the
data fix every link, so the chart is the point `U` with normaliser `1`; the reduction is applied
and gives the orbit clause. -/
theorem exists_gaugeTransform_eq_of_normaliser_zero_witness :
    ∃ (ε₀ : ℝ) (Φ : MixedField (Fin 2) (Fin 2) 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0))
      (U : LevelField (Fin 2) (Fin 2) 2 2 1),
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
          : Set (Fin 2 → ZMod (towerSize 2 2 1))))
        (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
          ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
            : Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U ∧
      (∀ U' : LevelField (Fin 2) (Fin 2) 2 2 1,
        IsCriticalConfiguration
          (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
          (domainWilsonAction ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
            : Set (Fin 2 → ZMod (towerSize 2 2 1))))
          (mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ Finset.univ) 0) 0
            ((Finset.univ : Finset (Fin 2 → ZMod (towerSize 2 2 1)))
              : Set (Fin 2 → ZMod (towerSize 2 2 1)))).preimage toUnitaryLevelField) Φ U' →
        ∃ u : (Fin 2 → ZMod (towerSize 2 2 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
          (∀ i ≤ 1, ∀ z ∈ levelSites 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0) i,
            u (towerLift 2 2 1 i z) = 1) ∧
          U' = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, Fin.zero_lt_one⟩ ≠ 1 := by
  obtain ⟨ε₁, B₃, Φ, U, -, -, -, -, -, hmin, hcrit, hV⟩ :=
    exists_minimalOrbit_and_unique_criticalOrbit_zero_curved_witness
  have hU := hcrit (B₃ * ε₁) le_rfl
  have hfix : ∀ U' : LevelField (Fin 2) (Fin 2) 2 2 1,
      mixedData (truncatedDomains (fun _ ↦ Finset.univ) 0) U' = Φ → U' = U := fun U' hU' ↦ by
    funext b
    have hb : b ∈ retainedBonds 2 2 1 (truncatedDomains (fun _ ↦ Finset.univ) 0) (Fin.last 1) :=
      mem_retainedBonds_truncatedDomains_zero_last_of_meets
        (Or.inl (Finset.mem_coe.2 (Finset.mem_univ _)))
    have h1 := congrFun (congrFun hU' (Fin.last 1)) ⟨b, hb⟩
    have h2 := congrFun (congrFun hmin.2.1 (Fin.last 1)) ⟨b, hb⟩
    change finestAverage 2 2 1 U' b = Φ (Fin.last 1) ⟨b, hb⟩ at h1
    change finestAverage 2 2 1 U b = Φ (Fin.last 1) ⟨b, hb⟩ at h2
    rw [finestAverage_self_apply] at h1 h2
    exact h1.trans h2.symm
  have hone : (Matrix.specialUnitaryGroup.toUnitary ∘
      (1 : (Fin 2 → ZMod (towerSize 2 2 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1 := by
    funext x
    simp
  refine ⟨B₃ * ε₁, Φ, U, hU, exists_gaugeTransform_eq_of_normaliser (Ω := fun _ ↦ Finset.univ)
    (k := 0) (fun _ : Unit ↦ toUnitaryLevelField U) (fun _ _ _ ↦ 1) Set.univ
    (fun U' hU' ↦ ⟨1, (), Set.mem_univ _, ?_, fun i _ z _ ↦ by simp⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) hU, hV⟩
  rw [hfix U' hU'.2.1, hone, gaugeTransform_one]

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.isCriticalConfiguration_gaugeTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isCriticalConfiguration_gaugeTransform

/-- info:
'LatticeGauge.isCriticalConfiguration_gaugeTransform_iff_of_forall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.isCriticalConfiguration_gaugeTransform_iff_of_forall

/-- info:
'LatticeGauge.IsCriticalConfiguration.eq_of_chart_of_fixedPoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsCriticalConfiguration.eq_of_chart_of_fixedPoint

/-- info:
'LatticeGauge.eq_of_chart_of_fixedPoint_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.eq_of_chart_of_fixedPoint_witness

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_gaugeTransform_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_gaugeTransform_iff

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_gaugeTransform_iff_of_towerLift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_gaugeTransform_iff_of_towerLift

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser

/-- info:
'LatticeGauge.LargeField.le_radius_and_eight_mul_radius_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.le_radius_and_eight_mul_radius_le

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_gaugeTransform_eq_of_normaliser_zero_witness
