/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MirrorFold

/-!
# The lower side of the fold comparison at every mirror normal

YM4/LP (lp:eq-fold-pressure) in the proof of `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex`
L1065–1079, upstream `58f1e2e`), the side `tκν(B) − o(1) ≤ N_Γ⁻¹ log (Z_u(t)/Z_u(0))`: Lemma
`lem:lp-lower-tangent` (L587–626) applied to the unfolded array, stated once for every admissible
mirror normal `n` (`n ⬝ᵥ n ∣ 2`) on a torus `Γ ≤ 2ℤᵈ` whose integer mirror coordinate
`(2/|n|²) n·x` is defined modulo `2M (2h)` (`2M` slabs of height `2h`, LP's `H = h|n|²`).

* `injOn_mirrorUnfold`: the `2M |P_∥/Γ|` copies `z h n + a` of the unfolded sum are distinct (their
  mirror coordinates `2zh`, `z < 2M`, differ by less than the period).
* `integral_mirrorUnfoldSum_comp_bondRep_ge` (the source count of `lem:lp-lower-tangent` on the
  unfolded array, L1071–1075): for a law `μ` invariant under `2ℤᵈ`, `h` even, a fundamental domain
  `D ⊇ D_in` and a test `B` bounded by `C` whose bonds translated by the sites of `D_in` stay in
  `D`, `2M |P_∥/Γ| μ(B) − 2C |D ∖ D_in| ≤ μ(S_u(· ∘ bondRep))`.
* `integral_sub_le_of_log_integral_exp_mirrorUnfoldSum_le`: for a `2ℤᵈ`-invariant Gibbs measure
  `μ` of a bounded plaquette energy, the lower tangent and the count give, from the torus fold
  comparison `log W_Γ(e^{t S_u}) ≤ t K Y` (`K = 2M |P_∥/Γ|`), the bound
  `μ(B) − (2C|D ∖ D_in|/K + 4|β| tail(D, D)/(tK)) ≤ Y`, `t > 0`. The torus fold comparison is the
  normal-specific input: `log_integral_exp_mirrorUnfoldSum_le_faceReflection` at the coordinate
  faces of the cubic tori (`FoldCoordinateLower`), `log_integral_exp_diagUnfoldSum_le` at the
  diagonal faces of the split tori.

The diagonal `injOn_diagUnfold`, `integral_diagUnfoldSum_comp_bondRep_ge` and the arithmetic of
`integral_sub_le_integral_map_tilted_diagFoldSum` (`FoldDomination`) are the normal
`e_τ − e_σ` (`diagUnfoldSum_eq_mirrorUnfoldSum`, `diagTangentFinset_eq_mirrorTangentFinset`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix Potential

namespace LatticeGauge

section UnfoldLower

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [MeasurableSpace G]
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} {n : Fin d → ℤ}

/-- **The copies of the unfolded sum are distinct**, at every mirror normal: `(z, a) ↦ [z h n] + a`
is injective on `ZMod 2M × P_∥/Γ` when the mirror coordinate of the torus is defined modulo
`2M (2h)` (the copies have mirror coordinates `2zh`, `0 ≤ z < 2M`). -/
theorem injOn_mirrorUnfold [Fintype ((Fin d → ℤ) ⧸ Γ)] (hn : n ⬝ᵥ n ∣ 2) {M : ℕ} [NeZero M]
    {h : ℤ} (hh : 0 < h) (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * (2 * h)) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ)) :
    Set.InjOn (fun x : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) ↦
      ((((x.1.val : ℤ) * h) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + x.2)
      ((Finset.univ ×ˢ mirrorTangentFinset Γ n :
        Finset (ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ))) : Set (ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ))) := by
  intro x hx y hy hxy
  have hc : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ n) = 2 := Int.ediv_mul_cancel hn
  obtain ⟨k, q⟩ := x
  obtain ⟨k', q'⟩ := y
  obtain ⟨-, hq⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
  obtain ⟨-, hq'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hy)
  obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq)
  obtain ⟨p', hp', rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq')
  simp only [QuotientAddGroup.mk'_apply] at hxy ⊢
  have hΓ := QuotientAddGroup.eq.1 (show (((((k.val : ℤ) * h) • n + p : Fin d → ℤ)) :
      (Fin d → ℤ) ⧸ Γ) = ((((k'.val : ℤ) * h) • n + p' : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
    exact hxy)
  have key : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ (-(((k.val : ℤ) * h) • n + p) + (((k'.val : ℤ) * h) • n +
      p'))) = 2 * h * ((k'.val : ℤ) - k.val) := by
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, (mem_mirrorTangent.1 hp).2,
      (mem_mirrorTangent.1 hp').2, smul_eq_mul, add_zero]
    linear_combination (h * ((k'.val : ℤ) - k.val)) * hc
  have hd := hdvd _ hΓ
  rw [key] at hd
  obtain ⟨c, hc'⟩ := hd
  have hdiv : (k'.val : ℤ) - k.val = 2 * M * c := by
    have h2h : (2 * h) ≠ 0 := (mul_pos two_pos hh).ne'
    exact mul_left_cancel₀ h2h (by linear_combination hc')
  have hk : k = k' := by
    refine ZMod.val_injective _ ?_
    have h1 : (k.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt k
    have h2 : (k'.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt k'
    have h1' : (0 : ℤ) ≤ k.val := Int.natCast_nonneg _
    have h2' : (0 : ℤ) ≤ k'.val := Int.natCast_nonneg _
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
    rw [this, mul_zero, sub_eq_zero] at hdiv
    exact_mod_cast hdiv.symm
  subst hk
  exact Prod.ext rfl (add_left_cancel hxy)

/-- **The mean of the unfolded sum under a `2ℤᵈ`-invariant law**, at every mirror normal (YM4/LP
L1071–1075, the source count of `lem:lp-lower-tangent` on the unfolded array): on a torus
`Γ ≤ 2ℤᵈ` whose mirror coordinate is defined modulo `2M (2h)`, `h > 0` even, with a fundamental
domain `D ⊇ D_in`, for a test `B` of the bonds `ΛB` bounded by `C` whose bonds translated by any
site of `D_in` stay in `D`, `2M |P_∥/Γ| μ(B) − 2C |D ∖ D_in| ≤ μ(S_u(· ∘ bondRep))`. -/
theorem integral_mirrorUnfoldSum_comp_bondRep_ge [Fintype ((Fin d → ℤ) ⧸ Γ)] (hn : n ⬝ᵥ n ∣ 2)
    {M : ℕ} [NeZero M] {h : ℤ} (hh : 0 < h) (h2 : (2 : ℤ) ∣ h)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * (2 * h)) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (hΓ2 : Γ ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ)) (hπ : IsTorusReduction Γ D πs)
    {Din : Finset (Fin d → ℤ)} {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hDin : ∀ x ∈ Din, ∀ l ∈ ΛB, l.site + x ∈ D)
    {μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)} [IsProbabilityMeasure μ]
    (hμ : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ), MeasurePreserving (linkShift v) μ μ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B)
    (hBd : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) :
    (2 * M * (mirrorTangentFinset Γ n).card : ℝ) * ∫ ω, B ω ∂μ - 2 * C * (D \ Din).card ≤
      ∫ ω, mirrorUnfoldSum Γ n h M (mirrorTangentSum Γ n B) (ω ∘ bondRep πs) ∂μ := by
  classical
  set c : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) → (Fin d → ℤ) ⧸ Γ := fun x ↦
    ((((x.1.val : ℤ) * h) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + x.2 with hcdef
  set g : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) → (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ :=
    fun x ω ↦ B (linkQuotientPullback Γ ((ω ∘ bondRep πs) ∘
      LatticeLink.congr (Equiv.addLeft (c x)) (Equiv.refl _))) with hgdef
  have hsum : ∀ ω : LatticeLink (Fin d → ℤ) (Fin d) → G,
      mirrorUnfoldSum Γ n h M (mirrorTangentSum Γ n B) (ω ∘ bondRep πs) =
        ∑ x ∈ Finset.univ ×ˢ mirrorTangentFinset Γ n, g x ω := fun ω ↦ by
    rw [Finset.sum_product]
    unfold mirrorUnfoldSum mirrorTangentSum
    simp only [comp_congr_addLeft_comp_congr_addLeft, hgdef, hcdef]
  have hR : Measurable fun ω : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ ω ∘ bondRep (Γ := Γ) πs :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hgm : ∀ x, Measurable (g x) := fun x ↦ hBm.comp (measurable_linkQuotientPullback.comp
    ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).comp hR))
  have hgi : ∀ x, Integrable (g x) μ := fun x ↦ Integrable.of_bound (hgm x).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBC _)
  simp_rw [hsum]
  rw [integral_finsetSum _ fun x _ ↦ hgi x]
  have hterm : ∀ x ∈ Finset.univ ×ˢ mirrorTangentFinset Γ n, ∫ ω, B ω ∂μ - 2 * C *
      (if domainRep πs (c x) ∈ Din then 0 else 1) ≤ ∫ ω, g x ω ∂μ := fun x hx ↦ by
    obtain ⟨-, hxa⟩ := Finset.mem_product.1 hx
    obtain ⟨p, hp, hpx⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hxa)
    have hq : c x = ((((x.1.val : ℤ) * h) • n + p : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
      rw [QuotientAddGroup.mk_add, ← QuotientAddGroup.mk'_apply Γ p, hpx]
    have hq2 : (((x.1.val : ℤ) * h) • n + p : Fin d → ℤ) ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ) := by
      refine AddSubgroup.add_mem _ ?_ ((mem_mirrorTangent.1 hp).1 |> fun h ↦ mem_piPeriods.2 ?_)
      · refine mem_piPeriods.2 fun i ↦ Int.mem_zmultiples_iff.2 ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (Dvd.dvd.mul_left h2 _).mul_right _
      · exact fun i ↦ Int.mem_zmultiples_iff.2 (h i)
    refine integral_comp_bondRep_congr_ge hπ hDin hBm hBd hBC (c x) (hμ _ ?_)
    rw [hq]
    exact domainRep_mk_mem_piPeriods hπ hΓ2 hq2
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  have hC0 : 0 ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := B) (C := C)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBC ω)
    rw [probReal_univ, mul_one] at h
    exact (norm_nonneg _).trans h
  have hbad : ∑ x ∈ Finset.univ ×ˢ mirrorTangentFinset Γ n,
      (if domainRep πs (c x) ∈ Din then (0 : ℝ) else 1) ≤ (D \ Din).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x ↦ domainRep πs (c x))
      (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨domainRep_mem hπ _, hx.2⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h' : c x = c y := by
        rw [← mk_domainRep hπ (c x), ← mk_domainRep hπ (c y)]
        exact congrArg _ hxy
      exact injOn_mirrorUnfold hn hh hdvd (Finset.mem_coe.2 hx.1) (Finset.mem_coe.2 hy.1) h'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_product, Finset.card_univ, ZMod.card,
    ← Finset.mul_sum, nsmul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hbad (by positivity : (0 : ℝ) ≤ 2 * C)]

end UnfoldLower

/-! ### The lower side from the upper side -/

section SplitLower

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}
  {n : Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The lower side of the fold comparison at a mirror normal, from the torus fold comparison**
(YM4/LP (lp:eq-fold-pressure), L1065–1079, before the volume limit; reduction of the lower side to
the upper one, which is the normal-specific chessboard input): for a `2ℤᵈ`-invariant Gibbs measure
`μ` of a bounded plaquette energy `f`, a test `B` of the bonds `ΛB` bounded by `C`, a torus
`Γ ≤ 2ℤᵈ` whose mirror coordinate is defined modulo `2M (2h)`, `h > 0` even, a fundamental domain
`D ⊇ D_in` whose translates of the bonds of `B` by the sites of `D_in` stay in `D`, and `t > 0`: if
`log W_Γ(e^{t S_u}) ≤ t K Y`, `K = 2M |P_∥/Γ|`, then
`μ(B) − (2C|D ∖ D_in|/K + 4|β| tail(D, D)/(tK)) ≤ Y`. Instances of the hypothesis `hup`:
`log_integral_exp_mirrorUnfoldSum_le_faceReflection` (coordinate faces of the cubic tori, `Y` the
mean of `B` under the lifted folded law; used in `FoldCoordinateLower`). -/
theorem integral_sub_le_of_log_integral_exp_mirrorUnfoldSum_le [Inhabited (Fin d)]
    (hn : n ⬝ᵥ n ∣ 2) {M : ℕ} [NeZero M] {h : ℤ} (hh : 0 < h) (h2 : (2 : ℤ) ∣ h)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * (2 * h)) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (hΓ2 : Γ ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ)) (hπ : IsTorusReduction Γ D πs)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ) {f : G → ℝ} (hf : Measurable f) {cf : ℝ}
    (hcf : ∀ g, |f g| ≤ cf)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f)]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f)]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) ν β))
    (hμP : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) μ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hBm : Measurable B)
    (hBd : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {Din : Finset (Fin d → ℤ)}
    (hDin : ∀ x ∈ Din, ∀ l ∈ ΛB, l.site + x ∈ D) {t : ℝ} (ht : 0 < t) {Y : ℝ}
    (hup : Real.log (∫ U, Real.exp (t * mirrorUnfoldSum Γ n h M (mirrorTangentSum Γ n B) U)
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ) ≤ t * (2 * M * (mirrorTangentFinset Γ n).card) * Y) :
    ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) -
        (2 * C * (D \ Din).card / (2 * M * (mirrorTangentFinset Γ n).card) +
          4 * |β| * (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail
            (bondsOver D) (bondsOver D) / (t * (2 * M * (mirrorTangentFinset Γ n).card))) ≤ Y := by
  have hs := measurable_mirrorTangentSum (Γ := Γ) (n := n) hBm
  have hsC := abs_mirrorTangentSum_le (Γ := Γ) (n := n) hBC
  have hVm : Measurable (mirrorUnfoldSum Γ n h M (mirrorTangentSum Γ n B)) :=
    Finset.measurable_sum _ fun z _ ↦ hs.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hVC : ∀ U, |mirrorUnfoldSum Γ n h M (mirrorTangentSum Γ n B) U| ≤
      (2 * M) * ((mirrorTangentFinset Γ n).card * C) := fun U ↦ by
    unfold mirrorUnfoldSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ ↦ hsC _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hlow := sub_le_log_integral_exp_wilsonMeasure_bondsOver hπ ν β hf hcf hμ hVm hVC t
  have hcount := integral_mirrorUnfoldSum_comp_bondRep_ge hn hh h2 hdvd hΓ2 hπ hDin
    (μ := (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))) hμP hBm hBd hBC
  have hT : 0 < (mirrorTangentFinset Γ n).card :=
    Finset.card_pos.2 ⟨0, mk_mem_mirrorTangentFinset (p := 0) (AddSubgroup.zero_mem _)⟩
  have hK : (0 : ℝ) < 2 * M * (mirrorTangentFinset Γ n).card := by
    have := Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  have htK : 0 < t * (2 * M * (mirrorTangentFinset Γ n).card) := mul_pos ht hK
  set K : ℝ := 2 * M * (mirrorTangentFinset Γ n).card with hKdef
  set X := ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
  set T := (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail
    (bondsOver D) (bondsOver D)
  have key : t * K * X - t * (2 * C * (D \ Din).card) - 4 * |β| * T ≤ t * K * Y := by
    have := mul_le_mul_of_nonneg_left hcount ht.le
    linarith
  have e : 2 * C * (D \ Din).card / K + 4 * |β| * T / (t * K) =
      (t * (2 * C * (D \ Din).card) + 4 * |β| * T) / (t * K) := by
    field_simp
  rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ htK]
  nlinarith [key]

end SplitLower

end LatticeGauge
