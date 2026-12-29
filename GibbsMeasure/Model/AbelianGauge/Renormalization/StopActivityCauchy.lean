/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityAbsorbed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityMarkLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityTerminalMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopTower
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The mark derivatives of the stop activity and the activity premises of the reference frame

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18481–18497). The reference
frame (`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) takes the first and
second mark derivatives of the absorbed activity as binders `DEf`, `DDEf` with the premises
`B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd`, which feed the Cauchy step on the circles of radius
`t_x/2` (`setWeightedCoeffNorm_markDeriv_le`, l.18487–18492). If the coefficients of the activity
are holomorphic on an open polydisc of radius `R > t_x`, they are analytic there (Osgood's lemma,
`DifferentiableOn.contDiffOn_of_finiteDimensional`), and the coefficientwise partial derivatives
are such derivative elements.

* `AbelianGauge.referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn`: derivative elements with
  `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd` exist; `..._witness` at a non-constant activity.
* `AbelianGauge.torusCoarse_mem_image_of_ne_zero`: the blocks of both ends of a link where a copy
  does not vanish lie in its block set `Q_c`.
* `AbelianGauge.referenceTail_stopActivity_localInteraction_of_mem_connectionDomain`: the premises
  at the absorbed activity of a member of `K_k^x` read along a holomorphic map of the marks into the
  connection domain (data level).
* `AbelianGauge.exists_chargeCeiling_referenceTail_localInteraction_of_stop`: the same premises at
  the absorbed activity `E^a = 𝓔 - 1_{M-cube} m_* ⟨ψ̄, ψ⟩` of any activity `𝓔` of `K_*^x` with its
  norm bound and any terminal mass `m_*` (the trajectory as binders, l.18465–18486).
* `AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_flow`: at the stop objects of the
  frame, below one charge ceiling, `B_hEan`, `B_hE`, `B_hsupp`, and derivative elements with
  `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd`, `B_hsuppD`, `B_hsuppDD`, `B_hloc`, `B_hlocDD`, the
  supports the generators admissible for the polymer, `𝒳P_c` the polymers meeting the cubes of
  the blocks `Q_c` of the end points of the support of `ĉ_c`.

## References

* QED3.tex 31a47c5: l.14866–14870, l.17154–17159, l.17347–17349, l.17926–17935,
  l.18035–18039, l.18465–18497, l.13547–13550.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  CubicalCochain EuclideanSpace
open scoped ContDiff

namespace AbelianGauge

open Extraction Polymer

/-- **The derivative premises of the reference frame from holomorphy on a larger polydisc**
(QED3.tex 31a47c5 l.18487–18495, the mark derivatives of the absorbed activity), a THEOREM in the
text of `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd` of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`. PREMISES, named first:
`0 < t_x < R`, and every coefficient of `E x X` is holomorphic on the open polydisc of radius `R`.
CONCLUSION: there are derivative elements `DEf` (the coefficientwise derivative in `t_c`) and
`DDEf` (its derivative in `t_{c'}`) with the four premises on `|t|_∞ ≤ t_x/2`. Proof: the
coefficients are analytic on the open polydisc (Osgood's lemma), so their Fréchet derivatives are
holomorphic there; the partial derivatives along the lines `w ↦ update t c w` are their values at
the coordinate vectors. -/
theorem referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn {Θ P C M I : Type*}
    [AddCommGroup M] [Module ℂ M] [Finite I] [LinearOrder I] [Finite C] [DecidableEq C]
    (bM : Module.Basis I ℂ M) {Ω : Set Θ} {𝒳 : Θ → Finset P}
    {E : Θ → P → (C → ℂ) → ExteriorAlgebra ℂ M} {tx R : ℝ} (htx : 0 < tx) (htxR : tx < R)
    (hE : ∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ
      (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.ball 0 R)) :
    ∃ (DEf : Θ → C → P → (C → ℂ) → ExteriorAlgebra ℂ M)
      (DDEf : Θ → C → C → P → (C → ℂ) → ExteriorAlgebra ℂ M),
      (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
          (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
      (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x,
        ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
          (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) ∧
      (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S,
        HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
            (E x X (Function.update (Function.update t c' z) c w)) S)
          (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
      ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        DifferentiableOn ℂ
          (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
          (Metric.closedBall (t c') (tx / 2)) := by
  have : Fintype C := Fintype.ofFinite C
  have hU : IsOpen (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hmem : ∀ u : C → ℂ, (∀ b, ‖u b‖ ≤ tx) →
      u ∈ Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R :=
    fun u hu ↦ Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((hu b).trans_lt htxR)
  have hhalf : ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ b, ‖t b‖ ≤ tx :=
    fun t ht b ↦ (ht b).trans (by linarith)
  have hupd : ∀ (t : C → ℂ) (c' : C) (z : ℂ), (∀ b, ‖t b‖ ≤ tx / 2) →
      z ∈ Metric.closedBall (t c') (tx / 2) → ∀ b, ‖Function.update t c' z b‖ ≤ tx := by
    intro t c' z ht hz b
    by_cases hb : b = c'
    · rw [hb, Function.update_self]
      have hz' : ‖z - t c'‖ ≤ tx / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_closedBall.1 hz
      calc ‖z‖ = ‖(z - t c') + t c'‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - t c'‖ + ‖t c'‖ := norm_add_le _ _
        _ ≤ tx := by linarith [ht c']
    · rw [Function.update_of_ne hb]
      exact hhalf t ht b
  have hrep : ∀ (f : Finset I → ℂ) (S : Finset I),
      bM.ExteriorAlgebra.repr (bM.ExteriorAlgebra.equivFun.symm f) S = f S :=
    fun f S ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have key : ∀ (g : (C → ℂ) → ℂ) (p : C → ℂ) (c : C), DifferentiableAt ℂ g p →
      HasDerivAt (fun w ↦ g (Function.update p c w)) (fderiv ℂ g p (Pi.single c 1)) (p c) := by
    intro g p c hg
    have h1 : HasFDerivAt g (fderiv ℂ g p) (Function.update p c (p c)) := by
      rw [Function.update_eq_self]
      exact hg.hasFDerivAt
    exact h1.comp_hasDerivAt (p c) (hasDerivAt_update p c (p c))
  have hfd : ∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ
      (fderiv ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S))
      (Set.univ.pi fun _ ↦ Metric.ball 0 R) := fun x hx X hX S ↦
    (((hE x hx X hX S).contDiffOn_of_finiteDimensional (n := 1 + 1) hU).fderiv_of_isOpen hU
      le_rfl).differentiableOn one_ne_zero
  refine ⟨fun x c X t ↦ bM.ExteriorAlgebra.equivFun.symm fun S ↦
      fderiv ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) t (Pi.single c 1),
    fun x c c' X t ↦ bM.ExteriorAlgebra.equivFun.symm fun S ↦
      fderiv ℂ (fun u ↦ fderiv ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) u
        (Pi.single c 1)) t (Pi.single c' 1), ?_, ?_, ?_, ?_⟩
  · intro x hx c t ht X hX S
    simp only [hrep]
    exact key (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) t c
      ((hE x hx X hX S).differentiableAt (hU.mem_nhds (hmem t (hhalf t ht))))
  · intro x hx c c' _ t ht X hX S
    simp only [hrep]
    exact key (fun u ↦ fderiv ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) u
      (Pi.single c 1)) t c' (((hfd x hx X hX S).differentiableAt
        (hU.mem_nhds (hmem t (hhalf t ht)))).clm_apply (differentiableAt_const _))
  · intro x hx c c' hcc t ht z hz X hX S
    simp only [hrep]
    have h := key (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) (Function.update t c' z) c
      ((hE x hx X hX S).differentiableAt (hU.mem_nhds (hmem _ (hupd t c' z ht hz))))
    rw [Function.update_of_ne hcc] at h
    exact h
  · intro x hx c c' _ t ht X hX S
    simp only [hrep]
    have hmaps : Set.MapsTo (Function.update t c') (Metric.closedBall (t c') (tx / 2))
        (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) :=
      fun z hz ↦ hmem _ (hupd t c' z ht hz)
    exact ((hfd x hx X hX S).comp (fun z _ ↦
      (hasDerivAt_update t c' z).differentiableAt.differentiableWithinAt) hmaps).clm_apply
        (differentiableOn_const _)

/-- **Witness at non-constant data** for `referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn`:
with two marks and two generators, the activity `E(u) = u_0 b_{0}` (non-constant), `t_x = 1` and
`R = 2`, the hypotheses hold. -/
theorem referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn_witness :
    let bM := Pi.basisFun ℂ (Fin 2)
    let E : Unit → Unit → (Fin 2 → ℂ) → ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
      fun _ _ u ↦ u 0 • bM.ExteriorAlgebra {0}
    E () () (Pi.single 0 1) ≠ E () () 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    ∀ x ∈ (Set.univ : Set Unit), ∀ X ∈ ({()} : Finset Unit), ∀ S, DifferentiableOn ℂ
      (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.ball 0 2) := by
  intro bM E
  have hr : ∀ (r : ℂ) (S : Finset (Fin 2)),
      bM.ExteriorAlgebra.repr (r • bM.ExteriorAlgebra {0}) S = r * Finsupp.single {0} 1 S :=
    fun r S ↦ by rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, one_pos, by norm_num, fun x _ X _ S ↦ ?_⟩
  · have h1 := congrArg (fun y ↦ bM.ExteriorAlgebra.repr y {0}) h
    simp only [E, hr, Pi.single_eq_same, Finsupp.single_eq_same, Pi.zero_apply] at h1
    norm_num at h1
  · have h1 : (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) =
        fun u ↦ u 0 * Finsupp.single {0} 1 S := by
      funext u
      simp only [E, hr]
    rw [h1]
    exact ((differentiable_apply (𝕜 := ℂ) (0 : Fin 2)).mul_const _).differentiableOn
/-- **The blocks of the supporting bonds of a copy contain the blocks of both ends of each of its
links** (QED3.tex 31a47c5 l.17347–17349, the print's `P_c` as the set `Q_c` of the activity
premises): if `ĉ l ≠ 0`, the unit blocks `torusCoarse t N₁` of `l.site` and of
`l.site + e_{l.dir}` lie in the image under `torusCoarse` of the sites `x` with `ĉ(x, μ) ≠ 0` or
`ĉ(x - e_μ, μ) ≠ 0` for some `μ`. Its form at `torusBlockIndex t N₁ (siteCast rfl ·)` is one
rewrite by `torusBlockIndex_siteCast_rfl_eq_torusCoarse` away. -/
theorem torusCoarse_mem_image_of_ne_zero {t N₁ : ℕ} [NeZero (t * N₁)]
    (ĉ : LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    [DecidablePred fun x : Fin 3 → ZMod (t * N₁) ↦
      ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0]
    (l : LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3)) (hl : ĉ l ≠ 0) :
    torusCoarse t N₁ l.site ∈
        ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁) ∧
      torusCoarse t N₁ (l.site + Pi.single l.dir 1) ∈
        ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁) :=
  ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, l.dir, Or.inl hl⟩),
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, l.dir,
      Or.inr (by rwa [add_sub_cancel_right])⟩)⟩

open Classical in
/-- **The activity premises of the reference frame at the absorbed activity, data level**
(QED3.tex 31a47c5 l.18465–18497), a REDUCTION: for a member `𝓔` of `K_k^x` read along a
holomorphic map `ζ` of the marks sending the open polydisc of radius `R > t_x > 0` into the
connection domain, with activity norm at most `B ≥ 0`, a weight `0 ≤ a` below both leg weights, a
mass `m` with `B + 4 M³ a² |m| ≤ w`, and the mark locality of `𝓔` off `𝒳P` on that polydisc
(`hconst`), and for `E` the absorbed activity
`E^a x X u = 𝓔(X; ζ x u) - 1_{X an M-cube} m ⟨ψ̄, ψ⟩_X` (`localInteraction`): `B_hEan`, `B_hE`
(at `w^E = w`), `B_hsupp` with `supp X` the generators admissible for `X`, and derivative elements
with `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd`, `B_hsuppD`, `B_hsuppDD`, `B_hloc`, `B_hlocDD`, for
every polymer. Proof: `referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain`, the Cauchy
step `referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn`, the locality
`subset_activityLegs_of_repr_localInteraction_ne_zero` with
`referenceTail_hsupp_hsuppD_hsuppDD_of_isLocal`, and the mass form, constant in the marks, with
`referenceTail_hloc_hlocDD_of_const`. -/
theorem referenceTail_stopActivity_localInteraction_of_mem_connectionDomain {n N M K : ℕ}
    [NeZero n] [NeZero N] [NeZero M] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ} (hα : 0 ≤ α)
    (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀) {Θ C : Type*} [Finite C] [DecidableEq C]
    (Ω : Set Θ)
    (ζ : Θ → (C → ℂ) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) {B a wT R tx : ℝ} (htx : 0 < tx)
    (htxR : tx < R) (hζd : ∀ x ∈ Ω, Differentiable ℂ (ζ x))
    (hζ : ∀ x ∈ Ω, ∀ u ∈ Set.univ.pi (fun _ : C ↦ Metric.ball (0 : ℂ) R),
      ζ x u ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
    (hnorm : activityNorm (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K)
        (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔.1.1) ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B) (ha0 : 0 ≤ a) (ha1 : a ≤ e ^ (-1 / 4 : ℝ)) (ha2 : a ≤ e ^ (-1 / 4 + ε))
    (hMK : M * K = N) (mt : ℂ) (hw : B + 4 * (M : ℝ) ^ 3 * a ^ 2 * ‖mt‖ ≤ wT)
    (𝒳P : Θ → C → Finset (Finset (Fin 3 → ZMod K)))
    (hconst : ∀ x ∈ Ω, ∀ c : C, ∀ X, X ∉ 𝒳P x c → ∀ u : C → ℂ, (∀ b, ‖u b‖ < R) →
      ∀ v : ℂ, ‖v‖ < R → extendFamily _ 𝓔.1.1 X (ζ x (Function.update u c v)) =
        extendFamily _ 𝓔.1.1 X (ζ x u))
    (E : Θ → Finset (Fin 3 → ZMod K) → (C → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hE : ∀ x X u, E x X u = localInteraction
      (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
      (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      ((n : ℝ)⁻¹ ^ 3 / 48) mt (fun X ↦ extendFamily _ 𝓔.1.1 X (ζ x u)) X) :
    let bM := Pi.basisFun ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let supp : Θ → Finset (Fin 3 → ZMod K) →
        Finset (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun _ X ↦ univ.filter fun g ↦
        g ∈ activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K X
    (∀ x ∈ Ω, ∀ X, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) ∧
      (∀ x ∈ Ω, ∀ X, ∀ u ∈ Set.univ.pi (fun _ : C ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          wT * Real.exp (-(κ * size K X))) ∧
      (∀ x ∈ Ω, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
        bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) ∧
      ∃ (DEf : Θ → C → Finset (Fin 3 → ZMod K) → (C → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (DDEf : Θ → C → C → Finset (Fin 3 → ZMod K) → (C → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
        (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
            (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) ∧
        (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
          ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
              (E x X (Function.update (Function.update t c' z) c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
        (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          DifferentiableOn ℂ
            (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
            (Metric.closedBall (t c') (tx / 2))) ∧
        (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, X ∉ 𝒳P x c →
          DEf x c X t = 0) ∧
        ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X,
          X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0 := by
  intro bM supp
  have hR := referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain hα 𝓔 Ω ζ
    (fun _ ↦ Finset.univ) (D := Set.univ.pi fun _ ↦ Metric.ball 0 R) hζd hζ hB hnorm ha0 ha1 ha2
    hMK mt
  have hsub : Set.univ.pi (fun _ : C ↦ Metric.closedBall (0 : ℂ) tx) ⊆
      Set.univ.pi fun _ ↦ Metric.ball 0 R :=
    Set.pi_mono fun _ _ ↦ Metric.closedBall_subset_ball htxR
  have hR1 : ∀ x ∈ Ω, ∀ X ∈ (fun _ ↦ (Finset.univ : Finset (Finset (Fin 3 → ZMod K)))) x, ∀ S,
      DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.ball 0 R) := by
    intro x hx X hX S
    simp only [hE]
    exact hR.1 x hx X hX S
  obtain ⟨DEf, DDEf, h1, h2, h3, h4⟩ := referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn bM
    (Ω := Ω) (𝒳 := fun _ ↦ Finset.univ) (E := E) htx htxR hR1
  have hloc : ∀ x ∈ Ω, ∀ X ∈ (fun _ ↦ (Finset.univ : Finset (Finset (Fin 3 → ZMod K)))) x,
      ∀ (t : C → ℂ) s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X := by
    intro x _ X _ t s hs g hg
    rw [hE] at hs
    simp only [supp, mem_filter, mem_univ, true_and]
    exact Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero 𝓔 _ mt X _ s hs g hg
  have hS := referenceTail_hsupp_hsuppD_hsuppDD_of_isLocal bM htx (Ω := Ω)
    (𝒳 := fun _ ↦ Finset.univ) (𝒳P := fun _ _ ↦ Finset.univ)
    (fun _ _ _ ↦ Finset.Subset.refl _) h1 h3 h2 hloc
  have hconstE : ∀ x ∈ Ω, ∀ c : C, ∀ X ∈ (fun _ ↦ (Finset.univ : Finset (Finset
      (Fin 3 → ZMod K)))) x, X ∉ 𝒳P x c → ∀ u : C → ℂ, (∀ b, ‖u b‖ < R) → ∀ v : ℂ, ‖v‖ < R →
      E x X (Function.update u c v) = E x X u := by
    intro x hx c X _ hXc u hu v hv
    rw [hE, hE]
    simp only [localInteraction]
    rw [hconst x hx c X hXc u hu v hv]
  have hLoc := referenceTail_hloc_hlocDD_of_const bM (Ω := Ω) (𝒳 := fun _ ↦ Finset.univ)
    (𝒳P := 𝒳P) (E := E) (DEf := DEf) (DDEf := DDEf) htx htxR hconstE h1 h3 h2
  refine ⟨fun x hx X S ↦ (hR1 x hx X (mem_univ X) S).mono hsub, fun x hx X u hu ↦ ?_,
    fun x hx t ht X s hs ↦ hS.1 x hx t ht X (mem_univ X) s hs, DEf, DDEf,
    fun x hx c t ht X S ↦ h1 x hx c t ht X (mem_univ X) S,
    fun x hx c c' hcc t ht X S ↦ h2 x hx c c' hcc t ht X (mem_univ X) S,
    fun x hx c c' hcc t ht z hz X S ↦ h3 x hx c c' hcc t ht z hz X (mem_univ X) S,
    fun x hx c c' hcc t ht X S ↦ h4 x hx c c' hcc t ht X (mem_univ X) S,
    fun x hx c t ht X s hs ↦ hS.2.1 x hx c t ht X (mem_univ X) s hs,
    fun x hx c c' hcc t ht X s hs ↦ hS.2.2 x hx c c' hcc t ht X (mem_univ X) s hs,
    fun x hx c t ht X hX ↦ hLoc.1 x hx c t ht X (mem_univ X) hX,
    fun x hx c c' hcc t ht X hX ↦ hLoc.2 x hx c c' hcc t ht X (mem_univ X) hX⟩
  rw [hE]
  exact (hR.2 x hx X (mem_univ X) u (hsub hu)).trans
    (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)

open Classical in
/-- WEAKER THAN THE PRINT, said first: as `exists_chargeCeiling_referenceTail_stopActivity_of_flow`
(one charge ceiling of its own, here that of the admission clause of the stop alone; `κ_V = κ_d`,
`d_M = d`; the derivative elements by an existence statement; the Hölder part of the marked field
not used).
**The activity premises of the reference frame at the absorbed activity of a trajectory given as
binders** (QED3.tex 31a47c5 l.18465–18497: the absorbed activity
`E^a = 𝓔_* - 1_{X an M-cube} m_* ⟨ψ̄, ψ⟩_X` l.18465–18470, eq:interacting-absorbed-activity
l.18478–18486 on `|t|_∞ ≤ t_x`, the Cauchy step l.18487–18495, the locality l.8542–8678 and
l.18496–18497; the admission clause l.14866–14870 and the marked field l.17154–17159,
l.17926–17935): for odd `L ≥ 13`, `0 ≤ α < 1`, every `m`, `p_s` and `0 < ε ≤ 1/200` there is a
ceiling `ē > 0` such that for every datum of prop:rgfl-scales with `e_{k_*} ≤ ē`, at the stop
`k₀ + 1 = k_*`, for the probe data of the frame, every `0 ≤ p_t ≤ v̂^{p_s}` and every weight
`0 ≤ a ≤ e_*^{-1/4+ε}`, every rate `κ_d`, every member `𝓔` of `K_*^x` (the activity of ANY
trajectory at the stop) with activity norm at most `w ≥ 0`, every terminal mass `m_*` with
`w + 4 M³ a² |m_*| ≤ e_*^{1/4-7ε}` (`M = L^m`), and every `E` equal to
`E^a(θ, A)(X; u) = 𝓔(X; H^ph_*(P θ A), ∑_c u_c ĉ_c) - 1_{X an M-cube} m_* ⟨ψ̄, ψ⟩_X`
(`localInteraction` at the ordinary legs, the site measure `η_*³/48`, the `M`-cubes):
`B_hEan`, `B_hE` (at `w^E = e_*^{1/4-7ε}`), `B_hsupp`, and derivative elements with `B_hDE'`,
`B_hDDE`, `B_hDEb`, `B_hDEd`, `B_hsuppD`, `B_hsuppDD`, `B_hloc`, `B_hlocDD`, as in the native
statement. The trajectory enters only through `𝓔`, `w` and `m_*`: the native rows
(`exists_chargeCeiling_referenceTail_stopActivity_of_flow`: the tuned masses, `m_* = 0`,
`w = e_*^{1/4-7ε}`) and the rows at the projected activity of the reference torus
(`exists_chargeCeiling_referenceTail_stopActivity_of_projected`) are its corollaries. -/
theorem exists_chargeCeiling_referenceTail_localInteraction_of_stop {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))] (m : ℕ) (ps : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧
    ∀ (rf T K : ℕ) (vK : ℝ), 0 < vK → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ : ℝ, 0 < h → 0 < e →
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) = e * √(η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ ps →
      ∀ a : ℝ, 0 ≤ a → a ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + ε) →
      ∀ (κd : ℝ) (𝓔 : chamberRealActivitySpace (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m)
        (L * chamberFlowSide L m T K (k₀ + 1)) (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε α
        κd ((L : ℝ) * ((L ^ m : ℕ) : ℝ))) (wE : ℝ) (mt : ℂ),
      activityNorm (fun g : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 : ℝ))
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * chamberFlowSide L m T K (k₀ + 1)))
        (connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 1)
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 2)
          (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 3)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 2 * ε))
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 3 * ε)))
        (extendFamily _ 𝓔.1.1) ≤ ENNReal.ofReal wE → 0 ≤ wE →
      wE + 4 * ((L ^ m : ℕ) : ℝ) ^ 3 * a ^ 2 * ‖mt‖ ≤
        Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * ε) →
      ∀ E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
            ℂ),
      (∀ x X u, E x X u = localInteraction
        (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ↦
          cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) y.1)
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) ×
            (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mt
        (fun X ↦ extendFamily _ 𝓔.1.1 X
          (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
                chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) ↦
              x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
                ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))),
            fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))) X) →
    let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (1 + √h * Cβ)
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) pt
    let bM := Pi.basisFun ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        Finset (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) X
    let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun c ↦ ((univ : Finset (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
    let 𝒳P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
        Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun _ c ↦ univ.filter fun X ↦
        ¬Disjoint X ((Q c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1))))
    (∀ x ∈ Ωsf, ∀ X, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) ∧
      (∀ x ∈ Ωsf, ∀ X, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * ε) *
            Real.exp (-(κd * size (L * chamberFlowSide L m T K (k₀ + 1)) X))) ∧
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
        bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) ∧
      ∃ (DEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ))
        (DDEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ)),
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
            (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
          ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
              (E x X (Function.update (Function.update t c' z) c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          DifferentiableOn ℂ
            (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
            (Metric.closedBall (t c') (tx / 2))) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, X ∉ 𝒳P x c →
          DEf x c X t = 0) ∧
        ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X,
          X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0 := by
  obtain ⟨ē, hē, H₂⟩ := exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow hα0
    hα1 L hL hL13 bE m ps hε.le hεbar
  refine ⟨ē, hē, fun rf T K vK hvK hscale h31 hT hK hstop k₀ hk₀ β z η r B hη hη1 hr0 hB hβ hβz
    hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ hh he hes has hCβ ĉ hĉ pt hpt0 hpt a ha0 ha κd 𝓔 wE mt
    hnorm hwE hBm E hE ↦ ?_⟩
  intro tx Ωsf bM supp Q 𝒳P
  have hes0 : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) := Real.exp_pos _
  have hdlc : 0 ≤ depthLogCharge L vK (K - (k₀ + 1)) := by
    have hlog : 0 ≤ Real.log L := Real.log_nonneg (Nat.one_le_cast.2 (NeZero.pos L))
    unfold depthLogCharge
    have : (0 : ℝ) ≤ ((K - (k₀ + 1) : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hlog
    linarith
  have hes1 : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hah : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases has with has | has <;> rw [has]
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hesh : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hCβpos : 0 < √h * Cβ := by
    rw [hCβ]
    have := Real.sqrt_pos.2 hh
    positivity
  have h3 : 0 < Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) :=
    Real.rpow_pos_of_pos hes0 _
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ,
      R = Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (√h * Cβ) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hRdef]
    exact div_pos h3 hCβpos
  have htx0 : 0 < tx := div_pos h3 (by linarith)
  have htxR : tx < R := by
    rw [hRdef]
    exact div_lt_div_of_pos_left h3 hCβpos (by linarith)
  have hdom : ∀ x ∈ Ωsf, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.ball (0 : ℂ) R),
      (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) ↦
            x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))),
        fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ)) ∈
      connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m)
        ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 1)
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 2)
        (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε 3)
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 2 * ε))
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 + 3 * ε)) := by
    intro x hx u hu
    have hP := H₂ rf T K vK hvK hscale h31 hT hK hstop k₀ hk₀ pt hpt0 hpt (fun _ ↦ 0)
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) x.1 x.2 hx.2
    rw [map_zero, sub_zero] at hP
    have hun : ‖u‖ < R :=
      (pi_norm_lt_iff hR0).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hu c)
    have hτh : ‖u‖ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) <
        Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
      rw [← hCβ]
      calc ‖u‖ * (√h * Cβ) < R * (√h * Cβ) := mul_lt_mul_of_pos_right hun hCβpos
        _ = Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
          rw [hRdef, div_mul_cancel₀ _ hCβpos.ne']
    exact prod_mem_connectionDomain_chamberPhotonField_sum_mul_probe L (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m) p hnp hη hη1 he hB hr0 hβ hβz
      hB₁ hB₂ hsep hah (latticePoint η wl) hadm F hF ĉ hĉ hes0 hes1 hesh hε.le hP (norm_nonneg u)
      hτh fun c ↦ norm_le_pi_norm u c
  have ha1 : a ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 : ℝ) :=
    ha.trans (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith))
  have hQc : ∀ c : ↥F, ∀ l : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (k₀ + 1))))) (Fin 3), ĉ c l ≠ 0 →
      torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) l.site ∈ Q c ∧
      torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
        (l.site + Pi.single l.dir 1) ∈ Q c :=
    fun c l hl ↦ torusCoarse_mem_image_of_ne_zero (ĉ c) l hl
  exact referenceTail_stopActivity_localInteraction_of_mem_connectionDomain hα0 𝓔 Ωsf
    (fun x u ↦ (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
        rfl (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) ↦
          x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))),
      fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))) htx0 htxR
    (fun _ _ ↦ (differentiable_const _).prodMk (differentiable_pi.2 fun l ↦
      Differentiable.fun_sum (u := Finset.univ)
        (A := fun (u' : ↥F) (y : ↥F → ℂ) ↦ y u' * (ĉ u' l : ℂ))
        fun u' _ ↦ (differentiable_apply u').mul_const _))
    hdom hnorm hwE ha0 ha1 ha (by ring) mt hBm 𝒳P
    (fun x hx c X hXc u hu v hv ↦ by
      have hdisj : Disjoint X
          ((Q c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)))) := by
        by_contra hc
        apply hXc
        simp only [𝒳P]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
      have hu' : u ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) R :=
        Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 (hu b)
      have huv : Function.update u c v ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) R := by
        refine Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ?_
        by_cases hb : b = c
        · rw [hb, Function.update_self]
          exact hv
        · rw [Function.update_of_ne hb]
          exact hu b
      exact (extendFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace 𝓔)
        X (hdom x hx u hu') (hdom x hx _ huv)
        (agreeOnMeets_sum_update_of_disjoint (fun b : ↥F ↦ ĉ b) c (Q c) (hQc c) X hdisj _ u
          v)).symm)
    E hE

open Classical in
/-- WEAKER THAN THE PRINT, said first: one charge ceiling `ē` of its own (the smaller of the
ceilings of the tuned activity bound and of the admission clause at the stop), which the frame's
ceiling must not exceed at composition; the polymer rate is the rate `κ_d` of the trajectory and
`d_M = d` the polymer size; the derivative elements are given by an existence statement (their
premises tie them to `E`); the Hölder part of the marked field is not used.
**The activity premises of the reference frame at the stop objects** (QED3.tex 31a47c5
l.18481–18497: eq:interacting-absorbed-activity on `|t|_∞ ≤ t_x`, the Cauchy step l.18487–18495,
the locality of the activity space l.8542–8678; with the activity input l.18035–18039 at the tuned
masses l.13547–13550, the admission clause l.14866–14870 and the marked field l.17154–17159,
l.17926–17935): for the fixed parameters of the frame, every rate `κ_d` of the window and
`0 < ε ≤ 1/200` with `1 - ε < α`, for all large `m` and every `p₀`, `p_s`, there is a ceiling
`ē > 0` such that for every datum of prop:rgfl-scales with `e_{k_*} ≤ ē`, at the stop
`k₀ + 1 = k_*`, for the probe data of the frame (a smooth two-form, an admitted placement, the cells
`F`, `e_* = e √(η L^{k_*})`, `C_β = 2 √h (1 + h + 3h²) B`, the copies `ĉ_c`), every
`0 ≤ p_t ≤ v̂^{p_s}` and every weight `0 ≤ a ≤ e_*^{-1/4+ε}`: with `t_x = e_*^{3ε}/(1 + √h C_β)`,
`Ω_sf = [-π, π]³ × TS(p_t)`, `E (θ, A) X u = 𝓔_*(X; H^ph_*(P θ A), ∑_c u_c ĉ_c)` for the activity
`𝓔_*` of the trajectory at the tuned masses at level `k_*` (the frame's `Ystop`) and `supp X` the
generators admissible for `X`: `B_hEan` and `B_hE` (at `w^E = e_*^{1/4-7ε}`, `κ_V = κ_d`) and
`B_hsupp` hold, and there are derivative elements with `B_hDE'`, `B_hDDE`, `B_hDEb`, `B_hDEd`,
`B_hsuppD`, `B_hsuppDD`, all for every polymer, and with the mark locality `B_hloc`, `B_hlocDD`
(l.18496–18497) for `𝒳P_c` the polymers having a cube in common with the cubes of the unit blocks
`Q_c` of the end points of the links where `ĉ_c ≠ 0` (the print's `P_c`, l.17347–17349; the `Q_c` of
`referenceTail_separation_admittedPlacement`). Proof: the corollary of
`exists_chargeCeiling_referenceTail_localInteraction_of_stop` at the activity of the trajectory at
the tuned masses, `m_* = 0` and `w = e_*^{1/4-7ε}` (`localInteraction_mass_zero`). -/
theorem exists_chargeCeiling_referenceTail_stopActivity_of_flow {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∀ (p₀ : ℕ) (ps : ℝ), ∃ ē : ℝ, 0 < ē ∧
    ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ : ℝ, 0 < h → 0 < e →
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) = e * √(η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ pt : ℝ, 0 ≤ pt → pt ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ ps →
      ∀ a : ℝ, 0 ≤ a → a ≤ Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (-1 / 4 + ε) →
    let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) / (1 + √h * Cβ)
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) pt
    let bM := Pi.basisFun ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        Finset (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
          (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
      fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))).compLeft (Fin 3))
          (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) X
    let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
            ℂ) :=
      fun x X u ↦ extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
        (tunedFlowMass (stopLevel L m rf T K vK) L
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m T K vK ε α κd)
          (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (k₀ + 1)).1.1 X
        (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
              chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) ↦
            x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
              ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))),
          fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))
    let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun c ↦ ((univ : Finset (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
    let 𝒳P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
        Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1)))) :=
      fun _ c ↦ univ.filter fun X ↦
        ¬Disjoint X ((Q c).image (cubeIndex (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1))))
    (∀ x ∈ Ωsf, ∀ X, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) ∧
      (∀ x ∈ Ωsf, ∀ X, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 7 * ε) *
            Real.exp (-(κd * size (L * chamberFlowSide L m T K (k₀ + 1)) X))) ∧
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
        bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) ∧
      ∃ (DEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ))
        (DDEf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ) → ↥F → ↥F →
          Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) → (↥F → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
              ℂ)),
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
            (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
          ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X, ∀ S,
          HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
              (E x X (Function.update (Function.update t c' z) c w)) S)
            (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ S,
          DifferentiableOn ℂ
            (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
            (Metric.closedBall (t c') (tx / 2))) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, ∀ s,
          bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) ∧
        (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X, X ∉ 𝒳P x c →
          DEf x c X t = 0) ∧
        ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X,
          X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivity_tunedFlowMass_le_of_rate
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m Hm
  intro p₀ ps
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm (p₀ : ℝ)
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_chargeCeiling_referenceTail_localInteraction_of_stop hα0 hα1 L
    hL hL13 bE m ps hε hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun rf T K vK mbar cf hcharge hvK hr hscale h31 hT hK hc hp0
    hmbar hstop k₀ hk₀ β z η r B hη hη1 hr0 hB hβ hβz hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ hh he
    hes has hCβ ĉ hĉ pt hpt0 hpt a ha0 ha ↦ ?_⟩
  intro tx Ωsf bM supp E Q 𝒳P
  have hH := (H₁ rf T K vK mbar cf (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) rfl hcharge
    hvK hr hscale h31 hT hK hc (Nat.one_le_cast.2 hp0) hmbar
    (hstop.trans (min_le_left _ _))).2 k₀ hk₀.le
  exact H₂ rf T K vK (by linarith) hscale h31 hT hK (hstop.trans (min_le_right _ _)) k₀ hk₀ β z η
    r B hη hη1 hr0 hB hβ hβz hB₁ hB₂ hsep p wl hnp hadm F hF h e Cβ hh he hes has hCβ ĉ hĉ pt hpt0
    hpt a ha0 ha κd
    (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
      (tunedFlowMass (stopLevel L m rf T K vK) L
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
        (chamberFlowMass L m T K vK ε α κd)
        (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (k₀ + 1) :
      chamberRealActivitySpace (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
        (L ^ m) (L * chamberFlowSide L m T K (k₀ + 1))
        (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) ε α κd ((L : ℝ) * ((L ^ m : ℕ) : ℝ)))
    _ 0 hH.1 (Real.rpow_nonneg (Real.exp_pos _).le _) (by simp) E
    fun x X u ↦ by
      simp only [E]
      exact Eq.symm (localInteraction_mass_zero _ _ _ _ _ X)

end AbelianGauge

/-- info: 'AbelianGauge.referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn

/-- info: 'AbelianGauge.referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn_witness' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hDE_hDDE_hDEb_hDEd_of_differentiableOn_witness

/-- info: 'AbelianGauge.torusCoarse_mem_image_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.torusCoarse_mem_image_of_ne_zero

/-- info: 'AbelianGauge.referenceTail_stopActivity_localInteraction_of_mem_connectionDomain' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_stopActivity_localInteraction_of_mem_connectionDomain

/-- info: 'AbelianGauge.exists_chargeCeiling_referenceTail_localInteraction_of_stop' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceTail_localInteraction_of_stop

/-- info: 'AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_flow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_referenceTail_stopActivity_of_flow
