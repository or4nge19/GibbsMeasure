/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep

/-!
# The mark locality of the stop activity

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18496–18497): a mark `t_c`
acts on the absorbed activity `E^a(X; t)` only through the polymers `X ∈ 𝒳_c` that meet the
cubes of the blocks `P_c` of the support of the copy `ĉ_c` (l.17347–17349); off `𝒳_c` the
derivatives in `t_c` vanish. The reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) carries this as the
premises `B_hloc` (`DEf_c(X) = 0` for `X ∉ 𝒳P_c`) and `B_hlocDD` (`DDEf_{c c'}(X) = 0` for
`X ∉ 𝒳P_c` or `X ∉ 𝒳P_{c'}`). The activity of the stop reads the connections only on the links
meeting the cubes of `X` (the locality clause of `K_k^{x,ℂ}`,
`extendFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace`), and the marked field
`∑_b t_b ĉ_b` changes along `t_c` only on the support of `ĉ_c`.

* `AbelianGauge.referenceTail_hloc_hlocDD_of_const`: `B_hloc` and `B_hlocDD` in the frame's text
  from the constancy of the activity along `t_c` on an open polydisc of radius `R > t_x` and the
  frame's derivative premises; `..._witness` at a non-constant activity.
* `AbelianGauge.agreeOnMeets_sum_update_of_disjoint`: the two marked pairs agree on the links
  meeting the cubes of a polymer that has no cube in common with the blocks of the support of
  `ĉ_c`; `..._witness` at a nonzero copy and a nonempty polymer.

## References

* QED3.tex 31a47c5: l.8542–8678, l.17347–17349, l.18487–18497.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Function ExteriorAlgebra LatticeGauge EuclideanSpace

namespace AbelianGauge

open Extraction

/-- **The mark-locality premises of the reference frame from the constancy of the activity along
a mark** (QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms, l.18496–18497), a
THEOREM in the text of the premises `B_hloc` and `B_hlocDD` of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`. PREMISES, named first:
`0 < t_x < R`; `hconst`: for `X ∈ 𝒳` outside `𝒳P_c` the activity `E(X; ·)` does not change when
the coordinate `t_c` moves inside the open polydisc of radius `R`; the frame's own premises
`B_hDE'`, `B_hDEb` (the first derivative elements `DEf` along `t_c`) and `B_hDDE` (the second ones
`DDEf` along `t_{c'}`). CONCLUSION: `B_hloc` and `B_hlocDD` on `|t|_∞ ≤ t_x/2`. Proof: the
coefficients of `E` are constant along the line through `t` in the direction `c`, so `DEf_c = 0`
(`HasDerivAt.unique`); for `DDEf` the coefficients of `DEf_c(X; update t c' z)` are constant in `z`
on the closed disc of radius `t_x/2` around `t_{c'}` (by `B_hDEb`; for `X ∉ 𝒳P_{c'}` through the
constancy along `t_{c'}` and `update_comm`), a neighbourhood of `t_{c'}`. -/
theorem referenceTail_hloc_hlocDD_of_const {Θ P C M I : Type*} [AddCommGroup M]
    [Module ℂ M] [LinearOrder I] [DecidableEq C] (bM : Module.Basis I ℂ M)
    {Ω : Set Θ} {𝒳 : Θ → Finset P} {𝒳P : Θ → C → Finset P}
    {E : Θ → P → (C → ℂ) → ExteriorAlgebra ℂ M}
    {DEf : Θ → C → P → (C → ℂ) → ExteriorAlgebra ℂ M}
    {DDEf : Θ → C → C → P → (C → ℂ) → ExteriorAlgebra ℂ M} {tx R : ℝ} (htx : 0 < tx)
    (htxR : tx < R)
    (hconst : ∀ x ∈ Ω, ∀ c : C, ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c → ∀ u : C → ℂ, (∀ b, ‖u b‖ < R) →
      ∀ w : ℂ, ‖w‖ < R → E x X (Function.update u c w) = E x X u)
    (hDE' : ∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
      HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c))
    (hDEb : ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S,
      HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
          (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c))
    (hDDE : ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x,
      ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
        (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) :
    (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c →
        DEf x c X t = 0) ∧
      ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x,
        X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0 := by
  have hrepr0 : ∀ y : ExteriorAlgebra ℂ M, (∀ S, bM.ExteriorAlgebra.repr y S = 0) → y = 0 :=
    fun y hy ↦ bM.ExteriorAlgebra.repr.injective
      ((Finsupp.ext fun S ↦ (hy S).trans Finsupp.zero_apply.symm).trans (map_zero _).symm)
  have hlt : ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ b, ‖t b‖ < R :=
    fun t ht b ↦ (ht b).trans_lt (by linarith)
  have hzlt : ∀ (t : C → ℂ) (c' : C), (∀ b, ‖t b‖ ≤ tx / 2) →
      ∀ z ∈ Metric.closedBall (t c') (tx / 2), ‖z‖ < R := by
    intro t c' ht z hz
    have hz' : ‖z - t c'‖ ≤ tx / 2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hz
    calc ‖z‖ = ‖(z - t c') + t c'‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - t c'‖ + ‖t c'‖ := norm_add_le _ _
      _ < R := by linarith [ht c']
  have hupd : ∀ (u : C → ℂ) (c : C) (w : ℂ), (∀ b, ‖u b‖ < R) → ‖w‖ < R →
      ∀ b, ‖Function.update u c w b‖ < R := by
    intro u c w hu hw b
    by_cases hb : b = c
    · rw [hb, Function.update_self]
      exact hw
    · rw [Function.update_of_ne hb]
      exact hu b
  have hcl : ∀ x ∈ Ω, ∀ c : C, ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c → ∀ u : C → ℂ, (∀ b, ‖u b‖ < R) →
      ∀ (S : Finset I) (p d : ℂ), p = u c → HasDerivAt
        (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update u c w)) S) d p → d = 0 := by
    intro x hx c X hX hXc u hu S p d hp hd
    subst hp
    have hev : (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update u c w)) S)
        =ᶠ[𝓝 (u c)] fun _ ↦ bM.ExteriorAlgebra.repr (E x X u) S :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hu c)))
        fun w hw ↦ by
          dsimp only
          rw [hconst x hx c X hX hXc u hu w (mem_ball_zero_iff.1 hw)]
    exact hd.unique ((hasDerivAt_const (u c) _).congr_of_eventuallyEq hev)
  refine ⟨fun x hx c t ht X hX hXc ↦ hrepr0 _ fun S ↦
      hcl x hx c X hX hXc t (hlt t ht) S (t c) _ rfl (hDE' x hx c t ht X hX S), ?_⟩
  intro x hx c c' hcc t ht X hX hXc
  refine hrepr0 _ fun S ↦ ?_
  have hconstD : ∃ v : ℂ, ∀ z ∈ Metric.closedBall (t c') (tx / 2),
      bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S = v := by
    rcases hXc with h | h
    · exact ⟨0, fun z hz ↦ hcl x hx c X hX h (Function.update t c' z)
        (hupd t c' z (hlt t ht) (hzlt t c' ht z hz)) S (t c) _
        (Function.update_of_ne hcc z t).symm (hDEb x hx c c' hcc t ht z hz X hX S)⟩
    · refine ⟨bM.ExteriorAlgebra.repr (DEf x c X t) S, fun z hz ↦ ?_⟩
      have hev : (fun w ↦ bM.ExteriorAlgebra.repr
          (E x X (Function.update (Function.update t c' z) c w)) S) =ᶠ[𝓝 (t c)]
          fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt t ht c)))
          fun w hw ↦ by
            dsimp only
            rw [Function.update_comm (Ne.symm hcc) z w t,
              hconst x hx c' X hX h (Function.update t c w)
                (hupd t c w (hlt t ht) (mem_ball_zero_iff.1 hw)) z (hzlt t c' ht z hz)]
      exact (hDEb x hx c c' hcc t ht z hz X hX S).unique
        ((hDE' x hx c t ht X hX S).congr_of_eventuallyEq hev)
  obtain ⟨v, hv⟩ := hconstD
  have hev : (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
      =ᶠ[𝓝 (t c')] fun _ ↦ v :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds (t c') (half_pos htx)) hv
  exact (hDDE x hx c c' hcc t ht X hX S).unique
    ((hasDerivAt_const (t c') v).congr_of_eventuallyEq hev)

/-- **Witness at non-constant data** for `referenceTail_hloc_hlocDD_of_const`: with two marks, two
generators, one field and one polymer, the activity `E(t) = t_0 b_{0}` (non-constant along `t_0`,
constant along `t_1`), the derivative elements `DEf_c = δ_{c0} b_{0}` (nonzero along `t_0`) and
`DDEf = 0`, `t_x = 1`, `R = 2` and `𝒳P_0 = {X}`, `𝒳P_1 = ∅`: the polymer lies outside `𝒳P_1`,
and `hconst`, `B_hDE'`, `B_hDEb`, `B_hDDE` hold together. -/
theorem referenceTail_hloc_hlocDD_of_const_witness :
    let bM := Pi.basisFun ℂ (Fin 2)
    let E : Unit → Unit → (Fin 2 → ℂ) → ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
      fun _ _ t ↦ t 0 • bM.ExteriorAlgebra {0}
    let DEf : Unit → Fin 2 → Unit → (Fin 2 → ℂ) → ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
      fun _ c _ _ ↦ (Pi.single 0 1 : Fin 2 → ℂ) c • bM.ExteriorAlgebra {0}
    let DDEf : Unit → Fin 2 → Fin 2 → Unit → (Fin 2 → ℂ) → ExteriorAlgebra ℂ (Fin 2 → ℂ) :=
      fun _ _ _ _ _ ↦ 0
    let 𝒳P : Unit → Fin 2 → Finset Unit := fun _ c ↦ if c = 0 then {()} else ∅
    E () () (Pi.single 0 1) ≠ E () () 0 ∧ DEf () 0 () 0 ≠ 0 ∧ () ∉ 𝒳P () 1 ∧
    (∀ x ∈ (Set.univ : Set Unit), ∀ c : Fin 2, ∀ X ∈ ({()} : Finset Unit), X ∉ 𝒳P x c →
      ∀ u : Fin 2 → ℂ, (∀ b, ‖u b‖ < 2) → ∀ w : ℂ, ‖w‖ < 2 →
        E x X (Function.update u c w) = E x X u) ∧
    (∀ x ∈ (Set.univ : Set Unit), ∀ c : Fin 2, ∀ t : Fin 2 → ℂ, (∀ b, ‖t b‖ ≤ 1 / 2) →
      ∀ X ∈ ({()} : Finset Unit), ∀ S, HasDerivAt
        (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) ∧
    (∀ x ∈ (Set.univ : Set Unit), ∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ,
      (∀ b, ‖t b‖ ≤ 1 / 2) → ∀ z ∈ Metric.closedBall (t c') (1 / 2), ∀ X ∈ ({()} : Finset Unit),
      ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr
          (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) ∧
    ∀ x ∈ (Set.univ : Set Unit), ∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ,
      (∀ b, ‖t b‖ ≤ 1 / 2) → ∀ X ∈ ({()} : Finset Unit), ∀ S, HasDerivAt
        (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
        (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c') := by
  intro bM E DEf DDEf 𝒳P
  obtain ⟨w1, w2, -, w4, w5, w6⟩ := referenceTail_hsupp_hsuppD_hsuppDD_of_isLocal_witness
  have hnot : () ∉ 𝒳P () 1 := by simp [𝒳P]
  refine ⟨w1, w2, hnot, fun x _ c X hX hXc u _ w _ ↦ ?_, w4, w5, w6⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact hXc (by simp [𝒳P])
  simp only [E, Function.update_of_ne (Ne.symm hc)]

/-- **The marked pairs agree on the links meeting a polymer away from the blocks of a copy**
(QED3.tex 31a47c5 l.17347–17349 with l.18496–18497): on the fine torus `(ℤ/ℓN')^ι` with the unit
blocks `torusCoarse ℓ N'` and the cubes `cubeIndex M K` of the unit sites, let `Q` contain the
unit blocks of both end points of every link of the support of the copy `ĉ_c` (the print's `P_c`).
If the polymer `X` has no cube in common with the cubes of the sites of `Q`, then the pairs
`(A, ∑_b u_b ĉ_b)` and `(A, ∑_b u'_b ĉ_b)` with `u' = update u c w` agree on every link meeting the
cubes of side `ℓ M` of `X`: on such a link `ĉ_c` vanishes (`cubeIndex_torusCoarse`). -/
theorem agreeOnMeets_sum_update_of_disjoint {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype F] [DecidableEq F] {ℓ N' M K : ℕ} [NeZero ℓ] [NeZero N']
    (ĉ : F → LatticeLink (ι → ZMod (ℓ * N')) ι → ℝ) (c : F) (Q : Finset (ι → ZMod N'))
    (hQ : ∀ l : LatticeLink (ι → ZMod (ℓ * N')) ι, ĉ c l ≠ 0 →
      torusCoarse ℓ N' l.site ∈ Q ∧ torusCoarse ℓ N' (l.site + Pi.single l.dir 1) ∈ Q)
    (X : Finset (ι → ZMod K)) (hX : Disjoint X (Q.image (cubeIndex M K)))
    (A : LatticeLink (ι → ZMod (ℓ * N')) ι → ℂ) (u : F → ℂ) (w : ℂ) :
    AgreeOnMeets (cubeIndex (ℓ * M) K) X (A, fun l ↦ ∑ b, u b * (ĉ b l : ℂ))
      (A, fun l ↦ ∑ b, Function.update u c w b * (ĉ b l : ℂ)) := by
  unfold AgreeOnMeets
  intro l hl
  have hnot : ∀ y : ι → ZMod (ℓ * N'), torusCoarse ℓ N' y ∈ Q → cubeIndex (ℓ * M) K y ∉ X := by
    intro y hy hyX
    refine Finset.disjoint_left.1 hX hyX ?_
    rw [← cubeIndex_torusCoarse (M := M) (K := K) y]
    exact Finset.mem_image_of_mem _ hy
  have hc0 : ĉ c l = 0 := by
    by_contra hne
    rcases hl with h | h
    · exact hnot l.site (hQ l hne).1 h
    · exact hnot (l.site + Pi.single l.dir 1) (hQ l hne).2 h
  refine ⟨rfl, Finset.sum_congr rfl fun b _ ↦ ?_⟩
  by_cases hb : b = c
  · rw [hb, hc0, Complex.ofReal_zero, mul_zero, mul_zero]
  · rw [Function.update_of_ne hb]

/-- **Witness at non-degenerate data** for `agreeOnMeets_sum_update_of_disjoint`: on the line
`ℤ/4` (`ι = Fin 1`, `ℓ = 1`, `N' = 4`) with cubes of side `M = 2` in `ℤ/2`, the copy equal to `1`
on the link at the origin and `0` elsewhere (nonzero), `Q = {0, 1}` (it contains the blocks of
both end points of the support, `hQ`) and the nonempty polymer `X = {1}` (`hX`). -/
theorem agreeOnMeets_sum_update_of_disjoint_witness :
    (fun l : LatticeLink (Fin 1 → ZMod (1 * 4)) (Fin 1) ↦ if l.site = 0 then (1 : ℝ) else 0)
        ⟨0, 0⟩ ≠ 0 ∧
      (∀ l : LatticeLink (Fin 1 → ZMod (1 * 4)) (Fin 1), (if l.site = 0 then (1 : ℝ) else 0) ≠ 0 →
        torusCoarse 1 4 l.site ∈ ({0, 1} : Finset (Fin 1 → ZMod 4)) ∧
        torusCoarse 1 4 (l.site + Pi.single l.dir 1) ∈ ({0, 1} : Finset (Fin 1 → ZMod 4))) ∧
      Disjoint ({1} : Finset (Fin 1 → ZMod 2))
        (({0, 1} : Finset (Fin 1 → ZMod 4)).image (cubeIndex 2 2)) := by
  refine ⟨by simp, fun l hl ↦ ?_, by decide⟩
  have h0 : l.site = 0 := by
    by_contra h
    exact hl (by simp [h])
  have hd : l.dir = 0 := Subsingleton.elim _ _
  rw [h0, hd]
  decide

end AbelianGauge

/-- info: 'AbelianGauge.referenceTail_hloc_hlocDD_of_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hloc_hlocDD_of_const

/-- info: 'AbelianGauge.referenceTail_hloc_hlocDD_of_const_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hloc_hlocDD_of_const_witness

/-- info: 'AbelianGauge.agreeOnMeets_sum_update_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.agreeOnMeets_sum_update_of_disjoint

/-- info: 'AbelianGauge.agreeOnMeets_sum_update_of_disjoint_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.agreeOnMeets_sum_update_of_disjoint_witness
