/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionMixedDerivativeSplit

/-!
# The derivative elements of the polymer interaction in the reference frame's tail

The tail of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`,
`ReferenceRootFlowStopOrders.lean`) takes the mark derivatives `∂_c V₊` and `∂_{c'} ∂_c V₊` as
binders `DVf`, `DDVf` with the premises `B_hDV` and `B_hdDV` (the same premises `hDV`, `hdDV` of
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`). At the print's elements
(QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms: `∂_c V₊ = T₁ + T₂ + T₃`,
l.18630–18632, and the split of `∂_{c'} ∂_c V₊`, l.18709–18716) both premises follow from the
derivative premises of the kernel, the legs and the activities that the frame already carries.

* `AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split`: `B_hDV` and `B_hdDV` at
  `DVf = T₁ + T₂ + T₃` and `DDVf` the split, from `B_hK`, `B_hF`, `B_hDEb`, `B_hdA₁`, `B_hF'`,
  `B_hG'`, `B_hDE'`, `B_hDDE`; `..._witness`: its kernel and leg premises at non-constant data.
-/

@[expose] public section

noncomputable section

open Function Filter Topology Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The premises `B_hDV` and `B_hdDV` of the reference frame at the print's derivative elements**
(QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms, l.18630–18632 and
l.18709–18716; `V₊` as in eq:interacting-tree-interaction, l.18499–18508). With
`DV_c(u) = -∑ A₁(c, u) ι ι + (∑_X map (F u) (DE_c X u) - ∑_X (DE_c X u)₀₀) +
∑_X mapDeriv (F u) (g_c u) (E X u)` (`T₁ + T₂ + T₃`) and `DDV_{c c'}(t)` the split of
`eq_of_hasDerivAt_repr_polymerInteraction_update_update`, the frame's derivative premises of the
kernel `K` (`B_hK`, `B_hdA₁`), of the legs `F` (`B_hF`, `B_hF'`, `B_hG'`) and of the activities
(`B_hDEb`, `B_hDE'`, `B_hDDE`) on `|t|_∞ ≤ t_x/2` give: the coefficients of `V₊` along `t_c`
have the derivatives of those of `DV_c`, near every `t_{c'}` (`B_hDV`), and those of `DV_c` along
`t_{c'}` the derivatives of those of `DDV_{c c'}` (`B_hdDV`). The two premises are therefore
consequences of the others at these elements, not further inputs. -/
theorem hasDerivAt_polymerInteraction_markDerivs_of_split {P C : Type*} [DecidableEq C]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (𝒳 : Finset P) (K : (C → ℂ) → J → J → ℂ)
    (F : (C → ℂ) → M →ₗ[ℂ] N) (E : P → (C → ℂ) → ExteriorAlgebra ℂ M)
    (A₁ : C → (C → ℂ) → J → J → ℂ) (A₂ : C → C → (C → ℂ) → J → J → ℂ)
    (g : C → (C → ℂ) → M →ₗ[ℂ] N) (G : C → C → (C → ℂ) → M →ₗ[ℂ] N)
    (DE : C → P → (C → ℂ) → ExteriorAlgebra ℂ M)
    (DDE : C → C → P → (C → ℂ) → ExteriorAlgebra ℂ M)
    {DV : C → (C → ℂ) → ExteriorAlgebra ℂ N} {DDV : C → C → (C → ℂ) → ExteriorAlgebra ℂ N}
    (hDVd : ∀ c u, DV c u = -(∑ j, ∑ j', A₁ c u j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      (∑ X ∈ 𝒳, ExteriorAlgebra.map (F u) (DE c X u) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE c X u))) +
      ∑ X ∈ 𝒳, mapDeriv (F u) (g c u) (E X u))
    (hDDVd : ∀ c c' t, DDV c c' t = -(∑ j, ∑ j', A₂ c c' t j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE c c' X t) +
          mapDeriv (F t) (g c' t) (DE c X t)) -
        algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE c c' X t))) +
      ∑ X ∈ 𝒳, (mapDeriv (F t) (G c c' t) (E X t) + mapDeriv (F t) (g c t) (DE c' X t) +
        ∑ i, ι ℂ (g c t (b i)) *
          mapDeriv (F t) (g c' t) (CliffordAlgebra.contractLeft (b.coord i) (E X t)))))
    {tx : ℝ} (htx : 0 < tx)
    (hK : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j',
      HasDerivAt (fun z ↦ K (update (update t c' w) c z) j j') (A₁ c (update t c' w) j j') (t c))
    (hF : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j,
      HasDerivAt (fun z ↦ b'.repr (F (update (update t c' w) c z) (b i)) j)
        (b'.repr (g c (update t c' w) (b i)) j) (t c))
    (hDE : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) →
      ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳, ∀ S,
      HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update (update t c' z) c w)) S)
        (b.ExteriorAlgebra.repr (DE c X (update t c' z)) S) (t c))
    (hA₂ : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ j j',
      HasDerivAt (fun w ↦ A₁ c (update t c' w) j j') (A₂ c c' t j j') (t c'))
    (hF' : ∀ c (t : C → ℂ), (∀ a, ‖t a‖ ≤ tx / 2) → ∀ i j,
      HasDerivAt (fun w ↦ b'.repr (F (update t c w) (b i)) j) (b'.repr (g c t (b i)) j) (t c))
    (hG : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ i j,
      HasDerivAt (fun w ↦ b'.repr (g c (update t c' w) (b i)) j)
        (b'.repr (G c c' t (b i)) j) (t c'))
    (hDE' : ∀ c (t : C → ℂ), (∀ a, ‖t a‖ ≤ tx / 2) → ∀ X ∈ 𝒳, ∀ S,
      HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c w)) S)
        (b.ExteriorAlgebra.repr (DE c X t) S) (t c))
    (hDDE : ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ X ∈ 𝒳, ∀ S,
      HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE c X (update t c' w)) S)
        (b.ExteriorAlgebra.repr (DDE c c' X t) S) (t c')) :
    (∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
      HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update (update t c' w) c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update (update t c' w) c z))
            (E X (update (update t c' w) c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N)
            (∑ X ∈ 𝒳, algebraMapInv (E X (update (update t c' w) c z)))) S)
        (b'.ExteriorAlgebra.repr (DV c (update t c' w)) S) (t c)) ∧
    ∀ c c', c ≠ c' → ∀ t : C → ℂ, (∀ a, ‖t a‖ ≤ tx / 2) → ∀ S,
      HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr (DV c (update t c' w)) S)
        (b'.ExteriorAlgebra.repr (DDV c c' t) S) (t c') := by
  refine ⟨fun c c' hcc t ht ↦ ?_, fun c c' hcc t ht S ↦ ?_⟩
  · have hpt : ∀ w, update t c' w c = t c := fun w ↦ update_of_ne hcc w t
    filter_upwards [hK c c' hcc t ht, hF c c' hcc t ht,
      Metric.closedBall_mem_nhds (t c') (half_pos htx)] with w hKw hFw hw S
    have h := hasDerivAt_repr_polymerInteraction_update b b' K (A₁ c (update t c' w)) F
      (g c (update t c' w)) 𝒳 E (fun X ↦ DE c X (update t c' w)) (t := update t c' w) c
      (by rw [hpt]; exact hKw) (by rw [hpt]; exact hFw)
      (by rw [hpt]; exact hDE c c' hcc t ht w hw) S
    rw [hpt] at h
    rw [hDVd]
    exact h
  · simp only [hDVd, hDDVd]
    have h := hasDerivAt_repr_polymerInteraction_markDeriv_update b b'
      (fun w ↦ A₁ c (update t c' w)) (A₂ c c' t) F (fun w ↦ g c (update t c' w)) (g c' t)
      (G c c' t) 𝒳 E (fun X w ↦ DE c X (update t c' w)) (fun X ↦ DE c' X t)
      (fun X ↦ DDE c c' X t) t c' (hA₂ c c' hcc t ht) (hF' c' t ht) (hG c c' hcc t ht)
      (hDE' c' t ht) (hDDE c c' hcc t ht) S
    simpa only [update_eq_self] using h

/-- **Witness at non-constant data** for `hasDerivAt_polymerInteraction_markDerivs_of_split`: with
two marks, two generators, no polymers, the leg substitution `0` and the kernel `K(t) = t_0` in
every entry (`A₁(c) = 1` at `c = 0`, `0` otherwise, `A₂ = 0`), the kernel premises `B_hK`,
`B_hdA₁` and the leg premises `B_hF`, `B_hF'`, `B_hG'` hold at `t_x = 1` (the activity premises
are empty). -/
theorem hasDerivAt_polymerInteraction_markDerivs_of_split_witness :
    (∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ, (∀ a, ‖t a‖ ≤ 1 / 2) → ∀ᶠ w in 𝓝 (t c'),
      ∀ _j _j' : Fin 2, HasDerivAt (fun z ↦ update (update t c' w) c z 0)
        (if c = 0 then 1 else 0) (t c)) ∧
    (∀ c c' : Fin 2, c ≠ c' → ∀ t : Fin 2 → ℂ, (∀ a, ‖t a‖ ≤ 1 / 2) → ∀ _j _j' : Fin 2,
      HasDerivAt (fun _ : ℂ ↦ if c = 0 then (1 : ℂ) else 0) 0 (t c')) ∧
    (∀ (c : Fin 2) (t : Fin 2 → ℂ) (i j : Fin 2), HasDerivAt
      (fun _ : ℂ ↦ (Pi.basisFun ℂ (Fin 2)).repr
        ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Pi.basisFun ℂ (Fin 2) i)) j)
      ((Pi.basisFun ℂ (Fin 2)).repr
        ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Pi.basisFun ℂ (Fin 2) i)) j) (t c)) := by
  refine ⟨fun c c' _ t _ ↦ Filter.Eventually.of_forall fun w _ _ ↦ ?_,
    fun _ _ _ _ _ _ _ ↦ hasDerivAt_const _ _, fun _ _ _ _ ↦ ?_⟩
  · by_cases hc : c = 0
    · have h1 : ∀ z, update (update t c' w) c z 0 = z := fun z ↦ by rw [← hc, update_self]
      simp only [h1, ite_eq_left hc]
      exact hasDerivAt_id' _
    · have h1 : ∀ z, update (update t c' w) c z 0 = update t c' w 0 := fun z ↦ by
        rw [update_of_ne (Ne.symm hc)]
      simp only [h1, ite_eq_right hc]
      exact hasDerivAt_const _ _
  · simp only [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    exact hasDerivAt_const _ _

end AbelianGauge

/-- info:
'AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split

/-- info:
'AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split_witness
