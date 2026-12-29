/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv

/-!
# The metric premises of the reference frame's tail on the coarse torus

The tail of the reference frame
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`,
`ReferenceRootFlowStopOrders.lean`) takes the distances of the tree norms as binders: `d_Y` on the
coarse sites, `d_J` on the generators, the polymer diameters `D_X`, the set distances `d_{XP}`,
`d_{PX}`, the polymer sizes `d_M` and the distances `d_P` of the coarse sites to the probe sets.
At the instance of QED3.tex 31a47c5 (the periodic sup distance on the coarse torus `(ℤ/N)³`,
l.17443–17447; the lattice distances of l.18453–18454, l.18555–18564, l.18937–18946 are natural
numbers) its metric premises are theorems.

* `AbelianGauge.referenceTail_metric_coarseTorus`: the premises `B_hd0`, `B_hdY0`, `B_hdYtri`,
  `B_hdYs`, `B_hDX`, `B_hdXP`, `B_hd₁0`, `B_hdM0`, `B_hsumY` and `B_hdPz` in the frame's form.
-/

@[expose] public section

noncomputable section

open Finset

namespace AbelianGauge

/-- **The metric premises of the reference frame's tail on the coarse torus** (QED3.tex 31a47c5:
the periodic sup distance and the lattice sum `∑_{y} e^{-(γ^F/2) d(ξ, y)} ≤ s_F = (24/γ^F)³`,
l.17440–17447; distances, diameters and polymer sizes on the lattice are natural numbers,
l.18453–18454, l.18555–18564, l.18937–18946). At the instance `d_Y = d` the periodic sup distance
on `(ℤ/N)³`, `d_J(j, j') = d(π' j, π' j')` for the coarse sites `π'` of the generators,
`d_P(c, ·)` through `d_{Ps}(c, y) = d({y}, Q_c)` (the distance of `y` to the probe set `Q_c`), and
`D_X`, `d_{XP}`, `d_{PX}`, `d_M` natural-valued: the premises `B_hd0` (`d_J(j, j) = 0`), `B_hdY0`,
`B_hdYtri`, `B_hdYs` (`d_Y` a pseudometric), `B_hDX`, `B_hdXP`, `B_hd₁0`, `B_hdM0` (nonnegative),
`B_hdPz` (`d_{Ps}(c, y) ≤ d_Y(y, z)` on `Q_c`) and, for `0 < γ^F ≤ 12` and `s_F = (24/γ^F)³`,
`B_hsumY`, in the frame's form over the fields `x ∈ Ωsf`. -/
theorem referenceTail_metric_coarseTorus {Ξ F Jg Pg : Type*} (Ωsf : Set Ξ)
    (𝒳 : Ξ → Finset Pg) {N : ℕ} [NeZero N] (π' : Ξ → Jg → Fin 3 → ZMod N)
    (Qz : Ξ → F → Finset (Fin 3 → ZMod N)) (DX dM : Ξ → Pg → ℕ) (dXP dPX : Ξ → F → Pg → ℕ)
    {γF sF : ℝ} (hγ : 0 < γF) (hγ12 : γF ≤ 12) (hsF : sF = (24 / γF) ^ 3) :
    (∀ x ∈ Ωsf, ∀ j, ZMod.torusSupDist (π' x j) (π' x j) = 0) ∧
    (∀ x ∈ Ωsf, ∀ ξ y : Fin 3 → ZMod N, 0 ≤ (ZMod.torusSupDist ξ y : ℝ)) ∧
    (∀ x ∈ Ωsf, ∀ ξ y z : Fin 3 → ZMod N,
      (ZMod.torusSupDist ξ z : ℝ) ≤ ZMod.torusSupDist ξ y + ZMod.torusSupDist y z) ∧
    (∀ x ∈ Ωsf, ∀ ξ y : Fin 3 → ZMod N,
      (ZMod.torusSupDist ξ y : ℝ) = ZMod.torusSupDist y ξ) ∧
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ (DX x X : ℝ)) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, 0 ≤ (dXP x c X : ℝ)) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ X ∈ 𝒳 x, 0 ≤ (dPX x c X : ℝ)) ∧
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ (dM x X : ℝ)) ∧
    (∀ x ∈ Ωsf, ∀ c, ∀ y, ∀ z ∈ Qz x c,
      (ZMod.setTorusSupDist {y} (Qz x c) : ℝ) ≤ ZMod.torusSupDist y z) ∧
    ∀ x ∈ Ωsf, ∀ ξ : Fin 3 → ZMod N,
      ∑ y, Real.exp (-(γF / 2 * (ZMod.torusSupDist ξ y : ℝ))) ≤ sF := by
  refine ⟨fun _ _ j ↦ ZMod.torusSupDist_self _, fun _ _ _ _ ↦ Nat.cast_nonneg _,
    fun _ _ ξ y z ↦ by exact_mod_cast ZMod.torusSupDist_triangle ξ y z,
    fun _ _ ξ y ↦ congrArg (Nat.cast : ℕ → ℝ) (ZMod.torusSupDist_comm ξ y),
    fun _ _ _ _ ↦ Nat.cast_nonneg _, fun _ _ _ _ _ ↦ Nat.cast_nonneg _,
    fun _ _ _ _ _ ↦ Nat.cast_nonneg _, fun _ _ _ _ ↦ Nat.cast_nonneg _,
    fun x _ c y z hz ↦ by exact_mod_cast ZMod.setTorusSupDist_le (Finset.mem_singleton_self y) hz,
    fun _ _ ξ ↦ ?_⟩
  have h := LatticeGauge.sum_exp_neg_mul_torusSupDist_le ξ (half_pos hγ) (by linarith)
  refine h.trans (le_of_eq ?_)
  rw [hsF, div_div_eq_mul_div]
  ring

/-- **Witness at non-constant data** for `referenceTail_metric_coarseTorus`: on `(ℤ/3)³` with
`γ^F = 1`, `s_F = 24³`, every field, the coarse site map `π'(x, j) = j`, the probe sets
`Q_c = {c}` and the natural-valued data `D_X(x, X) = X`, `d_M(x, X) = X`,
`d_{XP}(x, c, X) = d_{PX}(x, c, X) = X`; the lattice sum at the site `0`. -/
theorem referenceTail_metric_coarseTorus_witness :
    (∀ ξ y : Fin 3 → ZMod 3, (ZMod.torusSupDist ξ y : ℝ) = ZMod.torusSupDist y ξ) ∧
    (∀ y z : Fin 3 → ZMod 3, z ∈ ({z} : Finset (Fin 3 → ZMod 3)) →
      (ZMod.setTorusSupDist {y} {z} : ℝ) ≤ ZMod.torusSupDist y z) ∧
    ∑ y : Fin 3 → ZMod 3, Real.exp (-((1 : ℝ) / 2 * (ZMod.torusSupDist 0 y : ℝ))) ≤
      (24 / (1 : ℝ)) ^ 3 := by
  obtain ⟨-, -, -, hs, -, -, -, -, hP, hY⟩ := referenceTail_metric_coarseTorus (Ξ := Unit)
    (F := Fin 3 → ZMod 3) (Jg := Fin 3 → ZMod 3) (Pg := ℕ) Set.univ (fun _ ↦ {0, 1})
    (fun _ j ↦ j) (fun _ c ↦ {c}) (fun _ X ↦ X) (fun _ X ↦ X) (fun _ _ X ↦ X) (fun _ _ X ↦ X)
    one_pos (by norm_num) rfl
  exact ⟨hs () (Set.mem_univ _), fun y z hz ↦ hP () (Set.mem_univ _) z y z hz,
    hY () (Set.mem_univ _) 0⟩

end AbelianGauge

/-- info:
'AbelianGauge.referenceTail_metric_coarseTorus'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_metric_coarseTorus

/-- info:
'AbelianGauge.referenceTail_metric_coarseTorus_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_metric_coarseTorus_witness
