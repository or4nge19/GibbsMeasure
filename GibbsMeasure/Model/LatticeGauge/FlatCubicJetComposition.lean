/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatCubicJetKernel

/-!
# The jet kernel of the raw Wilson Hessian composed with the jet of `Φ′`

Research note rs103 (6.5), §8.3: the term `G₂ = N₀″(Φ) P` of the Hessian of CMP 102b (80) is the
raw Wilson Hessian read through the covariant jet `P u = (Φ′ u, ∇ Φ′ u)` of the configuration
factor `Φ′ = 1 - H D′` of the linearising change. This file builds `P` as an operator-valued
measured kernel (`Matrix.measuredKernelOfCLM`, fibre `V`, entries `V →L[ℝ] V`) and composes it
with the jet kernel of `FlatCubicJetKernel` at the jet normalizers `ℓ` (values) and `ℓ²`
(gradients).

* `Matrix.measuredKernelOfCLM_sub`, `Matrix.measuredKernelOfCLM_pi_sumElim_comp`: the kernel is
  additive, and the kernel of a jet `u ↦ (S u, G (S u))` is `K(S)` stacked over `K(G S)`;
* `Matrix.measuredApply_measuredMul`: the measured action of a measured product is the
  composite of the actions (operator-valued entries);
* `Matrix.isKernelBounded_measuredKernelOfCLM_one_sub_comp`,
  `Matrix.isKernelBounded_measuredKernelOfCLM_comp_one_sub_comp`,
  `Matrix.isKernelBounded_measuredKernelOfCLM_jet_one_sub_comp`: the operator-valued forms of
  the scalar bounds of `ConstrainedHessian` (`K(Φ′) ≤ 1 + b d₁`, `K(∇Φ′) ≤ g + b′ d₁`, the jet
  `≤ (1 + b d₁) + (g + b′ d₁)`);
* `Matrix.isKernelBounded_measuredMul_jet_one_sub_comp`: a jet kernel `G₀` bounded by `c` at the
  jet normalizers, composed with the jet of `Φ′`, is bounded by `c ((1 + b d₁) + (g + b′ d₁))`
  and acts on a direction `q` as `G₀` on the jet of `Φ′ q`;
* `TruncatedResponseTower.exists_isKernelBounded_traceForce_cubicRemainder_one_sub_comp`
  (rs103 (6.5), `G₂ = N₀″(Φ) P`): on the tower, the complex raw Wilson Hessian force composed
  with `Φ′ = 1 - H D′` is the measured action of a kernel two-sided bounded, from the value
  normalizers `ℓ` (paired `ℓ³`) of the direction to the force normalizers `ℓ³` (paired `ℓ`), by
  the jet-kernel constant of `FlatCubicJetKernel` times `(1 + b d₁) + (g + b′ d₁)`.

All results are auxiliary toward CMP 102b (189) (T. Bałaban, CMP 102 (1985), 277), NOT the source
statement (Divergences row CMP102b-P4-C4): the bounds `b`, `d₁`, `g`, `b′` of `K(H)`, `K(D′)`,
`K(∇)`, `K(∇H)` are inputs (on the source `H` and `D′` owed, rs103 §9 (2)–(3)); the constants are
ours.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {I J C P V : Type*} [PseudoMetricSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Operator-valued kernels of composite maps -/

section KernelOfCLM

/-- **The operator-valued kernel is additive** (home: `MeasuredAction`, next to
`measuredKernelOfCLM_comp`). -/
theorem measuredKernelOfCLM_sub [DecidableEq J] (μ : J → ℝ) (S T : (J → V) →L[ℝ] (I → V)) :
    measuredKernelOfCLM μ (S - T) = measuredKernelOfCLM μ S - measuredKernelOfCLM μ T := by
  ext x z v
  simp [measuredKernelOfCLM_apply, smul_sub]

/-- **The operator-valued kernel of a jet**: the map `u ↦ (S u, G (S u))` into the jet space
indexed by `I ⊕ J` has the kernel `K(S)` stacked over `K(G S)` (the operator-valued form of
`measuredKernelOf_pi_sumElim_comp`). -/
theorem measuredKernelOfCLM_pi_sumElim_comp {I' : Type*} [DecidableEq I'] (μ : I' → ℝ)
    (G : (I → V) →L[ℝ] (J → V)) (S : (I' → V) →L[ℝ] (I → V)) :
    measuredKernelOfCLM μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → V) →L[ℝ] V))
        fun z ↦ (ContinuousLinearMap.proj z : (J → V) →L[ℝ] V).comp G)).comp S) =
      fromRows (measuredKernelOfCLM μ S) (measuredKernelOfCLM μ (G.comp S)) := by
  ext (x | z) w v <;> rfl

/-- **The measured action of a measured product** of operator-valued kernels is the composite of
the actions: `(S ⋆ T) q = S (T q)` (home: `MeasuredAction`). -/
theorem measuredApply_measuredMul {K : Type*} [Fintype J] [Fintype K] [DecidableEq J]
    {μJ : J → ℝ} {μK : K → ℝ} (S : Matrix I J (V →L[ℝ] V)) (T : Matrix J K (V →L[ℝ] V))
    (q : K → V) :
    measuredApply μK (measuredMul μJ S T) q = measuredApply μJ S (measuredApply μK T q) := by
  funext x
  have hL : measuredApply μK (measuredMul μJ S T) q x =
      ∑ w, ∑ z, (μK w * μJ z) • S x z (T z w (q w)) := by
    rw [measuredApply_apply_eq_sum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [measuredMul_apply, _root_.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [_root_.smul_apply, smul_smul]
    rfl
  have hR : measuredApply μJ S (measuredApply μK T q) x =
      ∑ z, ∑ w, (μJ z * μK w) • S x z (T z w (q w)) := by
    rw [measuredApply_apply_eq_sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [measuredApply_apply_eq_sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, smul_smul]
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]

end KernelOfCLM

/-! ### Bounds of the jet of `Φ′` -/

section Bounds

variable [Fintype I] [Fintype J] [Fintype C]

/-- **The operator-valued kernel of `1 - H D′`** (rs103 (4.4); the operator-valued form of
`isKernelBounded_measuredKernelOf_one_sub_comp`): if `K(H) ≤ b` and `K(D′) ≤ d₁`, then
`K(1 - H D′) ≤ 1 + b d₁`. -/
theorem isKernelBounded_measuredKernelOfCLM_one_sub_comp [Nontrivial V] [DecidableEq I]
    [DecidableEq C] {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P} {pC : C → P} {μ : I → ℝ} {μC : C → ℝ}
    {W Ws : I → ℝ} {WC WCs : C → ℝ} (hμ : ∀ x, μ x ≠ 0) (hμC : ∀ c, μC c ≠ 0)
    (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0) (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0)
    {Hm : (C → V) →L[ℝ] (I → V)} {Dm : (I → V) →L[ℝ] (C → V)} {b d₁ : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC W Ws WC WCs (measuredKernelOfCLM μC Hm) b)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOfCLM μ Dm) d₁) :
    IsKernelBounded ρ pI pI μ μ W Ws W Ws (measuredKernelOfCLM μ (1 - Hm ∘L Dm))
      (1 + b * d₁) := by
  rw [measuredKernelOfCLM_sub, ContinuousLinearMap.one_def, measuredKernelOfCLM_id,
    measuredKernelOfCLM_comp hμC]
  exact (isKernelBounded_measuredOne hμ hW hWs).sub (hH.mul hρ hWC hWCs hD)

/-- **The operator-valued kernel of `G (1 - H D′)`** (rs103 (6.5): `∇Φ′`; the operator-valued
form of `isKernelBounded_measuredKernelOf_comp_one_sub_comp`): `K(G (1 - H D′)) ≤ g + b′ d₁` when
`K(G) ≤ g`, `K(G H) ≤ b′` and `K(D′) ≤ d₁`. -/
theorem isKernelBounded_measuredKernelOfCLM_comp_one_sub_comp [DecidableEq I] [DecidableEq C]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {pE : J → P} {pI : I → P} {pC : C → P} {μE : J → ℝ} {μ : I → ℝ}
    {μC : C → ℝ} {WE WEs : J → ℝ} {W Ws : I → ℝ} {WC WCs : C → ℝ} (hμC : ∀ c, μC c ≠ 0)
    (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0) {G : (I → V) →L[ℝ] (J → V)}
    {Hm : (C → V) →L[ℝ] (I → V)} {Dm : (I → V) →L[ℝ] (C → V)} {g b' d₁ : ℝ≥0}
    (hG : IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOfCLM μ G) g)
    (hGH : IsKernelBounded ρ pE pC μE μC WE WEs WC WCs (measuredKernelOfCLM μC (G ∘L Hm)) b')
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOfCLM μ Dm) d₁) :
    IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOfCLM μ (G ∘L (1 - Hm ∘L Dm)))
      (g + b' * d₁) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ← ContinuousLinearMap.comp_assoc, measuredKernelOfCLM_sub, measuredKernelOfCLM_comp hμC]
  exact hG.sub (hGH.mul hρ hWC hWCs hD)

/-- **The operator-valued kernel of the jet of `Φ′`** (rs103 (6.5): `P u = (Φ′ u, G Φ′ u)`; the
operator-valued form of `isKernelBounded_measuredKernelOf_jet_one_sub_comp`): it is two-sided
bounded by `(1 + b d₁) + (g + b′ d₁)` from the normalizers of the direction to the value
normalizers on the first rows and `WE`, `WEs` on the gradient rows. -/
theorem isKernelBounded_measuredKernelOfCLM_jet_one_sub_comp [Nontrivial V] [DecidableEq I]
    [DecidableEq C] {ρ : ℝ} (hρ : 0 ≤ ρ) {pE : J → P} {pI : I → P} {pC : C → P} {μE : J → ℝ}
    {μ : I → ℝ} {μC : C → ℝ} {WE WEs : J → ℝ} {W Ws : I → ℝ} {WC WCs : C → ℝ}
    (hμ : ∀ x, μ x ≠ 0) (hμC : ∀ c, μC c ≠ 0) (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0)
    (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0) {G : (I → V) →L[ℝ] (J → V)}
    {Hm : (C → V) →L[ℝ] (I → V)} {Dm : (I → V) →L[ℝ] (C → V)} {b d₁ g b' : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC W Ws WC WCs (measuredKernelOfCLM μC Hm) b)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOfCLM μ Dm) d₁)
    (hG : IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOfCLM μ G) g)
    (hGH : IsKernelBounded ρ pE pC μE μC WE WEs WC WCs (measuredKernelOfCLM μC (G ∘L Hm)) b') :
    IsKernelBounded ρ (Sum.elim pI pE) pI (Sum.elim μ μE) μ (Sum.elim W WE) (Sum.elim Ws WEs)
      W Ws (measuredKernelOfCLM μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → V) →L[ℝ] V))
        fun z ↦ (ContinuousLinearMap.proj z : (J → V) →L[ℝ] V).comp G)).comp (1 - Hm ∘L Dm)))
      ((1 + b * d₁) + (g + b' * d₁)) := by
  rw [measuredKernelOfCLM_pi_sumElim_comp]
  exact IsKernelBounded.fromRows
    (isKernelBounded_measuredKernelOfCLM_one_sub_comp hρ hμ hμC hW hWs hWC hWCs hH hD)
    (isKernelBounded_measuredKernelOfCLM_comp_one_sub_comp hρ hμC hWC hWCs hG hGH hD)

/-- **A jet kernel composed with the jet of `Φ′`** (rs103 (6.5), `G₂ = G₀ P`): if `G₀` is
two-sided bounded by `c` from the jet normalizers (`W`, `Ws` on the values, `WE`, `WEs` on the
gradients, the jet measure `μ₀` equal to `μ` on the values and `μE` on the gradients) and the
kernels of `H`, `D′`, `G`, `G H` are bounded by `b`, `d₁`, `g`, `b′`, then the measured product of
`G₀` with the kernel of the jet of `Φ′ = 1 - H D′` is two-sided bounded by
`c ((1 + b d₁) + (g + b′ d₁))` from the normalizers of the direction, and acts on a direction `q`
as `G₀` on the jet `(Φ′ q, G Φ′ q)`. -/
theorem isKernelBounded_measuredMul_jet_one_sub_comp [Nontrivial V] [DecidableEq I]
    [DecidableEq J] [DecidableEq C] {F : Type*} [Fintype F] {ρ : ℝ} (hρ : 0 ≤ ρ) {pF : F → P}
    {pE : J → P} {pI : I → P} {pC : C → P} {μF : F → ℝ} {μE : J → ℝ} {μ : I → ℝ} {μC : C → ℝ}
    {WF WFs : F → ℝ} {WE WEs : J → ℝ} {W Ws : I → ℝ} {WC WCs : C → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hμC : ∀ c, μC c ≠ 0) (hW : ∀ x, W x ≠ 0) (hWs : ∀ x, Ws x ≠ 0) (hWE : ∀ z, WE z ≠ 0)
    (hWEs : ∀ z, WEs z ≠ 0) (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0)
    {μ₀ : I ⊕ J → ℝ} (hμ₀l : ∀ x, μ₀ (Sum.inl x) = μ x) (hμ₀r : ∀ z, μ₀ (Sum.inr z) = μE z)
    {G₀ : Matrix F (I ⊕ J) (V →L[ℝ] V)} {c : ℝ≥0}
    (hG₀ : IsKernelBounded ρ pF (Sum.elim pI pE) μF μ₀ WF WFs (Sum.elim W WE)
      (Sum.elim Ws WEs) G₀ c)
    {G : (I → V) →L[ℝ] (J → V)} {Hm : (C → V) →L[ℝ] (I → V)} {Dm : (I → V) →L[ℝ] (C → V)}
    {b d₁ g b' : ℝ≥0}
    (hH : IsKernelBounded ρ pI pC μ μC W Ws WC WCs (measuredKernelOfCLM μC Hm) b)
    (hD : IsKernelBounded ρ pC pI μC μ WC WCs W Ws (measuredKernelOfCLM μ Dm) d₁)
    (hG : IsKernelBounded ρ pE pI μE μ WE WEs W Ws (measuredKernelOfCLM μ G) g)
    (hGH : IsKernelBounded ρ pE pC μE μC WE WEs WC WCs (measuredKernelOfCLM μC (G ∘L Hm)) b') :
    IsKernelBounded ρ pF pI μF μ WF WFs W Ws (measuredMul μ₀ G₀
      (measuredKernelOfCLM μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → V) →L[ℝ] V))
        fun z ↦ (ContinuousLinearMap.proj z : (J → V) →L[ℝ] V).comp G)).comp (1 - Hm ∘L Dm))))
      (c * ((1 + b * d₁) + (g + b' * d₁))) ∧
    ∀ q : I → V, measuredApply μ (measuredMul μ₀ G₀
      (measuredKernelOfCLM μ ((ContinuousLinearMap.pi (Sum.elim
        (fun x ↦ (ContinuousLinearMap.proj x : (I → V) →L[ℝ] V))
        fun z ↦ (ContinuousLinearMap.proj z : (J → V) →L[ℝ] V).comp G)).comp (1 - Hm ∘L Dm))))
      q = measuredApply μ₀ G₀
        (Sum.elim ((1 - Hm ∘L Dm) q) (G ((1 - Hm ∘L Dm) q))) := by
  have e : μ₀ = Sum.elim μ μE := funext fun k ↦ by
    rcases k with x | z
    exacts [hμ₀l x, hμ₀r z]
  subst e
  refine ⟨hG₀.mul hρ (fun z ↦ ?_) (fun z ↦ ?_)
    (isKernelBounded_measuredKernelOfCLM_jet_one_sub_comp hρ hμ hμC hW hWs hWC hWCs hH hD hG
      hGH), fun q ↦ ?_⟩
  · rcases z with x | z
    exacts [hW x, hWE z]
  · rcases z with x | z
    exacts [hWs x, hWEs z]
  · rw [measuredApply_measuredMul, measuredApply_measuredKernelOfCLM hμ]
    congr 1
    funext z
    rcases z with x | z <;> rfl

end Bounds

end Matrix

/-! ### The composition on the tower -/

namespace LatticeGauge

namespace TruncatedResponseTower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (T : TruncatedResponseTower ι)

section Composition

open Multiscale NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]
  (W : LatticeLink (ι → ZMod T.n) ι → unitary (Matrix n n ℂ))

/-- **The raw Wilson Hessian composed with the jet of `Φ′`, as a bounded kernel** (research note
rs103 (6.5), `G₂ = N₀″(Φ) P`; auxiliary toward CMP 102b (189), NOT the source statement): in the
setting of `isKernelBounded_measuredKernelOfCLM_traceForce_cubicRemainder_jet` (tower with
`L ≥ 2`, `n ≥ 3`, `P = P_in(Ω₀)` with the collar, `‖W_p - 1‖ L^{2 j} ≤ α`, `‖Y‖_η ≤ r`), let
`Φ′ = 1 - H D′` with real-linear `H`, `D′` through coarse rows `C`, and `∇` the covariant gradient
at mesh `η` (`Gr`). If the operator-valued kernels of `H`, `D′`, `∇`, `∇ H` are two-sided bounded
by `b`, `d₁`, `g`, `b′` at the value normalizers `ℓ` (paired `ℓ³`), the gradient normalizers `ℓ²`
and given coarse normalizers, then the complex raw Wilson Hessian force applied to `Φ′ q` is the
measured action (measure `η^d`) of a kernel two-sided bounded, from `ℓ` (paired `ℓ³`) to the force
normalizers `ℓ³` (paired `ℓ`), by the jet-kernel constant of `FlatCubicJetKernel` times
`(1 + b d₁) + (g + b′ d₁)`. The bounds `b`, `d₁`, `b′` on the source `H`, `D′` are owed (rs103
§9 (2)–(3)); the constant is ours. -/
theorem exists_isKernelBounded_traceForce_cubicRemainder_one_sub_comp (hL : 2 ≤ T.L)
    (hn : 3 ≤ T.n) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (fun l ↦ η * T.srcScale l.site)
      (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
      (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r)
    {C : Type*} [Fintype C] [DecidableEq C] {pC : C → ι → ZMod T.n} {μC : C → ℝ}
    {WC WCs : C → ℝ} (hμC : ∀ c, μC c ≠ 0) (hWC : ∀ c, WC c ≠ 0) (hWCs : ∀ c, WCs c ≠ 0)
    {Hm : (C → Matrix n n ℂ) →L[ℝ] (LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ)}
    {Dm : (LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) →L[ℝ] (C → Matrix n n ℂ)}
    {Gr : (LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) →L[ℝ]
      (LatticeLink (ι → ZMod T.n) ι × ι → Matrix n n ℂ)}
    (hGr : ∀ u k, Gr u k = covariantGrad (fun μ ↦ Pi.single μ 1) η W u k.2 k.1)
    {b d₁ g b' : ℝ≥0}
    (hH : letI := T.pseudoMetricSpace
      Matrix.IsKernelBounded ρ (fun l : LatticeLink (ι → ZMod T.n) ι ↦ l.site) pC
        (fun _ ↦ η ^ Fintype.card ι) μC (fun l ↦ η * T.srcScale l.site)
        (fun l ↦ (η * T.srcScale l.site) ^ 3) WC WCs (Matrix.measuredKernelOfCLM μC Hm) b)
    (hD : letI := T.pseudoMetricSpace
      Matrix.IsKernelBounded ρ pC (fun l : LatticeLink (ι → ZMod T.n) ι ↦ l.site) μC
        (fun _ ↦ η ^ Fintype.card ι) WC WCs (fun l ↦ η * T.srcScale l.site)
        (fun l ↦ (η * T.srcScale l.site) ^ 3)
        (Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι) Dm) d₁)
    (hG : letI := T.pseudoMetricSpace
      Matrix.IsKernelBounded ρ (fun k : LatticeLink (ι → ZMod T.n) ι × ι ↦ k.1.site)
        (fun l : LatticeLink (ι → ZMod T.n) ι ↦ l.site) (fun _ ↦ η ^ Fintype.card ι)
        (fun _ ↦ η ^ Fintype.card ι) (fun k ↦ (η * T.srcScale k.1.site) ^ 2)
        (fun k ↦ (η * T.srcScale k.1.site) ^ 2) (fun l ↦ η * T.srcScale l.site)
        (fun l ↦ (η * T.srcScale l.site) ^ 3)
        (Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι) Gr) g)
    (hGH : letI := T.pseudoMetricSpace
      Matrix.IsKernelBounded ρ (fun k : LatticeLink (ι → ZMod T.n) ι × ι ↦ k.1.site) pC
        (fun _ ↦ η ^ Fintype.card ι) μC (fun k ↦ (η * T.srcScale k.1.site) ^ 2)
        (fun k ↦ (η * T.srcScale k.1.site) ^ 2) WC WCs
        (Matrix.measuredKernelOfCLM μC (Gr ∘L Hm)) b') :
    letI := T.pseudoMetricSpace
    ∃ G₂ : Matrix (LatticeLink (ι → ZMod T.n) ι) (LatticeLink (ι → ZMod T.n) ι)
        (Matrix n n ℂ →L[ℝ] Matrix n n ℂ),
      Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site)
        (fun l : LatticeLink (ι → ZMod T.n) ι ↦ l.site)
        (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
        (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
        (fun l ↦ η * T.srcScale l.site) (fun l ↦ (η * T.srcScale l.site) ^ 3) G₂
        ((((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * ((6 * Fintype.card ι + 4) *
        (16 * (22 + 32 * α)) * (T.L : ℝ) ^ 4 * r + 32 * α * r + 64 * r ^ 2 * Real.exp (4 * r)) *
          Real.exp (ρ * 2)).toNNReal *
          ((1 + b * d₁) + (g + b' * d₁))) ∧
      ∀ q : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ,
        Matrix.measuredApply (fun _ ↦ η ^ Fintype.card ι) G₂ q = (
      traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
        fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
          (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) +
          traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
            (((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))).map exp).prod -
              List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y)) ((1 - Hm ∘L Dm) q) := by
  rcases isEmpty_or_nonempty n with hn0 | hn0
  · refine ⟨0, ⟨Matrix.weightedRowNorm_le_iff.2 fun x ↦ ?_,
      Matrix.weightedColNorm_le_iff.2 fun z ↦ ?_⟩, fun q ↦ ?_⟩
    · simp [Matrix.forwardKernel]
    · simp [Matrix.pairedKernel]
    · funext l
      exact Matrix.ext fun i ↦ (IsEmpty.false i).elim
  · let _ : PseudoMetricSpace (ι → ZMod T.n) := T.pseudoMetricSpace
    have hℓ (l : LatticeLink (ι → ZMod T.n) ι) : 0 < η * T.srcScale l.site :=
      mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
    obtain ⟨hG₀, hact⟩ := T.isKernelBounded_measuredKernelOfCLM_traceForce_cubicRemainder_jet W hL
      hn hρ hη hα hW hP hcol hY
    obtain ⟨hB, hA⟩ := Matrix.isKernelBounded_measuredMul_jet_one_sub_comp
      (V := Matrix n n ℂ) (P := ι → ZMod T.n) (I := LatticeLink (ι → ZMod T.n) ι)
      (J := LatticeLink (ι → ZMod T.n) ι × ι) (C := C) (F := LatticeLink (ι → ZMod T.n) ι)
      (pF := fun b ↦ b.site) (pE := fun k ↦ k.1.site) (pI := fun l ↦ l.site) (pC := pC)
      (μF := fun _ ↦ η ^ Fintype.card ι) (μE := fun _ ↦ η ^ Fintype.card ι)
      (μ := fun _ ↦ η ^ Fintype.card ι) (μC := μC)
      (WF := fun b ↦ (η * T.srcScale b.site) ^ 3) (WFs := fun b ↦ η * T.srcScale b.site)
      (WE := fun k ↦ (η * T.srcScale k.1.site) ^ 2) (WEs := fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (W := fun l ↦ η * T.srcScale l.site) (Ws := fun l ↦ (η * T.srcScale l.site) ^ 3)
      (WC := WC) (WCs := WCs) (μ₀ := fun _ ↦ η ^ Fintype.card ι) (Hm := Hm) (Dm := Dm) (G := Gr)
      hρ (fun _ ↦ pow_ne_zero _ hη.ne') hμC (fun l ↦ (hℓ l).ne') (fun l ↦ (pow_pos (hℓ l) 3).ne')
      (fun k ↦ (pow_pos (hℓ k.1) 2).ne') (fun k ↦ (pow_pos (hℓ k.1) 2).ne') hWC hWCs
      (fun _ ↦ rfl) (fun _ ↦ rfl) hG₀ hH hD hG hGH
    refine ⟨_, hB, fun q ↦ (hA q).trans ?_⟩
    have hj : (Sum.elim ((1 - Hm ∘L Dm) q) (Gr ((1 - Hm ∘L Dm) q)) :
        LatticeLink (ι → ZMod T.n) ι ⊕ LatticeLink (ι → ZMod T.n) ι × ι → Matrix n n ℂ) =
        Sum.elim ((1 - Hm ∘L Dm) q) fun k ↦
          covariantGrad (fun μ ↦ Pi.single μ 1) η W ((1 - Hm ∘L Dm) q) k.2 k.1 := by
      funext k
      rcases k with l | k
      · rfl
      · exact hGr _ _
    rw [hj]
    exact hact _

end Composition

end TruncatedResponseTower

end LatticeGauge
