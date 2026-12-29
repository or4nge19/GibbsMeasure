/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges

/-!
# The level family of the tuned flow

The fixed-point problem of `thm:rgfl-terminal-zero-pair` (QED3.tex 31a47c5, proof
l.13669–13698) lives "on the product of the real mass coordinates and the activity spaces `K_j`,
with `𝒞 = 0`" (l.13672–13673), `j ≤ t = k_*(R)`, with `E_0 = 0` (l.13524, l.13680). This file
gives the levels as data, in the depth form of `StoppingScale` (`R = h L^T`, cutoff level `K`,
depth `s = K - j`, cube side `M = L^m`, `v_K = -log(e √h)`):

* `chamberFlowSide L m T K j = L^{T+(K-j)-m-1}`: the side `K'_j = ℓ_j/(LM)` of the level-`j`
  cube torus in units of `L` blocks (`ℓ_j = R/a_j = L^{T+s}`, l.13395; `ℓ_j ∈ Cl` iff `K'_j` is
  odd and at least `13`, l.13399; the frozen step typing's `ℓ = L M K'`);
  `unitSide_eq_chamberFlowSide`, `chamberFlowSide_eq_mul_succ` (`K'_j = L K'_{j+1}` below the
  stop: the next side is admissible, l.13420);
* `chamberRealSingleActivitySpace.castSide`: the isometric identification of `K_k` at equal torus
  data `(n, N, K, e) = (n', N', K', e')` (the step's output torus `(L·L^j, M K'_j, K'_j,
  L^{1/2} e_j)` is the level-`(j+1)` torus `(L^{j+1}, L (M K'_{j+1}), L K'_{j+1}, e_{j+1})`);
* `chamberFlowSpace`: level `0` is the zero space (`E_0 = 0`, l.13524; the step at level zero
  has no incoming activity, l.12699, l.8688–8690), level `j ≥ 1` is `K_j`
  (`chamberRealSingleActivitySpace`, [RN1, §2.2], l.8665–8674) at the level data — mesh `L^j`,
  cube side `M`, `L K'_j` cubes per side, charge `e_j = exp(-v̂_{K-j})`
  (`e_j = e √a_j`, eq:rgfl-physical-scales l.13338–13341; `exp_neg_depthLogCharge_mul_sqrt_pow`),
  radius `R₀ = L M` (the frozen step typing's); with its normed, real Banach space instances.

The generator orders are data of every chamber object (no canonical order on the activity
legs); the level family takes ONE order for every leg type (`∀ a b`), so that the identification
of equal tori is an equality of spaces with the same order.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction Polymer

/-! ### The sides -/

/-- **The block side of level `j`** `K'_j = ℓ_j/(LM) = L^{T+(K-j)-m-1}` (QED3.tex 31a47c5
l.13395–13399: `ℓ_j = R/a_j = L^{T+s}` at depth `s = K - j` on the side `R = h L^T`, cube side
`M = L^m`; the frozen step typing's `ℓ = L M K'`). It is the exact quotient for `j ≤ k_*`
(`unitSide_eq_chamberFlowSide`). -/
def chamberFlowSide (L m T K j : ℕ) : ℕ := L ^ (T + (K - j) - m - 1)

instance instNeZeroChamberFlowSide (L m T K j : ℕ) [NeZero L] :
    NeZero (chamberFlowSide L m T K j) :=
  ⟨pow_ne_zero _ (NeZero.ne L)⟩

/-- **`ℓ_j ∈ Cl` with the level side** (QED3.tex 31a47c5 l.13398–13399, eq:rgfl-scale-ranges
l.13412): for `j ≤ k_*` (depth `K - j ≥ s_*`), `ℓ_j = L^{T+(K-j)} = L M K'_j` with `K'_j` odd and at
least `13`. -/
theorem unitSide_eq_chamberFlowSide {L m r T K : ℕ} {vK : ℝ} (hL : 13 ≤ L) (hLo : Odd L)
    (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {j : ℕ}
    (hj : stopDepth L m r T vK ≤ K - j) :
    L ^ (T + (K - j)) = L * L ^ m * chamberFlowSide L m T K j ∧
      Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j :=
  let h := unitSide_eq_of_stopDepth_le hL hLo hvK hscale h31 hT hj
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **`K'_j = L K'_{j+1}`** when level `j + 1 ≤ K` still has `T + (K - (j+1)) ≥ m + 2`: the side
of the next level is the side divided by `L` (`ℓ_{j+1} = ℓ_j/L`, QED3.tex 31a47c5 l.13420). -/
theorem chamberFlowSide_eq_mul_succ {L m T K j : ℕ} (hj : j + 1 ≤ K)
    (hm : m + 2 ≤ T + (K - (j + 1))) :
    chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) := by
  unfold chamberFlowSide
  rw [← pow_succ']
  congr 1
  omega

/-- **Below the stop the next side is admissible** (QED3.tex 31a47c5 l.13420, `ℓ_{j+1} ∈ Cl`):
for `j < k_*` (depth `K - (j+1) ≥ s_*`) the hypothesis `T + (K - (j+1)) ≥ m + 2` of
`chamberFlowSide_eq_mul_succ` holds. -/
theorem add_two_le_of_stopDepth_le {L m r T : ℕ} {vK : ℝ} (hL : 13 ≤ L) (hLo : Odd L)
    (hvK : 0 < vK) (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0) {s : ℕ}
    (hs : stopDepth L m r T vK ≤ s) : m + 2 ≤ T + s := by
  have := (unitSide_eq_of_stopDepth_le hL hLo hvK hscale h31 hT hs).2.2.2
  omega

/-! ### The identification of equal tori -/

section Transport

variable {M : ℕ} [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  {ε α κ R₀ : ℝ}

/-- **`K_k` at equal torus data** (no printed line: the identification of equal tori): for
`(n, N, K, e) = (n', N', K', e')` the two real one-connection activity spaces are the same space;
`castSide` is the identity transported along the equalities, an isometric `ℝ`-linear
equivalence. It moves the step's output torus `(L·L^j, M K'_j, K'_j, L^{1/2} e_j)` to the
level-`(j+1)` torus of `chamberFlowSpace`. The generator order is the one family of orders. -/
def chamberRealSingleActivitySpace.castSide {n N K n' N' K' : ℕ} [NeZero n] [NeZero N] [NeZero K]
    [NeZero n'] [NeZero N'] [NeZero K'] {e e' : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e') :
    chamberRealSingleActivitySpace n N M K e ε α κ R₀ ≃ₗᵢ[ℝ]
      chamberRealSingleActivitySpace n' N' M K' e' ε α κ R₀ := by
  subst hn hN hK he
  exact LinearIsometryEquiv.refl ℝ _

/-- At equal data written identically, `castSide` is the identity. -/
theorem chamberRealSingleActivitySpace.castSide_rfl {n N K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    {e : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀) :
    chamberRealSingleActivitySpace.castSide (M := M) (ε := ε) (α := α) (κ := κ) (R₀ := R₀)
      rfl rfl rfl rfl E = E :=
  rfl

/-- **`castSide` keeps the norm** (`‖castSide E‖_{K_{k'}} = ‖E‖_{K_k}`): the window conditions
of the flow are read through it unchanged. -/
theorem chamberRealSingleActivitySpace.norm_castSide {n N K n' N' K' : ℕ} [NeZero n]
    [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K'] {e e' : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e')
    (E : chamberRealSingleActivitySpace n N M K e ε α κ R₀) :
    ‖chamberRealSingleActivitySpace.castSide (α := α) (κ := κ) (R₀ := R₀) hn hN hK he E‖ =
      ‖E‖ :=
  LinearIsometryEquiv.norm_map _ E

end Transport

/-- **The charge of level `j`** (eq:rgfl-physical-scales l.13340, `e_j = e √a_j`): for
`v_K = -log(e √h)` and `e √h > 0`, `exp(-v̂_{K-j}) √L^{K-j} = e √h`. -/
theorem chamberFlowCharge_mul_sqrt_pow {L : ℕ} [NeZero L] (K j : ℕ) {e h : ℝ}
    (heh : 0 < e * Real.sqrt h) :
    Real.exp (-depthLogCharge L (-Real.log (e * Real.sqrt h)) (K - j)) * Real.sqrt L ^ (K - j) =
      e * Real.sqrt h := by
  rw [exp_neg_depthLogCharge_mul_sqrt_pow (NeZero.pos L), neg_neg, Real.exp_log heh]

/-- The generator weights of every level are positive (the charge `exp(-v̂)` is positive). -/
theorem chamberFlowSpace.fact_weight_pos (L m T K : ℕ) (vK ε : ℝ) (j : ℕ) :
    Fact (∀ g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ))
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
  fact_activityLegWeight_pos (Real.exp_pos _)

/-! ### The levels -/

section Levels

variable (L m T K : ℕ) [NeZero L] (vK ε α κ : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]

/-- **Label RV115-a.** READING. QED3.tex 31a47c5 l.13672–13673 with l.13524, l.13680: the activity
coordinate of level 0 is the zero space (E_0 = 0; the level-zero ball is {(m,0)}, l.8686–8688);
level j ≥ 1 is K_j (l.8665–8674) at mesh L^j, unit side L·M·K′_j, charge e_j = exp(−v̂_{K−j}),
radius L·M. The real normed structure is that of the real submodule; the instance supplies the norm
inequality only.

**The activity space of level `j` of the tuned flow** (QED3.tex 31a47c5 l.13672–13673, "the
activity spaces `K_j`, with `𝒞 = 0`"): at level `0` the zero space (`E_0 = 0`, l.13524, l.13680:
the step at level zero has no incoming activity, l.12699), at level `j ≥ 1` the real
one-connection space `K_j` (`chamberRealSingleActivitySpace`, [RN1, §2.2], l.8665–8674) at the
data of level `j` on the side `R = h L^T`: mesh `L^j`, cube side `M = L^m`, `L K'_j` cubes per side
(`K'_j = chamberFlowSide`), charge `e_j = exp(-v̂_{K-j})` (`e_j = e √a_j`, l.13340, with
`v_K = -log(e √h)`), radius `L M`; one generator order for every leg type. -/
def chamberFlowSpace : ℕ → Type
  | 0 => Unit
  | j + 1 => chamberRealSingleActivitySpace (L ^ (j + 1))
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) (L * chamberFlowSide L m T K (j + 1))
      (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α κ ((L : ℝ) * ((L ^ m : ℕ) : ℝ))

instance chamberFlowSpace.instNormedAddCommGroup (j : ℕ) :
    NormedAddCommGroup (chamberFlowSpace L m T K vK ε α κ j) := by
  cases j with
  | zero => exact inferInstanceAs (NormedAddCommGroup Unit)
  | succ j =>
    have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    dsimp only [chamberFlowSpace]
    infer_instance

/-- The real structure of a level: `‖r • E‖ ≤ |r| ‖E‖` from the complex norm of the activity
space (`r • E = (r : ℂ) • E`). -/
instance chamberFlowSpace.instNormedSpace (j : ℕ) :
    NormedSpace ℝ (chamberFlowSpace L m T K vK ε α κ j) := by
  cases j with
  | zero => exact inferInstanceAs (NormedSpace ℝ Unit)
  | succ j =>
    have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    dsimp only [chamberFlowSpace]
    refine { norm_smul_le := fun r E ↦ ?_ }
    rw [← Submodule.norm_coe, ← Submodule.norm_coe E, Submodule.coe_smul, ← Complex.coe_smul]
    exact (norm_smul_le _ _).trans_eq (by rw [Complex.norm_real])

/-- **The levels are real Banach spaces** (the completeness used by Banach's theorem in the proof
of `thm:rgfl-terminal-zero-pair`, QED3.tex 31a47c5 l.13680, l.13697): the zero space, and `K_j`
by `instCompleteSpaceChamberRealSingleActivitySpace`. -/
instance chamberFlowSpace.instCompleteSpace (j : ℕ) :
    CompleteSpace (chamberFlowSpace L m T K vK ε α κ j) := by
  cases j with
  | zero => exact FiniteDimensional.complete ℝ Unit
  | succ j =>
    have := chamberFlowSpace.fact_weight_pos L m T K vK ε j
    dsimp only [chamberFlowSpace]
    infer_instance

/-- **`E_0 = 0`** (QED3.tex 31a47c5 l.13524, l.13680): level zero has only the zero activity. -/
theorem chamberFlowSpace.eq_zero_of_level_zero (E : chamberFlowSpace L m T K vK ε α κ 0) :
    E = 0 :=
  Subsingleton.elim (α := Unit) E 0

end Levels

end AbelianGauge
