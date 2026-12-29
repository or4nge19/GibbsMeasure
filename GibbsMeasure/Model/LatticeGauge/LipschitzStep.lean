/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass
public import GibbsMeasure.Model.LatticeGauge.CouplingSlot

/-!
# The one-lattice Lipschitz step over a plaquette-weight slot: the statement

The same-cutoff Lipschitz step of the renormalisation group ([Y] Theorem 7.2 (e); register
Y-T7.2 = [T-L]) compares one complete step of Bałaban, on one lattice and with one frozen run of
couplings, applied to two inputs: the outputs differ by fixed multiples of the input difference,
measured in the weighted norms of the class of effective actions; a factor `θ(g_k)` for the
small-field terms, `θ(g_k)²` for the coupling slot, and a forgetting factor `q < 1` per step for
the large-field data, no multiple depending on the level. This file **states** it in the carrier's
objects; it proves nothing about Bałaban's step, whose construction and estimates are owed by
W94 (small-field step, HT-D) and W118 (large-field operations, HT-E/F).

* `EffectiveActionData.levelDist`: the weighted distance
  `sup e^{κ d_j(X)} ‖E^{(j)}(X, g, P) - E'^{(j)}(X, g, P)‖` of the terms of level `j` of two data,
  over the localisation domains `X`, the couplings `g ∈ [0, γ]` and the pairs `P ∈ 𝒰_j(X)`: the
  norm of the bound (1.18) (`isBoundedAt_iff_levelDist_bare_le`).
* `IsOneLatticeLipschitzStep`: a family of step maps, level `k` to level `k + 1`, on the inputs
  `(w, D, R)`: the coupling slot `w`, a complex plaquette weight entering the action through
  `weightedAction` (`CouplingSlot.lean`); the effective-action data `D`; and large-field data `R`,
  measured by a load `dR k` supplied with them. The slot is read through `‖w - w'‖` only.
* `IsOneLatticeLipschitzStep.typed`: **the typed step is an instance.** For a tensor slot,
  `w = x - ζ - c` with `c(p) = (h_p ⊙ δ)_{αβαβ} = (h_p)_{αα} + (h_p)_{ββ}` (`typedSlotWeight`), the
  composite step satisfies the same estimates with the slot load `2 B`, `B` a bound of the
  diagonal entries of `h - h'`. This is the proviso of [CA] Proposition 10.4:prop-typed-step
  (the step reads the coupling slot only through the entries listed there) as a theorem relative
  to the statement.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CStarAlgebra A] {n M L : ℕ}

/-! ### The weighted distance of the terms of one level -/

namespace EffectiveActionData

/-- **The weighted distance of the terms of level `j`** of two effective-action data, on the
domains `𝒰`, at decay `κ` and couplings in `[0, γ]`:
`sup e^{κ d_j(X)} ‖E^{(j)}(X, g, P) - E'^{(j)}(X, g, P)‖`. -/
def levelDist (D D' : EffectiveActionData ι A n M L)
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))
    (κ γ : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ (Xc : Finset (ι → ZMod (cubeCount n M L j))) (_ : IsLocalizationDomain _ Xc)
    (g : ℝ) (_ : g ∈ Set.Icc (0 : ℝ) γ) (P : ConfigPair (ι → ZMod n) ι A) (_ : P ∈ 𝒰 j Xc),
    ENNReal.ofReal (Real.exp (κ * linearSize _ Xc)) * ‖D.term j Xc g P - D'.term j Xc g P‖ₑ

variable {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A)}

omit [LinearOrder ι] in
theorem levelDist_comm (D D' : EffectiveActionData ι A n M L) (κ γ : ℝ) (j : ℕ) :
    levelDist D D' 𝒰 κ γ j = levelDist D' D 𝒰 κ γ j := by
  simp only [levelDist, enorm_sub_rev]

omit [LinearOrder ι] in
theorem levelDist_self (D : EffectiveActionData ι A n M L) (κ γ : ℝ) (j : ℕ) :
    levelDist D D 𝒰 κ γ j = 0 := by
  simp [levelDist]

omit [LinearOrder ι] in
/-- **The bound (1.18) is a bound of the weighted distance to the bare data**:
`|E^{(j)}(X, g, P)| ≤ E₀ e^{-κ d_j(X)}` on the domains iff the weighted distance of the terms of
level `j` to the bare data (no terms) is at most `E₀`. -/
theorem isBoundedAt_iff_levelDist_bare_le (D : EffectiveActionData ι A n M L) {κ E₀ γ γ' : ℝ}
    (hE₀ : 0 ≤ E₀) (j : ℕ) :
    D.IsBoundedAt 𝒰 κ E₀ γ j ↔
      levelDist D (bare ι A n M L γ') 𝒰 κ γ j ≤ ENNReal.ofReal E₀ := by
  have key (Xc : Finset (ι → ZMod (cubeCount n M L j))) (g : ℝ) (P : ConfigPair (ι → ZMod n) ι A) :
      ENNReal.ofReal (Real.exp (κ * linearSize _ Xc)) *
          ‖D.term j Xc g P - (bare ι A n M L γ').term j Xc g P‖ₑ ≤ ENNReal.ofReal E₀ ↔
        ‖D.term j Xc g P‖ ≤ E₀ * Real.exp (-κ * linearSize _ Xc) := by
    have he : 0 < Real.exp (κ * linearSize _ Xc) := Real.exp_pos _
    simp only [bare, sub_zero]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul he.le, ENNReal.ofReal_le_ofReal_iff hE₀,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ he, mul_comm]
  simp only [IsBoundedAt, levelDist, iSup_le_iff, key]

end EffectiveActionData

/-! ### The statement -/

/-- **The one-lattice Lipschitz step over a plaquette-weight slot** ([Y] Theorem 7.2 (e);
register Y-T7.2 = [T-L]). On the torus `(ℤ/n)^ι`, with the frozen run of couplings `g` and the
function `θ`, a family `step k` of maps from the inputs `(w, D, R)` of the step from level `k` (the
coupling slot `w`, the effective-action data `D`, the large-field data `R`) to its outputs is
Lipschitz with the constant `C`, uniform in the level: with
`δ = ‖w - w'‖ + d_k(D, D') + d^R_k(R, R')` the input difference (`d_k` the weighted distance of the
terms of level `k`, `d^R_k` the large-field load),
* the new terms (level `k + 1`) differ by at most `C θ(g_k) δ`;
* the output slots differ by at most `C θ(g_k)² δ`;
* the large-field loads satisfy `d^R_{k+1} ≤ q d^R_k + C δ'`, `δ' = ‖w - w'‖ + d_k(D, D')`, with
  the forgetting factor `q < 1`. -/
structure IsOneLatticeLipschitzStep [NeZero n] {R : Type*}
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))
    (κ γ : ℝ) (g : ℕ → ℝ) (θ : ℝ → ℝ) (C q : ℝ) (dR : ℕ → R → R → ℝ≥0∞)
    (step : ℕ → (LatticePlaquette (ι → ZMod n) ι → ℂ) × EffectiveActionData ι A n M L × R →
      (LatticePlaquette (ι → ZMod n) ι → ℂ) × EffectiveActionData ι A n M L × R) : Prop where
  /-- The forgetting factor of the large-field data. -/
  q_lt_one : q < 1
  /-- The new small-field terms. -/
  small : ∀ k x x', EffectiveActionData.levelDist (step k x).2.1 (step k x').2.1 𝒰 κ γ (k + 1) ≤
    ENNReal.ofReal (C * θ (g k)) *
      (‖x.1 - x'.1‖ₑ + EffectiveActionData.levelDist x.2.1 x'.2.1 𝒰 κ γ k + dR k x.2.2 x'.2.2)
  /-- The coupling slot, at second order. -/
  slot : ∀ k x x', ‖(step k x).1 - (step k x').1‖ₑ ≤
    ENNReal.ofReal (C * θ (g k) ^ 2) *
      (‖x.1 - x'.1‖ₑ + EffectiveActionData.levelDist x.2.1 x'.2.1 𝒰 κ γ k + dR k x.2.2 x'.2.2)
  /-- The large-field data, forgotten geometrically. -/
  large : ∀ k x x', dR (k + 1) (step k x).2.2 (step k x').2.2 ≤
    ENNReal.ofReal q * dR k x.2.2 x'.2.2 +
      ENNReal.ofReal C * (‖x.1 - x'.1‖ₑ + EffectiveActionData.levelDist x.2.1 x'.2.1 𝒰 κ γ k)

/-! ### The typed step is an instance -/

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor-slot weights of two families differ in sup norm by at most twice a bound of the
differences of their diagonal entries. -/
theorem enorm_typedSlotWeight_sub_le {X : Type*} [Fintype (LatticePlaquette X ι)]
    (h h' : LatticePlaquette X ι → Matrix ι ι ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p μ, ‖h p μ μ - h' p μ μ‖ ≤ B) :
    ‖(fun p ↦ typedSlotWeight (h p) p) - fun p ↦ typedSlotWeight (h' p) p‖ₑ ≤
      ENNReal.ofReal (2 * B) := by
  have hB2 : ∀ p : LatticePlaquette X ι, ‖typedSlotWeight (h p) p - typedSlotWeight (h' p) p‖ ≤
      2 * B := fun p ↦ by
    rw [typedSlotWeight_eq, typedSlotWeight_eq,
      show h p p.dir1 p.dir1 + h p p.dir2 p.dir2 - (h' p p.dir1 p.dir1 + h' p p.dir2 p.dir2) =
        (h p p.dir1 p.dir1 - h' p p.dir1 p.dir1) + (h p p.dir2 p.dir2 - h' p p.dir2 p.dir2) by
        ring]
    calc _ ≤ ‖h p p.dir1 p.dir1 - h' p p.dir1 p.dir1‖ + ‖h p p.dir2 p.dir2 - h' p p.dir2 p.dir2‖ :=
          norm_add_le _ _
      _ ≤ B + B := add_le_add (hB p _) (hB p _)
      _ = 2 * B := by ring
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun p ↦ hB2 p)

variable [NeZero n] {R : Type*}
  {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A)}
  {κ γ : ℝ} {g : ℕ → ℝ} {θ : ℝ → ℝ} {C q : ℝ} {dR : ℕ → R → R → ℝ≥0∞}
  {step : ℕ → (LatticePlaquette (ι → ZMod n) ι → ℂ) × EffectiveActionData ι A n M L × R →
    (LatticePlaquette (ι → ZMod n) ι → ℂ) × EffectiveActionData ι A n M L × R}

/-- **The typed step is an instance of the Lipschitz step** ([CA] Proposition
10.4:prop-typed-step, the proviso `(∗)`): for the dialled slot `x - ζ - c_h`,
`c_h(p) = (h_p)_{αα} + (h_p)_{ββ}` the weight of a tensor slot, the estimates of the step hold with
the slot difference replaced by `2 B`, `B` a bound of the differences of the diagonal entries of
the tensor weights. -/
theorem IsOneLatticeLipschitzStep.typed
    (hstep : IsOneLatticeLipschitzStep 𝒰 κ γ g θ C q dR step)
    (x : LatticePlaquette (ι → ZMod n) ι → ℂ) (ζ : ℂ)
    (h h' : LatticePlaquette (ι → ZMod n) ι → Matrix ι ι ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p μ, ‖h p μ μ - h' p μ μ‖ ≤ B) (D D' : EffectiveActionData ι A n M L) (r r' : R)
    (k : ℕ) :
    let w := x - (fun _ ↦ ζ) - fun p ↦ typedSlotWeight (h p) p
    let w' := x - (fun _ ↦ ζ) - fun p ↦ typedSlotWeight (h' p) p
    let δ := ENNReal.ofReal (2 * B) + EffectiveActionData.levelDist D D' 𝒰 κ γ k + dR k r r'
    EffectiveActionData.levelDist (step k (w, D, r)).2.1 (step k (w', D', r')).2.1 𝒰 κ γ (k + 1) ≤
        ENNReal.ofReal (C * θ (g k)) * δ ∧
      ‖(step k (w, D, r)).1 - (step k (w', D', r')).1‖ₑ ≤ ENNReal.ofReal (C * θ (g k) ^ 2) * δ ∧
      dR (k + 1) (step k (w, D, r)).2.2 (step k (w', D', r')).2.2 ≤
        ENNReal.ofReal q * dR k r r' +
          ENNReal.ofReal C *
            (ENNReal.ofReal (2 * B) + EffectiveActionData.levelDist D D' 𝒰 κ γ k) := by
  intro w w' δ
  have hw : ‖w - w'‖ₑ ≤ ENNReal.ofReal (2 * B) := by
    have e : w - w' = -((fun p ↦ typedSlotWeight (h p) p) - fun p ↦ typedSlotWeight (h' p) p) := by
      simp only [w, w']
      abel
    rw [e, enorm_neg]
    exact enorm_typedSlotWeight_sub_le h h' hB0 hB
  refine ⟨(hstep.small k (w, D, r) (w', D', r')).trans ?_,
    (hstep.slot k (w, D, r) (w', D', r')).trans ?_,
    (hstep.large k (w, D, r) (w', D', r')).trans ?_⟩
  · exact mul_le_mul_right (add_le_add_left (add_le_add_left hw _) _) _
  · exact mul_le_mul_right (add_le_add_left (add_le_add_left hw _) _) _
  · exact add_le_add_right (mul_le_mul_right (add_le_add_left hw _) _) _

end LatticeGauge
