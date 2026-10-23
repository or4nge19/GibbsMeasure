/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoop

/-!
# Open Dirac chains and the mass derivative

For a Clifford family `γ` and a mass `M`, the **open chain**
`diracChainOpen γ M L v = ŝ(v) X₀ ŝ(v - κ₀) X₁ ⋯ X_{n-1}` is a chain without its last propagator;
when the leg momenta sum to zero (`legSum L = 0`) its trace is a closed loop.

* `diracChainOpen_append`, `diracChain_eq_diracChainOpen_mul`: concatenation and closing;
* **the mass derivative**: `∂_M ŝ_M = -ŝ_M ŝ_M`
  (`ContinuousLinearMap.IsCliffordFamily.hasDerivAt_diracSymbol_mass`) and
  `∂_M chain = -∑_{L' ∈ massInsertions L} chain(L')`, the sum over the insertions of the mass
  vertex `(0, 1)` before each vertex (`IsCliffordFamily.hasDerivAt_diracChainOpen_mass`);
* **closing an inserted loop**: the trace of the open chain with `(0, 1)` inserted at `j` is the
  trace of the closed chain of the rotated legs at a shifted momentum
  (`clmTrace_diracChainOpen_insert`);
* **mass scaling** `chain_M(L)(M w) = M^{-(n+1)} chain_1(L / M)(w)` (`diracChain_smul_mass`);
* **decay**: `‖ŝ_M(u)‖ ≤ (2 / min m 1) (1 + ‖u‖)⁻¹` for `M ≥ m > 0`
  (`IsCliffordFamily.norm_diracSymbol_le_of_le`), the decay of open chains
  (`norm_diracChainOpen_sub_le`), and their joint continuity (`continuous_diracChainOpen_map`).

These are the mass derivative of the quartic response `q₄ = -¼ tr (S_M V)⁴` in momentum space
([PR1] eq:probe-mass-derivative).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.1.

## Searches

Mathlib `d13f23b7` has no Dirac symbol; the carrier's `DiracWard`, `DiracChain`, `DiracLoop` have
the closed chains, without the open form, the mass derivative or the mass scaling.
-/

@[expose] public section

open MeasureTheory Filter

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### Open chains -/

/-- **The open Dirac chain** `ŝ(v) X₀ ŝ(v - κ₀) X₁ ⋯ ŝ(v - κ₀ - ⋯ - κ_{n-2}) X_{n-1}`: a chain
without its last propagator. Its trace is a closed loop when the momenta sum to zero. -/
noncomputable def diracChainOpen (γ : Fin d → F →L[ℂ] F) (M : ℝ) :
    List (V × (F →L[ℂ] F)) → V → F →L[ℂ] F
  | [], _ => 1
  | (κ, X) :: L, v => diracSymbol γ M v * X * diracChainOpen γ M L (v - κ)

/-- The total momentum of a list of legs. -/
def legSum (L : List (V × (F →L[ℂ] F))) : V := (L.map Prod.fst).sum

omit [CompleteSpace F] in
theorem diracChainOpen_append (M : ℝ) (L₁ L₂ : List (V × (F →L[ℂ] F))) (v : V) :
    diracChainOpen γ M (L₁ ++ L₂) v =
      diracChainOpen γ M L₁ v * diracChainOpen γ M L₂ (v - legSum L₁) := by
  induction L₁ generalizing v with
  | nil => simp [diracChainOpen, legSum]
  | cons p L₁ ih =>
    obtain ⟨κ, X⟩ := p
    simp only [List.cons_append, diracChainOpen, ih, legSum, List.map_cons, List.sum_cons,
      sub_add_eq_sub_sub, mul_assoc]

omit [CompleteSpace F] in
theorem diracChain_eq_diracChainOpen_mul (M : ℝ) (L : List (V × (F →L[ℂ] F))) (v : V) :
    diracChain γ M L v = diracChainOpen γ M L v * diracSymbol γ M (v - legSum L) := by
  induction L generalizing v with
  | nil => simp [diracChain, diracChainOpen, legSum]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    simp only [diracChain, diracChainOpen, ih, legSum, List.map_cons, List.sum_cons,
      sub_add_eq_sub_sub, mul_assoc]

/-! ### The mass derivative -/

/-- The insertions of the mass vertex `(0, 1)` before each vertex of a list of legs. -/
def massInsertions (L : List (V × (F →L[ℂ] F))) : List (List (V × (F →L[ℂ] F))) :=
  (List.range L.length).map fun j ↦ L.take j ++ (0, 1) :: L.drop j

omit [CompleteSpace F] in
theorem massInsertions_cons (p : V × (F →L[ℂ] F)) (L : List (V × (F →L[ℂ] F))) :
    massInsertions (p :: L) = ((0, 1) :: p :: L) :: (massInsertions L).map (p :: ·) := by
  simp only [massInsertions, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.take_zero, List.drop_zero, List.nil_append, List.map_map, Function.comp_def,
    List.take_succ_cons, List.drop_succ_cons, List.cons_append]

theorem IsCliffordFamily.hasDerivAt_diracSymbol_mass (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (u : V) :
    HasDerivAt (fun M : ℝ ↦ diracSymbol γ M u)
      (-(diracSymbol γ M u * diracSymbol γ M u)) M := by
  have hD : HasDerivAt (fun M : ℝ ↦ diracOp γ M u) 1 M := by
    have h1 : HasDerivAt (fun M : ℝ ↦ (M : ℂ) • (1 : F →L[ℂ] F)) ((1 : ℝ) • 1) M := by
      have := (hasDerivAt_id M).smul_const (1 : F →L[ℂ] F)
      simpa [Complex.coe_smul] using this
    rw [one_smul] at h1
    simpa [diracOp] using h1.add_const ((2 * Real.pi * Complex.I : ℂ) • cliffordDot γ u)
  have h := hD.ringInverse (hγ.isUnit_diracOp hM u)
  simp only [hγ.ringInverse_diracOp hM, mul_one] at h
  have e : (fun y ↦ Ring.inverse (diracOp γ y u)) =ᶠ[nhds M] fun y ↦ diracSymbol γ y u := by
    filter_upwards [isOpen_ne.mem_nhds hM] with y hy
    exact hγ.ringInverse_diracOp hy u
  exact h.congr_of_eventuallyEq e.symm

/-- **The mass derivative of an open chain**: `∂_M chain = -∑ (chains with (0, 1) inserted)`. -/
theorem IsCliffordFamily.hasDerivAt_diracChainOpen_mass (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (L : List (V × (F →L[ℂ] F))) (v : V) :
    HasDerivAt (fun M : ℝ ↦ diracChainOpen γ M L v)
      (-((massInsertions L).map fun L' ↦ diracChainOpen γ M L' v).sum) M := by
  induction L generalizing v with
  | nil => simpa [diracChainOpen, massInsertions] using hasDerivAt_const M (1 : F →L[ℂ] F)
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have h := ((hγ.hasDerivAt_diracSymbol_mass hM v).mul_const X).mul (ih (v - κ))
    simp only [diracChainOpen] at h ⊢
    convert h using 1
    rw [massInsertions_cons]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons, diracChainOpen,
      sub_zero, mul_one, List.sum_map_mul_left]
    noncomm_ring

/-! ### Closing the inserted loops -/

omit [CompleteSpace F] in
theorem legSum_append (L₁ L₂ : List (V × (F →L[ℂ] F))) :
    legSum (L₁ ++ L₂) = legSum L₁ + legSum L₂ := by
  simp [legSum]

omit [CompleteSpace F] in
theorem clmTrace_diracChainOpen_insert [FiniteDimensional ℂ F] (M : ℝ)
    (L : List (V × (F →L[ℂ] F))) (hL : legSum L = 0) {j : ℕ} (hj : j ≤ L.length) (v : V) :
    clmTrace F (diracChainOpen γ M (L.take j ++ (0, 1) :: L.drop j) v) =
      clmTrace F (diracChain γ M (L.rotate j) (v - legSum (L.take j))) := by
  have hsplit : legSum (L.take j) + legSum (L.drop j) = 0 := by
    rw [← legSum_append, List.take_append_drop, hL]
  set w := v - legSum (L.take j)
  have hw : w - legSum (L.drop j) = v := by
    simp only [w]; rw [sub_sub, hsplit, sub_zero]
  have hw' : w - legSum (L.drop j ++ L.take j) = w := by
    rw [legSum_append, add_comm, hsplit, sub_zero]
  rw [diracChainOpen_append, diracChainOpen, sub_zero, mul_one,
    List.rotate_eq_drop_append_take hj, diracChain_eq_diracChainOpen_mul, hw',
    diracChainOpen_append, hw, clmTrace_mul_comm, mul_assoc, clmTrace_mul_comm]

/-! ### Mass scaling -/

omit [CompleteSpace F] in
/-- **Scaling of chains**: `chain_M(L)(M w) = M^{-(n+1)} chain_1(L / M)(w)`. -/
theorem diracChain_smul_mass {M : ℝ} (hM : 0 < M) (L : List (V × (F →L[ℂ] F))) (w : V) :
    diracChain γ M L (M • w) =
      (((M⁻¹) ^ (L.length + 1) : ℝ) : ℂ) • diracChain γ 1 (legScale M⁻¹ L) w := by
  induction L generalizing w with
  | nil => simp [diracChain, legScale, diracSymbol_smul hM]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have e : M • w - κ = M • (w - M⁻¹ • κ) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
    simp only [legScale, List.map_cons, diracChain_cons] at ih ⊢
    rw [e, ih, diracSymbol_smul hM, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
      List.length_cons, pow_succ]
    congr 1
    push_cast
    ring

/-! ### Bounds at positive mass -/

theorem IsCliffordFamily.norm_diracSymbol_le_of_le (hγ : IsCliffordFamily γ) {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (u : V) :
    ‖diracSymbol γ M u‖ ≤ 2 / min m 1 * (1 + ‖u‖)⁻¹ := by
  have hM : M ≠ 0 := (hm.trans_le hmM).ne'
  have h := hγ.norm_diracSymbol_sq_le hM u
  set c := min m 1
  have hc0 : 0 < c := lt_min hm one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcm : c ≤ M := (min_le_left _ _).trans hmM
  have hu := norm_nonneg u
  have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hle : (M ^ 2 + 4 * Real.pi ^ 2 * ‖u‖ ^ 2)⁻¹ ≤ (2 / c * (1 + ‖u‖)⁻¹) ^ 2 := by
    rw [mul_pow, div_pow, inv_pow, ← div_eq_mul_inv, div_div,
      inv_le_comm₀ (by positivity) (by positivity), inv_div]
    rw [div_le_iff₀ (by norm_num)]
    have h1 : c ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hc0.le hcm 2
    have h2 : c ^ 2 * ‖u‖ ^ 2 ≤ 4 * Real.pi ^ 2 * ‖u‖ ^ 2 := by
      have : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
      nlinarith [sq_nonneg ‖u‖]
    nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg c]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans hle)

omit [CompleteSpace F] in
/-- **The decay of an open chain** from a bound `‖ŝ(u)‖ ≤ c (1 + ‖u‖)⁻¹`. -/
theorem norm_diracChainOpen_sub_le {M c : ℝ} (hs : ∀ u : V, ‖diracSymbol γ M u‖ ≤ c * (1 + ‖u‖)⁻¹)
    (L : List (V × (F →L[ℂ] F))) (v a : V) :
    ‖diracChainOpen γ M L (v - a)‖ ≤ (L.map fun p ↦ ‖p.2‖).prod *
      (c * (1 + ‖a‖ + (L.map fun p ↦ ‖p.1‖).sum) * (1 + ‖v‖)⁻¹) ^ L.length := by
  induction L generalizing a with
  | nil =>
    simp only [diracChainOpen, List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul]
    exact norm_id_le
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    have hc : 0 ≤ c := by
      have := (norm_nonneg _).trans (hs 0)
      simpa using this
    have hR : 0 ≤ (L.map fun p ↦ ‖p.1‖).sum := List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    have hP : 0 ≤ (L.map fun p ↦ ‖p.2‖).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; positivity
    rw [diracChainOpen, sub_sub]
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    set R := (L.map fun p ↦ ‖p.1‖).sum
    set W := c * (1 + ‖a‖ + (‖κ‖ + R)) * (1 + ‖v‖)⁻¹
    have hW : 0 ≤ W := by positivity
    have hs' : ‖diracSymbol γ M (v - a)‖ ≤ W :=
      calc ‖diracSymbol γ M (v - a)‖ ≤ c * (1 + ‖v - a‖)⁻¹ := hs _
        _ ≤ c * ((1 + ‖a‖) * (1 + ‖v‖)⁻¹) := by
            gcongr; exact one_add_norm_sub_inv_le v a
        _ ≤ W := by
            simp only [W]
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (by positivity)
            linarith [norm_nonneg κ, hR, norm_nonneg a]
    have hb : c * (1 + ‖a + κ‖ + R) * (1 + ‖v‖)⁻¹ ≤ W := by
      simp only [W]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (by positivity)
      linarith [norm_add_le a κ]
    have hb0 : 0 ≤ c * (1 + ‖a + κ‖ + R) * (1 + ‖v‖)⁻¹ := by positivity
    have hih : ‖diracChainOpen γ M L (v - (a + κ))‖ ≤ (L.map fun p ↦ ‖p.2‖).prod * W ^ L.length :=
      (ih (a + κ)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb _) hP)
    calc ‖diracSymbol γ M (v - a) * X * diracChainOpen γ M L (v - (a + κ))‖
        ≤ ‖diracSymbol γ M (v - a)‖ * ‖X‖ * ‖diracChainOpen γ M L (v - (a + κ))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ W * ‖X‖ * ((L.map fun p ↦ ‖p.2‖).prod * W ^ L.length) := by gcongr
      _ = _ := by ring

theorem continuous_diracChainOpen_map {S : Type*} [TopologicalSpace S] {M : ℝ} (hM : M ≠ 0)
    (legs : List (S → V × (F →L[ℂ] F))) (hlegs : ∀ f ∈ legs, Continuous f) :
    Continuous fun p : S × V ↦ diracChainOpen γ M (legs.map fun f ↦ f p.1) p.2 := by
  induction legs with
  | nil => simpa [diracChainOpen] using continuous_const
  | cons f legs ih =>
    have hf := hlegs f (by simp)
    have ih' := ih fun g hg ↦ hlegs g (by simp [hg])
    simp only [List.map_cons]
    have e : (fun p : S × V ↦ diracChainOpen γ M (f p.1 :: legs.map fun g ↦ g p.1) p.2) =
        fun p ↦ diracSymbol γ M p.2 * (f p.1).2 *
          diracChainOpen γ M (legs.map fun g ↦ g p.1) (p.2 - (f p.1).1) := by
      funext p
      obtain ⟨κ, X⟩ := f p.1
      rfl
    rw [e]
    refine (((continuous_diracSymbol γ hM).comp continuous_snd).mul
      (continuous_snd.comp (hf.comp continuous_fst))).mul ?_
    exact ih'.comp (continuous_fst.prodMk
      (continuous_snd.sub (continuous_fst.comp (hf.comp continuous_fst))))

end ContinuousLinearMap
