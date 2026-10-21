/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusMirror
public import GibbsMeasure.Mathlib.Analysis.Complex.Counterterm
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Orthonormal
public import GibbsMeasure.Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The trace inequality between Wilson tori

For a source `W` with (M1) and (M2) (`LatticeGauge.integral_prod_rectTorus_eq_tsum_inner_pow`)
in the direction `μ`, cells of side `L = ε (r + 1)` and `2 (r + 1) ∣ 𝔫 μ`, the partition function
`Z_𝔫(W)` (`LatticeGauge.torusPartition`) of the sourced Wilson torus is `Tr (Y K⁰ Y† K⁰)^N`,
`N = 𝔫 μ / 2 (r + 1)`, with the source-free face operator `K⁰ = T T†`, `T` Hilbert–Schmidt
(`exists_eq_comp_adjoint_of_face`). The slab operator `Y` and `K⁰` depend only on the
cross-section and on the first `2 (r + 1)` layers (`torusSlabOp_congr`, `torusTransferOp_congr`),
so the torus `𝔫^{(μ,k)}`, `𝔫` with `𝔫 μ` replaced by `k 𝔫 μ`, has `Z = Tr (Y K⁰ Y† K⁰)^{kN}` with
the same operators. Hence ([Y] Lemma 6.4):

* `torusPartition_eq_re` ((3)): `Z_𝔫(W)` is a nonnegative real;
* `re_torusPartition_le_pow` ((4)): `Z_{𝔫^{(μ,k)}}(W) ≤ Z_𝔫(W)^k`;
* `re_torusPartition_le_pow_of_eq_smul` ((5)): for (M1)–(M2) in every direction and
  `2 (r + 1) ∣ 𝔫 ν` for all `ν`, `0 ≤ Z_{k𝔫}(W) ≤ Z_𝔫(W)^{k^{d+1}}`, one direction at a time
  through rectangular tori (`pow_le_pow_pow_of_forall_update_mul`).

The trace is taken in a countable Hilbert basis of `L²(G^E)`, which exists when the σ-algebra of
`G` is countably generated (`MeasurableSpace.CountablyGenerated.pi`, `Orthonormal.countable`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, Definition 6.3, Lemma 6.4 (3)–(5).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ) {d : ℕ}

/-! ### Two tori with the same cross-section -/

section Compare

variable (𝔫 𝔫' : Fin (d + 1) → ℕ) (μ : Fin (d + 1)) {n n₁ : ℕ} (m : Fin d → ℕ)
  (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j)
  (h₀' : 𝔫' μ = n₁ + 2) (hm' : ∀ j, 𝔫' (μ.succAbove j) = m j) (ε : ℝ)

/-- The barycentres of the spatial plaquettes of a layer do not depend on the time extent. -/
theorem rectBarycentre_spatial_congr {t : Fin (n + 2)} {t' : Fin (n₁ + 2)} (ht : t.val = t'.val)
    (q : LatticePlaquette (∀ j : Fin d, ZMod (m j)) (Fin d)) :
    rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (spatialPlaquette t q)) =
      rectBarycentre ε ((timeSplit 𝔫' μ m h₀' hm').plaquetteEquiv.symm
        (spatialPlaquette t' q)) := by
  funext ν
  rw [rectBarycentre_plaquetteEquiv_symm, rectBarycentre_plaquetteEquiv_symm]
  rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
  · simp only [spatialPlaquette, val_timeSplitSites_symm_self, ht]
    rfl
  · simp only [spatialPlaquette, val_timeSplitSites_symm_succAbove]
    rfl

/-- The barycentres of the time-like plaquettes between two layers do not depend on the time
extent. -/
theorem rectBarycentre_time_congr {t : Fin (n + 2)} {t' : Fin (n₁ + 2)} (ht : t.val = t'.val)
    (b : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d)) :
    rectBarycentre ε ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm (timePlaquette t b)) =
      rectBarycentre ε ((timeSplit 𝔫' μ m h₀' hm').plaquetteEquiv.symm
        (timePlaquette t' b)) := by
  funext ν
  rw [rectBarycentre_plaquetteEquiv_symm, rectBarycentre_plaquetteEquiv_symm]
  rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
  · simp only [timePlaquette, val_timeSplitSites_symm_self, ht]
    rfl
  · simp only [timePlaquette, val_timeSplitSites_symm_succAbove]
    rfl

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  [∀ ν, NeZero (𝔫 ν)] [∀ ν, NeZero (𝔫' ν)] [∀ j, NeZero (m j)]
  (W : (Fin (d + 1) → ℝ) → ℂ) (ν : Measure G) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- The layer operators of two tori with the same cross-section agree on the layers with the same
time. -/
theorem torusLayerOp_congr {t : Fin (n + 2)} {t' : Fin (n₁ + 2)} (ht : t.val = t'.val) :
    torusLayerOp ρ β hρ 𝔫 μ m h₀ hm ε W ν t = torusLayerOp ρ β hρ 𝔫' μ m h₀' hm' ε W ν t' :=
  layerWeightOp_congr _ _ _ _ _ _ fun q ↦ by
    unfold torusLayerWeight torusWeight
    rw [rectBarycentre_spatial_congr 𝔫 𝔫' μ m h₀ hm h₀' hm' ε ht q]

/-- The transfer operators of two tori with the same cross-section agree between the layers with
the same time. -/
theorem torusTransferOp_congr {t : Fin (n + 2)} {t' : Fin (n₁ + 2)} (ht : t.val = t'.val) :
    torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν t =
      torusTransferOp ρ β hρ 𝔫' μ m h₀' hm' ε W ν t' :=
  layerTransferOp_congr _ _ _ _ _ _ fun b ↦ by
    unfold torusLayerWeight torusWeight
    rw [rectBarycentre_time_congr 𝔫 𝔫' μ m h₀ hm h₀' hm' ε ht b]

open Fin.NatCast in
/-- The slab operators of two tori with the same cross-section agree. -/
theorem torusSlabOp_congr {r : ℕ} (hr : r < n + 2) (hr' : r < n₁ + 2) :
    torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r = torusSlabOp ρ β hρ 𝔫' μ m h₀' hm' ε W ν r := by
  have hv : ∀ s ≤ r, ((s : ℕ) : Fin (n + 2)).val = ((s : ℕ) : Fin (n₁ + 2)).val := fun s hs ↦ by
    rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (show s < n + 2 by omega),
      Nat.mod_eq_of_lt (show s < n₁ + 2 by omega)]
  have hf : (fun s : Fin r ↦ torusLayerOp ρ β hρ 𝔫 μ m h₀ hm ε W ν ((s : ℕ) : Fin (n + 2)) *
      torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν ((s : ℕ) : Fin (n + 2))) =
      fun s : Fin r ↦ torusLayerOp ρ β hρ 𝔫' μ m h₀' hm' ε W ν ((s : ℕ) : Fin (n₁ + 2)) *
        torusTransferOp ρ β hρ 𝔫' μ m h₀' hm' ε W ν ((s : ℕ) : Fin (n₁ + 2)) := funext fun s ↦ by
    rw [torusLayerOp_congr ρ β 𝔫 𝔫' μ m h₀ hm h₀' hm' ε hρ W ν (hv s s.2.le),
      torusTransferOp_congr ρ β 𝔫 𝔫' μ m h₀ hm h₀' hm' ε hρ W ν (hv s s.2.le)]
  rw [torusSlabOp, torusSlabOp, hf,
    torusLayerOp_congr ρ β 𝔫 𝔫' μ m h₀ hm h₀' hm' ε hρ W ν (hv r le_rfl)]

end Compare

/-! ### The face operator of a mirror-periodic torus -/

section Face

variable (𝔫 : Fin (d + 1) → ℕ) (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ)
  (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j) (ε : ℝ) (W : (Fin (d + 1) → ℝ) → ℂ)

/-- **(M2) makes the plaquettes across a face source-free**: between the layers `t` and `t + 1`
with `ε (t + 1) ∈ Lℤ`, `L = ε (r + 1)`, the time-like plaquettes carry the source-free weight. -/
theorem torusLayerWeight_timePlaquette_eq_zero {r : ℕ}
    (hM2 : ∀ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), (p.dir1 = μ ∨ p.dir2 = μ) →
      (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) → W (rectBarycentre ε p) = 0)
    {t : Fin (n + 2)} {a : ℤ} (ht : (t.val : ℝ) + 1 = a * (r + 1))
    (b : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d)) :
    torusLayerWeight ρ β 𝔫 μ m h₀ hm ε W (timePlaquette t b) = sourceWeight ρ β 0 := by
  funext g
  simp only [torusLayerWeight, torusWeight]
  rw [hM2 _ (dir_timePlaquette 𝔫 μ m h₀ hm _ b) ⟨a, ?_⟩]
  rw [rectBarycentre_time, Function.update_self, ht]
  ring

end Face

/-! ### The partition function and the trace inequality -/

section Trace

variable [MeasurableSpace G] (ε : ℝ) (W : (Fin (d + 1) → ℝ) → ℂ) (ν : Measure G)

/-- **The partition function** `Z_𝔫(W)` of the sourced Wilson torus `∏_ν ℤ/𝔫_ν`: the integral of
`∏_p e^{(W(x(p)) - β)(n - Re tr ρ(U_p))}` against the Haar product measure. -/
def torusPartition (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] : ℂ :=
  ∫ U, ∏ p, torusWeight ρ β 𝔫 ε W p (plaquetteHolonomy (rectUnit 𝔫) U p) ∂(Measure.pi fun _ ↦ ν)

variable [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [ν.IsMulLeftInvariant] [ν.IsInvInvariant] in
/-- The cross-section space `L²(G^E)` has a countable Hilbert basis. -/
theorem exists_countable_hilbertBasis_cross (m : Fin d → ℕ) [∀ j, NeZero (m j)] :
    ∃ (w : Set (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν)))
      (_ : HilbertBasis w ℂ
        (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))),
      Countable w := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ
    (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))
  exact ⟨w, b, b.orthonormal.countable⟩

omit [MeasurableSpace.CountablyGenerated G] in
open Fin.NatCast in
/-- **The mirrored trace with a Gram face operator**: on a split torus with `n + 2 = N · 2 (r + 1)`,
for a source with (M1)–(M2), `Z = Tr (Y K⁰ Y† K⁰)^N` with `K⁰ = T T†`, `T` Hilbert–Schmidt. -/
theorem exists_torusPartition_eq_tsum_inner_pow (hβ : 0 ≤ β) (𝔫 : Fin (d + 1) → ℕ)
    [∀ ν, NeZero (𝔫 ν)] (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ) [∀ j, NeZero (m j)]
    (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j) {r N : ℕ}
    (hn : n + 2 = N * (2 * (r + 1)))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), (p.dir1 = μ ∨ p.dir2 = μ) →
      (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) → W (rectBarycentre ε p) = 0)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ
      (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))) :
    ∃ T : Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦
        stdGaussianPi ((n' × n') ⊕ (n' × n'))) →L[ℂ]
        Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν),
      (∀ {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (Measure.pi fun _ :
        LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))),
        ∑' i, ‖T (c i)‖ₑ ^ 2 ≠ ∞) ∧
      torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2)) = T ∘L
        ContinuousLinearMap.adjoint T ∧
      torusPartition ρ β ε W ν 𝔫 =
        ∑' j, ⟪b j, ((torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r *
          torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2)) *
          ContinuousLinearMap.adjoint (torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r) *
          torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2))) ^ N) (b j)⟫_ℂ := by
  have hr : r < n + 2 := by
    have : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; omega)
    nlinarith
  have hface : ∀ b g, torusLayerWeight ρ β 𝔫 μ m h₀ hm ε W (timePlaquette (r : Fin (n + 2)) b) g =
      ((Real.exp (-β * Fintype.card n') * bondWeight ρ β g : ℝ) : ℂ) := fun b g ↦ by
    rw [torusLayerWeight_timePlaquette_eq_zero ρ β 𝔫 μ m h₀ hm ε W hM2 (a := 1) ?_ b,
      sourceWeight_zero]
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hr]
    push_cast
    ring
  obtain ⟨T, hT, hK⟩ := exists_eq_comp_adjoint_of_face ρ β (crossUnit m) ν hρ hβ
    (Real.exp_pos _).le hface (hasL2Kernel_layerTransferOp _ _ _ _ (r : Fin (n + 2)))
  exact ⟨T, hT, hK, integral_prod_rectTorus_eq_tsum_inner_pow ρ β hρ 𝔫 μ m h₀ hm ε W ν hn hM1
    hM2 b⟩

/-- The split data of a torus whose size in the direction `μ` is a positive multiple of
`2 (r + 1)`. -/
theorem exists_split {𝔫 : Fin (d + 1) → ℕ} [∀ ν, NeZero (𝔫 ν)] {μ : Fin (d + 1)} {r : ℕ}
    (h𝔫 : 2 * (r + 1) ∣ 𝔫 μ) :
    ∃ n N : ℕ, N ≠ 0 ∧ 𝔫 μ = n + 2 ∧ n + 2 = N * (2 * (r + 1)) := by
  obtain ⟨N, hN⟩ := h𝔫
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne (𝔫 μ) (by rw [hN, mul_zero])
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (𝔫 μ))) ⟨N, hN⟩
  exact ⟨𝔫 μ - 2, N, hN0, by omega, by rw [Nat.sub_add_cancel (by omega), hN, mul_comm]⟩

include hρ in
/-- **[Y] Lemma 6.4 (3)**: for a source with (M1)–(M2) in the direction `μ`, cells of side
`ε (r + 1)` and `2 (r + 1) ∣ 𝔫 μ`, the partition function of the sourced Wilson torus is a
nonnegative real. -/
theorem torusPartition_eq_re (hβ : 0 ≤ β) (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    (μ : Fin (d + 1)) {r : ℕ} (h𝔫 : 2 * (r + 1) ∣ 𝔫 μ)
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)), (p.dir1 = μ ∨ p.dir2 = μ) →
      (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) → W (rectBarycentre ε p) = 0) :
    torusPartition ρ β ε W ν 𝔫 = ((torusPartition ρ β ε W ν 𝔫).re : ℂ) ∧
      0 ≤ (torusPartition ρ β ε W ν 𝔫).re := by
  obtain ⟨n, N, hN0, h₀, hn⟩ := exists_split h𝔫
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℕ, ∀ j, 𝔫 (μ.succAbove j) = m j := ⟨_, fun _ ↦ rfl⟩
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by rw [← hm]; exact NeZero.ne _⟩
  obtain ⟨w, b, _⟩ := exists_countable_hilbertBasis_cross ν m
  obtain ⟨T, hT, hK, hZ⟩ := exists_torusPartition_eq_tsum_inner_pow ρ β ε W ν hρ hβ 𝔫 μ m h₀ hm
    hn hM1 hM2 b
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.pi fun _ :
    LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))
  have h := ContinuousLinearMap.re_tsum_inner_pow_mul_le b c (hT c) hK
    (torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r) hN0
  rw [hZ]
  exact ⟨h.1, h.2.1⟩

include hρ in
open Fin.NatCast in
/-- **[Y] Lemma 6.4 (4)**: for a source with (M1)–(M2) in the direction `μ`, cells of side
`ε (r + 1)` and `2 (r + 1) ∣ 𝔫 μ`, the torus `𝔫'` with `𝔫' μ = k 𝔫 μ` and the same cross-section
has `Z_{𝔫'}(W) ≤ Z_𝔫(W)^k`. (M2) is asked on the plaquettes of every torus. -/
theorem re_torusPartition_le_pow (hβ : 0 ≤ β) (𝔫 𝔫' : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    [∀ ν, NeZero (𝔫' ν)] (μ : Fin (d + 1)) {r k : ℕ} (hk : k ≠ 0) (h𝔫 : 2 * (r + 1) ∣ 𝔫 μ)
    (hμ : 𝔫' μ = k * 𝔫 μ) (hcross : ∀ j, 𝔫' (μ.succAbove j) = 𝔫 (μ.succAbove j))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        W (rectBarycentre ε p) = 0) :
    (torusPartition ρ β ε W ν 𝔫').re ≤ (torusPartition ρ β ε W ν 𝔫).re ^ k := by
  obtain ⟨n, N, hN0, h₀, hn⟩ := exists_split h𝔫
  obtain ⟨n₁, N₁, -, h₀', hn'⟩ := exists_split (𝔫 := 𝔫') (μ := μ) (r := r)
    (by rw [hμ]; exact Dvd.dvd.mul_left h𝔫 k)
  have hN₁ : N₁ = N * k := by
    have h : N₁ * (2 * (r + 1)) = N * k * (2 * (r + 1)) := by
      rw [← hn', ← h₀', hμ, h₀, hn]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  subst hN₁
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℕ, ∀ j, 𝔫 (μ.succAbove j) = m j := ⟨_, fun _ ↦ rfl⟩
  have hm' : ∀ j, 𝔫' (μ.succAbove j) = m j := fun j ↦ (hcross j).trans (hm j)
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by rw [← hm]; exact NeZero.ne _⟩
  obtain ⟨w, b, _⟩ := exists_countable_hilbertBasis_cross ν m
  obtain ⟨T, hT, hK, hZ⟩ := exists_torusPartition_eq_tsum_inner_pow ρ β ε W ν hρ hβ 𝔫 μ m h₀ hm
    hn hM1 (hM2 𝔫) b
  have hZ' := integral_prod_rectTorus_eq_tsum_inner_pow ρ β hρ 𝔫' μ m h₀' hm' ε W ν hn' hM1
    (hM2 𝔫') b
  have hr : r < n + 2 := by
    have : 0 < N := Nat.pos_of_ne_zero hN0
    nlinarith
  have hr' : r < n₁ + 2 := by
    have : 0 < N * k := Nat.pos_of_ne_zero (mul_ne_zero hN0 hk)
    nlinarith
  rw [torusSlabOp_congr ρ β 𝔫' 𝔫 μ m h₀' hm' h₀ hm ε hρ W ν hr' hr,
    torusTransferOp_congr ρ β 𝔫' 𝔫 μ m h₀' hm' h₀ hm ε hρ W ν (t' := (r : Fin (n + 2)))
      (by rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'])]
    at hZ'
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.pi fun _ :
    LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))
  have h := ContinuousLinearMap.re_tsum_inner_pow_mul_le b c (hT c) hK
    (torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r) hN0
  have hZ'' : torusPartition ρ β ε W ν 𝔫' = _ := hZ'
  rw [hZ'', hZ]
  exact h.2.2 hk

include hρ in
/-- **[Y] Lemma 6.4 (5), all directions**: for a source with (M1)–(M2) in every direction, cells
of side `ε (r + 1)` and `2 (r + 1) ∣ 𝔫 ν` for every `ν`, the torus `k 𝔫` has
`0 ≤ Z_{k𝔫}(W) ≤ Z_𝔫(W)^{k^{d+1}}`, passing from `𝔫` to `k 𝔫` one direction at a time through
rectangular tori. -/
theorem re_torusPartition_le_pow_of_eq_smul (hβ : 0 ≤ β) {r k : ℕ}
    (hM1 : ∀ μ, ∀ a : ℤ, ∀ x,
      W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ μ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        W (rectBarycentre ε p) = 0)
    (𝔫 𝔫' : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] [∀ ν, NeZero (𝔫' ν)]
    (h𝔫 : ∀ ν, 2 * (r + 1) ∣ 𝔫 ν) (h𝔫' : 𝔫' = k • 𝔫) :
    0 ≤ (torusPartition ρ β ε W ν 𝔫').re ∧
      (torusPartition ρ β ε W ν 𝔫').re ≤ (torusPartition ρ β ε W ν 𝔫).re ^ (k ^ (d + 1)) := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact NeZero.ne (𝔫' 0) (by rw [h𝔫', zero_smul, Pi.zero_apply])
  set Z : (Fin (d + 1) → ℕ) → ℝ := fun 𝔪 ↦ if h : ∀ i, 𝔪 i ≠ 0 then
    haveI : ∀ i, NeZero (𝔪 i) := fun i ↦ ⟨h i⟩
    (torusPartition ρ β ε W ν 𝔪).re else 0 with hZdef
  have hZeq : ∀ (𝔪 : Fin (d + 1) → ℕ) [∀ i, NeZero (𝔪 i)],
      Z 𝔪 = (torusPartition ρ β ε W ν 𝔪).re := fun 𝔪 _ ↦
    dite_eq_left fun i ↦ NeZero.ne (𝔪 i)
  set A : Set (Fin (d + 1) → ℕ) := {𝔪 | ∀ i, 𝔪 i ≠ 0 ∧ 2 * (r + 1) ∣ 𝔪 i} with hAdef
  have hZ : ∀ 𝔪 ∈ A, 0 ≤ Z 𝔪 := fun 𝔪 h𝔪 ↦ by
    have : ∀ i, NeZero (𝔪 i) := fun i ↦ ⟨(h𝔪 i).1⟩
    rw [hZeq]
    exact (torusPartition_eq_re ρ β ε W ν hρ hβ 𝔪 0 (h𝔪 0).2 (hM1 0) (hM2 0 𝔪)).2
  have hA : ∀ 𝔪 ∈ A, ∀ μ, Function.update 𝔪 μ (k * 𝔪 μ) ∈ A := fun 𝔪 h𝔪 μ i ↦ by
    rcases eq_or_ne i μ with rfl | hi
    · rw [Function.update_self]
      exact ⟨mul_ne_zero hk (h𝔪 i).1, Dvd.dvd.mul_left (h𝔪 i).2 k⟩
    · rw [Function.update_of_ne hi]
      exact h𝔪 i
  have hdir : ∀ 𝔪 ∈ A, ∀ μ, Z (Function.update 𝔪 μ (k * 𝔪 μ)) ≤ Z 𝔪 ^ k := fun 𝔪 h𝔪 μ ↦ by
    have : ∀ i, NeZero (𝔪 i) := fun i ↦ ⟨(h𝔪 i).1⟩
    have : ∀ i, NeZero (Function.update 𝔪 μ (k * 𝔪 μ) i) := fun i ↦ ⟨(hA 𝔪 h𝔪 μ i).1⟩
    rw [hZeq, hZeq]
    exact re_torusPartition_le_pow ρ β ε W ν hρ hβ 𝔪 _ μ hk (h𝔪 μ).2 (Function.update_self ..)
      (fun j ↦ Function.update_of_ne (Fin.succAbove_ne μ j) _ _) (hM1 μ) (hM2 μ)
  have h𝔫A : 𝔫 ∈ A := fun i ↦ ⟨NeZero.ne _, h𝔫 i⟩
  have h𝔫'A : 𝔫' ∈ A := by
    rw [h𝔫']
    exact fun i ↦ ⟨by rw [Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hk (NeZero.ne _),
      by rw [Pi.smul_apply, smul_eq_mul]; exact Dvd.dvd.mul_left (h𝔫 i) k⟩
  have h := pow_le_pow_pow_of_forall_update_mul hZ hA hdir h𝔫A
  rw [← h𝔫', hZeq, hZeq] at h
  have h0 := hZ 𝔫' h𝔫'A
  rw [hZeq] at h0
  exact ⟨h0, h⟩

end Trace

end LatticeGauge
