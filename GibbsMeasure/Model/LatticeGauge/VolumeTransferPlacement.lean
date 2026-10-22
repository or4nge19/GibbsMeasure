/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.VolumeTransferFace

/-!
# Step 0 of the volume transfer: transport and placement

[Y] transports a source `F` on `ℝ⁴` to the torus of period `P` by periodisation,
`F^{(m)}(x) = ∑_{n ∈ ℤ⁴} F(x + P n)` (`LatticeGauge.periodise`), and places its ball inside a cell
by a lattice translation, which changes neither generating function: the Wilson measure is
invariant under the translations of the torus (`torusPartition_comp_add`, through the lattice
isometry `rectTranslate`), and the periodised source of the translated `F` is the translated
periodised source. A ball of radius `R` is carried to the centre of the cell `0` by a lattice
translation (`centreShift`, `centreShift_mem`), where it lies at distance `≥ D` from the faces
when `2R + 2D + ε ≤ εℓ`.

* `norm_iteratedFDeriv_log_torusPartition_periodise_sub_le`: **[Y] Theorem 6.13 for sources in a
  ball anywhere**: the generating functions of the periodised sources on the two tori satisfy
  (6.12), Bałaban's inputs being asked for the placed sources.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.1 (transport), §6.4 (Step 0, Lemma 6.11).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set Metric EuclideanSpace SimpleGraph
open scoped ComplexConjugate

namespace LatticeGauge

variable {d : ℕ}

/-! ### The translations of the torus -/

section Transport

/-- **The translation by `a`** of the rectangular torus, a lattice isometry with all signs `+1`. -/
def rectTranslate (𝔫 : Fin (d + 1) → ℕ) (a : RectTorus 𝔫) :
    CubicalCochain.LatticeIsometry (rectUnit 𝔫) (rectUnit 𝔫) :=
  { Equiv.addRight a with
    dirs := Equiv.refl _
    sign := fun _ ↦ 1
    map_add_step := fun x ν ↦ by
      change x + rectUnit 𝔫 ν + a = x + a + _
      rw [Units.val_one, one_zsmul, Equiv.refl_apply, add_right_comm] }

theorem rectBarycentre_rectTranslate {𝔫 : Fin (d + 1) → ℕ} (ε : ℝ) (a : RectTorus 𝔫)
    (p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) (ν : Fin (d + 1)) :
    rectBarycentre ε ((rectTranslate 𝔫 a).plaquetteEquiv p) ν =
      ε * ((p.site ν + a ν).val + 1 / 2 + ((if ν = p.dir1 then 1 / 2 else 0) +
        (if ν = p.dir2 then 1 / 2 else 0))) := by
  rw [CubicalCochain.LatticeIsometry.plaquetteEquiv_apply, rectBarycentre_ofNe]
  rfl

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ) [MeasurableSpace G] (ε : ℝ) (ν : Measure G)
  [SigmaFinite ν]

/-- **The Wilson measure is invariant under the translations of the torus**: for a source of the
periods `ε 𝔫_μ`, the lattice translates `x ↦ W(x + ε k)` have the generating function of `W`. -/
theorem torusPartition_comp_add (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    {W : (Fin (d + 1) → ℝ) → ℂ}
    (hW : ∀ x (n : Fin (d + 1) → ℤ), W (fun μ ↦ x μ + ε * 𝔫 μ * n μ) = W x)
    (k : Fin (d + 1) → ℤ) :
    torusPartition ρ β ε (fun x ↦ W (fun μ ↦ x μ + ε * k μ)) ν 𝔫 =
      torusPartition ρ β ε W ν 𝔫 := by
  set a : RectTorus 𝔫 := fun μ ↦ (k μ : ZMod (𝔫 μ))
  have h := (rectTranslate 𝔫 a).integral_prod_plaquette_comp_plaquetteEquiv (fun _ ↦ rfl) ν
    (f := torusWeight ρ β 𝔫 ε W) (fun q g ↦ sourceWeight_inv ρ β _ g)
  unfold torusPartition
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun U ↦ Finset.prod_congr rfl fun p _ ↦ ?_)
  -- the barycentre of the translate is the translated barycentre, up to periods
  have hval : ∀ μ, ∃ n : ℤ, (((p.site μ + a μ).val : ℕ) : ℝ) =
      (p.site μ).val + k μ + 𝔫 μ * n := fun μ ↦ by
    have h1 : (((p.site μ + a μ).val : ℕ) : ℤ) = ((p.site μ).val + k μ) % (𝔫 μ : ℤ) := by
      rw [show p.site μ + a μ = (((p.site μ).val + k μ : ℤ) : ZMod (𝔫 μ)) by simp [a],
        ZMod.val_intCast]
    refine ⟨-(((p.site μ).val + k μ) / (𝔫 μ : ℤ)), ?_⟩
    have h2 := Int.emod_def ((p.site μ).val + k μ) (𝔫 μ : ℤ)
    have : ((((p.site μ + a μ).val : ℕ) : ℤ) : ℝ) = (((p.site μ).val + k μ - 𝔫 μ *
        (((p.site μ).val + k μ) / (𝔫 μ : ℤ)) : ℤ) : ℝ) := by rw [h1, h2]
    push_cast at this ⊢
    linarith
  choose n hn using hval
  have hbar : rectBarycentre ε ((rectTranslate 𝔫 a).plaquetteEquiv p) =
      fun μ ↦ (rectBarycentre ε p μ + ε * k μ) + ε * 𝔫 μ * n μ := by
    funext μ
    rw [rectBarycentre_rectTranslate, rectBarycentre, hn μ]
    ring
  simp only [torusWeight]
  rw [hbar, hW]

/-! ### Periodised sources -/

/-- **The periodisation** `F^{(m)}(x) = ∑_{n ∈ ℤ^{d+1}} F(x + P n)` of a source on `ℝ^{d+1}`
([Y] §6.1, transport to the torus of period `P`). -/
def periodise (P : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ) : ℝ :=
  ∑' n : Fin (d + 1) → ℤ, F fun μ ↦ x μ + P * n μ

theorem periodise_add (P : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ) (x : Fin (d + 1) → ℝ)
    (m : Fin (d + 1) → ℤ) : periodise P F (fun μ ↦ x μ + P * m μ) = periodise P F x := by
  unfold periodise
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  congr 1
  funext n
  congr 1
  funext μ
  simp only [Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
  ring

/-- On the closed fundamental domain the periodisation of a source of the open box is the
source. -/
theorem periodise_eq_of_mem (P : ℝ) {F : (Fin (d + 1) → ℝ) → ℝ}
    (hF : ∀ y, F y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < P) {x : Fin (d + 1) → ℝ}
    (hx : ∀ μ, 0 ≤ x μ ∧ x μ ≤ P) : periodise P F x = F x := by
  unfold periodise
  rw [tsum_eq_single 0 fun n hn ↦ ?_]
  · simp
  · by_contra h
    obtain ⟨μ, hμ⟩ : ∃ μ, n μ ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hn (funext h')
    have hFy := hF _ h μ
    rcases lt_or_gt_of_ne hμ with h₁ | h₁
    · have hn₁ : (n μ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).2, hFy.1]
    · have hn₁ : (1 : ℝ) ≤ n μ := by exact_mod_cast h₁
      have hP : 0 < P := by linarith [hFy.1, hFy.2]
      nlinarith [(hx μ).1, hFy.2]

theorem periodise_comp_add (P : ℝ) (F : (Fin (d + 1) → ℝ) → ℝ) (c : Fin (d + 1) → ℝ)
    (x : Fin (d + 1) → ℝ) :
    periodise P (fun y ↦ F fun μ ↦ y μ + c μ) x = periodise P F (fun μ ↦ x μ + c μ) := by
  unfold periodise
  congr 1
  funext n
  dsimp only
  congr 1
  funext μ
  ring

/-- The barycentres of the cubic torus `(ℤ/M)^{d+1}` lie in `[0, ε M]^{d+1}`. -/
theorem rectBarycentre_mem_Icc_cubic {M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 ≤ ε)
    (q : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1))) (μ : Fin (d + 1)) :
    0 ≤ rectBarycentre (𝔫 := fun _ ↦ M) ε q μ ∧ rectBarycentre (𝔫 := fun _ ↦ M) ε q μ ≤ ε * M := by
  rw [rectBarycentre_cubic]
  have hδ : ((if μ = q.dir1 then (1 / 2 : ℝ) else 0) + (if μ = q.dir2 then 1 / 2 else 0)) ≤
      1 / 2 := by
    have hne := q.dir1_lt_dir2.ne
    by_cases h₁ : μ = q.dir1
    · rw [ite_eq_left h₁, ite_eq_right (h₁ ▸ hne)]; norm_num
    · rw [ite_eq_right h₁]; split_ifs <;> norm_num
  have hδ0 : (0 : ℝ) ≤ ((if μ = q.dir1 then (1 / 2 : ℝ) else 0) +
      (if μ = q.dir2 then 1 / 2 else 0)) := by positivity
  have hv : ((q.site μ).val : ℝ) + 1 ≤ M := by
    have := ZMod.val_lt (q.site μ)
    exact_mod_cast this
  constructor
  · positivity
  · nlinarith

/-- **Transport and placement do not change the generating function**: on the cubic torus
`(ℤ/M)^{d+1}`, the periodised sources `F^{(m)}` and the lattice translates `F_c = F(· + ε k)` read
at the barycentres, when the `F_c` vanish off the open box `(0, ε M)^{d+1}`, give the same
generating function. -/
theorem torusPartition_periodise_eq {M : ℕ} [NeZero M] (hε : 0 ≤ ε) {n : ℕ}
    (F Fc : Fin n → (Fin (d + 1) → ℝ) → ℝ) (k : Fin (d + 1) → ℤ)
    (hFc : ∀ i x, Fc i x = F i fun μ ↦ x μ + ε * k μ)
    (hsupp : ∀ i y, Fc i y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * M) (z : Fin n → ℂ) :
    torusPartition ρ β ε (sourceOf (fun i ↦ periodise (ε * M) (F i)) z) ν (fun _ ↦ M) =
      torusPartition ρ β ε (sourceOf Fc z) ν (fun _ ↦ M) := by
  have hper : ∀ x (m : Fin (d + 1) → ℤ),
      sourceOf (fun i ↦ periodise (ε * M) (F i)) z (fun μ ↦ x μ + ε * ((fun _ ↦ M) μ : ℕ) * m μ) =
        sourceOf (fun i ↦ periodise (ε * M) (F i)) z x := fun x m ↦ by
    simp only [sourceOf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← periodise_add (ε * M) (F i) x m]
  rw [← torusPartition_comp_add ρ β ε ν (fun _ ↦ M) hper k]
  unfold torusPartition
  refine integral_congr_ae (ae_of_all _ fun U ↦ Finset.prod_congr rfl fun p _ ↦ ?_)
  have hval : sourceOf (fun i ↦ periodise (ε * M) (F i)) z
      (fun μ ↦ rectBarycentre ε p μ + ε * k μ) = sourceOf Fc z (rectBarycentre ε p) := by
    simp only [sourceOf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hshift : periodise (ε * M) (F i) (fun μ ↦ rectBarycentre ε p μ + ε * k μ) =
        periodise (ε * M) (Fc i) (rectBarycentre ε p) := by
      rw [← periodise_comp_add]
      congr 1
      funext y
      exact (hFc i y).symm
    rw [hshift, periodise_eq_of_mem (ε * M) (hsupp i) fun μ ↦ rectBarycentre_mem_Icc_cubic hε p μ]
  simp only [torusWeight]
  rw [hval]

end Transport

/-! ### Placement of a ball in the cell `0` -/

/-- **The shift centring a point in the cell `0`**: `k_μ = round((y_μ - εℓ/2)/ε)`, so that
`|y_μ - ε k_μ - εℓ/2| ≤ ε/2`. -/
def centreShift (ε a : ℝ) (y : Fin (d + 1) → ℝ) : Fin (d + 1) → ℤ :=
  fun μ ↦ round ((y μ - a / 2) / ε)

theorem abs_sub_centreShift_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) (y : Fin (d + 1) → ℝ)
    (μ : Fin (d + 1)) : |y μ - ε * centreShift ε a y μ - a / 2| ≤ ε / 2 := by
  have h := abs_sub_round ((y μ - a / 2) / ε)
  have : y μ - ε * centreShift ε a y μ - a / 2 =
      ε * ((y μ - a / 2) / ε - round ((y μ - a / 2) / ε)) := by
    simp only [centreShift]
    field_simp
    ring
  rw [this, abs_mul, abs_of_pos hε]
  nlinarith

/-- **Placement** ([Y] Lemma 6.11): a source supported within `R` (in each coordinate) of `y` is
carried by the lattice translation `centreShift` into the cell `(0, εℓ)^{d+1}`, at distance `≥ D`
from every hyperplane `{x_μ ∈ εℓℤ}`, when `2R + 2D + ε ≤ εℓ` and `D > 0`. -/
theorem centreShift_mem {ε a R D : ℝ} (hε : 0 < ε) (hD : 0 < D) (ha : 2 * R + 2 * D + ε ≤ a)
    {y x : Fin (d + 1) → ℝ} (hx : ∀ μ, |x μ + ε * centreShift ε a y μ - y μ| ≤ R)
    (μ : Fin (d + 1)) :
    (0 < x μ ∧ x μ < a) ∧ ∀ j : ℤ, D ≤ |x μ - a * j| := by
  have h := abs_sub_centreShift_le hε a y μ
  have hxμ := hx μ
  rw [abs_le] at h hxμ
  have h1 : D ≤ x μ := by linarith [h.1, h.2, hxμ.1, hxμ.2]
  have h2 : x μ ≤ a - D := by linarith [h.1, h.2, hxμ.1, hxμ.2]
  refine ⟨⟨by linarith, by linarith⟩, fun j ↦ ?_⟩
  rcases le_or_gt j 0 with hj | hj
  · have : a * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by exact_mod_cast hj)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : a ≤ a * j := le_mul_of_one_le_right (by linarith) (by exact_mod_cast hj)
    rw [abs_of_nonpos (by linarith)]
    linarith

/-! ### [Y] Theorem 6.13 for a source anywhere -/

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

open Classical in
include hρ in
/-- **[Y] Theorem 6.13 on the four-dimensional Wilson torus for a source in a ball anywhere**
(Step 0 with the volume transfer). Let the sources `Fᵢ` on `ℝ⁴` vanish off the closed ball of
radius `R` about `y`, with `2R + 2D + ε ≤ ε (r + 1)`, and periodise them (`periodise`) to the tori
`T_{m'} = (ℤ/2N(r+1))⁴` and `T_m = (ℤ/2qN(r+1))⁴` of spacing `ε ≤ 1`. Let
`F_c = Fᵢ(· + ε k)` be the sources placed by the lattice translation `k = centreShift` in the
cell `0`, at distance `≥ D` from its faces. Then the connected correlations of the periodised
sources on the two tori satisfy (6.12), with exactly the hypotheses of
`norm_iteratedFDeriv_log_torusPartition_sub_le_of_balaban` for `F_c`: Bałaban's locality (d1),
analyticity (d2), decay (d3) with `(3/4 - δ₀)κ ≥ 5⁴(2 log 8 + 1)`, the stability bound (S) (from
(d4)), the free-energy bounds (F) and the vacuum-energy comparison Lemma 6.8. -/
theorem norm_iteratedFDeriv_log_torusPartition_periodise_sub_le (hβ : 0 ≤ β) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {r N q : ℕ} [NeZero N] [NeZero q] {n : ℕ} (hn : n ≠ 0)
    {F Fc : Fin n → (Fin 4 → ℝ) → ℝ} {y : Fin 4 → ℝ} {R D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hRD : 2 * R + 2 * D + ε ≤ ε * (r + 1))
    (hFy : ∀ i x, F i x ≠ 0 → dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ≤ R)
    (hFc : ∀ i x, Fc i x = F i fun μ ↦ x μ + ε * centreShift ε (ε * (r + 1)) y μ)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {𝔯 : ℝ} (h𝔯 : 0 < 𝔯)
    {I : Finset ℕ} {L M : ℝ} (hL : 2 ≤ L) (hM : 0 < M) (hεs : ∀ i ∈ I, ε ≤ M / L ^ i)
    {Ns : ℕ → ℕ} [∀ i, NeZero (Ns i)]
    (hper : ∀ i ∈ I, M / L ^ i * Ns i = 2 * N * (ε * (r + 1)))
    {𝒴 : ∀ i, Finset (Finset (Fin 4 → ZMod (Ns i)))}
    (h𝒴 : ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ((addCayley (Set.range fun k : Fin 4 => Pi.single k (1 : ZMod (Ns i)))).induce
        (X : Set (Fin 4 → ZMod (Ns i)))).Connected)
    {e : ∀ i, Finset (Fin 4 → ZMod (Ns i)) →
      (LatticePlaquette (Fin 4 → ZMod (2 * (N * (r + 1)))) (Fin 4) → ℂ) → ℂ}
    (hLoc : ∀ i X v v', (∀ p ∈ plaquettesMeeting (N := N) (ℓ := r + 1) ε
      (cubeHull (M / L ^ i) X), v p = v' p) → e i X v = e i X v')
    (he0 : ∀ i X, e i X 0 = 0)
    (hA : ∀ i ∈ I, ∀ X ∈ 𝒴 i, ∀ c, AnalyticOnNhd ℂ (fun z ↦ e i X (cellSourceCopy ε r Fc c z))
      {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    (hA₀ : ∀ i ∈ I, ∀ X ∈ 𝒴 i, AnalyticOnNhd ℂ (fun z ↦ e i X (fun p ↦
      sourceOf Fc z (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p)))
      {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯})
    {Ce κ δ₀ : ℝ} (hCe : 0 ≤ Ce) (hκ : 0 < κ)
    (hκδ : 5 ^ 4 * (2 * Real.log 8 + 1) ≤ (3 / 4 - δ₀) * κ)
    (hB : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 → ∀ i ∈ I, ∀ X ∈ 𝒴 i,
      ‖e i X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf Fc z)
          (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖ ≤
        Ce * Real.exp (-((1 - δ₀) * κ) * (torusTreeLength (Ns i) X).toReal) ∧
      ‖e i X (fun p ↦ sourceOf Fc z (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))‖
        ≤ Ce * Real.exp (-((1 - δ₀) * κ) * (torusTreeLength (Ns i) X).toReal))
    {E₁ E₂ Eₛ Cl δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      ‖Complex.exp (-(E₂ : ℂ) - ∑ i ∈ I, ∑ X ∈ 𝒴 i, e i X (fun p ↦
          mirrorPeriodise (ε * (r + 1)) (sourceOf Fc z)
            (rectBarycentre (𝔫 := fun _ : Fin 4 ↦ 2 * (N * (r + 1))) ε p))) *
        torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) (sourceOf Fc z)) ν
          (fun _ : Fin 4 ↦ 2 * (N * (r + 1)))‖ ≤
        Real.exp (Eₛ * ((ε * (r + 1)) ^ 4 * (((2 * N) ^ 4 : ℕ) : ℝ))))
    (hF₁ : Real.exp (-Cl * ((ε * (r + 1)) ^ 4 * (((2 * (q * N)) ^ 4 : ℕ) : ℝ))) ≤
      Real.exp (-E₁) * (torusPartition ρ β ε 0 ν (fun _ : Fin 4 ↦ 2 * (q * N * (r + 1)))).re)
    (hF₂ : Real.exp (-Cl * ((ε * (r + 1)) ^ 4 * (((2 * N) ^ 4 : ℕ) : ℝ))) ≤
      Real.exp (-E₂) * (torusPartition ρ β ε 0 ν (fun _ : Fin 4 ↦ 2 * (N * (r + 1)))).re)
    (hvac : E₂ / ((ε * (r + 1)) ^ 4 * (((2 * N) ^ 4 : ℕ) : ℝ)) -
      E₁ / ((ε * (r + 1)) ^ 4 * (((2 * (q * N)) ^ 4 : ℕ) : ℝ)) ≤ δ) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * ((2 * (q * N * (r + 1)) : ℕ) : ℝ)) (F i)) z) ν
          (fun _ : Fin 4 ↦ 2 * (q * N * (r + 1))))) 0 (fun l ↦ Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * ((2 * (N * (r + 1)) : ℕ) : ℝ)) (F i)) z) ν
          (fun _ : Fin 4 ↦ 2 * (N * (r + 1))))) 0 (fun l ↦ Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Real.exp ((Eₛ + Cl + δ) * (ε * (r + 1)) ^ 4 +
        2 * faceConstant L M Ce κ R D) + 1) * 𝔯 * n) ^ n * ∏ i, a i) := by
  set k := centreShift ε (ε * (r + 1)) y
  -- the placed sources lie in the cell `0`, at distance `≥ D` from its faces
  have hplaced : ∀ i x, Fc i x ≠ 0 → ∀ μ, (0 < x μ ∧ x μ < ε * (r + 1)) ∧
      ∀ j : ℤ, D ≤ |x μ - ε * (r + 1) * j| := fun i x hx μ ↦ by
    rw [hFc] at hx
    refine centreShift_mem (y := y) hε hD hRD (fun ν ↦ ?_) μ
    have h := (PiLp.dist_apply_le _ _ ν).trans (hFy i _ hx)
    simpa only [PiLp.toLp_apply, Real.dist_eq] using h
  have hsupp : ∀ m : ℕ, r + 1 ≤ m → ∀ i x, Fc i x ≠ 0 → ∀ μ, 0 < x μ ∧ x μ < ε * m :=
    fun m hm i x hx μ ↦ by
      have h := (hplaced i x hx μ).1
      have hm' : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hm
      exact ⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_left hm' hε.le)⟩
  have hlarge : (fun z ↦ Complex.log (torusPartition ρ β ε
      (sourceOf (fun i ↦ periodise (ε * ((2 * (q * N * (r + 1)) : ℕ) : ℝ)) (F i)) z) ν
      (fun _ : Fin 4 ↦ 2 * (q * N * (r + 1))))) = fun z ↦ Complex.log (torusPartition ρ β ε
      (sourceOf Fc z) ν (fun _ : Fin 4 ↦ 2 * (q * N * (r + 1)))) := by
    funext z
    rw [torusPartition_periodise_eq ρ β ε ν hε.le F Fc k hFc
      (hsupp _ (Nat.le_mul_of_pos_left _
        (Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne q) (NeZero.ne N))) |>.trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))) z]
  have hsmall : (fun z ↦ Complex.log (torusPartition ρ β ε
      (sourceOf (fun i ↦ periodise (ε * ((2 * (N * (r + 1)) : ℕ) : ℝ)) (F i)) z) ν
      (fun _ : Fin 4 ↦ 2 * (N * (r + 1))))) = fun z ↦ Complex.log (torusPartition ρ β ε
      (sourceOf Fc z) ν (fun _ : Fin 4 ↦ 2 * (N * (r + 1)))) := by
    funext z
    rw [torusPartition_periodise_eq ρ β ε ν hε.le F Fc k hFc
      (hsupp _ (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N)) |>.trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))) z]
  rw [hlarge, hsmall]
  refine norm_iteratedFDeriv_log_torusPartition_sub_le_of_balaban ρ β hρ ν hβ hε hε₁ hn
    (fun i x hx μ ↦ (hplaced i x hx μ).1) (x₀ := WithLp.toLp 2 fun μ ↦ y μ - ε * k μ) hR hD
    (fun i x hx ↦ ?_) (fun i x hx μ ↦ (hplaced i x hx μ).2) ha h𝔯 hL hM hεs hper h𝒴 hLoc he0 hA
    hA₀ hCe hκ hκδ hB hδ hS hF₁ hF₂ hvac
  rw [hFc] at hx
  refine le_of_eq_of_le ?_ (hFy i _ hx)
  simp only [EuclideanSpace.dist_eq, Real.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 2
  ring

end LatticeGauge
