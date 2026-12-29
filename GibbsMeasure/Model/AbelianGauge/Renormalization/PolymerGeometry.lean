/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.FreeNet
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusLogarithm
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusFreeLogarithm

/-!
# Polymer geometry with the constants of the extraction step

The polymers of [RN1, App. B] are wall-connected sets of the cubes of the torus `(ℤ/N)³`, and
their linear size `d_M(X)` is the least length of a connected net of the continuum torus meeting
every closed cube of `X`, in units of the cube side. The net may leave the polymer: `d_M` is the
free-net size `EuclideanSpace.torusFreeTreeLength` (`AbelianGauge.Polymer.size`), at most the
length `torusTreeLength` of the networks inside the cubes. NLM1 (the activity norm, the
resummation, the cluster logarithm, the scaled correction) and TPM1 use this `d_M`. With the
constants `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36` of [RN1]:

* `size_le_card_sub_one`, `card_le_sizeConst_mul` ([RN1, eq:polymer-size-tree]):
  `d_M(X) ≤ |X|_M - 1`, `|X|_M ≤ c_X (d_M(X) + 1)`;
* `sum_exp_neg_mul_size_le`, `sum_exp_neg_mul_size_le_mul_card` ([RN1, eq:polymer-counting]):
  `∑_{X ⊇ □} e^{-κ d_M(X)} ≤ K₀` and `∑_{X ⊆ Y} e^{-κ d_M(X)} ≤ K₀ |Y|_M` for `κ ≥ κ₀`, from the
  animal count `SimpleGraph.sum_exp_neg_mul_le_of_card_le_of_lt_one` with degree `6` and ratio
  `1/2`;
* `mul_size_coarse_le` ([RN1, eq:polymer-reblock-tree]): `L d_M(X') ≤ d_M(X)` for the blocks of
  side `L` met by `X` (`EuclideanSpace.torusFreeTreeLength_coarse_le`);
* `sum_exp_neg_mul_size_coarse_le` ([RN1, eq:polymer-reblock-sum]): for `κ' ≥ κ₀`,
  `∑_{X : X̄ᴸ = LY} e^{-κ' d_M(X)} ≤ c_X K₀ L³ e^{-L(κ' - κ₀ - 1) d_M(Y)}`; it is derived from
  `sum_exp_neg_mul_size_coarse_le_sub_one`, the rate `L(κ' - κ₀) - 1` of the proof of
  [NL1, prop:rgnl-scaled-correction] (`|LY|_M ≤ L³ c_X (d_M(Y) + 1) ≤ c_X L³ e^{d_M(Y)}`);
* `Extraction.norm_vacuumCounterterm_le_count₀`, `Extraction.sum_norm_massCounterterm_le_count₀`:
  the counterterm bounds of [RN1, prop:rg-scalar-counterterms] with the polymer count discharged,
  `|ε_v| ≤ K₀ B / V₀` and `∑ |M_{ββ'}| ≤ K₀ B / (V₀ h²)`.

* `dist_add_three_le` ([RN1, eq:rg-chain-length]): a shortest face chain of a small polymer
  has `dist + 3 ≤ 3 c_X L`.

The nonwrapping lifts `torusCoveringEquiv` and `exists_image_eq_treeLength_eq_torusFreeTreeLength`
(`Mathlib/Analysis/InnerProductSpace/TreeLength/TorusLift`) are stated for `d_M` (free networks),
as is the diameter bound of a small polymer
(`EuclideanSpace.abs_valMinAbs_sub_le_of_torusFreeTreeLength_le`).
-/

@[expose] public section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge.Polymer

/-- The size constant `c_X = 54` of [RN1, App. B]. -/
def sizeConst : ℝ := 54

/-- The decay threshold `κ₀ = 54 log 72` of [RN1, App. B]. -/
noncomputable def decay₀ : ℝ := 54 * Real.log 72

/-- The polymer-count constant `K₀ = e^{κ₀} / 36` of [RN1, App. B]. -/
noncomputable def count₀ : ℝ := Real.exp decay₀ / 36

variable {N : ℕ}

/-- **The linear size** `d_M(X)` of a set of cubes of the torus ([RN1, App. B]), in units of the
cube side: the least length of a connected net meeting every cube of a lift of `X`, anywhere
(`EuclideanSpace.torusFreeTreeLength`). -/
noncomputable def size (N : ℕ) (X : Finset (Fin 3 → ZMod N)) : ℝ :=
  (torusFreeTreeLength N X).toReal

theorem size_nonneg (X : Finset (Fin 3 → ZMod N)) : 0 ≤ size N X :=
  ENNReal.toReal_nonneg

/-- **`d_M(X) ≤ |X|_M - 1`** for a wall-connected polymer ([RN1, eq:polymer-size-tree]). -/
theorem size_le_card_sub_one {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    size N X ≤ X.card - 1 := by
  have h := torusTreeLength_add_one_le_card hX
  have htop : torusTreeLength N X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card) (le_self_add.trans h)
  have h' := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rw [ENNReal.toReal_add htop ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at h'
  have hle := ENNReal.toReal_mono htop (torusFreeTreeLength_le_torusTreeLength (N := N) X)
  rw [size]
  linarith

/-- **`|X|_M ≤ c_X (d_M(X) + 1)`** for a wall-connected polymer ([RN1, eq:polymer-size-tree]),
from `|X|_M ≤ 3³ (d_M(X) + 1)`. -/
theorem card_le_sizeConst_mul {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    (X.card : ℝ) ≤ sizeConst * (size N X + 1) := by
  have h := card_le_three_pow_mul_toReal_torusFreeTreeLength_add_one hX
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [sizeConst, size]
  have := ENNReal.toReal_nonneg (a := torusFreeTreeLength N X)
  nlinarith

/-- **The shortest face chains of a small polymer** ([RN1, eq:rg-chain-length]): in a
wall-connected polymer `X` with `d_M(X) ≤ L`, `L ≥ 1`, a shortest chain `(□₀, …, □ₙ)` of cubes of
`X` between two of them (`n` the graph distance) has `n + 3 ≤ 3 c_X L`: it repeats no cube and
`|X|_M ≤ c_X (L + 1)`. The `ℓ¹` length `(n + 3) M` of its photon steps in [RN1] is this count
times the cube side `M`; the cube geometry is not formalized here. -/
theorem dist_add_three_le {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {L : ℝ} (hL : 1 ≤ L) (hsmall : size N X ≤ L) (a b : (X : Set (Fin 3 → ZMod N))) :
    ((((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).dist a b : ℕ) : ℝ) +
      3 ≤ 3 * sizeConst * L := by
  classical
  obtain ⟨p⟩ := hX.preconnected a b
  have hd := SimpleGraph.dist_le p.toPath.1
  have hlt := p.toPath.2.length_lt
  have hc : Fintype.card (X : Set (Fin 3 → ZMod N)) = X.card := by simp
  rw [hc] at hlt
  have hcard := card_le_sizeConst_mul hX
  have h1 : (((cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).dist a b : ℝ) + 1 ≤ X.card := by
    exact_mod_cast hd.trans_lt hlt
  rw [sizeConst] at hcard ⊢
  nlinarith

theorem decay₀_eq : decay₀ = sizeConst * Real.log ((6 : ℕ) ^ 2 / (1 / 2 : ℝ)) := by
  rw [decay₀, sizeConst]
  norm_num

/-- **The polymer count** ([RN1, eq:polymer-counting]): for `κ ≥ κ₀ = 54 log 72`, a finite family
of wall-connected polymers containing a cube `q` has `∑_X e^{-κ d_M(X)} ≤ K₀ = e^{κ₀}/36`. The
sets with `n` cubes are lattice animals, at most `36^{n-1}` of them, and each has
`d_M ≥ n/c_X - 1`. -/
theorem sum_exp_neg_mul_size_le (q : Fin 3 → ZMod N) (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮, q ∈ X ∧
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {κ : ℝ} (hκ : decay₀ ≤ κ) :
    ∑ X ∈ 𝒮, Real.exp (-κ * size N X) ≤ count₀ := by
  classical
  have h := SimpleGraph.sum_exp_neg_mul_le_of_card_le_of_lt_one
    (G := cubeWallGraph (Fin 3) (ZMod N)) (Δ := 6)
    (by norm_num) (fun v ↦ (degree_addCayley_range_single_le v).trans_eq (by simp)) q 𝒮 h𝒮
    (size N) (c := sizeConst) (κ := κ) (r := 1 / 2) (by norm_num) (by norm_num)
    (fun X _ ↦ size_nonneg X) (fun X hX ↦ card_le_sizeConst_mul (h𝒮 X hX).2)
    (by rw [← decay₀_eq]; exact hκ)
  refine h.trans (le_of_eq ?_)
  rw [← decay₀_eq, count₀]
  norm_num
  ring

/-- **The polymer count inside a union of cubes** ([RN1, eq:polymer-counting]): the
wall-connected polymers in `Y` have `∑_{X ⊆ Y} e^{-κ d_M(X)} ≤ K₀ |Y|_M`. -/
theorem sum_exp_neg_mul_size_le_mul_card (Y : Finset (Fin 3 → ZMod N))
    (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {κ : ℝ} (hκ : decay₀ ≤ κ) :
    ∑ X ∈ 𝒮, Real.exp (-κ * size N X) ≤ count₀ * Y.card := by
  classical
  calc ∑ X ∈ 𝒮, Real.exp (-κ * size N X)
      ≤ ∑ X ∈ 𝒮, ∑ q ∈ Y with q ∈ X, Real.exp (-κ * size N X) := by
        refine sum_le_sum fun X hX ↦ ?_
        obtain ⟨q, hq⟩ := (h𝒮 X hX).2.1
        exact single_le_sum (f := fun _ ↦ Real.exp (-κ * size N X))
          (fun _ _ ↦ (Real.exp_pos _).le) (mem_filter.2 ⟨(h𝒮 X hX).1 hq, hq⟩)
    _ = ∑ q ∈ Y, ∑ X ∈ 𝒮 with q ∈ X, Real.exp (-κ * size N X) := by
        simp only [sum_filter]
        exact sum_comm
    _ ≤ ∑ _q ∈ Y, count₀ := sum_le_sum fun q _ ↦
        sum_exp_neg_mul_size_le q _ (fun X hX ↦ ⟨(mem_filter.1 hX).2,
          (h𝒮 X (mem_filter.1 hX).1).2.2⟩) hκ
    _ = count₀ * Y.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Reblocking** ([RN1, eq:polymer-reblock-tree]): the blocks `X'` of side `L` met by a
wall-connected polymer `X` have `L d_M(X') ≤ d_M(X)`. -/
theorem mul_size_coarse_le {L N' : ℕ} [NeZero L] [NeZero N'] {X : Finset (Fin 3 → ZMod (L * N'))}
    (hX : ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected) :
    L * size N' (X.image (torusCoarse L N')) ≤ size (L * N') X := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have htop := torusFreeTreeLength_ne_top hX
  have hinv : (L : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast NeZero.ne L)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hinv htop)
    (torusFreeTreeLength_coarse_le (ι := Fin 3) X)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  rw [size, size]
  calc (L : ℝ) * (torusFreeTreeLength N' (X.image (torusCoarse L N'))).toReal
      ≤ L * ((L : ℝ)⁻¹ * (torusFreeTreeLength (L * N') X).toReal) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L)
    _ = (torusFreeTreeLength (L * N') X).toReal := by field_simp

/-- **The reblock sum at the rate `L(κ' - κ₀) - 1`** (the proof of [NL1,
prop:rgnl-scaled-correction]): for `κ' ≥ κ₀`,
`∑_{X : X̄ᴸ = LY} e^{-κ' d_M(X)} ≤ c_X K₀ L³ e^{-(L(κ' - κ₀) - 1) d_M(Y)}`, from
`L d_M(Y) ≤ d_M(X)`, the count `∑_{X ⊆ LY} e^{-κ₀ d_M(X)} ≤ K₀ |LY|_M` and
`|LY|_M ≤ L³ c_X (d_M(Y) + 1) ≤ c_X L³ e^{d_M(Y)}`. -/
theorem sum_exp_neg_mul_size_coarse_le_sub_one {L N' : ℕ} [NeZero L] [NeZero N']
    (Y : Finset (Fin 3 → ZMod N')) (𝒮 : Finset (Finset (Fin 3 → ZMod (L * N'))))
    (h𝒮 : ∀ X ∈ 𝒮, X.image (torusCoarse L N') = Y ∧
      ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    {κ' : ℝ} (hκ' : decay₀ ≤ κ') :
    ∑ X ∈ 𝒮, Real.exp (-κ' * size (L * N') X) ≤
      sizeConst * count₀ * L ^ 3 * Real.exp (-(L * (κ' - decay₀) - 1) * size N' Y) := by
  classical
  have hc : 0 ≤ sizeConst * count₀ * (L : ℝ) ^ 3 := by
    rw [sizeConst, count₀]
    positivity
  rcases 𝒮.eq_empty_or_nonempty with rfl | ⟨X₀, hX₀⟩
  · rw [sum_empty]
    exact mul_nonneg hc (Real.exp_pos _).le
  have hY : ((cubeWallGraph (Fin 3) (ZMod N')).induce (Y : Set (Fin 3 → ZMod N'))).Connected := by
    rw [← (h𝒮 X₀ hX₀).1]
    exact connected_induce_image_torusCoarse (h𝒮 X₀ hX₀).2
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hsY := size_nonneg (N := N') Y
  set LY := univ.filter fun x : Fin 3 → ZMod (L * N') ↦ torusCoarse L N' x ∈ Y
  have hLY : (LY.card : ℝ) ≤ L ^ 3 * (sizeConst * Real.exp (size N' Y)) := by
    have h1 : (LY.card : ℝ) ≤ L ^ 3 * Y.card := by
      exact_mod_cast (card_filter_torusCoarse_mem_le (L := L) Y).trans_eq (by simp)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (card_le_sizeConst_mul hY).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [sizeConst]))
    linarith [Real.add_one_le_exp (size N' Y)]
  have hcount : 0 ≤ count₀ := by rw [count₀]; positivity
  calc ∑ X ∈ 𝒮, Real.exp (-κ' * size (L * N') X)
      ≤ ∑ X ∈ 𝒮, Real.exp (-(κ' - decay₀) * (L * size N' Y)) *
          Real.exp (-decay₀ * size (L * N') X) := by
        refine sum_le_sum fun X hX ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_size_coarse_le (h𝒮 X hX).2
        rw [(h𝒮 X hX).1] at h1
        nlinarith
    _ = Real.exp (-(κ' - decay₀) * (L * size N' Y)) *
          ∑ X ∈ 𝒮, Real.exp (-decay₀ * size (L * N') X) := (mul_sum _ _ _).symm
    _ ≤ Real.exp (-(κ' - decay₀) * (L * size N' Y)) * (count₀ * LY.card) := by
        refine mul_le_mul_of_nonneg_left (sum_exp_neg_mul_size_le_mul_card LY 𝒮
          (fun X hX ↦ ⟨fun x hx ↦ ?_, ?_, (h𝒮 X hX).2⟩) le_rfl) (Real.exp_pos _).le
        · simp only [LY, mem_filter, mem_univ, true_and]
          rw [← (h𝒮 X hX).1]
          exact mem_image_of_mem _ hx
        · exact_mod_cast (h𝒮 X hX).2.induce_nonempty
    _ ≤ Real.exp (-(κ' - decay₀) * (L * size N' Y)) *
          (count₀ * (L ^ 3 * (sizeConst * Real.exp (size N' Y)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLY hcount) (Real.exp_pos _).le
    _ = sizeConst * count₀ * L ^ 3 * Real.exp (-(L * (κ' - decay₀) - 1) * size N' Y) := by
        rw [show -(L * (κ' - decay₀) - 1) * size N' Y =
          -(κ' - decay₀) * (L * size N' Y) + size N' Y by ring, Real.exp_add]
        ring

/-- **The reblocked sum** ([RN1, eq:polymer-reblock-sum]): the wall-connected polymers `X` of the
fine torus whose blocks of side `L` form `Y` have, for `κ' ≥ κ₀`,
`∑_X e^{-κ' d_M(X)} ≤ c_X K₀ L³ e^{-L(κ' - κ₀ - 1) d_M(Y)}`. Split the decay at `κ₀`, use
`L d_M(Y) ≤ d_M(X)` on the second factor and count the `X ⊆ LY` with the first
(`sum_exp_neg_mul_size_coarse_le_sub_one`; `L(κ' - κ₀) - 1 ≥ L(κ' - κ₀ - 1)` as `L ≥ 1`). -/
theorem sum_exp_neg_mul_size_coarse_le {L N' : ℕ} [NeZero L] [NeZero N']
    (Y : Finset (Fin 3 → ZMod N')) (𝒮 : Finset (Finset (Fin 3 → ZMod (L * N'))))
    (h𝒮 : ∀ X ∈ 𝒮, X.image (torusCoarse L N') = Y ∧
      ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    {κ' : ℝ} (hκ' : decay₀ ≤ κ') :
    ∑ X ∈ 𝒮, Real.exp (-κ' * size (L * N') X) ≤
      sizeConst * count₀ * L ^ 3 * Real.exp (-(L * (κ' - decay₀ - 1)) * size N' Y) := by
  have hc : 0 ≤ sizeConst * count₀ * (L : ℝ) ^ 3 := by
    rw [sizeConst, count₀]
    positivity
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hsY := size_nonneg (N := N') Y
  refine (sum_exp_neg_mul_size_coarse_le_sub_one Y 𝒮 h𝒮 hκ').trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc)
  nlinarith

end AbelianGauge.Polymer

/-! ### The counterterm bounds with the constants of [RN1] -/

namespace AbelianGauge.Extraction

open Polymer ExteriorAlgebra

variable {G V s : Type*} [Fintype G] [LinearOrder G] [Fintype V] [Fintype s] {N : ℕ}
  {cube : V → (Fin 3 → ZMod N)} {ψ ψb : V × s → G} {w : G → ℝ}

/-- **The vacuum counterterm bound** ([RN1, eq:rg-counterterm-bounds]) on the wall-connected
polymers of the torus with the linear size `d_M`: for `κ ≥ κ₀ = 54 log 72`,
`‖E₀(X)‖ ≤ B e^{-κ d_M(X)}` and `Vol(X) ≥ V₀` (`= M³`), `|ε_v(□)| ≤ K₀ B / V₀`. -/
theorem norm_vacuumCounterterm_le_count₀ (hw : 0 ≤ w)
    {𝒮 : Finset (Finset (Fin 3 → ZMod N))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {ν : ℝ}
    (E₀ : Finset (Fin 3 → ZMod N) → ExteriorAlgebra ℂ (G → ℂ)) {V₀ B κ : ℝ} (hV₀ : 0 < V₀)
    (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤
      B * Real.exp (-κ * size N X)) (hB0 : 0 ≤ B) (hκ : decay₀ ≤ κ) (q : Fin 3 → ZMod N) :
    ‖vacuumCounterterm cube 𝒮 ν E₀ q‖ ≤ count₀ * B / V₀ :=
  norm_vacuumCounterterm_le hw E₀ hV₀ hvol (size N) hB hB0 q
    (sum_exp_neg_mul_size_le q _ (fun X hX ↦ ⟨(mem_filter.1 hX).2,
      h𝒮 X (mem_filter.1 hX).1⟩) hκ)

/-- **The mass counterterm bound** ([RN1, eq:rg-counterterm-bounds]) on the wall-connected
polymers of the torus: `∑ |M_{ββ'}| ≤ K₀ B / (V₀ h²)` for `κ ≥ κ₀`. -/
theorem sum_norm_massCounterterm_le_count₀ (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (hw : 0 ≤ w) {h : ℝ}
    (hψw : ∀ a, w (ψ a) = h) (hψbw : ∀ a, w (ψb a) = h) (hh : 0 < h)
    {𝒮 : Finset (Finset (Fin 3 → ZMod N))}
    (h𝒮 : ∀ X ∈ 𝒮, ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {ν : ℝ}
    (hν : 0 < ν) (σ : Finset (Fin 3 → ZMod N) → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (E₀ : Finset (Fin 3 → ZMod N) → ExteriorAlgebra ℂ (G → ℂ))
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {V₀ B κ : ℝ} (hV₀ : 0 < V₀)
    (hvol : ∀ X ∈ 𝒮, V₀ ≤ polymerVolume cube ν X)
    (hB : ∀ X ∈ 𝒮, weightedCoeffNorm (Pi.basisFun ℂ G) w (E₀ X) ≤
      B * Real.exp (-κ * size N X)) (hB0 : 0 ≤ B) (hκ : decay₀ ≤ κ) (q : Fin 3 → ZMod N) :
    ∑ β, ∑ β', ‖massCounterterm cube ψ ψb 𝒮 ν σ E₀ q β β'‖ ≤ count₀ * B / (V₀ * h ^ 2) :=
  sum_norm_massCounterterm_le hψ hψb hdisj hw hψw hψbw hh hν σ hσ E₀ hne hV₀ hvol (size N) hB hB0
    q (sum_exp_neg_mul_size_le q _ (fun X hX ↦ ⟨(mem_filter.1 hX).2,
      h𝒮 X (mem_filter.1 hX).1⟩) hκ)

end AbelianGauge.Extraction
