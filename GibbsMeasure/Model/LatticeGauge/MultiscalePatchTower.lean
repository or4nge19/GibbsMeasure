/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchSlice

/-!
# The covariant multiscale slice on the tori of the print (no volume hypothesis)

NO PRINTED COUNTERPART: an internal step of the lane's route to CMP 99b Theorems 3.1–3.3, which
the print proves by the random walk expansions of its Sect. C (T. Bałaban, CMP 99 (1985), 389).
AGAINST THE PRINT'S SETTING, FIRST (as for
`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette`): the
averages are ANOTHER OBJECT than the print's `Q_j(U)`, `Q'_j(U)` ((3.19)–(3.21); the main term
(125) of CMP 98 (124) only), not a weaker one; the first domain is the whole torus (no Dirichlet
condition on the complement of `Ω₀`); the fields take values in a general space on which `U`
acts, in place of the Lie algebra with the adjoint action; the separation
`ϱ ≥ max (sliceSeparation d L, 2 (d + 3) L)` in place of `M ≥ M₁`; the hypothesis on the
background is the plaquettes only, `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` with `c(d, L) κ₀² ≤ 1/2`, a WEAKER
hypothesis than (3.35) (a stronger statement in that respect).

**The volume hypothesis `4 L^k ≤ n` is the print's torus.** CMP 109 (1987), 249, (0.1) takes the
torus `-L_μ ≤ x_μ ≤ L_μ`, `L_μ = L^m` with `m` a positive integer and `L` odd, `> 11`, at spacing
`L^{-K}`: at depth `k ≤ K` its coarse torus has side `2 L^{m + K - k} ≥ 2 L`, and on the fine torus
`n = 2 L^{m + K}` of that tower `4 L^k ≤ n` holds (`four_mul_pow_le_towerSize`, `k < m + K`). On the
tower `(ℤ/2 L^q)^ι` of the owed representation it fails exactly at the top level `k = q`, the
coarse torus of side `2` (`four_mul_pow_le_towerSize_two_iff`), and the representation's levels
`k` have `m_𝕋 + k ≤ q`, `m_𝕋 ≥ 11` ((H5), `BalabanParameters.add_le_of_volumeFloor_add_le`), so
they never reach it.

* `four_mul_pow_le_towerSize`, `four_mul_pow_le_towerSize_two_iff`: the volume condition on the
  tower;
* `exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize`:
  the slice on every torus `(ℤ/L^q N)^ι`, `N ≥ 2`, at every depth `k < q` (the tori of CMP 109
  (0.1) at `N = 2`, `q = m + K`, `k ≤ K`), with no volume hypothesis;
* `exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_volumeFloor`:
  the slice at the levels `k` of the owed representation on `(ℤ/2 L^q)^ι` ((H5): `m_𝕋(y) + k ≤ q`).
* `exists_twoLayer_plaquetteHolonomy_and_ne_one`, `exists_mul_pi_div_pow_sq_sq_le`,
  `exists_twoLayer_joint`, `exists_twoLayer_forall_exists_sum_div_norm_sub_torusDiffMatrix_sq_le`:
  a joint instance of all the hypotheses on `(ℤ/2 L^q)^ι` with two
  layers (`Ω j = univ` below `k`, `Ω k` one block) and a non-flat (central `U(1)`) background.

Every constant depends on `d` and `L` only (not on the colour space).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

/-! ### The volume condition on the tower -/

/-- **The volume condition of the slice holds below the top of every tower of coarse side at least
`2`**: for `L ≥ 2`, `N ≥ 2` and `k < q`, `4 L^k ≤ L^q N = towerSize L N q`. -/
theorem four_mul_pow_le_towerSize {L N k q : ℕ} (hL : 2 ≤ L) (hN : 2 ≤ N) (hkq : k < q) :
    4 * L ^ k ≤ towerSize L N q := by
  rw [towerSize_eq]
  have h1 : L ^ (k + 1) ≤ L ^ q := Nat.pow_le_pow_right (by omega) hkq
  have h2 : 2 * L ^ k ≤ L ^ (k + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hL le_rfl
  have h3 : 2 * L ^ q ≤ L ^ q * N := by
    rw [mul_comm]
    exact Nat.mul_le_mul le_rfl hN
  calc 4 * L ^ k = 2 * (2 * L ^ k) := by ring
    _ ≤ 2 * L ^ q := Nat.mul_le_mul le_rfl (h2.trans h1)
    _ ≤ L ^ q * N := h3

/-- **On the tower of coarse side `2` the volume condition excludes exactly the top level**: for
`L ≥ 2`, `4 L^k ≤ 2 L^q = towerSize L 2 q` iff `k < q`. At `k = q` the coarse torus is
`(ℤ/2)^ι`, below the tori of CMP 109 (0.1) (coarse side `2 L^m ≥ 2 L`, `m ≥ 1`). -/
theorem four_mul_pow_le_towerSize_two_iff {L k q : ℕ} (hL : 2 ≤ L) :
    4 * L ^ k ≤ towerSize L 2 q ↔ k < q := by
  refine ⟨fun h ↦ ?_, fun h ↦ four_mul_pow_le_towerSize hL le_rfl h⟩
  by_contra hkq
  have h1 : L ^ q ≤ L ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := Nat.one_le_pow q L (by omega)
  rw [towerSize_eq] at h
  omega

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The slice on the tori of the print -/

/-- **The covariant multiscale slice on the tori of the print, with no volume hypothesis** (NO
PRINTED COUNTERPART: an internal step of the lane's route to CMP 99b Theorems 3.1–3.3. AGAINST THE
PRINT'S SETTING, FIRST: the averages are ANOTHER OBJECT than CMP 99 (3.19)–(3.21); the first domain
is the whole torus; a general space with an action in place of the Lie algebra with the adjoint
action; the separation `ϱ ≥ max (sliceSeparation d L, 2 (d + 3) L)` in place of `M ≥ M₁`; the
hypothesis on the background is the plaquettes only, `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` with
`2 d⁴ L⁴ κ₀² ≤ 1/2` and `c(d, L) κ₀² ≤ 1/2`, `c` explicit, WEAKER than (3.35)). The statement of
`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette` on the
torus `n = L^q N`, `N ≥ 2`, at every depth `k < q`: CMP 109 (1987), 249, (0.1) has `N = 2`,
`q = m + K` with `m ≥ 1` and depths `k ≤ K`. The volume hypothesis `4 L^k ≤ n` is derived
(`four_mul_pow_le_towerSize`). The excluded top level `k = q` of `N = 2` (coarse side `2`) is
outside the print. For every `1`-form `v` there is a gauge function `w` with vanishing covariant
cell sums and
`∑ ℓ⁻² ‖v - D_U w‖² ≤ 4 K max(1, a⁻¹) (‖C(U) (v - D_U w)‖² + lineAverageEnergy U a (v - D_U w))`,
`K = 72 · 3^d K_g ā L² K_p`, a constant of `d` and `L` only. A joint instance of the hypotheses
with two layers and a non-flat background on `(ℤ/2 L^q)^ι`, with the conclusion, is
`exists_twoLayer_forall_exists_sum_div_norm_sub_torusDiffMatrix_sq_le`. -/
theorem exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize
    {N q : ℕ} (hn : n = towerSize L N q) (hN : 2 ≤ N) (hkq : k < q)
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        4 * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
              (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w)) :=
  exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette
    hgeom hL2 (by rw [hn]; exact four_mul_pow_le_towerSize hL2 hN hkq)
    ho ho' hsep hϱ hϱ' hκ₀ hU hsmall habs ha v

/-- **The covariant multiscale slice at the levels of the owed representation** (NO PRINTED
COUNTERPART, and AGAINST THE PRINT'S SETTING, FIRST: the items of
`exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize`).
On the torus `(ℤ/2 L^q)^ι` of `IsBalabanRepresentation`, the level-`k` clause is asserted only when
`m_𝕋(x_j) + j ≤ q` for `j ≤ k` ((H5), [CA] L56514–56522; `volumeFloor = 11 + m' + log_L R`). Under
`m_𝕋(y) + k ≤ q` the slice holds at depth `k` with no volume hypothesis, since `k + 11 ≤ q`. -/
theorem exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_volumeFloor
    (𝔭 : BalabanParameters) {q : ℕ} {y : ℝ} (hn : n = towerSize L 2 q)
    (hH5 : 𝔭.volumeFloor L y + k ≤ q)
    (hgeom : IsMultiscaleGeometry L k Ω) (hL2 : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (hϱ' : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2)
    (habs : (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2)
    {a : ℝ} (ha : 0 < a) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) ∧
      ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        4 * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
              (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
            lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w)) :=
  exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize hn le_rfl
    (by have := 𝔭.add_le_of_volumeFloor_add_le hH5; omega) hgeom hL2
    ho ho' hsep hϱ hϱ' hκ₀ hU hsmall habs ha v

/-! ### A joint instance with two layers -/

omit [DecidableEq κ] in
/-- **A two-layer instance of the hypotheses on the tower of the owed representation**
(non-degenerate in the layers; a non-flat background): on `(ℤ/2 L^q)^ι`, `L ≥ 2`, at depth `k`,
`1 ≤ k < q`, with directions `μ₀ < ν₀`, the domains `Ω j = univ` for `j < k` and `Ω k` the block of
side `L^k` at the origin (CMP 99 (1985), 75, (1.3)–(1.4), which admits domains equal to the torus)
form a multiscale geometry separated at every `ϱ` (vacuously: `Ω j` is the torus below `k`) with
two layers (`k` at the origin, `k - 1` at the site `(L^k, …, L^k)`); the volume condition holds;
and the constant curvature field of one flux quantum in the plane `(μ₀, ν₀)` (a central `U(1)`
background) has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at `κ₀ = π / L^{2(q - k)}`, its plaquette at the origin
not `1`. -/
theorem exists_twoLayer_plaquetteHolonomy_and_ne_one [Nonempty κ] [NeZero L] (hL : 2 ≤ L)
    (hk : 1 ≤ k) {q : ℕ} (hkq : k < q) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (ϱ : ℝ) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
      (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
      IsMultiscaleGeometry L k Ω ∧ 4 * L ^ k ≤ towerSize L 2 q ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))).dist x y : ℝ)) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L 2 q)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 / layerScale L k Ω p.site ^ 2) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      layer k Ω 0 = k ∧ layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 := by
  have hL0 : 0 < L := by omega
  have hLk : L ^ k < towerSize L 2 q := by
    rw [towerSize_eq]
    have h1 : L ^ k ≤ L ^ q := Nat.pow_le_pow_right hL0 hkq.le
    have h2 := Nat.one_le_pow k L hL0
    omega
  have hM3 : 3 ≤ towerSize L 2 q := by
    have h1 : L ^ 1 ≤ L ^ k := Nat.pow_le_pow_right hL0 hk
    rw [pow_one] at h1
    omega
  set Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)) := fun j ↦
    if j < k then univ else univ.filter (fun x ↦ blockCorner L k x = 0) with hΩ
  have hΩlt : ∀ j, j < k → Ω j = univ := fun j hj ↦ by simp [hΩ, hj]
  have hΩk : Ω k = univ.filter (fun x ↦ blockCorner L k x = 0) := by simp [hΩ]
  have hA : (0 : ℝ) < (L : ℝ) ^ (q - k) := pow_pos (by exact_mod_cast hL0) _
  have hMr : ((towerSize L 2 q : ℕ) : ℝ) = (L : ℝ) ^ k * (L : ℝ) ^ (q - k) * 2 := by
    rw [towerSize_eq, ← pow_add, Nat.add_sub_of_le hkq.le]
    norm_num
  have e : Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 * ((L : ℝ) ^ k * (L : ℝ) ^ (q - k) * 2) ^ 2 =
      4 * Real.pi * ((L : ℝ) ^ k) ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_pos hA 2).ne']
    ring
  have hκ : 4 * Real.pi * ((L : ℝ) ^ k) ^ 2 ≤
      Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 * ((towerSize L 2 q : ℕ) : ℝ) ^ 2 := by
    rw [hMr]
    exact e.ge
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) hM3 hμν hL0 Ω hκ
  have hb0 : blockCorner L k (0 : ι → ZMod (towerSize L 2 q)) = 0 := by
    funext μ
    simp [blockCorner]
  have hb1 : blockCorner L k (fun _ : ι ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) ≠ 0 := by
    intro h
    have h1 : (blockCorner L k (fun _ : ι ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) μ₀).val =
        L ^ k / L ^ k * L ^ k := by
      rw [val_blockCorner]
      exact congrArg (· / L ^ k * L ^ k) (ZMod.val_natCast_of_lt hLk)
    rw [h, Pi.zero_apply, ZMod.val_zero, Nat.div_self (pow_pos hL0 k), one_mul] at h1
    exact (pow_pos hL0 k).ne' h1.symm
  have hl0 : layer k Ω 0 = k := by
    unfold layer
    refine Nat.findGreatest_eq_iff.2 ⟨le_rfl, fun _ ↦ ?_, fun n hn hnk ↦ absurd hnk (by omega)⟩
    rw [hΩk]
    simpa using hb0
  have hl1 : layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 := by
    unfold layer
    refine Nat.findGreatest_eq_iff.2 ⟨by omega, fun _ ↦ ?_, fun n hn hnk ↦ ?_⟩
    · rw [hΩlt (k - 1) (by omega)]
      exact mem_univ _
    · have hnk' : n = k := by omega
      rw [hnk', hΩk]
      simpa using hb1
  refine ⟨Ω, U, ⟨by omega, ?_, fun j _ hj ↦ ?_, fun j _ hjk x y hxy hx ↦ ?_⟩,
    four_mul_pow_le_towerSize hL le_rfl hkq, fun j _ hj x hx ↦ ?_, hU, hne, hl0, hl1⟩
  · rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkq.le) 2
  · rw [hΩlt j (by omega)]
    exact subset_univ _
  · by_cases h : j < k
    · rw [hΩlt j h]
      exact mem_univ y
    · have hjk' : j = k := by omega
      rw [hjk'] at hxy hx ⊢
      rw [hΩk] at hx ⊢
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [← hxy]
      exact hx
  · exact absurd (by rw [hΩlt j (by omega)]; exact mem_univ x) hx

/-- **The smallness hypotheses hold high enough on the tower**: for `L ≥ 2` and every constant `c`
there is `m₀` with `c (π / L^{2m})² ≤ 1/2` for every `m ≥ m₀` (the hypotheses `hsmall`, `habs` of
the slice at `κ₀ = π / L^{2(q - k)}` once `q - k ≥ m₀`). -/
theorem exists_mul_pi_div_pow_sq_sq_le (hL : 2 ≤ L) (c : ℝ) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → c * (Real.pi / ((L : ℝ) ^ m) ^ 2) ^ 2 ≤ 1 / 2 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 * |c| * Real.pi ^ 2) hL1
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ hL1.le
  have hXm : (L : ℝ) ^ m₀ ≤ (L : ℝ) ^ m := pow_le_pow_right₀ hL1.le hm
  have hX0 : (0 : ℝ) < (L : ℝ) ^ m := by linarith
  have hXX : (L : ℝ) ^ m ≤ (((L : ℝ) ^ m) ^ 2) ^ 2 := by
    calc (L : ℝ) ^ m = (L : ℝ) ^ m * 1 := (mul_one _).symm
      _ ≤ (L : ℝ) ^ m * ((L : ℝ) ^ m) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hX1) hX0.le
      _ = (((L : ℝ) ^ m) ^ 2) ^ 2 := by ring
  have hq : (Real.pi / ((L : ℝ) ^ m) ^ 2) ^ 2 ≤ Real.pi ^ 2 / (L : ℝ) ^ m := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hX0]
    exact mul_le_mul_of_nonneg_left hXX (by positivity)
  have hc : c * (Real.pi / ((L : ℝ) ^ m) ^ 2) ^ 2 ≤ |c| * (Real.pi ^ 2 / (L : ℝ) ^ m) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hq (abs_nonneg c))
  have h2 : 2 * |c| * Real.pi ^ 2 ≤ (L : ℝ) ^ m := hm₀.le.trans hXm
  have h3 : |c| * (Real.pi ^ 2 / (L : ℝ) ^ m) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hX0]
    linarith
  linarith

omit [DecidableEq κ] in
/-- **A joint instance of all the hypotheses of the slice on the tori of the print, with two layers
and a non-flat background** (non-degenerate in the layers): for `L ≥ 2`, `1 ≤ k` and directions
`μ₀ < ν₀` there is a level `q > k` of the tower `(ℤ/2 L^q)^ι` (the tori of CMP 109 (0.1)) with
domains `Ω` of two layers, a complete list `o` without repetitions, a separation `ϱ`, a `κ₀ ≥ 0`
and a non-flat (central `U(1)`) background `U` at which every hypothesis of
`exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize` holds
(also the volume hypothesis `4 L^k ≤ 2 L^q`, on the torus `(ℤ/2 L^q)^ι` of CMP 109 (0.1)): the
geometry, the separation (hsep holds vacuously: `Ω j` is the torus below `k`), both lower bounds on
`ϱ`, the plaquettes (central background),
`hsmall` and `habs`. -/
theorem exists_twoLayer_joint [Nonempty κ] [NeZero L] (hL : 2 ≤ L) (hk : 1 ≤ k) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) :
    ∃ q, k < q ∧ ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q))) (o : List ι) (ϱ κ₀ : ℝ)
      (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
      IsMultiscaleGeometry L k Ω ∧ 4 * L ^ k ≤ towerSize L 2 q ∧ o.Nodup ∧ (∀ μ, μ ∈ o) ∧
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))).dist x y : ℝ)) ∧
      sliceSeparation (Fintype.card ι) L ≤ ϱ ∧ 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ ∧
      0 ≤ κ₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L 2 q)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) ∧
      2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * κ₀ ^ 2 ≤ 1 / 2 ∧
      (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
            layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
          ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
            24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
        12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
              (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
              (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
                192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
            256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * κ₀ ^ 2 ≤ 1 / 2 ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      layer k Ω 0 = k ∧ layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 := by
  obtain ⟨m₁, hm₁⟩ := exists_mul_pi_div_pow_sq_sq_le hL
    (2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4)
  obtain ⟨m₂, hm₂⟩ := exists_mul_pi_div_pow_sq_sq_le hL
    (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
            layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
            (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
          ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
            24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
        12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
              (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
              (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
                192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
            256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
              (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)))
  obtain ⟨Ω, U, hgeom, h4, hsep, hU, hne, hl0, hl1⟩ :=
    exists_twoLayer_plaquetteHolonomy_and_ne_one (κ := κ) hL hk
      (q := k + (max m₁ m₂ + 1)) (by omega) hμν
      (max (sliceSeparation (Fintype.card ι) L) (2 * ((Fintype.card ι : ℝ) + 3) * L))
  refine ⟨k + (max m₁ m₂ + 1), by omega, Ω, (univ : Finset ι).toList,
    max (sliceSeparation (Fintype.card ι) L) (2 * ((Fintype.card ι : ℝ) + 3) * L),
    Real.pi / ((L : ℝ) ^ (k + (max m₁ m₂ + 1) - k)) ^ 2, U, hgeom, h4,
    (univ : Finset ι).nodup_toList, fun μ ↦ mem_toList.2 (mem_univ μ), hsep, le_max_left _ _,
    le_max_right _ _, by positivity, hU, hm₁ _ (by omega), hm₂ _ (by omega), hne, hl0, hl1⟩

/-- **The slice at a non-degenerate joint instance, assembled** (NO PRINTED COUNTERPART; AGAINST
THE PRINT'S SETTING: the items of
`exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize`): for
`L ≥ 2`, `1 ≤ k`, `a > 0` and directions `μ₀ < ν₀` there are a level `q > k` of the tower
`(ℤ/2 L^q)^ι`, domains `Ω` with two layers (hsep holds vacuously), a complete list `o` without
repetitions and a non-flat central `U(1)` background `U` (both smallness conditions met) at which
the conclusion of the slice holds: every `1`-form `v` has a gauge function `w` with vanishing
covariant cell sums and `∑ ℓ⁻² ‖v - D_U w‖² ≤ 4 K max(1, a⁻¹) (‖C(U) (v - D_U w)‖² +
lineAverageEnergy U a (v - D_U w))`. -/
theorem exists_twoLayer_forall_exists_sum_div_norm_sub_torusDiffMatrix_sq_le [Nonempty κ]
    [NeZero L] (hL : 2 ≤ L) (hk : 1 ≤ k) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ q, k < q ∧ ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q))) (o : List ι)
      (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      layer k Ω 0 = k ∧ layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 ∧
      ∀ v : ((ι → ZMod (towerSize L 2 q)) × ι) × κ → ℂ,
          ∃ w : (ι → ZMod (towerSize L 2 q)) × κ → ℂ,
          (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
            ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (euclideanField w x) = 0) ∧
          ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
            4 * (72 * 3 ^ Fintype.card ι *
              layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
              (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
              (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ *
              (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
                  (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
                lineAverageEnergy univ o L k Ω U a (v - torusDiffMatrix U *ᵥ w))
        := by
  obtain ⟨q, hkq, Ω, o, ϱ, κ₀, U, hgeom, -, ho, ho', hsep, hϱ, hϱ', hκ₀, hU, hsmall, habs, hne,
    hl0, hl1⟩ := exists_twoLayer_joint (κ := κ) hL hk hμν
  exact ⟨q, hkq, Ω, o, U, hne, hl0, hl1, fun v ↦
    exists_sum_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_of_plaquette_towerSize
      (n := towerSize L 2 q) rfl le_rfl hkq hgeom hL ho ho' hsep hϱ hϱ' hκ₀ hU hsmall habs ha v⟩

end Multiscale

end LatticeGauge
