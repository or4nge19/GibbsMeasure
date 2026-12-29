/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitness
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation

/-!
# The print's average of gauge transformations against the covariant cell sum

NO PRINTED COUNTERPART for the comparison: it is part P1 of the comparison of the lane's
route to T. Bałaban, CMP 99 (1985), 389, Theorems 3.1–3.3 with the print's operators (the print
proves those theorems at its own operators, by the random walk expansions of its Sect. C). The
covariant cell sum `layerCellSumMatrix` (the axial transports of `U` itself from the cell
corner) is ANOTHER OBJECT than the print's `Q'_j(U)`. The constant depends on `d` and, through
`C_ρ`, on the representation; it does not depend on the depth, on `k`, `K`, `N`, `Ω` or `U`.

The print's operator is `Q'_j(U)` of CMP 99 (3.18)–(3.19) (extract A.md:155–159):
`(Q'_j(U) λ)(y) = ∑_{x ∈ B^j(y)} L^{-jd} R(U(Γ^{(j)}_{y,x})) λ(x)`, the contour variable
`U(Γ^{(j)}_{y,x}) = Ū^{j-1}(Γ_{y,x_{j-1}}) ⋯ Ū(Γ_{x_2,x_1}) U(Γ_{x_1,x})` of CMP 98 (1985), 17
(extract C.md:181, the unnumbered sentence before (77); CMP 99 cites "(52), (53)" of CMP 98,
which in the extract are plaquette bounds, B.md:113, :125), `R(X) Y = X Y X⁻¹` (CMP 98 (56)).
On the carrier it is the physical tower average `towerGaugeAverage`, whose trace-orthonormal
coordinates on the cell of a corner are the row of `cellKernelMatrix` of `gaugeAverageKernel` in
the adjoint representation (`Multiscale.towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec`); with
one axial contour the kernel is `ρ(U(Γ^{(j)}_{y,x}))` (`gaugeAverageKernel_axialWord_map`).

* `IsAveragingKernel.exists_norm_cellKernelMatrix_mulVec_sub_le`: an averaging kernel within `δ`
  of the covariant cell sum differs from it on the cell of every corner, after one unitary `W`
  of the cell, by at most `δ ∑_{x ∈ cell} ‖v x‖`;
* `exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`: the print's kernel in
  a unitary representation `ρ` with `‖ρ u - 1‖ ≤ C_ρ ‖u - 1‖`, for every contour family, under
  plaquettes within `ε₀ ℓ(c)⁻²` of `1` near every corner: `δ = C_ρ C_d ε₀`,
  `C_d = 2 d (d + 4 π (d + 1)²)`;
* `exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le`: the print's
  `Q'_j(U)` itself (the physical average, the adjoint representation `R`): on the cell of a
  corner `c` of layer `j`,
  `‖L^{jd} Q'_j(U) ω (c) - W (Q_{cell}(R ∘ U) ω)(c)‖ ≤ C_R C_d ε₀ ∑_{x ∈ cell} ‖ω x‖`;
* `exists_tower_plaquetteHolonomy_le_and_ne_one`: the lattice hypotheses hold together at a
  non-flat background on the finest torus of every tower with a large coarsest side;
* `exists_ne_one_and_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`: the
  comparison assembled at that background (the fundamental representation).

Against the print, said first: the hypothesis is the plaquette bound near the corners, weaker
than CMP 99 (3.35) (a stronger statement); every contour family is allowed (the print's single
axial contour of CMP 98 extract B.md:25–29 is one of them); `R` acts on `selfAdjoint A` with a
trace-orthonormal basis, not on `𝔤` (for `𝔰𝔲(n)` the traceless part is invariant); the coarsest
side satisfies `2 ((2d + 3) L + 1) ≤ L N` (by hand it follows from the torus of side `2 L^m`
of CMP 109 (0.1) at `d = 4`, `L > 11`; not compiled).
-/

@[expose] public section

open Finset Matrix Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **An averaging kernel against the covariant cell sum, on every cell** (NO PRINTED
COUNTERPART: the comparison of the print's averages with the lane's model). If `M` is an
averaging kernel within `δ` of the covariant cell sum (`IsAveragingKernel`), then on the cell of
every corner `c` there is one unitary `W` such that for every field `v`
`‖(M v)(c) - W (Q v)(c)‖ ≤ δ ∑_{x ∈ cell c} ‖v x‖`, `Q = layerCellSumMatrix` the axial cell
sum. -/
theorem IsAveragingKernel.exists_norm_cellKernelMatrix_mulVec_sub_le {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼), ∀ v : (ι → ZMod n) × κ → ℂ,
      ‖euclideanField (cellKernelMatrix L k Ω M *ᵥ v) c -
          (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c)‖ ≤
        δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ := by
  obtain ⟨W, hW⟩ := hM.near c hc
  refine ⟨W, fun v ↦ ?_⟩
  have h1 : euclideanField (cellKernelMatrix L k Ω M *ᵥ v) c =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M c x (euclideanField v x) := by
    ext i
    exact cellKernelMatrix_mulVec v c i
  have h2 : euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField v x) := by
    rw [← cellKernelMatrix_layerTransport]
    ext i
    exact cellKernelMatrix_mulVec v c i
  rw [h1, h2, map_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
  have hx' : layerCorner L k Ω x = c := (mem_filter.1 hx).2
  have e : M c x (euclideanField v x) - (W : 𝔼 →L[ℂ] 𝔼)
      (((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v x)) =
      (M c x - (W : 𝔼 →L[ℂ] 𝔼) *
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼))
          (euclideanField v x) := rfl
  rw [e]
  exact ((M c x - _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hW x hx') (norm_nonneg _))

/-- **The print's gauge-average kernel against the covariant cell sum, in a representation**
(NO PRINTED COUNTERPART for the comparison; the kernel is that of T. Bałaban, CMP 99 (1985), 389,
(3.19), in the representation `ρ` and for every contour family `F`). Under the hypotheses of
`isAveragingKernel_gaugeAverageKernel_map` (plaquettes within `ε₀ ℓ(c)⁻²` of `1` near every
corner, `ε₀` small, the coarsest side `N` large), on the cell of every corner `c` some unitary `W`
has `‖(Q'_ρ v)(c) - W (Q(ρ ∘ U) v)(c)‖ ≤ C_ρ C_d ε₀ ∑_{x ∈ cell c} ‖v x‖` for every `v`,
`Q'_ρ` the cell matrix of the represented contour frames and `Q` the axial cell sum of the
represented field; `C_d = 2 d (d + 4 π (d + 1)²)`. -/
theorem exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le
    {B : Type*} [CStarAlgebra B] (ρ : unitary B →* unitary (𝔼 →L[ℂ] 𝔼)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ) (hρ : ∀ u : unitary B, ‖(ρ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cρ * ‖(u : B) - 1‖)
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {o : List ι} {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2)
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c) :
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼), ∀ v : (ι → ZMod (towerSize L N K)) × κ → ℂ,
      ‖euclideanField (cellKernelMatrix L k Ω
            (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) *ᵥ v) c -
          (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω (ρ ∘ U) *ᵥ v) c)‖ ≤
        Cρ * (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ :=
  (isAveragingKernel_gaugeAverageKernel_map ρ hCρ hρ hF hgeom hkK hL hN ho ho' hε₀ hC
    hU).exists_norm_cellKernelMatrix_mulVec_sub_le hc

/-- **The print's average of gauge transformations against the covariant cell sum** (NO PRINTED
COUNTERPART for the comparison; the operator is `Q'_j(U)` of T. Bałaban, CMP 99 (1985), 389,
(3.18)–(3.19), the physical tower average `towerGaugeAverage` for every contour family, with the
adjoint action `R(X) Y = X Y X⁻¹` of CMP 98 (1985), 17, (56), in the coordinates of a
trace-orthonormal basis `b` of `selfAdjoint A`). Under plaquettes within `ε₀ ℓ(c)⁻²` of `1` near
every corner (weaker than CMP 99 (3.35)), `ε₀` small and the coarsest side `N` large, on the
cell of every corner `c` of layer `j` some unitary `W` has, for every `ω`,
`‖L^{jd} Q'_j(U) ω (c) - W (Q(R ∘ U) ω)(c)‖ ≤ C_R C_d ε₀ ∑_{x ∈ cell c} ‖ω x‖`, `Q` the axial
cell sum of the represented field (the lane's model, ANOTHER OBJECT),
`C_R = 4 ∑_{a,a'} ‖τ‖ ‖b a‖ ‖b a'‖`, `C_d = 2 d (d + 4 π (d + 1)²)`: independent of the depth. -/
theorem exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le
    {A : Type*} [CStarAlgebra A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {o : List ι} {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2)
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c) :
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼), ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ‖((L : ℝ) ^ (Fintype.card ι * layer k Ω c)) • WithLp.toLp 2 (fun a ↦
            (b.repr (towerGaugeAverage F U (K - layer k Ω c) ω
              (towerIndex L N K (K - layer k Ω c) c)) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω
            (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ
              (fun p ↦ (b.repr (ω p.1) p.2 : ℂ))) c)‖ ≤
        (4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          (2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) * ε₀) *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
            ‖euclideanField (fun p ↦ (b.repr (ω p.1) p.2 : ℂ)) x‖ := by
  obtain ⟨W, hW⟩ := exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le
    (selfAdjoint.adjointColour b τ hτ hb)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hF hgeom hkK hL hN ho ho'
    hε₀ hC hU hc
  refine ⟨W, fun ω ↦ ?_⟩
  have h := towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec b τ hτ hb hF hgeom hkK U hc ω
  have hpos : ((L : ℝ) ^ (Fintype.card ι * layer k Ω c)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [h, smul_smul, mul_inv_cancel₀ hpos, one_smul]
  exact hW _

omit [DecidableEq κ] in
/-- **The lattice hypotheses of the comparison hold together at a non-flat background** (a
witness; ONE LAYER: every domain the whole torus, degenerate in the layers; a central `U(1)`
background in the fundamental representation, on which the adjoint representation acts
trivially). For `L ≥ 2` and directions `μ₀ < ν₀` there is `N₀` such that for every coarsest side
`N ≥ N₀` and every depth `k ≤ K` some field on the finest torus `(ℤ/L^K N)^ι` of the tower has:
the uniform geometry, `2 ((2d + 3) L + 1) ≤ L N`, the smallness `432 (π (d+1)(2d+3))² ε₀ ≤ 1/3`
at `ε₀ = 4π / N²`, every plaquette within `ε₀ ℓ(c)⁻²` of `1` near every corner, and its
plaquette at the origin in the plane `(μ₀, ν₀)` not `1`. -/
theorem exists_tower_plaquetteHolonomy_le_and_ne_one [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ [NeZero N] (K k : ℕ), k ≤ K →
      ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼),
        IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) ∧
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N ∧
        432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
            (4 * π / (N : ℝ) ^ 2) ≤ 1 / 3 ∧
        (∀ c, layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c = c →
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L *
            layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            4 * π / (N : ℝ) ^ 2 /
              layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c ^ 2) ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt
    (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (4 * π) * 3)
  refine ⟨max m (4 * Fintype.card ι + 8), fun N hN _ K k hkK ↦ ?_⟩
  have hNm : m ≤ N := le_of_max_le_left hN
  have hNd : 4 * Fintype.card ι + 8 ≤ N := le_of_max_le_right hN
  have hL1 : 1 ≤ L := by omega
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hM : 3 ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact le_trans (by omega) (Nat.le_mul_of_pos_left N (pow_pos (by omega) K))
  have hLk : ((L : ℝ) ^ k) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h1 hkK) 2
  have e : 4 * π / (N : ℝ) ^ 2 * ((towerSize L N K : ℕ) : ℝ) ^ 2 =
      4 * π * ((L : ℝ) ^ K) ^ 2 := by
    rw [towerSize_eq, Nat.cast_mul, Nat.cast_pow, mul_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 hN0)]
    ring
  have hκ : 4 * π * ((L : ℝ) ^ k) ^ 2 ≤ 4 * π / (N : ℝ) ^ 2 * ((towerSize L N K : ℕ) : ℝ) ^ 2 := by
    rw [e]
    exact mul_le_mul_of_nonneg_left hLk (by positivity)
  obtain ⟨U, hU, hne⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) hM hμν hL1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (k := k) hκ
  refine ⟨U, isMultiscaleGeometry_const_univ hL1 ?_, ?_, ?_, fun c _ p _ ↦ ?_, hne⟩
  · rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  · nlinarith [Nat.mul_le_mul_left L hNd]
  · have hmN : (m : ℝ) ≤ N := by exact_mod_cast hNm
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ hN2]
    linarith
  · refine (hU p).trans_eq ?_
    simp only [layerScale, layer_const_univ]

/-- **The comparison at a non-flat background** (NO PRINTED COUNTERPART; the assembled instance
of `exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le` in the fundamental
representation at the background of `exists_tower_plaquetteHolonomy_le_and_ne_one`: ONE LAYER,
a central `U(1)` background). For `L ≥ 2` there is `N₀` such that for every `N ≥ N₀` and every
depth `k ≤ K` some field with a plaquette `≠ 1` has, for every complete order `o`, every contour
family and every corner `c`, a unitary `W` with
`‖(Q'_U v)(c) - W (Q(U) v)(c)‖ ≤ C_d (4π / N²) ∑_{x ∈ cell c} ‖v x‖` for every `v`. -/
theorem exists_ne_one_and_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le
    [Nonempty κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ [NeZero N] (K k : ℕ), k ≤ K →
      ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼),
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
        ∀ c, layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c = c →
        ∃ W : unitary (𝔼 →L[ℂ] 𝔼), ∀ v : (ι → ZMod (towerSize L N K)) × κ → ℂ,
          ‖euclideanField (cellKernelMatrix L k
                (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
                (gaugeAverageKernel L N K F k
                  (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U) *ᵥ v) c -
              (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k
                (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U *ᵥ v) c)‖ ≤
            2 * Fintype.card ι * (Fintype.card ι + 4 * π * (Fintype.card ι + 1) ^ 2) *
                (4 * π / (N : ℝ) ^ 2) *
              ∑ x ∈ univ.filter (fun x ↦
                layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x = c),
                ‖euclideanField v x‖ := by
  obtain ⟨N₀, hN₀⟩ := exists_tower_plaquetteHolonomy_le_and_ne_one (κ := κ) hL hμν
  refine ⟨N₀, fun N hN _ K k hkK ↦ ?_⟩
  obtain ⟨U, hgeom, hN', hC, hU, hne⟩ := hN₀ N hN K k hkK
  refine ⟨U, hne, fun o ho ho' F hF c hc ↦ ?_⟩
  exact (isAveragingKernel_gaugeAverageKernel hF hgeom hkK hL hN' ho ho' (by positivity) hC
    hU).exists_norm_cellKernelMatrix_mulVec_sub_le hc

end LatticeGauge.Multiscale
