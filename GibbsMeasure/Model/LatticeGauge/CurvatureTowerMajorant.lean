/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantTower
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuation

/-!
# The tower majorant at the constant curvature backgrounds

The plaquettes of a field along a generator `exp (i B_{θ,c} t₀)` all equal
`exp (i (θ(e_μ, e_ν) - θ(e_ν, e_μ)) t₀)` (`plaquetteHolonomy_lineField_linearCurvatureField`; on
the torus, for the field with transition functions under flux quantization,
`plaquetteHolonomy_lineField_torusCurvatureField`), so the averaged field of level `j` of the
background `U_s = exp (i T_{sθ, sc, 0} t₀)` (`curvatureBackground`), a constant curvature field of
curvature `(L²)^{K-j} s θ` (`levelFieldN_lineField_torusCurvatureField`), has plaquettes within
`a_j = (L²)^{K-j} |s| Θ ‖t₀‖` of `1`, `Θ` a bound on the curvatures
`|θ(e_μ, e_ν) - θ(e_ν, e_μ)|`. In units of the scales `σ_j = L^{-j}` this is `a_j = κ σ_j²`,
`κ = |s| Θ ‖t₀‖ L^{2K}` the curvature in units of the coarsest scale.

* `exists_curvatureBackground_tower_bounds` (M2 at `U_s`): there are `C`, `κ₀ > 0`, depending on
  `d`, `L` and `A` only, such that for `κ ≤ κ₀` and `s θ` flux quantized on the finest torus the
  linearised averages `Q_i(U_s)` satisfy the bounds of the covariant curl-aware norm at the
  averaged backgrounds with the constant `exp ((C_S / L + C κ) / (L - 1))`, **uniformly in `K`,
  `i` and the volume** (the loops of the averages are within `π` by `abs_loopFlux_le`, and those
  of every level near `1` by `towerLoopsNear_of_plaquettes`).
* `exists_nonflat_curvatureBackground`: **the hypotheses are not vacuous**: for every `κ₀ > 0`
  there is `N₀` such that for every `N ≥ N₀` and **every depth `K`** the background of curvature
  `2π / (L^K N)²` in a coordinate plane (`t₀ = 1`) satisfies them, with `κ = 2π / N²`, and has a
  plaquette holonomy `≠ 1`. The flux through each coordinate `2`-torus of the finest torus is then
  `2π`, the minimal Dirac flux.
* `Abelian.exists_link_not_near_of_constant_flux`: **no gauge makes every link near `1` under a
  nonzero constant flux** on a finite lattice, which is why the majorants at these backgrounds are
  stated in the covariant norm (`CovariantCurlNorm`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### The plaquettes of the constant curvature fields -/

section Plaquette

omit [Fintype ι] in
/-- **The plaquettes of `exp (i B_{θ,c} t₀)`** on `ℤ^ι` are
`exp (i (θ(e_μ, e_ν) - θ(e_ν, e_μ)) t₀)`. -/
theorem plaquetteHolonomy_lineField_linearCurvatureField (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (p : LatticePlaquette (ι → ℤ) ι) :
    plaquetteHolonomy (Pi.single · 1) (lineField t₀ (linearCurvatureField θ c)) p =
      selfAdjoint.expUnitary ((θ (Pi.single p.dir1 1) (Pi.single p.dir2 1) -
        θ (Pi.single p.dir2 1) (Pi.single p.dir1 1)) • t₀) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_lineField, plaquetteWord,
    pathSum_square_linearCurvatureField]

omit [Fintype ι] in
/-- **The plaquettes of the torus field** with transition functions under flux quantization are
those of `B_{θ,c}`: `exp (i (θ(e_μ, e_ν) - θ(e_ν, e_μ)) t₀)`, for every twist and seam phase. -/
theorem plaquetteHolonomy_lineField_torusCurvatureField {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsFluxQuantizedAlong M θ t₀)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) (p : LatticePlaquette (ι → ZMod M) ι) :
    plaquetteHolonomy (Pi.single · 1) (lineField t₀ (torusCurvatureField M θ c κ)) p =
      selfAdjoint.expUnitary ((θ (Pi.single p.dir1 1) (Pi.single p.dir2 1) -
        θ (Pi.single p.dir2 1) (Pi.single p.dir1 1)) • t₀) := by
  obtain ⟨x, μ, ν, h⟩ := p
  have hpull := plaquetteHolonomy_comp_map (ZMod.torusCast M) (ZMod.torusCast_single M)
    (lineField t₀ (torusCurvatureField M θ c κ)) (⟨ZMod.torusLift x, μ, ν, h⟩ :
      LatticePlaquette (ι → ℤ) ι)
  have hfield : (fun l : LatticeLink (ι → ℤ) ι ↦
      lineField t₀ (torusCurvatureField M θ c κ) ⟨ZMod.torusCast M l.site, l.dir⟩) =
      lineField t₀ (linearCurvatureField θ c -
        Abelian.gradient (Pi.single · 1) (transitionGauge M θ κ)) :=
    funext fun l ↦ lineField_torusCurvatureField_torusCast hq c κ l
  rw [hfield, plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_lineField, plaquetteWord,
    Abelian.pathSum_sub_gradient_of_pathEnd_eq _ _ (pathEnd_square _ _ _),
    pathSum_square_linearCurvatureField, ZMod.torusCast_torusLift] at hpull
  exact hpull.symm

end Plaquette

/-! ### The loops of the tower from its plaquettes -/

section Loops

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The loops of every level are near `1` when the plaquettes of every level are**: within
`((d + 1) L)² a` of `1` for plaquettes within `a`. -/
theorem towerLoopsNear_of_plaquettes (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {a r : ℝ} (ha : 0 ≤ a) (har : a < r / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1))
    (hpl : ∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p :
      unitary A) : A) - 1‖ ≤ a) :
    TowerLoopsNear A L N K r U := fun i hi _ _ ht ↦
  norm_pathHolonomy_blockLoopWord_sub_one_lt ha (hpl (i + 1) hi) har _ _ ht

end Loops

/-! ### The tower majorant at the constant curvature backgrounds -/

section Background

variable [Nonempty ι]

omit [Nonempty ι] in
/-- **The averaged fields of the constant curvature background**: for
`κ = |s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))` (so that the loops of the averages are within `π`,
`abs_loopFlux_le`), the averaged field of level `j ≤ K` of `U_s` is the constant curvature field
`exp (i T_{(L²)^{K-j} s θ, c^{(K-j)}, κ^{(K-j)}} t₀)` of the torus of level `j`
(`levelFieldN_lineField_torusCurvatureField`). -/
theorem levelFieldN_curvatureBackground {L N K : ℕ} [NeZero L] [NeZero N] {t₀ : selfAdjoint A}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {j : ℕ} (hj : j ≤ K) :
    levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) j =
      lineField t₀ (torusCurvatureField (towerSize L N j) (((L : ℝ) ^ 2) ^ (K - j) • (s • θ))
        (towerTwist L (s • θ) (s • c) (K - j)) (towerSeam L (s • θ) 0 (K - j))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.pos L)
  set Cl := loopFluxConst ι L
  have hCl0 : 0 ≤ Cl := loopFluxConst_nonneg L
  set κ := |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 with hκdef
  have hLpow : ∀ d ≤ K, ((L : ℝ) ^ 2) ^ d ≤ ((L : ℝ) ^ K) ^ 2 := fun d hd ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hL1 (by omega)
  -- the loops of the averages are within `π`
  have hsmall : ∀ d < K, ∀ μ, ∀ t ∈ loopIndex L,
      ‖loopFlux L (((L : ℝ) ^ 2) ^ d • (s • θ)) μ t • t₀‖ < Real.pi := by
    intro d hd μ t ht
    rw [norm_smul, loopFlux_smul, loopFlux_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2) ^ d)]
    have h1 := abs_loopFlux_le hΘ μ ht
    have h2 := hLpow d hd.le
    have h3 : ((L : ℝ) ^ 2) ^ d * (|s| * |loopFlux L θ μ t|) * ‖t₀‖ ≤ Cl * κ := by
      have : ((L : ℝ) ^ 2) ^ d * (|s| * |loopFlux L θ μ t|) * ‖t₀‖ ≤
          ((L : ℝ) ^ K) ^ 2 * (|s| * (Cl * Θ)) * ‖t₀‖ := by
        gcongr
      refine this.trans (le_of_eq ?_)
      rw [hκdef]
      ring
    have h4 : Cl * κ ≤ Cl * (Real.pi / (2 * (Cl + 1))) := mul_le_mul_of_nonneg_left hκπ hCl0
    have h5 : Cl * (Real.pi / (2 * (Cl + 1))) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  rw [curvatureBackground, levelFieldN_lineField_torusCurvatureField hq hsmall _ _ hj]

omit [Nonempty ι] in
/-- **The plaquettes of the levels of the constant curvature background**: for
`κ = |s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))` (so that the loops of the averages are within `π`,
`abs_loopFlux_le`), the plaquettes of the averaged field of level `j` are within
`(L²)^{K-j} |s| Θ ‖t₀‖` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le {L N K : ℕ} [NeZero L]
    [NeZero N] {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ} {s Θ : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {j : ℕ} (hj : j ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
        (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) j) p : unitary A) : A) - 1‖ ≤
      ((L : ℝ) ^ 2) ^ (K - j) * |s| * Θ * ‖t₀‖ := by
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ p.dir1 p.dir1)
  rw [levelFieldN_curvatureBackground hq hΘ hκπ hj,
    plaquetteHolonomy_lineField_torusCurvatureField (hq.level hj)]
  refine (Unitary.norm_expUnitary_smul_sub_one_le _ _).trans ?_
  simp only [AddMonoidHom.smul_apply, smul_eq_mul]
  have e : ((L : ℝ) ^ 2) ^ (K - j) * (s * θ (Pi.single p.dir1 1) (Pi.single p.dir2 1)) -
      ((L : ℝ) ^ 2) ^ (K - j) * (s * θ (Pi.single p.dir2 1) (Pi.single p.dir1 1)) =
      ((L : ℝ) ^ 2) ^ (K - j) * s * (θ (Pi.single p.dir1 1) (Pi.single p.dir2 1) -
        θ (Pi.single p.dir2 1) (Pi.single p.dir1 1)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2) ^ (K - j))]
  have h1 := hΘ p.dir1 p.dir2
  have h2 : 0 ≤ ((L : ℝ) ^ 2) ^ (K - j) * |s| := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith [norm_nonneg t₀]

/-- **The tower majorant at the constant curvature backgrounds** (M2 at `U_s`): there are `C ≥ 0`
and `κ₀ > 0`, depending on `d`, `L ≥ 2` and `A` only, such that on every tower with
`2 (2 (d + 2) L + 4) < L N`, for every generator `t₀`, form `θ` with curvatures at most `Θ`, twist
`c` and `s` with `s θ` flux quantized along `t₀` on the finest torus, if
`κ = |s| Θ ‖t₀‖ L^{2K} ≤ κ₀` then for every fluctuation `Y` with `‖Y(l)‖ ≤ r L^{-K}` and
`‖h^{U_s}_{∂p}(Y)‖ ≤ r L^{-2K}`, `Q_i(U_s) Y` satisfies the bounds of the covariant curl-aware
norm at the averaged background of level `i` and the scale `L^{-i}` with the constant
`exp ((C_S / L + C κ) / (L - 1))`. The hypotheses hold at nonflat backgrounds at fixed `N` and every
`K` (`exists_nonflat_curvatureBackground`). -/
theorem exists_curvatureBackground_tower_bounds (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 0 < κ₀ ∧ ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ (Y : FineField ι A L N K) {r : ℝ}, 0 ≤ r →
        (∀ l, ‖(Y l : A)‖ ≤ r * ((L : ℝ) ^ K)⁻¹) →
        (∀ p, ‖covariantCurlC (Pi.single · 1) (curvatureBackground L N K t₀ θ c s)
          (fun l ↦ (Y l : A)) p‖ ≤ r * (((L : ℝ) ^ K)⁻¹) ^ 2) →
        ∀ {i : ℕ}, i ≤ K →
          (∀ l, ‖(towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y l : A)‖ ≤
            Real.exp ((linkStokesConstant ι L / L + C * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2)) *
              (1 / (L - 1))) * r * (((L : ℝ) ^ K)⁻¹ * L ^ (K - i))) ∧
          ∀ p, ‖covariantCurlC (Pi.single · 1)
            (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) i)
            (fun l ↦ (towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y l : A)) p‖ ≤
              Real.exp ((linkStokesConstant ι L / L + C * (|s| * Θ * ‖t₀‖ *
                ((L : ℝ) ^ K) ^ 2)) * (1 / (L - 1))) * r * (((L : ℝ) ^ K)⁻¹ * L ^ (K - i)) ^ 2 := by
  obtain ⟨C, ρ, r₀, hC, hρ, hr₀, H⟩ := exists_covariant_tower_bounds (ι := ι) (A := A) L
  set m' : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hm'
  set Cl : ℝ := loopFluxConst ι L with hCl
  have hCl0 : 0 ≤ Cl := loopFluxConst_nonneg L
  refine ⟨C, min (min (ρ / 2) (r₀ / (m' + 1) / 2)) (Real.pi / (2 * (Cl + 1))), hC,
    lt_min (lt_min (half_pos hρ) (half_pos (div_pos hr₀ (by positivity)))) (by positivity),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ Y r hr hl hc i hi ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.pos L)
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  set κ := |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκ₁ : κ ≤ min (ρ / 2) (r₀ / (m' + 1) / 2) := hκ.trans (min_le_left _ _)
  have hκπ : κ ≤ Real.pi / (2 * (Cl + 1)) := hκ.trans (min_le_right _ _)
  set U := curvatureBackground L N K t₀ θ c s with hUdef
  set a : ℕ → ℝ := fun j ↦ ((L : ℝ) ^ 2) ^ (K - j) * |s| * Θ * ‖t₀‖ with hadef
  have hLpow : ∀ d ≤ K, ((L : ℝ) ^ 2) ^ d ≤ ((L : ℝ) ^ K) ^ 2 := fun d hd ↦ by
    rw [← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_right₀ hL1 (by omega)
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ by positivity
  have haκ : ∀ j, a j ≤ κ := fun j ↦ by
    have h1 := hLpow (K - j) (Nat.sub_le K j)
    have h3 : 0 ≤ |s| * Θ * ‖t₀‖ := by positivity
    rw [hκdef, hadef]
    nlinarith
  -- the plaquettes of the levels
  have hpl : ∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p :
      unitary A) : A) - 1‖ ≤ a j := fun j hj p ↦
    norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ hκπ hj p
  -- the tower majorant with these plaquettes
  have hκρ : κ < ρ := hκ₁.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ))
  have hκr : κ < r₀ / (m' + 1) :=
    hκ₁.trans_lt ((min_le_right _ _).trans_lt (half_lt_self (div_pos hr₀ (by positivity))))
  have hloops : TowerLoopsNear A L N K r₀ U :=
    towerLoopsNear_of_plaquettes U hκ0 hκr fun j hj p ↦ (hpl j hj p).trans (haκ j)
  set σ : ℝ := ((L : ℝ) ^ K)⁻¹ with hσdef
  have hσ : 0 < σ := by positivity
  have hσK : σ * (L : ℝ) ^ K ≤ 1 := by
    rw [hσdef, inv_mul_cancel₀ (by positivity)]
  obtain ⟨hlink, hcurl⟩ := H N K hN U a ha0 (fun j ↦ (haκ j).trans_lt hκρ) hpl hloops Y hσ hσK hr
    hl hc hi
  have hdef := covTowerDefect_le_exp (ι := ι) hL K hσ hC hκ0 ha0 (fun j _ ↦ by
    have e : K - (j + 1) = K - 1 - j := by omega
    change ((L : ℝ) ^ 2) ^ (K - (j + 1)) * |s| * Θ * ‖t₀‖ ≤
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 * (((L : ℝ) ^ K)⁻¹ * (L : ℝ) ^ (K - 1 - j)) ^ 2
    rw [e]
    have hLK : ((L : ℝ) ^ K) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    ring) i
  have hσL : σ * (L : ℝ) ^ K / (L - 1) = 1 / (L - 1) := by
    rw [hσdef, inv_mul_cancel₀ (by positivity)]
  rw [hσL] at hdef
  refine ⟨fun l ↦ (hlink l).trans ?_, fun p ↦ (hcurl p).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdef hr) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdef hr) (by positivity)

/-- The curvature of the plane `(a, b)`: `1` at `(a, b)`, `0` elsewhere. -/
def planeCurvature (a b : ι) : ι → ι → ℝ := fun μ ν ↦ if μ = a ∧ ν = b then 1 else 0

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nonempty ι] in
theorem intPhase_single_single (Θ : ι → ι → ℝ) [Fintype ι] [DecidableEq ι] (μ ν : ι) :
    MagneticKernel.intPhase Θ (Pi.single μ 1) (Pi.single ν 1) = Θ μ ν := by
  simp [MagneticKernel.intPhase_apply, Pi.single_apply]

omit [Nonempty ι] in
/-- **The hypotheses of M2 hold at a nonflat background at fixed `N` and every depth**: for every
radius `κ₀ > 0` there is `N₀` such that for every `N ≥ N₀` and every `K` the background of
curvature `s = 2π / (L^K N)²` in the plane `(a, b)` (`t₀ = 1`, `θ = intPhase E_{ab}`, the Landau
gauge, `Θ = 1`) is flux quantized on the finest torus (flux `2π` through each `(a, b)` torus), has
`κ = 2π / N² ≤ κ₀`, and has a plaquette holonomy `≠ 1`. -/
theorem exists_nonflat_curvatureBackground [Nontrivial A] (L : ℕ) [NeZero L] {a b : ι}
    (hab : a < b) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (_ : NeZero N) (K : ℕ),
      2 * stepFrameRadius ι L < L * N ∧
      IsFluxQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ) ^ 2) •
        MagneticKernel.intPhase (planeCurvature a b)) (1 : selfAdjoint A) ∧
      (∀ μ ν : ι, |MagneticKernel.intPhase (planeCurvature a b) (Pi.single μ 1) (Pi.single ν 1) -
        MagneticKernel.intPhase (planeCurvature a b) (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
      |2 * Real.pi / (towerSize L N K : ℝ) ^ 2| * 1 * ‖(1 : selfAdjoint A)‖ *
        ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
      ∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
        (curvatureBackground L N K (1 : selfAdjoint A)
          (MagneticKernel.intPhase (planeCurvature a b)) c
          (2 * Real.pi / (towerSize L N K : ℝ) ^ 2)) ⟨0, a, b, hab⟩ ≠ 1 := by
  refine ⟨2 * stepFrameRadius ι L + ⌈2 * Real.pi / κ₀⌉₊ + 2, fun N hN _ K ↦ ?_⟩
  have hL1 : 1 ≤ L := NeZero.one_le
  have hN2 : 2 ≤ N := by omega
  have hNR : 2 * stepFrameRadius ι L < L * N := by nlinarith
  set M := towerSize L N K with hMdef
  have hMN : N ≤ M := by
    rw [hMdef, towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hN2.trans hMN
  set s : ℝ := 2 * Real.pi / (M : ℝ) ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s < 2 * Real.pi := by
    have h4 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    rw [hs, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hq : IsFluxQuantizedAlong M (s • MagneticKernel.intPhase (planeCurvature a b))
      (1 : selfAdjoint A) := by
    have e : s • MagneticKernel.intPhase (planeCurvature a b) =
        MagneticKernel.intPhase (s • planeCurvature a b) := by
      refine AddMonoidHom.ext fun v ↦ AddMonoidHom.ext fun w ↦ ?_
      simp only [AddMonoidHom.smul_apply, MagneticKernel.intPhase_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [e]
    refine isFluxQuantizedAlong_intPhase M (fun μ ν ↦ if μ = a ∧ ν = b then 1 else 0) ?_
    intro μ ν
    simp only [Pi.smul_apply, planeCurvature, hs, smul_eq_mul]
    split_ifs
    · field_simp
      push_cast
      ring
    · simp
  have hnorm : ‖(1 : selfAdjoint A)‖ = 1 := by
    rw [← norm_one (α := A)]
    rfl
  refine ⟨hNR, hq, fun μ ν ↦ ?_, ?_, fun c ↦ ?_⟩
  · rw [intPhase_single_single, intPhase_single_single]
    simp only [planeCurvature]
    split_ifs <;> norm_num
  · rw [abs_of_pos hs0, hnorm, mul_one, mul_one, hs, hMdef, towerSize_eq]
    have hLK : (0 : ℝ) < (L : ℝ) ^ K := by positivity
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have e : 2 * Real.pi / (((L ^ K * N : ℕ) : ℝ)) ^ 2 * ((L : ℝ) ^ K) ^ 2 =
        2 * Real.pi / (N : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [e]
    have hceil : 2 * Real.pi / κ₀ ≤ N := by
      have := Nat.le_ceil (2 * Real.pi / κ₀)
      have h' : (⌈2 * Real.pi / κ₀⌉₊ : ℝ) ≤ N := by
        exact_mod_cast (by omega : ⌈2 * Real.pi / κ₀⌉₊ ≤ N)
      linarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ₀] at hceil
    nlinarith
  · rw [curvatureBackground, plaquetteHolonomy_lineField_torusCurvatureField hq]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, intPhase_single_single, planeCurvature]
    have hba : ¬ (b = a ∧ a = b) := fun h ↦ (ne_of_lt hab) h.2
    simp only [and_self, ite_true, hba, ite_false, mul_one, mul_zero, sub_zero]
    exact selfAdjoint.expUnitary_smul_one_ne_one hs0.ne' (by rwa [abs_of_pos hs0])

end Background

/-! ### No gauge makes every link near `1` under a nonzero constant flux -/

namespace Abelian

variable {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)

omit [Fintype ι] in
/-- **The curls of a plane add up to zero on a finite lattice**: the case of the indicator of the
plane `(μ, ν)` of the orthogonality of constant and exact curvatures (`sum_mul_curl_eq_zero`). -/
theorem sum_curl_eq_zero [Finite ι] (B : LatticeLink X ι → ℝ) {μ ν : ι} (h : μ < ν) :
    ∑ x : X, curl e B ⟨x, μ, ν, h⟩ = 0 := by
  have := Fintype.ofFinite ι
  have h₀ := sum_mul_curl_eq_zero e (fun α β ↦ if α = μ ∧ β = ν then 1 else 0) B
  simp only [ite_mul, one_mul, zero_mul] at h₀
  rw [← Finset.sum_filter] at h₀
  rw [← h₀]
  refine Finset.sum_nbij' (fun x ↦ ⟨x, μ, ν, h⟩) (fun p ↦ p.site) (fun x _ ↦ by simp)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.1 hp).2
  obtain ⟨x, α, β, hαβ⟩ := p
  simp only at h₁ h₂
  subst h₁ h₂
  rfl

omit [Fintype X] [Fintype ι] in
/-- **No gauge makes every link near the periods under a nonzero constant flux**: if the curl
of a real field `B` on a finite lattice is `f` modulo `T` on every plaquette of a coordinate plane,
with `0 < |f| < T / 2`, then for every gauge function `χ` some link of `B + ∇χ` is farther than
`ε` from `T ℤ`, for every `ε < T / 8`. For `B` the angles of a field `exp (i B t₀)` along a
generator with `exp (i T t₀) = 1` (a constant curvature field of quantized nonzero flux,
`IsFluxQuantizedAlong`), no gauge makes all its links near `1`: near `1`, the real curls of the
reduced angles would all equal `f`, while their sum over the plane vanishes
(`sum_curl_eq_zero`). -/
theorem exists_link_not_near_of_constant_flux [Finite X] [Finite ι] (B : LatticeLink X ι → ℝ)
    {μ ν : ι} (hμν : μ < ν)
    {T f ε : ℝ} (hT : 0 < T) (hf0 : f ≠ 0) (hfT : |f| < T / 2) (hε : 4 * ε < T / 2)
    (hflux : ∀ x : X, ∃ k : ℤ, curl e B ⟨x, μ, ν, hμν⟩ = f + k * T) (χ : X → ℝ) :
    ∃ l : LatticeLink X ι, ∀ k : ℤ, ε < |(B + gradient e χ) l - k * T| := by
  have := Fintype.ofFinite X
  by_contra H
  push Not at H
  choose k hk using H
  set b : LatticeLink X ι → ℝ := fun l ↦ (B + gradient e χ) l - k l * T with hb
  have hcurl : ∀ x : X, curl e b ⟨x, μ, ν, hμν⟩ = f := by
    intro x
    obtain ⟨m, hm⟩ := hflux x
    have e₁ : curl e b ⟨x, μ, ν, hμν⟩ = f + (m - (k ⟨x, μ⟩ + k ⟨x + e μ, ν⟩ -
        k ⟨x + e ν, μ⟩ - k ⟨x, ν⟩) : ℤ) * T := by
      have hg : curl e (B + gradient e χ) ⟨x, μ, ν, hμν⟩ = curl e B ⟨x, μ, ν, hμν⟩ := by
        rw [map_add, curl_gradient, add_zero]
      have := hg.trans hm
      simp only [curl_apply] at this ⊢
      simp only [hb]
      push_cast
      linarith
    set n : ℤ := m - (k ⟨x, μ⟩ + k ⟨x + e μ, ν⟩ - k ⟨x + e ν, μ⟩ - k ⟨x, ν⟩) with hn
    have hbound : |curl e b ⟨x, μ, ν, hμν⟩| ≤ 4 * ε := by
      simp only [curl_apply]
      have h1 := hk ⟨x, μ⟩
      have h2 := hk ⟨x + e μ, ν⟩
      have h3 := hk ⟨x + e ν, μ⟩
      have h4 := hk ⟨x, ν⟩
      simp only [hb]
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    rw [e₁] at hbound ⊢
    by_contra hne
    have hn0 : n ≠ 0 := by
      rintro h0
      exact hne (by rw [h0]; simp)
    have hnT : T ≤ |(n : ℝ) * T| := by
      rw [abs_mul, abs_of_pos hT]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn0
      nlinarith
    have : |(n : ℝ) * T| ≤ |f + n * T| + |f| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) (-f)
      rw [sub_neg_eq_add, abs_neg, add_comm] at this
      linarith
    linarith
  have hsum := sum_curl_eq_zero e b hμν
  simp only [hcurl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨0⟩
    exact_mod_cast this.ne'
  exact hf0 ((mul_eq_zero.1 hsum).resolve_left hcard)

end Abelian

end LatticeGauge
