/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorColumnBall
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMagneticWitness

/-!
# The column at a quantized flux and the centred frame on a fixed side: the saddle entries

The centred sector column `C(N, s)` is read on the finest torus of side `L^K N` at the constant
curvature background `U_s`, at fluxes `s` quantized on that torus; the centred background `W_s`
(`centredCurvatureBackground`) of one fixed side `N₁` is defined at every flux. This file compares
the saddle entries `[[H + Sᵀ S, Qᵀ], [-Q, 0]]` of the two at the indices of the chart of the blocks
(sites `v`, `|v_a| ≤ 1`, and `0` of the level `K - k`), through the cover of side `N N₁`:

* `curvatureBackground_torusReduce_eq_centredCurvatureBackground`: near `0` the two pullbacks to
  the side `N N₁` agree (link quantization on the side `N`);
* `exists_fromBlocks_curvatureBackground_chart_eq_centred`: **the saddle entries at the chart of
  `U_s` on the side `N` are those of `W_s` on the side `N₁`** (loops near `1`, sizes);
* `eventually_fromBlocks_curvatureBackground_chart_eq_centred`: the same for every flux near `0`
  and every side `N` with `s θ` link quantized on its finest torus, the loops discharged.
* `exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred`: **joint example of
  the regime premises**: at a nonflat plane curvature `s = 2π / (L^K N)` along `t₀ = diag d`, every
  fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3` and every large `N`, the premises of the eventual form hold
  together (the neighbourhood of `0` does not depend on `N`, and `s → 0` as `N → ∞`).

The phases of the column, the analyticity in `s` of the entries of the frame and the jet of the
column are in `SectorColumnFrame` (`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_
eq_centred`, `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [Fintype ι] in
/-- **Near `0` the pulled-back curvature background is the pulled-back centred frame**: for
`N ∣ P`, `N₁ ∣ P` and `s θ` link quantized along `t₀` on the finest torus over `(ℤ/N)^ι`, at a
link of the finest torus over `(ℤ/P)^ι` whose site has centred lift `ẑ` with `2 (|ẑ_a| + 1) <
L^K N₁`, the background `U_s` of side `N` read at the reduced link equals the centred background
`W_s` of side `N₁` read at the reduced link: both are `exp (i s B_{θ,c}(ẑ, μ) t₀)`
(`lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong`,
`centredCurvatureBackground_apply_of_valMinAbs`). -/
theorem curvatureBackground_torusReduce_eq_centredCurvatureBackground {A : Type*}
    [CStarAlgebra A] {N N₁ P K : ℕ} [NeZero N] [NeZero N₁] [NeZero P] (h : N ∣ P) (h₁ : N₁ ∣ P)
    (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s : ℝ)
    (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (l : LatticeLink (ι → ZMod (towerSize L P K)) ι)
    (hl : ∀ a, 2 * (|(l.site a).valMinAbs| + 1) < towerSize L N₁ K) :
    curvatureBackground L N K t₀ θ c s
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩ =
      centredCurvatureBackground L N₁ K t₀ θ c s
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h₁ K) l.site, l.dir⟩ := by
  have hzl : ZMod.torusCast (towerSize L P K) (fun a ↦ (l.site a).valMinAbs) = l.site :=
    ZMod.torusCast_valMinAbs _ l.site
  have hπ : Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site =
      ZMod.torusCast (towerSize L N K) (fun a ↦ (l.site a).valMinAbs) := by
    have key : Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
        (ZMod.torusCast (towerSize L P K) (fun a ↦ (l.site a).valMinAbs)) =
          ZMod.torusCast _ (fun a ↦ (l.site a).valMinAbs) := by
      ext μ
      rw [Abelian.torusReduce_apply, ZMod.torusCast_apply, ZMod.torusCast_apply, map_intCast]
    rwa [hzl] at key
  have hπ₁ : Abelian.torusReduce ι (towerSize_dvd_towerSize h₁ K) l.site =
      ZMod.torusCast (towerSize L N₁ K) (fun a ↦ (l.site a).valMinAbs) := by
    have key : Abelian.torusReduce ι (towerSize_dvd_towerSize h₁ K)
        (ZMod.torusCast (towerSize L P K) (fun a ↦ (l.site a).valMinAbs)) =
          ZMod.torusCast _ (fun a ↦ (l.site a).valMinAbs) := by
      ext μ
      rw [Abelian.torusReduce_apply, ZMod.torusCast_apply, ZMod.torusCast_apply, map_intCast]
    rwa [hzl] at key
  have hv : ∀ a, (ZMod.torusCast (towerSize L N₁ K) (fun a ↦ (l.site a).valMinAbs) a).valMinAbs =
      (l.site a).valMinAbs := fun a ↦ by
    have h1 := hl a
    have h2 := neg_abs_le (l.site a).valMinAbs
    have h3 := le_abs_self (l.site a).valMinAbs
    rw [ZMod.torusCast_apply]
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
  have hl' : ∀ a, 2 * (|((⟨ZMod.torusCast (towerSize L N₁ K) (fun a ↦ (l.site a).valMinAbs),
      l.dir⟩ : LatticeLink (ι → ZMod (towerSize L N₁ K)) ι).site a).valMinAbs| + 1) <
        towerSize L N₁ K := fun a ↦ by
    dsimp only
    rw [hv a]
    exact hl a
  rw [hπ, hπ₁, centredCurvatureBackground_apply_of_valMinAbs t₀ θ c s _ hl']
  have hB := lineField_torusCurvatureField_torusCast_of_isLinkQuantizedAlong hq (s • c)
    ⟨fun a ↦ (l.site a).valMinAbs, l.dir⟩
  simp only [curvatureBackground]
  refine hB.trans ?_
  simp only [lineField, hv, linearCurvatureField, AddMonoidHom.smul_apply, Pi.smul_apply,
    smul_eq_mul, mul_add]

open scoped _root_.Matrix in
/-- **The saddle entries at the chart of the column at a quantized flux are those of the centred
frame on a fixed side**: there is `r > 0` such that for `s θ` link quantized along `t₀` on the
finest torus over `(ℤ/N)^ι`, loops of every level within `r` of `1` for `U_s` (side `N`) and for
the centred background `W_s` (side `N₁`), `k ≤ K`, `3 ≤ L^{K-k} N`, `3 ≤ L^{K-k} N₁` and
`2 (ρ_k + 1) < L^K N₁`, `ρ_k = (2 d + 3 + (3 d + 2) L k) L^k`, the entries of the saddle matrix
`[[H + Sᵀ S, Qᵀ], [-Q, 0]]` at `U_s` between the indices of the chart at the sites `v`,
`|v_a| ≤ 1`, and `0` are its entries at `W_s` at the same indices over `(ℤ/N₁)^ι`. Proof: the two
covers `N ∣ N N₁`, `N₁ ∣ N N₁` (`exists_fromBlocks_torusReduce_piBlockEquiv_symm`) and, on the side
`N N₁`, the locality at the chart (`exists_fromBlocks_towerHessianMatrix_chart_apply_congr`): the
pullbacks agree on the finest ball of radius `ρ_k`
(`curvatureBackground_torusReduce_eq_centredCurvatureBackground`) and their loops are those of
`U_s`, `W_s` (`towerLoopsNear_comp_torusReduce`). The loops premises are regime-dependent; they
are discharged in `eventually_fromBlocks_curvatureBackground_chart_eq_centred`. -/
theorem exists_fromBlocks_curvatureBackground_chart_eq_centred {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (o : List ι) : ∃ r > 0,
    ∀ (N N₁ K : ℕ) [NeZero N] [NeZero N₁] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c₀ : ι → ℝ) (s : ℝ), IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      TowerLoopsNear A L N K r (curvatureBackground L N K t₀ θ c₀ s) → TowerLoopsNear A L N₁ K r
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) → 3 ≤ towerSize L N₁ (K - k) →
      2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k + 1) <
        (towerSize L N₁ K : ℝ) →
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) (levelAxialSlice ι κ L N K o
            k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K
          t₀ θ c₀ s) k 0 + S₁ᵀ * S₁)
        Q₁ᵀ (-Q₁) 0 →
      ∀ Q₂, Q₂ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
        (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k →
      ∀ S₂, S₂ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
        (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) (levelAxialSlice ι κ
            L N₁ K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k →
      ∀ R₂, R₂ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ (centredCurvatureBackground
          L N₁ K t₀ θ c₀ s) k 0 + S₂ᵀ * S₂)
        Q₂ᵀ (-Q₂) 0 →
      ∀ (e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
        (e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)))
        (v : ι → ℤ), (∀ w, |v w| ≤ 1) → ∀ (i j : ((ι → ZMod (L ^ k)) × ι) ⊕ ι) (c c' : κ),
        R₁ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N (K - k))) j) =
        R₂ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N₁ (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N₁ (K - k))) j) := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_fromBlocks_torusReduce_piBlockEquiv_symm (L := L) (κ := κ) b τ
      htr o
  obtain ⟨r₂, hr₂, H₂⟩ := exists_fromBlocks_towerHessianMatrix_chart_apply_congr (L := L)
    (κ := κ) b τ htr o
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun N N₁ K _ _ t₀ θ c₀ s hq hU hW k hk hN hN₁ hρ Q₁ hQ₁ S₁ hS₁
    R₁ hR₁ Q₂ hQ₂ S₂ hS₂ R₂ hR₂ e₁ e₂ v hv i j c c' ↦ ?_⟩
  have hle : ∀ {M : ℕ} [NeZero M] {V : LatticeLink (ι → ZMod (towerSize L M K)) ι → unitary A}
      {r : ℝ}, TowerLoopsNear A L M K (min r₁ r₂) V → min r₁ r₂ ≤ r → TowerLoopsNear A L M K r V :=
    fun hV hr n hn l t ht ↦ (hV n hn l t ht).trans_le hr
  have h : N ∣ N * N₁ := Dvd.intro N₁ rfl
  have h₁ : N₁ ∣ N * N₁ := Dvd.intro_left N rfl
  have hsize : L ^ k * towerSize L (N * N₁) (K - k) = towerSize L (N * N₁) (K - 0) := by
    rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hagree : ∀ l : LatticeLink (ι → ZMod (towerSize L (N * N₁) K)) ι,
      torusDist l.site 0 ≤ ((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
        (L : ℝ) ^ k →
      curvatureBackground L N K t₀ θ c₀ s ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
          l.site, l.dir⟩ =
        centredCurvatureBackground L N₁ K t₀ θ c₀ s ⟨Abelian.torusReduce ι
            (towerSize_dvd_towerSize h₁ K) l.site, l.dir⟩ := by
    intro l hl
    refine curvatureBackground_torusReduce_eq_centredCurvatureBackground h h₁ t₀ θ c₀ s hq l
      fun a ↦ ?_
    have h1 : (|(l.site a).valMinAbs| : ℝ) ≤ torusDist l.site 0 := by
      have h2 := Finset.single_le_sum (f := fun ν ↦ (((l.site ν - (0 : ι → ZMod
        (towerSize L (N * N₁) K)) ν).valMinAbs.natAbs : ℕ) : ℝ)) (fun ν _ ↦ Nat.cast_nonneg _)
        (Finset.mem_univ a)
      have h4 : (|((l.site a).valMinAbs : ℝ)|) = ((l.site a - (0 : ι → ZMod
          (towerSize L (N * N₁) K)) a).valMinAbs.natAbs : ℝ) := by
        rw [Pi.zero_apply, sub_zero, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [h4]
      exact h2
    have h3 : ((2 * (|(l.site a).valMinAbs| + 1) : ℤ) : ℝ) < (towerSize L N₁ K : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3
  have e1 := H₁ h (curvatureBackground L N K t₀ θ c₀ s) (hle hU (min_le_left _ _)) hk hN _ rfl _
      rfl _ rfl Q₁ hQ₁ S₁ hS₁ R₁ hR₁ e₁
    (ZMod.ringEquivCongr hsize) v hv i j c c'
  have e2 := H₁ h₁ (centredCurvatureBackground L N₁ K t₀ θ c₀ s) (hle hW (min_le_left _ _)) hk hN₁
      _ rfl _ rfl _ rfl Q₂ hQ₂ S₂ hS₂ R₂ hR₂
    e₂ (ZMod.ringEquivCongr hsize) v hv i j c c'
  have e3 := H₂ (N * N₁) K _ _ (towerLoopsNear_comp_torusReduce h (hle hU (min_le_right _ _)))
    (towerLoopsNear_comp_torusReduce h₁ (hle hW (min_le_right _ _))) hk hagree _ rfl _ rfl _ rfl
    _ rfl _ rfl _ rfl (ZMod.ringEquivCongr hsize) v hv i j c c'
  exact (e1.symm.trans e3).trans e2

open scoped _root_.Matrix in
/-- **The same for every small flux, with the loops discharged**: for a nonempty set of
directions (the hypothesis of `exists_towerLoopsNear_curvatureBackground`) and a fixed side `N₁`
with
`3 ≤ L^{K-k} N₁` and `2 (ρ_k + 1) < L^K N₁`, for every flux `s` near `0` and every side `N` with
`3 ≤ L^{K-k} N` on whose finest torus `s θ` is link quantized along `t₀`, the saddle entries at
the chart of `U_s` (side `N`) are those of the centred frame `W_s` (side `N₁`)
(`exists_fromBlocks_curvatureBackground_chart_eq_centred`; the loops of `U_s` by
`exists_towerLoopsNear_curvatureBackground` with `Θ = ∑ |θ(e_μ, e_ν) - θ(e_ν, e_μ)|`, uniformly in
`N`; those of `W_s` by `eventually_towerLoopsNear_centredCurvatureBackground`). The neighbourhood
depends on `N₁`, `K`, `θ`, `t₀`, not on `N`. The remaining premise, link quantization on the side
`N`, is regime-dependent (it holds at `s = 2π / (L^K N)` for the plane curvature,
`nonflat_isLinkQuantizedAlong_curvatureBackground`; all the premises together:
`exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred`). -/
theorem eventually_fromBlocks_curvatureBackground_chart_eq_centred {A κ : Type*}
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [Nonempty ι] (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (o : List ι) (N₁ K : ℕ) [NeZero N₁]
    (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (N : ℕ) [NeZero N], IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
        3 ≤ towerSize L N (K - k) →
        ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
        ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) (levelAxialSlice ι κ L N K
              o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
        ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ (curvatureBackground L N
            K t₀ θ c₀ s) k 0 + S₁ᵀ * S₁)
          Q₁ᵀ (-Q₁) 0 →
        ∀ Q₂, Q₂ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k →
        ∀ S₂, S₂ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) (levelAxialSlice ι
              κ L N₁ K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k →
        ∀ R₂, R₂ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
            (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 + S₂ᵀ * S₂)
          Q₂ᵀ (-Q₂) 0 →
        ∀ (e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
          (e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)))
          (v : ι → ℤ), (∀ w, |v w| ≤ 1) → ∀ (i j : ((ι → ZMod (L ^ k)) × ι) ⊕ ι) (c c' : κ),
          R₁ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N (K - k))) j) =
          R₂ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N₁ (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N₁ (K - k))) j) := by
  obtain ⟨r, hr, H⟩ := exists_fromBlocks_curvatureBackground_chart_eq_centred (L := L) (κ := κ) b τ
    htr o
  obtain ⟨κ₀, hκ₀, Hκ⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr
  have hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤
      ∑ μ', ∑ ν', |θ (Pi.single μ' 1) (Pi.single ν' 1) - θ (Pi.single ν' 1) (Pi.single μ' 1)| :=
    fun μ ν ↦ (Finset.single_le_sum (f := fun ν' ↦ |θ (Pi.single μ 1) (Pi.single ν' 1) -
      θ (Pi.single ν' 1) (Pi.single μ 1)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
        (Finset.single_le_sum (f := fun μ' ↦ ∑ ν', |θ (Pi.single μ' 1) (Pi.single ν' 1) -
          θ (Pi.single ν' 1) (Pi.single μ' 1)|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            abs_nonneg _) (Finset.mem_univ μ))
  have hT : Tendsto (fun s : ℝ ↦ |s| * (∑ μ', ∑ ν', |θ (Pi.single μ' 1) (Pi.single ν' 1) -
      θ (Pi.single ν' 1) (Pi.single μ' 1)|) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2) (𝓝 0) (𝓝 0) := by
    have h0 := (((continuous_abs.mul continuous_const).mul continuous_const).mul
      continuous_const).tendsto (0 : ℝ) (f := fun s : ℝ ↦ |s| * (∑ μ', ∑ ν', |θ (Pi.single μ' 1)
        (Pi.single ν' 1) - θ (Pi.single ν' 1) (Pi.single μ' 1)|) * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2)
    simpa using h0
  filter_upwards [eventually_towerLoopsNear_centredCurvatureBackground (L := L) (N := N₁) (K := K)
    t₀ θ c₀ hr, hT.eventually (ge_mem_nhds hκ₀)] with s hW hs N _ hq hN
  exact H N N₁ K t₀ θ c₀ s hq (Hκ N K t₀ θ c₀ s _ hq.isFluxQuantizedAlong hΘ hs) hW hk hN hN₁ hρ

open scoped _root_.Matrix Matrix.Norms.L2Operator in
/-- **Joint example of the regime premises of the chart comparison at nonflat data**: on
`Matrix (Fin 2) (Fin 2) ℂ` with the cyclic functional `re tr` and the basis `hermitianBasis`
(orthonormal for `re tr`), there are a self-adjoint `t₀ = diag d` with the charge
`d 0 - d 1 = 2` such that for every depth `K`, every `k ≤ K`, the plane curvature
`θ = intPhase E_{μν}`, every twist `c₀` and every fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3`,
`ρ_k = (2 d + 3 + (3 d + 2) L k) L^k`: the fixed-side premises `3 ≤ L^{K-k} N₁` and
`2 (ρ_k + 1) < L^K N₁` hold, and there is `N₀` such that for every `N ≥ N₀` the background of
curvature `s = 2π / (L^K N)` is nonflat (a plaquette holonomy `≠ 1`), `s θ` is link quantized
along `t₀` on the finest torus over `(ℤ/N)^ι` (`nonflat_isLinkQuantizedAlong_curvatureBackground`),
`3 ≤ L^{K-k} N`, and the saddle entries at the chart of `U_s` (side `N`) are those of the centred
frame `W_s` (side `N₁`). The quantifier orders compose: the neighbourhood of `0` of
`eventually_fromBlocks_curvatureBackground_chart_eq_centred` depends on `N₁`, `K`, `θ`, `t₀`, `c₀`,
not on `N`, and `2π / (L^K N) → 0`. The regime-dependent premises (link quantization on the side
`N`, the loops, the sizes) are all discharged here; `N₀` is not explicit. -/
theorem exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) (o : List ι) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, reTrace (Fin 2) (x * y) = reTrace (Fin 2) (y * x)) ∧
      (∀ p q : Fin 2 × Fin 2, reTrace (Fin 2)
        ((Matrix.hermitianBasis p : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.hermitianBasis q) =
          if p = q then 1 else 0) ∧
      ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
      ∀ c₀ : ι → ℝ, ∀ (N₁ : ℕ) [NeZero N₁],
      2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k⌉₊ + 3 ≤
        N₁ →
      3 ≤ towerSize L N₁ (K - k) ∧
      2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k + 1) <
        (towerSize L N₁ K : ℝ) ∧
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c₀ s)
          ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧ 3 ≤ towerSize L N (K - k) ∧
        ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N
            (K - j))
          (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c₀ s)) k →
        ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
          (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c₀ s))
          (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0)
          (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N K o k (j + 1)) k →
        ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
            Finset.univ (curvatureBackground L N K t₀ θ c₀ s) k 0 + S₁ᵀ * S₁)
          Q₁ᵀ (-Q₁) 0 →
        ∀ Q₂, Q₂ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁
            (K - j))
          (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            k →
        ∀ S₂, S₂ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
          (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
          (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0)
          (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k (j + 1)) k →
        ∀ R₂, R₂ = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
            Finset.univ (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 + S₂ᵀ * S₂)
          Q₂ᵀ (-Q₂) 0 →
        ∀ (e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
          (e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)))
          (v : ι → ℤ), (∀ w, |v w| ≤ 1) → ∀ (i j : ((ι → ZMod (L ^ k)) × ι) ⊕ ι)
          (c c' : Fin 2 × Fin 2),
          R₁ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k))) j) =
          R₂ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N₁ (K - k))), μ⟩, c) :
              levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₂ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N₁ (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k)))
              j) := by
  obtain ⟨t₀, d, ht, hd, hcyc, horth, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, hcyc, horth, fun K k hk θ hθ c₀ N₁ _ hN₁ ↦ ?_⟩
  have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) j)
  have h3 : 3 ≤ towerSize L N₁ (K - k) := (by omega : 3 ≤ N₁).trans (hle N₁ (K - k))
  have hc := Nat.le_ceil (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
    (L : ℝ) ^ k)
  have hN₁r : ((2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k⌉₊ + 3 : ℕ) : ℝ) ≤ (towerSize L N₁ K : ℝ) := by
    exact_mod_cast hN₁.trans (hle N₁ K)
  have hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ) := by
    push_cast at hN₁r
    linarith
  refine ⟨h3, hρ, ?_⟩
  have : Nonempty ι := ⟨μ⟩
  have hev := eventually_fromBlocks_curvatureBackground_chart_eq_centred (L := L)
    (κ := Fin 2 × Fin 2) Matrix.hermitianBasis (reTrace (Fin 2)) hcyc o N₁ K t₀ θ c₀ hk h3 hρ
  have hT : Tendsto (fun N : ℕ ↦ 2 * Real.pi / (towerSize L N K : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      (tendsto_atTop_mono (fun N ↦ hle N K) tendsto_id)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hT.eventually hev)
  refine ⟨max N₂ (max 3 (2 * stepFrameRadius ι L +
    ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2)), fun N _ hN s hs ↦ ?_⟩
  have hw := hW one_pos K N (le_of_max_le_right (le_of_max_le_right hN))
  have h3N : 3 ≤ towerSize L N (K - k) :=
    (le_of_max_le_left (le_of_max_le_right hN)).trans (hle N (K - k))
  subst hθ hs
  exact ⟨hw.2 c₀, hw.1, h3N, hN₂ N (le_of_max_le_left hN) N hw.1 h3N⟩

end LatticeGauge

/-- info:
'LatticeGauge.curvatureBackground_torusReduce_eq_centredCurvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.curvatureBackground_torusReduce_eq_centredCurvatureBackground

/-- info:
'LatticeGauge.exists_fromBlocks_curvatureBackground_chart_eq_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_curvatureBackground_chart_eq_centred

/-- info:
'LatticeGauge.eventually_fromBlocks_curvatureBackground_chart_eq_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_fromBlocks_curvatureBackground_chart_eq_centred

/-- info:
'LatticeGauge.exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred
