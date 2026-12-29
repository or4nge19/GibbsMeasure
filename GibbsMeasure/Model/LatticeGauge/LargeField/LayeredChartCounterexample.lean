/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartLink
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation

/-!
# The fields of a layered chart give neither the link weight uniformly nor tracelessness

Why the averaging weight (72) of T. Bałaban, CMP 102 (1985) 277 must be DERIVED from the
composition of the one-step averages (CMP 98 (1985) 17, Proposition 5, (148)–(157)) and cannot be
read off the structural interface `IsLayeredChart Φ H ρ M η`: a quadratic perturbation of one fine
link keeps every field of `IsLayeredChart` and of `IsLayeredChart.IsReal` with constants free of
the depth, while its single-link derivative carries no averaging weight.

For a chart `Φ`, a fine link `b₀` and a scalar `s` with `‖s‖ ‖z(b₀)‖ ≤ ‖z‖`, the perturbed chart
is `Φ + q`, `q z (j, c) = (s z(b₀))²` on every row (`IsLayeredChart.add_sq_link`: the bound becomes
`M + ρ²`; `q` is analytic, `q 0 = 0`, `q′(0) = 0`, so `H` and `η` are unchanged). If both `Φ` and
`Φ + q` had the link weight with a constant `C`, the derivative of `q` would have it with `2 C`
(`norm_fderiv_sq_link_le_of_isLayeredLinkAveraging`).

At the (0.4) chart (`isLayeredChart_structureNewCoordC`), in the geometry with every domain the
whole torus (inside the hypotheses of the instance: `towerFlatLinearizingMap_spec_hypotheses`),
`s = L^K` and the constant field `z = t 1` (no curl, `‖z‖ ≤ L^K t`), the derivative of `q` in the
value `1` of `b₀` at a retained row of level `0` is `2 L^{2K} t 1`, against
`2 C ‖z‖ L^K / L^{K d} ≤ 2 C L^{2K} t / L^{K d}` allowed: no constant works at every depth
(`not_isLayeredLinkAveraging_and_add_sq_link`). The same perturbation at `2 × 2` matrices maps the
traceless constant field `t diag(1, −1)` to `(L^K t)² 1`: the (0.4) chart and its perturbation are
not both traceless (`not_isTracelessLayeredChart_and_add_sq_link`).

## Main statements

* `IsLayeredChart.add_sq_link`, `IsLayeredChart.IsReal.add_sq_link`: the perturbation keeps the
  fields.
* `norm_fderiv_sq_link_le_of_isLayeredLinkAveraging`: the link weight of two charts passes to
  the derivative of their difference.
* `not_isLayeredLinkAveraging_and_add_sq_link`: for every `C` there is a depth at which the (0.4)
  chart and its perturbation at any fine link, both real layered charts with the depth-free
  constants `ρ`, `M` (resp. `M + ρ²`), `η`, do not both have the link weight with constant `C` on
  any ball.
* `not_isTracelessLayeredChart_and_add_sq_link`: at `2 × 2` matrices, at every depth, the two
  charts are not both traceless on any ball.
-/

@[expose] public section

open Complex Metric Finset

namespace LatticeGauge

variable {L : ℕ} [NeZero L]

/-! ### The geometry with every domain the whole torus -/

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {N : ℕ} [NeZero N]

/-- With every domain the whole torus, the scale of every site is `L ^ K`. -/
theorem Multiscale.layerScale_const_univ (K : ℕ) (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layerScale L K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x =
      (L : ℝ) ^ K := by
  rw [Multiscale.layerScale, Multiscale.layer_const_univ]

end Geometry

/-! ### The quadratic perturbation of one fine link -/

section Perturbation

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {K N : ℕ} [NeZero N]
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (A Ω) in
/-- **The square of the scaled value of one fine link**, on every row: analytic everywhere, with
derivative `v ↦ (s z(b₀)) (s v(b₀)) + (s v(b₀)) (s z(b₀))` at `z`. -/
theorem analyticOnNhd_sq_link [FiniteDimensional ℂ A]
    (b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (s : ℂ) :
    AnalyticOnNhd ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) Set.univ ∧
      ∀ z v (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
            (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) z v j c =
          (s • ScaledSup.toFun z b₀) * (s • ScaledSup.toFun v b₀) +
            (s • ScaledSup.toFun v b₀) * (s • ScaledSup.toFun z b₀) := by
  set S := layerCurlScaling A L K N Ω
  let mu : ScaledSup S →L[ℂ] A :=
    s • (ContinuousLinearMap.proj b₀).comp (ScaledSup.equiv S).toContinuousLinearMap
  let diag : A →L[ℂ] ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ A
  have hmu (x : ScaledSup S) : mu x = s • ScaledSup.toFun x b₀ := rfl
  have hq : (fun (z : ScaledSup S) (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦
      (s • ScaledSup.toFun z b₀) ^ 2) = fun x ↦ diag (mu x * mu x) := by
    funext x j c
    simp [diag, hmu, sq]
  have hd (z : ScaledSup S) : HasFDerivAt (fun x ↦ diag (mu x * mu x))
      (diag.comp (mu z • mu + MulOpposite.op (mu z) • mu)) z :=
    diag.hasFDerivAt.comp z (mu.hasFDerivAt.mul' mu.hasFDerivAt)
  rw [hq]
  refine ⟨fun x _ ↦ (diag.analyticAt _).comp ((mu.analyticAt x).mul (mu.analyticAt x)),
    fun z v j c ↦ ?_⟩
  rw [(hd z).fderiv]
  simp [diag, hmu]

variable {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) →
    retainedBonds L N K Ω j → A}
  {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
    ScaledSup (layerCurlScaling A L K N Ω)} {ρ M η : ℝ}

/-- **The perturbation of one fine link keeps the fields of a layered chart**: if
`‖s‖ ‖z(b₀)‖ ≤ ‖z‖`, then `Φ + q`, `q z (j, c) = (s z(b₀))²`, is a layered chart with the same
`ρ`, `H`, `η` and the bound `M + ρ²`. -/
theorem IsLayeredChart.add_sq_link [FiniteDimensional ℂ A] (hΦ : IsLayeredChart Φ H ρ M η)
    (b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι) {s : ℂ}
    (hs : ∀ z : ScaledSup (layerCurlScaling A L K N Ω), ‖s‖ * ‖ScaledSup.toFun z b₀‖ ≤ ‖z‖) :
    IsLayeredChart (Φ + fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) H ρ (M + ρ ^ 2) η := by
  obtain ⟨hqa, hqd⟩ := analyticOnNhd_sq_link A Ω b₀ s
  have hΦd := (hΦ.analyticOnNhd 0 (mem_ball_self hΦ.pos)).differentiableAt
  have hqd0 := (hqa 0 (Set.mem_univ 0)).differentiableAt
  have e : fderiv ℂ (Φ + fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) 0 =
      fderiv ℂ Φ 0 + fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
        (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) 0 :=
    (hΦd.hasFDerivAt.add hqd0.hasFDerivAt).fderiv
  refine
    { pos := hΦ.pos
      analyticOnNhd := fun z hz ↦ (hΦ.analyticOnNhd z hz).add (hqa z (Set.mem_univ z))
      norm_le := fun z hz ↦ ?_
      map_zero := ?_
      fderiv_apply_H := fun w ↦ ?_
      norm_H_le := hΦ.norm_H_le }
  · have hzρ : ‖z‖ < ρ := mem_ball_zero_iff.1 hz
    have hM := hΦ.norm_le z hz
    have hμ : ‖s • ScaledSup.toFun z b₀‖ ≤ ρ := by
      rw [norm_smul]
      exact (hs z).trans hzρ.le
    have hM0 : 0 ≤ M + ρ ^ 2 := by nlinarith [norm_nonneg (Φ z)]
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun j ↦ (pi_norm_le_iff_of_nonneg hM0).2 fun c ↦ ?_
    rw [Pi.add_apply]
    calc ‖Φ z j c + (s • ScaledSup.toFun z b₀) ^ 2‖
        ≤ ‖Φ z j c‖ + ‖s • ScaledSup.toFun z b₀‖ ^ 2 :=
          (norm_add_le _ _).trans (by gcongr; exact norm_pow_le' _ two_pos)
      _ ≤ M + ρ ^ 2 := by
          gcongr
          exact ((norm_le_pi_norm (Φ z j) c).trans (norm_le_pi_norm (Φ z) j)).trans hM
  · rw [Pi.add_apply, hΦ.map_zero]
    funext j c
    simp
  · funext j c
    rw [e, add_apply, Pi.add_apply, Pi.add_apply, hΦ.fderiv_apply_H w,
      hqd 0 (H w) j c]
    simp

/-- **The perturbation of one fine link by a real scalar keeps reality.** -/
theorem IsLayeredChart.IsReal.add_sq_link (hR : IsLayeredChart.IsReal Φ H ρ)
    (b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι) {s : ℂ} (hs : star s = s) :
    IsLayeredChart.IsReal (Φ + fun (z : ScaledSup (layerCurlScaling A L K N Ω))
      (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) H ρ where
  star_apply z hz := by
    funext j c
    rw [Pi.add_apply, Pi.add_apply, hR.star_apply z hz]
    simp [star_pow, star_smul, hs]
  toFun_H_star := hR.toFun_H_star

/-- **The link weight of two charts passes to the derivative of their difference**: if `Φ` and
`Φ + q`, `q z (j, c) = (s z(b₀))²`, both have the averaging weight of one fine link with the
constant `C` on the ball of radius `ρ′`, then at every `z` in both balls the derivative of `q` in
the value `u` of a fine link is at most `2 C ‖z‖ L^{K-j} / L^{(K-j) d} ‖u‖`. -/
theorem norm_fderiv_sq_link_le_of_isLayeredLinkAveraging [FiniteDimensional ℂ A]
    (hΦ : IsLayeredChart Φ H ρ M η) (b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (s : ℂ)
    {ρ' C : ℝ} (h₁ : IsLayeredLinkAveraging Φ ρ' C)
    (h₂ : IsLayeredLinkAveraging (Φ + fun (z : ScaledSup (layerCurlScaling A L K N Ω))
      (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) ρ' C)
    {z : ScaledSup (layerCurlScaling A L K N Ω)} (hz : z ∈ ball 0 ρ) (hz' : z ∈ ball 0 ρ')
    (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) :
    ‖fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) z
        (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      2 * (C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
        ‖u‖) := by
  obtain ⟨hqa, hqd⟩ := analyticOnNhd_sq_link A Ω b₀ s
  have e (x : ScaledSup (layerCurlScaling A L K N Ω)) (hx : x ∈ ball 0 ρ) :
      fderiv ℂ (Φ + fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
        (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) x =
      fderiv ℂ Φ x + fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω))
        (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) x :=
    ((hΦ.analyticOnNhd x hx).differentiableAt.hasFDerivAt.add
      (hqa x (Set.mem_univ x)).differentiableAt.hasFDerivAt).fderiv
  have h1 := h₁ z hz' j c l u
  have h2 := h₂ z hz' j c l u
  rw [e z hz, e 0 (mem_ball_self hΦ.pos)] at h2
  simp only [add_apply, Pi.add_apply] at h2
  simp only [hqd 0, ScaledSup.toFun_zero, Pi.zero_apply, smul_zero, zero_mul, mul_zero,
    add_zero] at h2
  have key : fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
      (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) z
        (ScaledSup.ofFun _ (Pi.single l u)) j c =
      (fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c +
          fderiv ℂ (fun (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1))
            (_ : retainedBonds L N K Ω j) ↦ (s • ScaledSup.toFun z b₀) ^ 2) z
            (ScaledSup.ofFun _ (Pi.single l u)) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l u)) j c) -
        (fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l u)) j c) := by abel
  rw [key]
  exact (norm_sub_le _ _).trans (by linarith)

end Perturbation

/-! ### The (0.4) chart and its perturbation -/

section Instance

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (L) in
/-- **The link weight is not uniform in the depth for the fields of a layered chart** (why
CMP 102b (72) is derived from CMP 98 Proposition 5 for the composite of the one-step averages; a
non-uniformity statement, at a geometry inside the hypotheses of
`isLayeredChart_structureNewCoordC`): there are `ρ > 0`, `M ≥ 0`, `η ≥ 0` and `ϱ₀` (those of the
(0.4) instance) such that for every `C` there are a depth `K` and a volume `N` with the domain
sequence `Ω_j = univ` (separation `ϱ₀`, `2 (R + 1) ≤ L N`) and a complete axial order `o` for
which, at every fine link `b₀`, the (0.4) chart `Φ₀` and `Φ₀ + q`, `q z (j, c) = (L^K z(b₀))²`,
are real layered charts with `H = towerFlatVariationalH` and the constants `ρ, M, η` resp.
`ρ, M + ρ², η`, and on no ball do both have the averaging weight of one fine link with the
constant `C`. -/
theorem not_isLayeredLinkAveraging_and_add_sq_link [Nonempty ι] {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Nontrivial A] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ C : ℝ, ∃ K N : ℕ, ∃ _ : NeZero N,
      IsDomainSequence L N K 0 ϱ₀ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧ ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
      ∀ b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L K N (fun _ ↦ univ) o) ρ M η ∧
        IsLayeredChart.IsReal (fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z))
          (towerFlatVariationalH A L K N (fun _ ↦ univ) o) ρ) ∧
        (IsLayeredChart ((fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) +
            fun z j (_ : retainedBonds L N K (fun _ ↦ univ) j) ↦
              (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2)
          (towerFlatVariationalH A L K N (fun _ ↦ univ) o) ρ (M + ρ ^ 2) η ∧
        IsLayeredChart.IsReal ((fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) +
            fun z j (_ : retainedBonds L N K (fun _ ↦ univ) j) ↦
              (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2)
          (towerFlatVariationalH A L K N (fun _ ↦ univ) o) ρ) ∧
        ∀ ρ' > 0, ¬ (IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) ρ' C ∧
          IsLayeredLinkAveraging ((fun Z : ScaledSup (layerCurlScaling A L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) +
            fun z j (_ : retainedBonds L N K (fun _ ↦ univ) j) ↦
              (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2) ρ' C) := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, Hch⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  refine ⟨ρ, hρ, M, hM, η, hη, ϱ₀, fun C ↦ ?_⟩
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C hL1
  obtain ⟨N, hN0, hΩ, hN, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses (ι := ι) (L := L) (by omega) ϱ₀ K 0
  refine ⟨K, N, hN0, hΩ, hN, o, ho, ho', fun b₀ ↦ ?_⟩
  obtain ⟨hΦ, hR⟩ := Hch ϱ₀ le_rfl N K 0 _ hΩ hN o ho ho'
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := by positivity
  have hval (z : ScaledSup (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) (l) :
      ‖ScaledSup.toFun z l‖ ≤ ‖z‖ * ((L : ℝ) ^ K)⁻¹ := by
    have h := ((CurlNorm.norm_le_iff (norm_nonneg z)).1 le_rfl).1 l
    simpa only [Multiscale.layerScale_const_univ] using h
  have hs (z : ScaledSup (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) :
      ‖((L : ℂ) ^ K)‖ * ‖ScaledSup.toFun z b₀‖ ≤ ‖z‖ := by
    rw [norm_pow, Complex.norm_natCast]
    calc (L : ℝ) ^ K * ‖ScaledSup.toFun z b₀‖ ≤ (L : ℝ) ^ K * (‖z‖ * ((L : ℝ) ^ K)⁻¹) := by
          gcongr
          exact hval z b₀
      _ = ‖z‖ := by field_simp
  have hstar : star ((L : ℂ) ^ K) = (L : ℂ) ^ K := by simp [star_pow]
  refine ⟨⟨hΦ, hR⟩, ⟨hΦ.add_sq_link b₀ hs, hR.add_sq_link b₀ hstar⟩, fun ρ' hρ' h ↦ ?_⟩
  -- the constant field `t 1`
  have hm : 0 < min ρ ρ' := lt_min hρ hρ'
  set t : ℝ := min ρ ρ' / (2 * (L : ℝ) ^ K) with ht
  have ht0 : 0 < t := by positivity
  set z : ScaledSup (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) :=
    ScaledSup.ofFun _ fun _ ↦ (t : ℂ) • (1 : A) with hzdef
  have hz : ‖z‖ ≤ (L : ℝ) ^ K * t := by
    refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · simp only [Multiscale.layerScale_const_univ, hzdef, ScaledSup.toFun_ofFun, norm_smul,
        norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_one]
      field_simp
      rfl
    · have hc : curlC (Pi.single · 1) (ScaledSup.toFun z) p = 0 := by
        simp [hzdef, curlC, curl_apply]
      rw [hc, norm_zero]
      positivity
  have hzt : (L : ℝ) ^ K * t = min ρ ρ' / 2 := by rw [ht]; field_simp
  have hzρ : z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) ρ :=
    mem_ball_zero_iff.2 (by linarith [min_le_left ρ ρ'])
  have hzρ' : z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) ρ' :=
    mem_ball_zero_iff.2 (by linarith [min_le_right ρ ρ'])
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  have key := norm_fderiv_sq_link_le_of_isLayeredLinkAveraging hΦ b₀ ((L : ℂ) ^ K) h.1 h.2
    hzρ hzρ' 0 ⟨⟨0, μ₀⟩, by rw [retainedBonds_univ]; exact Finset.mem_univ _⟩ b₀ 1
  rw [(analyticOnNhd_sq_link A _ b₀ _).2] at key
  have hzb : ScaledSup.toFun z b₀ = (t : ℂ) • (1 : A) := by rw [hzdef, ScaledSup.toFun_ofFun]
  have hvb : ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) (Pi.single b₀ (1 : A))) b₀ = 1 := by
    rw [ScaledSup.toFun_ofFun, Pi.single_eq_same]
  rw [hzb, hvb] at key
  have hcomp : ((L : ℂ) ^ K • (t : ℂ) • (1 : A)) * ((L : ℂ) ^ K • (1 : A)) +
      ((L : ℂ) ^ K • (1 : A)) * ((L : ℂ) ^ K • (t : ℂ) • (1 : A)) =
      ((2 * ((L : ℝ) ^ K) ^ 2 * t : ℝ) : ℂ) • (1 : A) := by
    rw [smul_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul]
    congr 1
    push_cast
    ring
  rw [hcomp, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Fin.val_zero, Nat.sub_zero] at key
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hW : (L : ℝ) ^ K / (L : ℝ) ^ (K * Fintype.card ι) ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ hL1.le (by nlinarith)) (by positivity)
  have hW0 : 0 ≤ (L : ℝ) ^ K / (L : ℝ) ^ (K * Fintype.card ι) := by positivity
  rcases le_or_gt C 0 with hC | hC
  · nlinarith [norm_nonneg z, mul_nonneg (mul_nonneg (neg_nonneg.2 hC) (norm_nonneg z)) hW0]
  · have h1 : C * ‖z‖ ≤ C * ((L : ℝ) ^ K * t) := mul_le_mul_of_nonneg_left hz hC.le
    have h2 : C * ((L : ℝ) ^ K * t) < (L : ℝ) ^ K * ((L : ℝ) ^ K * t) :=
      mul_lt_mul_of_pos_right hK (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ C * ‖z‖)]

open scoped Matrix.Norms.L2Operator in
variable (L) in
/-- **Tracelessness does not follow from the fields of a layered chart** (`2 × 2` matrices; at a
geometry inside the hypotheses of `isLayeredChart_structureNewCoordC`): with the constants of the
(0.4) instance, at every depth `K`, for the volume `N`, the domain sequence `Ω_j = univ` and the
axial order `o` of `towerFlatLinearizingMap_spec_hypotheses`, and at every fine link `b₀`, the
(0.4) chart `Φ₀` and `Φ₀ + q`, `q z (j, c) = (L^K z(b₀))²`, are layered charts with
`H = towerFlatVariationalH` and the constants `ρ, M, η` resp. `ρ, M + ρ², η`, and on no ball are
both traceless: at the traceless constant field `t diag(1, −1)` the rows of `q` are
`(L^K t)² 1`. -/
theorem not_isTracelessLayeredChart_and_add_sq_link [Nonempty ι] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ M ≥ 0, ∃ η ≥ 0, ∃ ϱ₀ : ℝ, ∀ K : ℕ, ∃ N : ℕ, ∃ _ : NeZero N,
      IsDomainSequence L N K 0 ϱ₀ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧ ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
      ∀ b₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z))
          (towerFlatVariationalH (Matrix (Fin 2) (Fin 2) ℂ) L K N (fun _ ↦ univ) o) ρ M η ∧
        IsLayeredChart ((fun Z : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) +
            fun z j (_ : retainedBonds L N K (fun _ ↦ univ) j) ↦
              (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2)
          (towerFlatVariationalH (Matrix (Fin 2) (Fin 2) ℂ) L K N (fun _ ↦ univ) o) ρ
          (M + ρ ^ 2) η ∧
        ∀ ρ' > 0, ¬ (IsTracelessLayeredChart (fun Z : ScaledSup (layerCurlScaling
            (Matrix (Fin 2) (Fin 2) ℂ) L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) ρ' ∧
          IsTracelessLayeredChart ((fun Z : ScaledSup (layerCurlScaling
            (Matrix (Fin 2) (Fin 2) ℂ) L K N
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) ↦
            structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
              (retainedBonds L N K (fun _ ↦ univ)) (ScaledSup.toFun Z)) +
            fun z j (_ : retainedBonds L N K (fun _ ↦ univ) j) ↦
              (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2) ρ') := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, Hch⟩ :=
    isLayeredChart_structureNewCoordC (ι := ι) (Matrix (Fin 2) (Fin 2) ℂ) L hL
  refine ⟨ρ, hρ, M, hM, η, hη, ϱ₀, fun K ↦ ?_⟩
  obtain ⟨N, hN0, hΩ, hN, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses (ι := ι) (L := L) (by omega) ϱ₀ K 0
  refine ⟨N, hN0, hΩ, hN, o, ho, ho', fun b₀ ↦ ?_⟩
  obtain ⟨hΦ, -⟩ := Hch ϱ₀ le_rfl N K 0 _ hΩ hN o ho ho'
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := by positivity
  have hval (z : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) (l) :
      ‖ScaledSup.toFun z l‖ ≤ ‖z‖ * ((L : ℝ) ^ K)⁻¹ := by
    have h := ((CurlNorm.norm_le_iff (norm_nonneg z)).1 le_rfl).1 l
    simpa only [Multiscale.layerScale_const_univ] using h
  have hs (z : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) :
      ‖((L : ℂ) ^ K)‖ * ‖ScaledSup.toFun z b₀‖ ≤ ‖z‖ := by
    rw [norm_pow, Complex.norm_natCast]
    calc (L : ℝ) ^ K * ‖ScaledSup.toFun z b₀‖ ≤ (L : ℝ) ^ K * (‖z‖ * ((L : ℝ) ^ K)⁻¹) := by
          gcongr
          exact hval z b₀
      _ = ‖z‖ := by field_simp
  refine ⟨hΦ, hΦ.add_sq_link b₀ hs, fun ρ' hρ' h ↦ ?_⟩
  -- the traceless constant field `t diag(1, −1)`
  set D₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1] with hD₀
  have hm : 0 < min ρ ρ' := lt_min hρ hρ'
  have hD : 0 ≤ ‖D₀‖ := norm_nonneg _
  set t : ℝ := min ρ ρ' / (2 * (L : ℝ) ^ K * (‖D₀‖ + 1)) with ht
  have ht0 : 0 < t := by positivity
  set z : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))) :=
    ScaledSup.ofFun _ fun _ ↦ (t : ℂ) • D₀ with hzdef
  have hz : ‖z‖ ≤ (L : ℝ) ^ K * t * ‖D₀‖ := by
    refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · simp only [Multiscale.layerScale_const_univ, hzdef, ScaledSup.toFun_ofFun, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      field_simp
      rfl
    · have hc : curlC (Pi.single · 1) (ScaledSup.toFun z) p = 0 := by
        simp [hzdef, curlC, curl_apply]
      rw [hc, norm_zero]
      positivity
  have hzt : (L : ℝ) ^ K * t * ‖D₀‖ < min ρ ρ' := by
    have e : (L : ℝ) ^ K * t * ‖D₀‖ = min ρ ρ' / 2 * (‖D₀‖ / (‖D₀‖ + 1)) := by
      rw [ht]
      field_simp
    have h2 : ‖D₀‖ / (‖D₀‖ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h3 : 0 ≤ ‖D₀‖ / (‖D₀‖ + 1) := by positivity
    rw [e]
    nlinarith
  have hzρ' : z ∈ ball (0 : ScaledSup (layerCurlScaling (Matrix (Fin 2) (Fin 2) ℂ) L K N
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))))) ρ' :=
    mem_ball_zero_iff.2 (by linarith [min_le_right ρ ρ'])
  have htr (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      (ScaledSup.toFun z l).trace = 0 := by
    simp [hzdef, hD₀, Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_two]
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  have h1 := h.1 z hzρ' htr 0 ⟨⟨0, μ₀⟩, by rw [retainedBonds_univ]; exact Finset.mem_univ _⟩
  have h2 := h.2 z hzρ' htr 0 ⟨⟨0, μ₀⟩, by rw [retainedBonds_univ]; exact Finset.mem_univ _⟩
  beta_reduce at h1
  simp only [Pi.add_apply, Matrix.trace_add] at h2
  rw [h1, zero_add] at h2
  have hsq : D₀ ^ 2 = 1 := by
    rw [hD₀, sq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  have hq : (((L : ℂ) ^ K) • ScaledSup.toFun z b₀) ^ 2 =
      (((L : ℂ) ^ K * t) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hzdef, ScaledSup.toFun_ofFun, smul_smul, smul_pow, hsq]
  rw [hq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h2
  have hne : ((L : ℂ) ^ K * t) ^ 2 * ((2 : ℕ) : ℂ) ≠ 0 := by
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero K hL0) ht')) (by norm_num)
  exact hne h2

end Instance

end LatticeGauge
