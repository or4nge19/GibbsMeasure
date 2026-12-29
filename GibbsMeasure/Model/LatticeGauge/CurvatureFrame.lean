/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.TorusFrame
public import GibbsMeasure.Model.LatticeGauge.TowerContourJet
public import GibbsMeasure.Model.LatticeGauge.LargeField.BoxGeometry

/-!
# The frame of the constant curvature torus field near a site

The torus field `T = torusCurvatureField M θ c κ` is, near a base site `y`, a gauge transform of
the affine field `θ(v, e_μ)` of [CA] Definition 10.6 centred at `y` (`v` the displacement of the
site from `y`, read through the centred lift `centredLift`): with `g = φ ∘ centredLift y`,
`φ(u) = θ(ŷ, u) + c · u - G(u)`, `G` the transition gauge,

  `T(l) + g(x) - g(x + e_μ) = θ(v(x), e_μ)`

on every link `l = (x, μ)` with `|v(x)| ≤ w` that does not cross the Dirac string
(`θ(z - z̃, wrap) = 0`, `torusCurvatureField_torusCast`; this fails on the links reading the corner
plaquettes, `torusCurvatureField_corner`). The right-hand side is the restriction of a frame field
`B'` small on the whole torus: `B'(x, μ) = θ(τ_w(v(x)), e_μ)`, `τ_w` the tent cutoff (the
identity on `[-w, w]`, `0` outside `(-2w, 2w)`, `1`-Lipschitz), with `|B'| ≤ d w Θ` and curls at
most `2 Θ`, `Θ` a bound on `|θ(e_a, e_b)|` and `M ≥ 4 w + 2` (`exists_curvatureFrame`).

This is the frame in which the jets along a generator
(`exists_norm_iteratedDeriv_towerAverageDeriv_le`, `exists_norm_iteratedDeriv_contourSliceDeriv_le`)
apply to the constant curvature background, on the coarse links whose read cone avoids the
corners (`exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame`, for every family of link
sets closed under reading).

**The cones off the seam.** For a fine site `x`, the links of level `j` within
`R_j = (3 d + 2) L (L^{j-i} - 1) / (L - 1)` of the block of level `j` of `x` are closed under
reading (`torusDist_towerIndex_le_of_mem_blockAverageReadLinks`), and the steps of the contour
variable of `x` lie within `2 d L` of its blocks
(`torusDist_towerIndex_succ_le_of_mem_pathLinks_averageStep`). A link off the last slice of the
fundamental domain does not wrap (`torusWrap_eq_zero`), so a ball of radius `w` around a site at
least `w` from the seam lies off the Dirac string
(`abs_valMinAbs_le_and_string_of_torusDist_le`; such sites exist,
`exists_forall_le_val_and_val_add_lt`). Hence, with one frame gauge for `x`:

* `exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame_towerIndex`: (M3) in the frame on
  every coarse link of every level `i ≤ K` in the block chain of `x`, for `R_K ≤ w`;
* `exists_norm_iteratedDeriv_contourSliceDeriv_curvatureFrame`: the jets of Q′ (the linearised
  contour gauges of depth `m`) in the frame at `x`, for `(3 d + 2) L (L^m - 1) / (L - 1) ≤ w`.

All bounds are on the jets at `s = 0` of the frame family `u_s · U_s`, not on those of `Q_i(U_s)`
itself (`towerAverageJet`).

**The affine frame** (rs21 §3.1). Under flux quantization the nonabelian field
`exp (i T t₀)` has a frame with no seam condition and no bound on the symmetric part of `θ`: for
every corner `a`, a gauge valued in `exp (i ℝ t₀)` turns every link `(x, μ)` of the box
`a + [0, M - 1)^ι` into the Landau field `exp (i ∑_{ν < μ} F_{νμ} r_ν t₀)`, `r = torusLift (x - a)`,
`F_{νμ} = θ(e_ν, e_μ) - θ(e_μ, e_ν)` (`exists_affineFrame_lineField_torusCurvatureField`; the
symmetric remainder `θ - θ_L` is a gradient, `sub_intPhase_landau_symm`). At the background `U_s`
the links of a box of side `w` are then within `d w |s| Θ ‖t₀‖` of `1`, `Θ` a bound on the
antisymmetric part only (`exists_affineFrame_curvatureBackground`, rs21 (3.2)): linear in `w`,
where the box-tree frame `torusFrame` gives `O(w² δ)`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The frame of the constant curvature torus field near a site**: see the module
documentation. -/
theorem exists_curvatureFrame {M : ℕ} [NeZero M] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (κ : (ι → ℤ) →+ ℝ) (y : ι → ZMod M) {w : ℕ} (hMw : 4 * w + 2 ≤ M) {Θ : ℝ}
    (hΘ : ∀ a b : ι, |θ (Pi.single a 1) (Pi.single b 1)| ≤ Θ) :
    ∃ g : (ι → ZMod M) → ℝ, ∃ B' : LatticeLink (ι → ZMod M) ι → ℝ,
      (∀ l : LatticeLink (ι → ZMod M) ι, (∀ a, |(l.site a - y a).valMinAbs| ≤ w) →
        θ (centredLift y l.site - ZMod.torusLift l.site) (torusWrap l) = 0 →
        torusCurvatureField M θ c κ l + g l.site - g (l.target (Pi.single · 1)) = B' l) ∧
      (∀ l, |B' l| ≤ Fintype.card ι * w * Θ) ∧
      ∀ p : LatticePlaquette (ι → ZMod M) ι,
        |B' ⟨p.site, p.dir1⟩ + B' ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          B' ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - B' ⟨p.site, p.dir2⟩| ≤ 2 * Θ := by
  classical
  -- the tent cutoff
  set τ : ℤ → ℤ := fun n ↦ max (-(w : ℤ)) (min w n) - max 0 (min (w : ℤ) (n - w)) -
    min 0 (max (-(w : ℤ)) (n + w)) with hτ
  have hτid (n : ℤ) (h : |n| ≤ w) : τ n = n := by
    simp only [hτ]; rw [abs_le] at h; omega
  have hτle (n : ℤ) : |τ n| ≤ w := by
    simp only [hτ]; rw [abs_le]; omega
  have hτ1 (n : ℤ) : |τ (n + 1) - τ n| ≤ 1 := by
    simp only [hτ]; rw [abs_le]; omega
  have hτ0 (n : ℤ) (h : 2 * (w : ℤ) ≤ |n|) : τ n = 0 := by
    simp only [hτ]; rw [le_abs] at h; omega
  -- one step of the centred displacement
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast NeZero.one_le
  have hstep (a : ZMod M) : (a + 1).valMinAbs = a.valMinAbs + 1 ∨
      ((a + 1).valMinAbs = a.valMinAbs + 1 - M ∧ (M : ℤ) < (a.valMinAbs + 1) * 2) := by
    have hm := ZMod.valMinAbs_mem_Ioc a
    rw [Set.mem_Ioc] at hm
    by_cases h : (a.valMinAbs + 1) * 2 ≤ M
    · left
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, h⟩
      · push_cast [ZMod.coe_valMinAbs]; rfl
      · omega
    · right
      refine ⟨(ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩, by omega⟩
      · push_cast [ZMod.coe_valMinAbs, ZMod.natCast_self]; ring
      · omega
      · omega
  -- the displacement, its tent and the lift
  set v : (ι → ZMod M) → ι → ℤ := fun x a ↦ (x a - y a).valMinAbs with hv
  set tv : (ι → ZMod M) → ι → ℤ := fun x a ↦ τ (v x a) with htv
  set z₀ : ι → ℤ := fun a ↦ (y a).valMinAbs with hz₀
  have hcl (x : ι → ZMod M) : centredLift y x = z₀ + v x := by
    funext a
    simp only [centredLift, hz₀, hv, Pi.add_apply]
  set φ : (ι → ℤ) → ℝ := fun u ↦ θ z₀ u + ∑ a, c a * (u a : ℝ) - transitionGauge M θ κ u with hφ
  -- `θ(t, e_b)` in coordinates
  have hθsum (t : ι → ℤ) (b : ι) :
      θ t (Pi.single b 1) = ∑ a, (t a : ℝ) * θ (Pi.single a 1) (Pi.single b 1) := by
    conv_lhs => rw [pi_eq_sum_univ' t]
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul]
  have hΘ0 (b : ι) : 0 ≤ Θ := (abs_nonneg _).trans (hΘ b b)
  -- one step of the tent of the displacement
  have hshift (x : ι → ZMod M) (b : ι) :
      ∃ δ : ℤ, |δ| ≤ 1 ∧ tv (x + Pi.single b 1) = tv x + δ • Pi.single b 1 := by
    refine ⟨tv (x + Pi.single b 1) b - tv x b, ?_, ?_⟩
    · simp only [htv, hv, Pi.add_apply, Pi.single_eq_same]
      have e : x b + 1 - y b = (x b - y b) + 1 := by ring
      rw [e]
      have hm := ZMod.valMinAbs_mem_Ioc (x b - y b)
      rw [Set.mem_Ioc] at hm
      rcases hstep (x b - y b) with h1 | ⟨h1, h2⟩
      · rw [h1]
        exact hτ1 _
      · rw [h1, hτ0 _ (by rw [le_abs]; omega), hτ0 _ (by rw [le_abs]; omega)]
        simp
    · funext a
      by_cases h : a = b
      · subst h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        ring
      · simp only [htv, hv, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, add_zero,
          smul_zero]
  refine ⟨fun x ↦ φ (centredLift y x), fun l ↦ θ (tv l.site) (Pi.single l.dir 1), ?_, ?_, ?_⟩
  · rintro ⟨x, μ⟩ hl hd
    simp only at hl hd ⊢
    -- no wrap of the centred lift along the link
    have hsh : centredLift y (x + Pi.single μ 1) = centredLift y x + Pi.single μ 1 := by
      rw [hcl, hcl]
      funext a
      by_cases h : a = μ
      · subst h
        simp only [hv, Pi.add_apply, Pi.single_eq_same]
        have e : x a + 1 - y a = (x a - y a) + 1 := by ring
        rw [e]
        rcases hstep (x a - y a) with h1 | ⟨h1, h2⟩
        · rw [h1]
          ring
        · exfalso
          have := hl a
          rw [abs_le] at this
          omega
      · simp only [hv, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    have hT := torusCurvatureField_torusCast (M := M) θ c κ (centredLift y x) μ
    rw [torusCast_centredLift] at hT
    have htgt : (⟨x, μ⟩ : LatticeLink (ι → ZMod M) ι).target (Pi.single · 1) =
        x + Pi.single μ 1 := rfl
    have htvx : tv x = v x := funext fun a ↦ hτid _ (hl a)
    rw [hT, hd, htgt, hsh, htvx]
    simp only [hφ, hcl, Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk,
      linearCurvatureField, map_add, AddMonoidHom.add_apply, Pi.add_apply, Int.cast_add,
      mul_add, Finset.sum_add_distrib]
    have hs : ∑ a, c a * ((Pi.single μ (1 : ℤ) : ι → ℤ) a : ℝ) = c μ := by
      simp [Pi.single_apply]
    rw [hs]
    ring
  · intro l
    change |θ (tv l.site) (Pi.single l.dir 1)| ≤ _
    rw [hθsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (a : ι) : |((tv l.site a : ℤ) : ℝ) * θ (Pi.single a 1) (Pi.single l.dir 1)| ≤
        (w : ℝ) * Θ := by
      rw [abs_mul]
      refine mul_le_mul ?_ (hΘ a l.dir) (abs_nonneg _) (by positivity)
      exact_mod_cast hτle _
    refine (Finset.sum_le_sum fun a _ ↦ h a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · rintro ⟨x, μ, ν, hμν⟩
    simp only
    obtain ⟨δμ, hδμ, eμ⟩ := hshift x μ
    obtain ⟨δν, hδν, eν⟩ := hshift x ν
    rw [eμ, eν]
    simp only [map_add, AddMonoidHom.add_apply]
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, zsmul_eq_mul,
      zsmul_eq_mul]
    have e : θ (tv x) (Pi.single μ 1) +
        (θ (tv x) (Pi.single ν 1) + (δμ : ℝ) * θ (Pi.single μ 1) (Pi.single ν 1)) -
        (θ (tv x) (Pi.single μ 1) + (δν : ℝ) * θ (Pi.single ν 1) (Pi.single μ 1)) -
        θ (tv x) (Pi.single ν 1) =
        (δμ : ℝ) * θ (Pi.single μ 1) (Pi.single ν 1) -
          (δν : ℝ) * θ (Pi.single ν 1) (Pi.single μ 1) := by ring
    rw [e]
    have h1 : |(δμ : ℝ)| ≤ 1 := by exact_mod_cast hδμ
    have h2 : |(δν : ℝ)| ≤ 1 := by exact_mod_cast hδν
    have h3 := hΘ μ ν
    have h4 := hΘ ν μ
    have hΘ0' := hΘ0 μ
    calc _ ≤ |(δμ : ℝ) * θ (Pi.single μ 1) (Pi.single ν 1)| +
          |(δν : ℝ) * θ (Pi.single ν 1) (Pi.single μ 1)| := abs_sub _ _
      _ ≤ 1 * Θ + 1 * Θ := by
          rw [abs_mul, abs_mul]
          gcongr
      _ = 2 * Θ := by ring

/-! ### The frame jets at the constant curvature background ((M3) in the frame of a coarse link)

The bounds below are on the jets at `s = 0` of the **frame family** `u_s · U_s`, not on those of
`Q_i(U_s)` itself (`towerAverageJet`, `exists_hasSum_towerAverageJet`). -/

section M3

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] in
/-- The fields along a generator are analytic in the parameter, and `1` at `0`. -/
theorem analyticAt_coe_lineField_smul {X : Type*} (t₀ : selfAdjoint A)
    (B : LatticeLink X ι → ℝ) (l : LatticeLink X ι) :
    AnalyticAt ℝ (fun s : ℝ ↦ (lineField t₀ (s • B) l : A)) 0 := by
  have e : (fun s : ℝ ↦ (lineField t₀ (s • B) l : A)) =
      fun s ↦ NormedSpace.exp (s • (Complex.I • (B l • (t₀ : A)))) := by
    funext s
    simp only [lineField, selfAdjoint.expUnitary_coe, Pi.smul_apply, smul_eq_mul,
      selfAdjoint.val_smul]
    congr 1
    rw [mul_smul, smul_comm s Complex.I]
  rw [e]
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)

omit [Fintype ι] [NeZero L] in
/-- **The frame family is a field along the generator**: the gauge transform of `U_s` by
`u_s = exp (i s g t₀)` is `exp (i s B'' t₀)`, `B'' = T + g ∘ site - g ∘ target` the gauge transform
of the torus field `T`. -/
theorem gaugeTransform_curvatureBackground {N K : ℕ} [NeZero N] (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (tw : ι → ℝ) (g : (ι → ZMod (towerSize L N K)) → ℝ) (s : ℝ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ selfAdjoint.expUnitary ((s * g x) • t₀)) (curvatureBackground L N K t₀ θ tw s) =
      lineField t₀ (s • fun l ↦ torusCurvatureField (towerSize L N K) θ tw 0 l + g l.site -
        g (l.target (Pi.single · 1))) := by
  funext l
  have hU : curvatureBackground L N K t₀ θ tw s l =
      selfAdjoint.expUnitary ((s * torusCurvatureField (towerSize L N K) θ tw 0 l) • t₀) := by
    have h := torusCurvatureField_smul (towerSize L N K) s θ tw 0
    rw [smul_zero] at h
    simp only [curvatureBackground, lineField, h, Pi.smul_apply, smul_eq_mul]
  rw [gaugeTransform_apply, hU, expUnitary_inv, ← neg_smul, ← expUnitary_smul_add,
    ← expUnitary_smul_add]
  simp only [lineField, Pi.smul_apply, smul_eq_mul]
  congr 2
  ring

variable (A L) in
/-- **The jets at `s = 0` of the frame family of the constant curvature background, uniformly in
the volume and the depth** ((M3) in the frame of a coarse link, ruling 2026-10-30 (2)): with `r`,
`C` of `exists_norm_iteratedDeriv_towerAverageDeriv_le`, on every tower, for a base site `y` and a
radius `w` with `M ≥ 4 w + 2`, there is a frame gauge `g` (`exists_curvatureFrame`) such that on
every coarse link `c` of level `i` whose read cone `S` (a family of link sets closed under reading)
lies within `w` of `y` and off the Dirac string, the linearised averages at the frame family
`u_s · U_s`, `u_s = exp (i s g t₀)`, have jets
`‖∂_s^j Q_i(u_s · U_s) Y (c)|_{s=0}‖ ≤ j! C σ_i υ (β / r)^j`, `σ_i = L^{K-i} η`, for every `β` with
`d w Θ ‖t₀‖ ≤ η β` and `2 Θ ‖t₀‖ ≤ η² β`. By gauge covariance
(`coe_towerAverageDeriv_gaugeTransform`) the frame family is `Ad(ū_s) Q_i(U_s) (Ad(u_s⁻¹) Y) (c)`.
The links whose cone reads a corner plaquette get no such claim (`torusCurvatureField_corner`).
The cone hypotheses have a witness at every level `i ≤ K`
(`exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame_towerIndex`). -/
theorem exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (tw : ι → ℝ) (Θ : ℝ),
      (∀ a b : ι, |θ (Pi.single a 1) (Pi.single b 1)| ≤ Θ) →
      ∀ (y : ι → ZMod (towerSize L N K)) (w : ℕ), 4 * w + 2 ≤ towerSize L N K →
      ∃ g : (ι → ZMod (towerSize L N K)) → ℝ,
      ∀ (β : ℝ), 0 < β → (Fintype.card ι * w * Θ) * ‖(t₀ : A)‖ ≤ η * β →
        2 * Θ * ‖(t₀ : A)‖ ≤ η ^ 2 * β →
      ∀ (Y : FineField ι A L N K) (υ : ℝ), 0 < υ → (∀ l, ‖(Y l : A)‖ ≤ η * υ) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * υ) →
      ∀ (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)),
        (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c,
          l ∈ S (j + 1)) →
        (∀ l ∈ S K, ∀ a, |(l.site a - y a).valMinAbs| ≤ w) →
        (∀ l ∈ S K, θ (centredLift y l.site - ZMod.torusLift l.site) (torusWrap l) = 0) →
      ∀ {i : ℕ}, i ≤ K → ∀ c ∈ S i, ∀ j : ℕ,
        ‖iteratedDeriv j (fun s : ℝ ↦ towerAverageDeriv
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun x ↦ selfAdjoint.expUnitary ((s * g x) • t₀))
            (curvatureBackground L N K t₀ θ tw s)) i Y c) 0‖ ≤
          j.factorial * C * ((L : ℝ) ^ (K - i) * η) * υ * (β / r) ^ j := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_norm_iteratedDeriv_towerAverageDeriv_le (ι := ι) A L hL
  refine ⟨r, hr, C, hC, fun N K _ η hη hN hσ t₀ θ tw Θ hΘ y w hMw ↦ ?_⟩
  obtain ⟨g, B', hfr, hBl, hBc⟩ := exists_curvatureFrame θ tw 0 y hMw hΘ
  refine ⟨g, fun β hβ hB1 hB2 Y υ hυ hYl hYc S hS hbox hstr i hi c hc j ↦ ?_⟩
  set T := torusCurvatureField (towerSize L N K) θ tw 0 with hT
  set B'' : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ :=
    fun l ↦ T l + g l.site - g (l.target (Pi.single · 1)) with hB''
  -- the frame family is a field along the generator
  have hgT (s : ℝ) : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x ↦ selfAdjoint.expUnitary ((s * g x) • t₀)) (curvatureBackground L N K t₀ θ tw s) =
      lineField t₀ (s • B'') :=
    gaugeTransform_curvatureBackground t₀ θ tw g s
  -- the frame field on the read cone
  have hagree (s : ℝ) : ∀ l ∈ S K, lineField t₀ (s • B'') l = lineField t₀ (s • B') l := by
    intro l hl
    simp only [lineField, Pi.smul_apply, hB'', hfr l (hbox l hl) (hstr l hl)]
  -- the jets of the frame field
  have hjet := H N K η hη hN hσ t₀ B' Y β υ hβ hυ (fun l ↦ ?_) (fun p ↦ ?_) hYl hYc hi c j
  · refine (le_of_eq ?_).trans hjet
    congr 1
    have hev : (fun s : ℝ ↦ towerAverageDeriv
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ selfAdjoint.expUnitary ((s * g x) • t₀))
          (curvatureBackground L N K t₀ θ tw s)) i Y c) =ᶠ[𝓝 0]
        fun s : ℝ ↦ towerAverageDeriv (lineField t₀ (s • B')) i Y c := by
      have h0 (B₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) :
          lineField t₀ ((0 : ℝ) • B₀) = 1 := by
        funext l
        simp [lineField, selfAdjoint.expUnitary_zero]
      have hd₁ := eventually_differentiableAt_levelCoord (A := A) (L := L) (N := N) (K := K)
        (F := fun s ↦ lineField t₀ (s • B'')) (analyticAt_coe_lineField_smul t₀ B'') (h0 B'') hi
      have hd₂ := eventually_differentiableAt_levelCoord (A := A) (L := L) (N := N) (K := K)
        (F := fun s ↦ lineField t₀ (s • B')) (analyticAt_coe_lineField_smul t₀ B') (h0 B') hi
      filter_upwards [hd₁, hd₂] with s h₁ h₂
      simp only [hgT]
      exact towerAverageDeriv_apply_congr hS (hagree s) (fun _ _ ↦ rfl) hi h₁ h₂ hc
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  · rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs]
    calc |B' l| * ‖(t₀ : A)‖ ≤ (Fintype.card ι * w * Θ) * ‖(t₀ : A)‖ :=
          mul_le_mul_of_nonneg_right (hBl l) (norm_nonneg _)
      _ ≤ η * β := hB1
  · have e : curlC (Pi.single · 1) (fun l ↦ ((B' l • t₀ : selfAdjoint A) : A)) p =
        (B' ⟨p.site, p.dir1⟩ + B' ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          B' ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - B' ⟨p.site, p.dir2⟩) • (t₀ : A) := by
      simp only [curlC_eq_sub, selfAdjoint.val_smul, add_smul, sub_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 2 * Θ * ‖(t₀ : A)‖ := mul_le_mul_of_nonneg_right (hBc p) (norm_nonneg _)
      _ ≤ η ^ 2 * β := hB2

end M3

/-! ### The read cones of the block chain of a site, off the seam -/

section Cone

omit [Fintype ι] in
/-- **A link off the seam does not wrap**: `torusWrap l = 0` when the site of `l` is not on the
last slice `x_μ = M - 1` of its direction. -/
theorem torusWrap_eq_zero {M : ℕ} [NeZero M] {l : LatticeLink (ι → ZMod M) ι}
    (h : (l.site l.dir).val + 1 < M) : torusWrap l = 0 := by
  have h1 : (1 : ZMod M).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  funext a
  simp only [torusWrap, LatticeLink.target, ZMod.torusLift_apply, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply]
  by_cases ha : a = l.dir
  · subst ha
    rw [Pi.single_eq_same, Pi.single_eq_same, ZMod.val_add_of_lt (by rw [h1]; exact h), h1]
    push_cast
    ring
  · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne ha, add_zero, add_zero, sub_self]

/-- **A ball off the seam**: if `z` is within `w` of `x` and `x` is at least `w` from both ends of
the fundamental domain `[0, M)`, with room for one more step, then `z` is not on the last slice. -/
theorem val_add_one_lt_of_abs_valMinAbs_sub_le {M : ℕ} [NeZero M] {x z : ZMod M} {w : ℕ}
    (hz : |(z - x).valMinAbs| ≤ w) (hx₀ : w ≤ x.val) (hx₁ : x.val + w + 1 < M) :
    z.val + 1 < M := by
  have e : (((x.val : ℤ) + (z - x).valMinAbs : ℤ) : ZMod M) = z := by
    push_cast [ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    ring
  have hv := ZMod.val_intCast (n := M) ((x.val : ℤ) + (z - x).valMinAbs)
  rw [e] at hv
  rw [abs_le] at hz
  have h0 : 0 ≤ (x.val : ℤ) + (z - x).valMinAbs := by omega
  have h1 : (x.val : ℤ) + (z - x).valMinAbs < M := by omega
  rw [Int.emod_eq_of_lt h0 h1] at hv
  omega

omit [Fintype ι] [LinearOrder ι] in
/-- **Sites off the seam exist**: for `2 w + 2 ≤ M`, the site with every coordinate `w` is at
least `w` from both ends of the fundamental domain, with room for one more step. -/
theorem exists_forall_le_val_and_val_add_lt {M w : ℕ} (hM : 2 * w + 2 ≤ M) :
    ∃ x : ι → ZMod M, ∀ a, w ≤ (x a).val ∧ (x a).val + w + 1 < M := by
  have : NeZero M := ⟨by omega⟩
  refine ⟨fun _ ↦ (w : ZMod M), fun a ↦ ?_⟩
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **The links near a site off the seam are in the frame of `exists_curvatureFrame`**: within
`w` of `x` in every coordinate, and off the Dirac string (they do not wrap). -/
theorem abs_valMinAbs_le_and_string_of_torusDist_le {M : ℕ} [NeZero M]
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) {x : ι → ZMod M} {w : ℕ}
    (hx : ∀ a, w ≤ (x a).val ∧ (x a).val + w + 1 < M) {l : LatticeLink (ι → ZMod M) ι}
    (hl : torusDist l.site x ≤ w) :
    (∀ a, |(l.site a - x a).valMinAbs| ≤ w) ∧
      θ (centredLift x l.site - ZMod.torusLift l.site) (torusWrap l) = 0 := by
  have hb (a : ι) : |(l.site a - x a).valMinAbs| ≤ w := by
    have h : (((l.site a - x a).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist l.site x :=
      Finset.single_le_sum (f := fun ν ↦ (((l.site ν - x ν).valMinAbs.natAbs : ℕ) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h.trans hl
  refine ⟨hb, ?_⟩
  rw [torusWrap_eq_zero (val_add_one_lt_of_abs_valMinAbs_sub_le (hb l.dir) (hx l.dir).1
    (hx l.dir).2), map_zero]

variable {L : ℕ} [NeZero L]

/-- **One reading step along the block chain of a site**: if the coarse link `c` of level `j`
lies within `R_j` of the block of level `j` of the fine site `x`, the links read by the block
average on `c` lie within `R_{j+1}` of the block of level `j + 1`, for the radii
`R_j = (3 d + 2) L (L^j / L^i - 1) / (L - 1)` (`R_{j+1} = L R_j + (3 d + 2) L`: one block average
reads within `2 (d + 1) L` of the centre of the block of `c`,
`LargeField.torusDist_site_le_of_mem_blockAverageReadLinks`, and the centre is within `d L` of
every site of its block). -/
theorem torusDist_towerIndex_le_of_mem_blockAverageReadLinks (hL : 2 ≤ L) {N K : ℕ} [NeZero N]
    (x : ι → ZMod (towerSize L N K)) (i : ℕ) {j : ℕ} (hj : j < K)
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (hc : torusDist c.site (towerIndex L N K j x) ≤
      (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ j / L ^ i - 1) / (L - 1))
    {l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N j) c) :
    torusDist l.site (towerIndex L N K (j + 1) x) ≤
      (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ (j + 1) / L ^ i - 1) / (L - 1) := by
  change torusDist (M := L * towerSize L N j) l.site (towerIndex L N K (j + 1) x) ≤ _
  have h₁ := LargeField.torusDist_site_le_of_mem_blockAverageReadLinks hl
  have h₂ := torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j) c.site
    (towerIndex L N K j x)
  have h₃ := Abelian.torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j)
    (towerIndex L N K (j + 1) x)
  rw [torusBlockIndex_towerIndex_succ hj x] at h₃
  have h₃' := (torusDist_comm (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x))
    (towerIndex L N K (j + 1) x)).trans_le h₃
  have h₄ := torusDist_triangle (M := L * towerSize L N j) l.site
    (torusBlockCenter L (towerSize L N j) c.site) (towerIndex L N K (j + 1) x)
  have h₅ := torusDist_triangle (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) c.site)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x)) (towerIndex L N K (j + 1) x)
  have h₆ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)
  have hL1 : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have e : (L : ℝ) * ((3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ j / L ^ i - 1) / (L - 1)) +
      (3 * Fintype.card ι + 2) * L =
      (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ (j + 1) / L ^ i - 1) / (L - 1) := by
    field_simp
    ring
  linarith

/-- **The steps of the contour variable run near the block chain**: the links of the step of `x`
from level `i` lie within `2 d L` of the block of level `i + 1` of `x`. -/
theorem torusDist_towerIndex_succ_le_of_mem_pathLinks_averageStep {N K : ℕ} [NeZero N]
    {o : List ι} (ho : o.Nodup) {i : ℕ} (hi : i + 1 ≤ K) (x : ι → ZMod (towerSize L N K))
    {l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι}
    (hl : l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
      (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))) :
    torusDist l.site (towerIndex L N K (i + 1) x) ≤ 2 * Fintype.card ι * L := by
  change torusDist (M := L * towerSize L N i) l.site (towerIndex L N K (i + 1) x) ≤ _
  have h₁ := torusDist_le_of_mem_pathLinks hl
  have hlen := length_axialWord_le ho (L := L)
    fun ν ↦ natAbs_torusBlockOffset_le (towerIndex L N K (i + 1) x) ν
  have hlen' : ((axialWord o (torusBlockOffset L (towerSize L N i)
      (towerIndex L N K (i + 1) x))).length : ℝ) ≤ Fintype.card ι * L := by
    exact_mod_cast hlen
  have h₂ := Abelian.torusDist_torusBlockCenter_le (L := L) (N := towerSize L N i)
    (towerIndex L N K (i + 1) x)
  rw [torusBlockIndex_towerIndex_succ hi x] at h₂
  have h₂' := (torusDist_comm (M := L * towerSize L N i)
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
    (towerIndex L N K (i + 1) x)).trans_le h₂
  have h₃ := torusDist_triangle (M := L * towerSize L N i) l.site
    (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x)) (towerIndex L N K (i + 1) x)
  linarith

end Cone

/-! ### (M3) and the jets of Q′ on the block chain of a site off the seam, at every level -/

section Chain

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The frame jets at the constant curvature background on the block chain of a site, at every
level** ((M3) in the frame; the cone hypotheses of
`exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame` discharged): with `r`, `C` of that
theorem, for a fine site `x` at least `w` from the seam in every coordinate
(`exists_forall_le_val_and_val_add_lt`) there is a frame gauge `g` such that on every coarse link
`c` of every level `i ≤ K` at the block of level `i` of `x`, with
`(3 d + 2) L (L^{K-i} - 1) / (L - 1) ≤ w`, the jets of the linearised averages at the frame family
`u_s · U_s` obey `‖∂_s^j Q_i(u_s · U_s) Y (c)|₀‖ ≤ j! C σ_i υ (β / r)^j`. The read cone of `c`
lies in the balls of radius `(3 d + 2) L (L^{j-i} - 1) / (L - 1)` around the blocks of `x`
(`torusDist_towerIndex_le_of_mem_blockAverageReadLinks`), so it avoids the seam and the Dirac
string. -/
theorem exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame_towerIndex (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (tw : ι → ℝ) (Θ : ℝ),
      (∀ a b : ι, |θ (Pi.single a 1) (Pi.single b 1)| ≤ Θ) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : ℕ), 4 * w + 2 ≤ towerSize L N K →
      (∀ a, w ≤ (x a).val ∧ (x a).val + w + 1 < towerSize L N K) →
      ∃ g : (ι → ZMod (towerSize L N K)) → ℝ,
      ∀ (β : ℝ), 0 < β → (Fintype.card ι * w * Θ) * ‖(t₀ : A)‖ ≤ η * β →
        2 * Θ * ‖(t₀ : A)‖ ≤ η ^ 2 * β →
      ∀ (Y : FineField ι A L N K) (υ : ℝ), 0 < υ → (∀ l, ‖(Y l : A)‖ ≤ η * υ) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * υ) →
      ∀ {i : ℕ}, i ≤ K →
        (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ (K - i) - 1) / (L - 1) ≤ w →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, c.site = towerIndex L N K i x →
      ∀ j : ℕ,
        ‖iteratedDeriv j (fun s : ℝ ↦ towerAverageDeriv
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun z ↦ selfAdjoint.expUnitary ((s * g z) • t₀))
            (curvatureBackground L N K t₀ θ tw s)) i Y c) 0‖ ≤
          j.factorial * C * ((L : ℝ) ^ (K - i) * η) * υ * (β / r) ^ j := by
  obtain ⟨r, hr, C, hC, H⟩ :=
    exists_norm_iteratedDeriv_towerAverageDeriv_curvatureFrame (ι := ι) A L hL
  refine ⟨r, hr, C, hC, fun N K _ η hη hN hσ t₀ θ tw Θ hΘ x w hMw hx ↦ ?_⟩
  obtain ⟨g, hg⟩ := H N K η hη hN hσ t₀ θ tw Θ hΘ x w hMw
  refine ⟨g, fun β hβ hB1 hB2 Y υ hυ hYl hYc i hi hw c hc j ↦ ?_⟩
  obtain ⟨S, hS_def⟩ : ∃ S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι),
      S = fun j ↦ {l | torusDist l.site (towerIndex L N K j x) ≤
        (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ j / L ^ i - 1) / (L - 1)} := ⟨_, rfl⟩
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c,
      l ∈ S (j + 1) := by
    intro j hj c hc l hl
    simp only [hS_def, Set.mem_ofPred_eq] at hc ⊢
    exact torusDist_towerIndex_le_of_mem_blockAverageReadLinks hL x i hj hc hl
  have hSK : ∀ l ∈ S K, torusDist l.site x ≤ w := by
    intro l hl
    simp only [hS_def, Set.mem_ofPred_eq, towerIndex_self] at hl
    rw [div_eq_mul_inv ((L : ℝ) ^ K), ← pow_sub₀ _ hL0 hi] at hl
    exact hl.trans hw
  have hci : c ∈ S i := by
    simp only [hS_def, Set.mem_ofPred_eq, hc, torusDist_self]
    rw [div_self (pow_ne_zero _ hL0), sub_self, mul_zero, zero_div]
  exact hg β hβ hB1 hB2 Y υ hυ hYl hYc S hS
    (fun l hl ↦ (abs_valMinAbs_le_and_string_of_torusDist_le θ hx (hSK l hl)).1)
    (fun l hl ↦ (abs_valMinAbs_le_and_string_of_torusDist_le θ hx (hSK l hl)).2) hi c hci j

variable (A L) in
/-- **The jets of Q′ at `s = 0` of the frame family of the constant curvature background, at a
site off the seam**:
with `r`, `C` of `exists_norm_iteratedDeriv_contourSliceDeriv_le` (an order `o` without
repetitions), for a fine site `x` at least `w` from the seam in every coordinate there is a frame
gauge `g` (`exists_curvatureFrame` at `x`) such that for every depth `m ≤ K` with
`(3 d + 2) L (L^m - 1) / (L - 1) ≤ w` the linearised contour gauges at the frame family
`u_s · U_s`, `u_s = exp (i s g t₀)`, have jets
`‖∂_s^j σ_m(u_s · U_s) Y (x)|_{s=0}‖ ≤ j! C L^m η υ (β / r)^j`, for every `β` with
`d w Θ ‖t₀‖ ≤ η β` and `2 Θ ‖t₀‖ ≤ η² β`. The contour variable of depth `m` at `x` reads its steps
within `2 d L` of the blocks of `x` (`torusDist_towerIndex_succ_le_of_mem_pathLinks_averageStep`)
and their read cones (`contourSliceDeriv_apply_congr`), all within `w` of `x`. -/
theorem exists_norm_iteratedDeriv_contourSliceDeriv_curvatureFrame (hL : 2 ≤ L) {o : List ι}
    (ho : o.Nodup) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (tw : ι → ℝ) (Θ : ℝ),
      (∀ a b : ι, |θ (Pi.single a 1) (Pi.single b 1)| ≤ Θ) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : ℕ), 4 * w + 2 ≤ towerSize L N K →
      (∀ a, w ≤ (x a).val ∧ (x a).val + w + 1 < towerSize L N K) →
      ∃ g : (ι → ZMod (towerSize L N K)) → ℝ,
      ∀ (β : ℝ), 0 < β → (Fintype.card ι * w * Θ) * ‖(t₀ : A)‖ ≤ η * β →
        2 * Θ * ‖(t₀ : A)‖ ≤ η ^ 2 * β →
      ∀ (Y : FineField ι A L N K) (υ : ℝ), 0 < υ → (∀ l, ‖(Y l : A)‖ ≤ η * υ) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * υ) →
      ∀ {m : ℕ}, m ≤ K → (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ m - 1) / (L - 1) ≤ w →
      ∀ j : ℕ,
        ‖iteratedDeriv j (fun s : ℝ ↦ contourSliceDeriv o
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (fun z ↦ selfAdjoint.expUnitary ((s * g z) • t₀))
            (curvatureBackground L N K t₀ θ tw s)) m Y x) 0‖ ≤
          j.factorial * C * ((L : ℝ) ^ m * η) * υ * (β / r) ^ j := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_norm_iteratedDeriv_contourSliceDeriv_le A L hL o
  refine ⟨r, hr, C, hC, fun N K _ η hη hN hσ t₀ θ tw Θ hΘ x w hMw hx ↦ ?_⟩
  obtain ⟨g, B', hfr, hBl, hBc⟩ := exists_curvatureFrame θ tw 0 x hMw hΘ
  refine ⟨g, fun β hβ hB1 hB2 Y υ hυ hYl hYc m hm hw j ↦ ?_⟩
  obtain ⟨B'', hB''⟩ : ∃ B'' : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ,
      B'' = fun l ↦ torusCurvatureField (towerSize L N K) θ tw 0 l + g l.site -
        g (l.target (Pi.single · 1)) := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι),
      S = fun j ↦ {l | torusDist l.site (towerIndex L N K j x) ≤
        (3 * Fintype.card ι + 2) * L * ((L : ℝ) ^ j / L ^ (K - m) - 1) / (L - 1)} := ⟨_, rfl⟩
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c,
      l ∈ S (j + 1) := by
    intro j hj c hc l hl
    simp only [hS_def, Set.mem_ofPred_eq] at hc ⊢
    exact torusDist_towerIndex_le_of_mem_blockAverageReadLinks hL x (K - m) hj hc hl
  have hSK : ∀ l ∈ S K, torusDist l.site x ≤ w := by
    intro l hl
    simp only [hS_def, Set.mem_ofPred_eq, towerIndex_self] at hl
    rw [div_eq_mul_inv ((L : ℝ) ^ K), ← pow_sub₀ _ hL0 (Nat.sub_le K m),
      Nat.sub_sub_self hm] at hl
    exact hl.trans hw
  have hstep : ∀ i, K - m ≤ i → i < K → ∀ l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
      (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))),
      l ∈ S (i + 1) := by
    intro i hi hiK l hl
    simp only [hS_def]
    refine (torusDist_towerIndex_succ_le_of_mem_pathLinks_averageStep ho hiK x hl).trans ?_
    have hp : (L : ℝ) * L ^ (K - m) ≤ L ^ (i + 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hq : (L : ℝ) ≤ L ^ (i + 1) / L ^ (K - m) := by
      rw [le_div_iff₀ (by positivity)]
      exact hp
    have h1 : 1 ≤ ((L : ℝ) ^ (i + 1) / L ^ (K - m) - 1) / (L - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    rw [mul_div_assoc]
    calc 2 * (Fintype.card ι : ℝ) * L ≤ (3 * Fintype.card ι + 2) * L * 1 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hagree (s : ℝ) : ∀ l ∈ S K, lineField t₀ (s • B'') l = lineField t₀ (s • B') l := by
    intro l hl
    obtain ⟨hb, hs⟩ := abs_valMinAbs_le_and_string_of_torusDist_le θ hx (hSK l hl)
    simp only [lineField, Pi.smul_apply, hB'', hfr l hb hs]
  have hjet := H N K η hη hN hσ t₀ B' Y β υ hβ hυ (fun l ↦ ?_) (fun p ↦ ?_) hYl hYc hm x j
  · refine (le_of_eq ?_).trans hjet
    congr 1
    have hev : (fun s : ℝ ↦ contourSliceDeriv o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun z ↦ selfAdjoint.expUnitary ((s * g z) • t₀))
          (curvatureBackground L N K t₀ θ tw s)) m Y x) =ᶠ[𝓝 0]
        fun s : ℝ ↦ contourSliceDeriv o (lineField t₀ (s • B')) m Y x := by
      have h0 (B₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) :
          lineField t₀ ((0 : ℝ) • B₀) = 1 := by
        funext l
        simp [lineField, selfAdjoint.expUnitary_zero]
      have hd₁ := eventually_differentiableAt_contourCoord (A := A) (L := L) (N := N) (K := K) o
        (F := fun s ↦ lineField t₀ (s • B'')) (analyticAt_coe_lineField_smul t₀ B'') (h0 B'') hm
      have hd₂ := eventually_differentiableAt_contourCoord (A := A) (L := L) (N := N) (K := K) o
        (F := fun s ↦ lineField t₀ (s • B')) (analyticAt_coe_lineField_smul t₀ B') (h0 B') hm
      filter_upwards [hd₁, hd₂] with s h₁ h₂
      rw [gaugeTransform_curvatureBackground, ← hB'']
      exact contourSliceDeriv_apply_congr o hS (hagree s) (fun _ _ ↦ rfl) hm h₁ h₂ hstep
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  · rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs]
    calc |B' l| * ‖(t₀ : A)‖ ≤ (Fintype.card ι * w * Θ) * ‖(t₀ : A)‖ :=
          mul_le_mul_of_nonneg_right (hBl l) (norm_nonneg _)
      _ ≤ η * β := hB1
  · have e : curlC (Pi.single · 1) (fun l ↦ ((B' l • t₀ : selfAdjoint A) : A)) p =
        (B' ⟨p.site, p.dir1⟩ + B' ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          B' ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - B' ⟨p.site, p.dir2⟩) • (t₀ : A) := by
      simp only [curlC_eq_sub, selfAdjoint.val_smul, add_smul, sub_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    calc _ ≤ 2 * Θ * ‖(t₀ : A)‖ := mul_le_mul_of_nonneg_right (hBc p) (norm_nonneg _)
      _ ≤ η ^ 2 * β := hB2

end Chain

/-! ### The affine frame of the constant curvature torus field -/

section AffineFrame

omit [LinearOrder ι] in
/-- **A bi-additive form on `ℤ^ι` is the phase of its values on the unit vectors**:
`θ = intPhase (θ(e_a, e_b))`. -/
theorem intPhase_apply_single [DecidableEq ι] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) :
    MagneticKernel.intPhase (fun a b ↦ θ (Pi.single a 1) (Pi.single b 1)) = θ := by
  refine AddMonoidHom.ext fun v ↦ AddMonoidHom.ext fun w ↦ ?_
  rw [MagneticKernel.intPhase_apply]
  conv_rhs => rw [pi_eq_sum_univ' v]
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_zsmul, AddMonoidHom.smul_apply]
  conv_rhs => rw [pi_eq_sum_univ' w]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- **The Landau form of the curvature of `θ`**: `θ_L(v, w) = ∑_{ν < μ} F_{νμ} v_ν w_μ`,
`F_{νμ} = θ(e_ν, e_μ) - θ(e_μ, e_ν)` (the strictly upper part of the curvature; the Landau gauge of
[CA] Definition 10.6). Its field `B_{θ_L, 0}(x, μ) = ∑_{ν < μ} F_{νμ} x_ν` has the curvature of
`θ` and does not depend on `x_μ`. -/
theorem intPhase_landau_apply (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (v : ι → ℤ) (μ : ι) :
    MagneticKernel.intPhase (fun ν μ ↦ if ν < μ then
        θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else 0)
      v (Pi.single μ 1) =
      ∑ ν, if ν < μ then
        (θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1)) * v ν else 0 := by
  rw [MagneticKernel.intPhase_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_eq_single μ (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb]; simp)
    (fun h ↦ absurd (Finset.mem_univ μ) h), Pi.single_eq_same]
  split_ifs <;> simp [mul_comm]

/-- **The symmetric remainder of the Landau form**: `θ - θ_L` is symmetric. -/
theorem sub_intPhase_landau_symm (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (v w : ι → ℤ) :
    (θ - MagneticKernel.intPhase (fun ν μ ↦ if ν < μ then
        θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else 0)) v w =
      (θ - MagneticKernel.intPhase (fun ν μ ↦ if ν < μ then
        θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else 0)) w v := by
  set S : ι → ι → ℝ := fun a b ↦ θ (Pi.single a 1) (Pi.single b 1) - if a < b then
    θ (Pi.single a 1) (Pi.single b 1) - θ (Pi.single b 1) (Pi.single a 1) else 0 with hS
  have hSs (a b : ι) : S a b = S b a := by
    simp only [hS]
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [h, lt_asymm h, ↓reduceIte]
      ring
    · simp
    · simp only [h, lt_asymm h, ↓reduceIte]
      ring
  have hexp (v w : ι → ℤ) : (θ - MagneticKernel.intPhase (fun ν μ ↦ if ν < μ then
      θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else 0)) v w =
        ∑ a, ∑ b, S a b * v a * w b := by
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun (intPhase_apply_single θ) v) w
    rw [MagneticKernel.intPhase_apply] at h1
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, ← h1, MagneticKernel.intPhase_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [hS]; ring
  rw [hexp, hexp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hSs]; ring

omit [Fintype ι] [LinearOrder ι] in
/-- **No wrap along a link off the last slice**: if the lift of `y` is below `M - 1` in direction
`μ`, the lift of `y + e_μ` is the lift of `y` plus `e_μ`. -/
theorem torusLift_add_single_of_lt {M : ℕ} [NeZero M] [DecidableEq ι] (y : ι → ZMod M) (μ : ι)
    (h : ZMod.torusLift y μ + 1 < M) :
    ZMod.torusLift (y + Pi.single μ 1) = ZMod.torusLift y + Pi.single μ 1 := by
  have e : y + Pi.single μ 1 = ZMod.torusCast M (ZMod.torusLift y + Pi.single μ 1) := by
    rw [map_add, ZMod.torusCast_torusLift, ZMod.torusCast_single]
  rw [e]
  refine ZMod.torusLift_torusCast_of_mem M (fun i ↦ ?_) (fun i ↦ ?_)
  · have := ZMod.torusLift_nonneg y i
    by_cases hi : i = μ
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simpa [Pi.single_eq_of_ne hi] using this
  · have := ZMod.torusLift_lt y i
    by_cases hi : i = μ
    · subst hi
      simpa using h
    · simpa [Pi.single_eq_of_ne hi] using this

variable {A : Type*} [CStarAlgebra A]

/-- **The affine frame of the constant curvature torus field** (rs21 §3.1): under flux
quantization, for every corner `a` there is a gauge `u`, valued in the one-parameter subgroup of
`t₀`, in which every link `(x, μ)` whose displacement `r = torusLift (x - a)` from the corner stays
below the last slice in direction `μ` is the Landau field `exp (i ∑_{ν < μ} F_{νμ} r_ν t₀)`,
`F_{νμ} = θ(e_ν, e_μ) - θ(e_μ, e_ν)` (`intPhase_landau_apply`). Only the curvature of `θ` enters:
the symmetric part of `θ` (`sub_intPhase_landau_symm`, `linearCurvatureField_of_symm`), the twist
`c`, the seam phase `κ` and the transition gauge are gauged away, and the Dirac string of
`torusCurvatureField` is a period (`lineField_torusCurvatureField_torusCast`). The links of every
box `a + [0, M - 1)^ι` qualify, seam crossings included. -/
theorem exists_affineFrame_lineField_torusCurvatureField {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsFluxQuantizedAlong M θ t₀)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) (a : ι → ZMod M) :
    ∃ u : (ι → ZMod M) → unitary A, ∀ l : LatticeLink (ι → ZMod M) ι,
      ZMod.torusLift (l.site - a) l.dir + 1 < M →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (lineField t₀ (torusCurvatureField M θ c κ)) l =
        lineField t₀ (linearCurvatureField (MagneticKernel.intPhase fun ν μ ↦
          if ν < μ then θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1)
          else 0) 0) ⟨ZMod.torusLift (l.site - a), l.dir⟩ := by
  classical
  set θL := MagneticKernel.intPhase fun ν μ ↦ if ν < μ then
    θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else (0 : ℝ) with hθL
  set S := θ - θL with hSdef
  have hS : ∀ v w, S v w = S w v := sub_intPhase_landau_symm θ
  set za : ι → ℤ := ZMod.torusLift a with hza
  set k : ι → ℝ := fun ν ↦ c ν - S (Pi.single ν 1) (Pi.single ν 1) / 2 + θL za (Pi.single ν 1)
    with hk
  set Φ : (ι → ℤ) → ℝ := fun z ↦ S z z / 2 + ∑ ν, k ν * (z ν : ℝ) - transitionGauge M θ κ z
    with hΦ
  -- the identity on the cover
  have hcover (z : ι → ℤ) (μ : ι) :
      (linearCurvatureField θ c - Abelian.gradient (Pi.single · 1) (transitionGauge M θ κ))
          ⟨z, μ⟩ = θL (z - za) (Pi.single μ 1) + (Φ (z + Pi.single μ 1) - Φ z) := by
    have hlin : ∑ ν, k ν * (((z + Pi.single μ 1 : ι → ℤ) ν : ℤ) : ℝ) -
        ∑ ν, k ν * (z ν : ℝ) = k μ := by
      rw [← Finset.sum_sub_distrib]
      simp only [Pi.add_apply, Int.cast_add, mul_add, add_sub_cancel_left]
      rw [Finset.sum_eq_single μ (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb]; simp)
        (fun h ↦ absurd (Finset.mem_univ μ) h)]
      simp
    have hSz : S (z + Pi.single μ 1) (z + Pi.single μ 1) =
        S z z + 2 * S z (Pi.single μ 1) + S (Pi.single μ 1) (Pi.single μ 1) := by
      rw [map_add S, AddMonoidHom.add_apply, map_add (S z), map_add (S (Pi.single μ 1)),
        hS (Pi.single μ 1) z]
      ring
    have hθ : θ z (Pi.single μ 1) = θL z (Pi.single μ 1) + S z (Pi.single μ 1) := by
      rw [hSdef, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply]
      ring
    have hkμ : k μ = c μ - S (Pi.single μ 1) (Pi.single μ 1) / 2 + θL za (Pi.single μ 1) := rfl
    simp only [Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk, linearCurvatureField,
      hΦ, map_sub, AddMonoidHom.sub_apply]
    rw [hθ]
    linarith [hSz, hlin, hkμ]
  refine ⟨fun x ↦ selfAdjoint.expUnitary (Φ (za + ZMod.torusLift (x - a)) • t₀), fun l hl ↦ ?_⟩
  obtain ⟨x, μ⟩ := l
  simp only at hl ⊢
  set r := ZMod.torusLift (x - a) with hr
  have hx : ZMod.torusCast M (za + r) = x := by
    rw [map_add, hza, hr, ZMod.torusCast_torusLift, ZMod.torusCast_torusLift]
    abel
  have hr' : ZMod.torusLift (x + Pi.single μ 1 - a) = r + Pi.single μ 1 := by
    rw [show x + Pi.single μ 1 - a = (x - a) + Pi.single μ 1 by abel]
    exact torusLift_add_single_of_lt _ μ hl
  have hU : lineField t₀ (torusCurvatureField M θ c κ) ⟨x, μ⟩ = selfAdjoint.expUnitary
      ((θL r (Pi.single μ 1) + (Φ (za + (r + Pi.single μ 1)) - Φ (za + r))) • t₀) := by
    have h := lineField_torusCurvatureField_torusCast hq c κ ⟨za + r, μ⟩
    simp only at h
    rw [hx] at h
    rw [h, lineField, hcover, add_sub_cancel_left, add_assoc]
  rw [gaugeTransform_apply, hU]
  simp only [LatticeLink.target_mk, hr', lineField, linearCurvatureField, Pi.zero_apply, add_zero]
  rw [← expLine_ofAdd, ← expLine_ofAdd, ← expLine_ofAdd, ← expLine_ofAdd, ← map_inv, ← map_mul,
    ← map_mul, ← ofAdd_add, ← ofAdd_neg, ← ofAdd_add]
  congr 2
  ring

/-- **The Landau field is small on a box**: `|B_{θ_L, 0}(r, μ)| ≤ d w Θ` if `|r_ν| ≤ w` and
`|θ(e_ν, e_μ) - θ(e_μ, e_ν)| ≤ Θ` (only the antisymmetric part of `θ` is bounded). -/
theorem abs_intPhase_landau_le (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) {Θ w : ℝ}
    (hΘ : ∀ ν μ : ι, |θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1)| ≤ Θ)
    {r : ι → ℤ} (hr : ∀ ν, |(r ν : ℝ)| ≤ w) (μ : ι) :
    |MagneticKernel.intPhase (fun ν μ ↦ if ν < μ then
        θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1) else 0)
      r (Pi.single μ 1)| ≤ Fintype.card ι * w * Θ := by
  rw [intPhase_landau_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (ν : ι) : |if ν < μ then (θ (Pi.single ν 1) (Pi.single μ 1) -
      θ (Pi.single μ 1) (Pi.single ν 1)) * r ν else 0| ≤ w * Θ := by
    have hw : 0 ≤ w := (abs_nonneg _).trans (hr ν)
    have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ ν ν)
    split_ifs
    · rw [abs_mul, mul_comm w]
      exact mul_le_mul (hΘ ν μ) (hr ν) (abs_nonneg _) hΘ0
    · rw [abs_zero]
      positivity
  calc ∑ ν, |_| ≤ ∑ _ν : ι, w * Θ := Finset.sum_le_sum fun ν _ ↦ h ν
    _ = Fintype.card ι * w * Θ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **The affine frame is near `1` on a box** (rs21 (3.2)): in the frame of
`exists_affineFrame_lineField_torusCurvatureField`, the Landau field at a displacement `|r_ν| ≤ w`
is within `d w Θ ‖t₀‖` of `1`. -/
theorem norm_lineField_landau_sub_one_le (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (t₀ : selfAdjoint A)
    {Θ w : ℝ}
    (hΘ : ∀ ν μ : ι, |θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1)| ≤ Θ)
    {r : ι → ℤ} (hr : ∀ ν, |(r ν : ℝ)| ≤ w) (μ : ι) :
    ‖((lineField t₀ (linearCurvatureField (MagneticKernel.intPhase fun ν μ ↦
        if ν < μ then θ (Pi.single ν 1) (Pi.single μ 1) - θ (Pi.single μ 1) (Pi.single ν 1)
        else 0) 0) ⟨r, μ⟩ : unitary A) : A) - 1‖ ≤ Fintype.card ι * w * Θ * ‖t₀‖ := by
  refine (Unitary.norm_expUnitary_smul_sub_one_le _ _).trans ?_
  simp only [linearCurvatureField, Pi.zero_apply, add_zero]
  exact mul_le_mul_of_nonneg_right (abs_intPhase_landau_le θ hΘ hr μ) (norm_nonneg _)

/-- **The affine frame of the constant curvature background** (rs21 §3.1, (3.2)): for every corner
`a` there is a gauge `u` in which every link `(x, μ)` of the box `a + [0, M - 1)^ι`,
`M = L^K N`, is the Landau field of the curvature `s (θ_{νμ} - θ_{μν})` at the displacement
`r = torusLift (x - a)`, and is within `d w |s| Θ ‖t₀‖` of `1` when `r_ν ≤ w` for all `ν`. Only
the antisymmetric part of `θ` is bounded (`|θ_{μν} - θ_{νμ}| ≤ Θ`), and there is no condition
on the seam (unlike `exists_curvatureFrame`). -/
theorem exists_affineFrame_curvatureBackground {L N K : ℕ} [NeZero L] [NeZero N]
    {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {s : ℝ}
    (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ) {Θ : ℝ}
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (a : ι → ZMod (towerSize L N K)) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A, ∀ l : LatticeLink _ ι,
      ZMod.torusLift (l.site - a) l.dir + 1 < towerSize L N K →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) l =
        lineField t₀ (linearCurvatureField (MagneticKernel.intPhase fun ν μ ↦
          if ν < μ then (s • θ) (Pi.single ν 1) (Pi.single μ 1) -
            (s • θ) (Pi.single μ 1) (Pi.single ν 1) else 0) 0)
          ⟨ZMod.torusLift (l.site - a), l.dir⟩ ∧
      ∀ w : ℝ, (∀ ν, (ZMod.torusLift (l.site - a) ν : ℝ) ≤ w) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (curvatureBackground L N K t₀ θ c s) l : unitary A) : A) - 1‖ ≤
          Fintype.card ι * w * (|s| * Θ) * ‖t₀‖ := by
  obtain ⟨u, hu⟩ := exists_affineFrame_lineField_torusCurvatureField hq (s • c) 0 a
  refine ⟨u, fun l hl ↦ ⟨hu l hl, fun w hw ↦ ?_⟩⟩
  have hΘs : ∀ ν μ : ι, |(s • θ) (Pi.single ν 1) (Pi.single μ 1) -
      (s • θ) (Pi.single μ 1) (Pi.single ν 1)| ≤ |s| * Θ := fun ν μ ↦ by
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hΘ ν μ) (abs_nonneg s)
  change ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
    (lineField t₀ (torusCurvatureField (towerSize L N K) (s • θ) (s • c) 0)) l : unitary A) : A) -
      1‖ ≤ _
  rw [hu l hl]
  exact norm_lineField_landau_sub_one_le (s • θ) t₀ hΘs (fun ν ↦ by
    rw [abs_of_nonneg (by exact_mod_cast ZMod.torusLift_nonneg _ ν)]
    exact hw ν) l.dir

end AffineFrame

end LatticeGauge
