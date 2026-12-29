/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolderPointwise

/-!
# Transported Hölder bounds of `G₀` at a source of `X_p`

T. Bałaban, CMP 99 (1985), 389, (3.43) (p. 398) for the print's `G₀` (p. 421) at a source spread
over all links with the weight of `X_p`, for a uniformly averaging frame and rows in
`IsLevelBondRows` at small plaquettes. Each class theorem is followed by its instance at the
carrier's objects (an `example`).

* `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow`: the transported Hölder bound
  of a cut component of `T⁻¹ s`, `T = G⁻¹(Qb) + Δ'`, at a source `s` of `X_p`;
* `exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow`: the same for
  `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` on the links (the inverse of the print's `G₀`;
  `inv_submatrix_val_mulVec_apply`: the inverse on the bonds of `univ`, read on the links).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementHolder` (AGAINST THE PRINT there).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The inverse on the bonds of `univ`, read on the links, at a source on the links**: for a
matrix `T` on the links of the torus, `T_s = T` read through the bonds of `univ`, and a vector `s`
on the links, `(T_s⁻¹ (s ∘ val))(b) = (T⁻¹ s)(b)` at every link `b`
(`Matrix.inv_submatrix_equiv`, `Matrix.submatrix_mulVec_equiv` at `Equiv.subtypeUnivEquiv`). -/
theorem inv_submatrix_val_mulVec_apply {n : ℕ} [NeZero n]
    (T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (s : ((ι → ZMod n) × ι) × κ → ℂ) (b : ((ι → ZMod n) × ι) × κ) :
    ((T.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val)⁻¹ *ᵥ
        fun q : BondOn (univ : Finset (ι → ZMod n)) κ ↦ s q.1) ⟨b, Or.inl (mem_univ _)⟩ =
      (T⁻¹ *ᵥ s) b := by
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
      (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
  have h1 : T.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val =
      T.submatrix e e := rfl
  have h2 : (fun q : BondOn (univ : Finset (ι → ZMod n)) κ ↦ s q.1) = s ∘ e := rfl
  rw [h1, h2, inv_submatrix_equiv, submatrix_mulVec_equiv]
  rfl

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The transported Hölder bound of a cut component of `T⁻¹ s`, `T = G⁻¹(Qb) + Δ'`, at a source
`s` of `X_p`, for a uniformly averaging frame and rows in the class** (T. Bałaban, CMP 99 (1985),
389, (3.43), p. 398, for the print's `G₀` of p. 421 read on the bonds, at a source spread over all
links with the weight of `X_p`; the observed field is the value of a component): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, an observation radius `R`, an integer `p`, `R_q ≥ 2` and
`K_Q ≥ 0` there are `C ≥ 0`, a rate `λ₀ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*` such that for
every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R_q`, `|q| ≤ q₀`
and `K_Q`: `T` is invertible and, for every rate `0 ≤ λ ≤ λ₀`, corner `c₀`, source `s` with
`‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}` and `0 ≤ β ≤ 1`, `‖T_w (ζ (T⁻¹ s)_ν')(x_w) - (ζ (T⁻¹
s)_ν')(x)‖ ≤ C (Z_β + Z) ℓ(y)^{2-β} |w|^β A ℓ(y)^p e^{-λ D(y, c₀)}`. Proof: the single-cell bounds
`exists_pointwise_inv_hessianCurlDefect_le` (rate `δ₀`), lifted to the cut field by
`norm_pathHolonomy_smul_sub_le_of_sq_decay` and summed over the cells by
`norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow` at `b = δ₀ / 4`. -/
theorem exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) (Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩) x‖ ≤
        C * (Zβ + Z) * layerScale L k Ω y ^ (2 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlg0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  obtain ⟨Cv, δ₀, hCv, hδ₀, H₀⟩ := exists_pointwise_inv_hessianCurlDefect_le b τ htr hb
    hL ha hΦ hγ hε₁ hC₀ Rq hRq hKQ
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H⟩ := H₀
  have hK₁ : 0 ≤ 2 * Cv * (L : ℝ) ^ 2 + Cv * L :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hCv) (sq_nonneg _)) (mul_nonneg hCv hL0)
  have ha₁ : 0 ≤ 2 * (p.natAbs : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hlg0) hδ₀.le
  have ha₂ : 0 ≤ 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hlg0) hδ₀.le
  refine ⟨Fintype.card ι * ((2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
      Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * Real.exp (δ₀ * Fintype.card ι) *
      (L : ℝ) ^ p.natAbs * Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)), δ₀ / 4, εs,
    max ϱs (max (2 * ((R : ℝ) + 1) * L)
      (2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ + 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀)),
    q₀, νs, ?_, div_pos hδ₀ (by norm_num), hεs, hq₀,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb ↦ ?_⟩
  · exact mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK₁
      (Real.exp_pos _).le) (Real.exp_pos _).le) (pow_nonneg hL0 _)) (Real.exp_pos _).le)
      (layerSumConst_nonneg _ _ _))
  intro T
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱR : 2 * ((R : ℝ) + 1) * L ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ2 : 2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ1 : 1 < ϱ := by linarith
  have HT := H N K k Ω hgeom hkK hN ϱ hϱs hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
  refine ⟨HT.1, fun lam hlam0 hlam c₀ s A' hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦
    ?_⟩
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hA' : 0 ≤ A' := by
    have h0 := (norm_nonneg _).trans (hs 0 (Classical.arbitrary ι))
    have h1 : 0 < layerScale L k Ω 0 ^ p := zpow_pos (layerScale_pos hgeom.one_le 0) p
    exact (mul_nonneg_iff_of_pos_right h1).1
      ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0)
  have hconv : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c),
      Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) ≤
        Real.exp (δ₀ * Fintype.card ι) *
          Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) := by
    intro c hc
    have h1 := infLayerDist_cellSites_le hc y
    have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω y) c
    have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block y
    rw [layerDist_comm hL0] at h3
    have h5 : infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y ≤
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω y) c +
          Fintype.card ι := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hδ₀.le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  let V : ((((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod (towerSize L N K) ↦ (z, ν')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (⟨q, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) ∘ₗ
          (T⁻¹).mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
              ((ι → ZMod (towerSize L N K)) × ι) × κ)
  have hcell : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              V f (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • V f x‖ ≤
          (Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
            Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
            (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
            m₀ := by
    intro c hc f m₀ hf hm
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm (0, Classical.arbitrary ι))
    have Hc := HT.2 c hc (fun b ↦ f b.1) (fun i hi ↦ hf i.1 hi) m₀ (fun q ↦ hm q)
    have key := norm_pathHolonomy_smul_sub_le_of_sq_decay hgeom hsep (Nat.cast_nonneg R) hϱR
      (fun l ↦ 𝒜 (W l)) (V f) c (r := δ₀) (N₁ := Cv * m₀) (N₂ := Cv * m₀) hδ₀.le
      (mul_nonneg hCv hm0) (mul_nonneg hCv hm0) (fun z ↦ (Hc z ν').1)
      (fun z μ ↦ by
        have h := (Hc z ν').2 μ
        rw [euclideanField_torusDiffMatrix_mulVec] at h
        exact h)
      y ζ hβ0 hβ1 hZβ hζZ hζy hζβ x w
    refine key.trans ?_
    have hX : 0 ≤ (Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
        Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
        (w.length : ℝ) ^ β * m₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hZβ hZ) hK₁)
        (Real.exp_pos _).le) (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hm0
    calc _ = ((Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
          Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
          (w.length : ℝ) ^ β * m₀) *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by ring
      _ ≤ ((Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
          Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
          (w.length : ℝ) ^ β * m₀) *
          (Real.exp (δ₀ * Fintype.card ι) *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              y))) :=
        mul_le_mul_of_nonneg_left (hconv c hc) hX
      _ = _ := by ring
  have hsum : 2 * (Fintype.card ι : ℝ) * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h1 : 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    have e : δ₀ / 4 / 2 * (16 * (Fintype.card ι : ℝ) * Real.log L / δ₀) =
        2 * (Fintype.card ι : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ₀ - lam - δ₀ / 4) * (ϱ - 1) := by
    have h1 : 2 * (p.natAbs : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    have e : δ₀ / 2 * (2 * (p.natAbs : ℝ) * Real.log L / δ₀) =
        (p.natAbs : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hK : 0 ≤ (Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
      Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
      (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hZβ hZ) hK₁)
      (Real.exp_pos _).le) (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.exp_pos _).le
  have key := norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow hgeom hsep hϱ1 V
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ x
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) y hK hcell p hlam0
    (b := δ₀ / 4) (div_pos hδ₀ (by norm_num)) hrate hsum c₀
    (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) hA' hs
  refine key.trans ?_
  have hex : Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hY : 0 ≤ (Fintype.card ι : ℝ) * ((Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
      Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
      (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
      layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) :=
    mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (pow_nonneg hL0 _)) (layerSumConst_nonneg _ _ _)) hA') (zpow_nonneg hℓ.le p))
      (Real.exp_pos _).le)
  calc _ = (Fintype.card ι : ℝ) * ((Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
        Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) := by ring
    _ ≤ (Fintype.card ι : ℝ) * ((Zβ + Z) * (2 * Cv * (L : ℝ) ^ 2 + Cv * L) *
        Real.exp (δ₀ * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hex hY
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) (p : ℤ) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν'), q.2), Or.inl (mem_univ _)⟩) x‖ ≤
        C * (Zβ + Z) * layerScale L k Ω y ^ (2 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨C, lam₀, εs, ϱs, q₀, νs, hC₀', hlam₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R p (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', hlam₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The transported Hölder bound of `G₀ s` at a source `s` of `X_p`, on the links, for a uniformly
averaging frame and rows in the class**: with the constants of
`exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow` at `Φ`, `R`, `p`, `R_q` and `K_Q`,
for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel `Q'` of `Φ`, `R_q`,
`|q| ≤ q₀` and `K_Q`, `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` (the inverse of the print's `G₀`, T. Bałaban, CMP
99 (1985), 389, p. 421, on all links of the torus) is invertible and `T⁻¹ s` obeys the same bound
for every source `s` on the links with `‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`. Proof: `T` read on
the bonds is `G⁻¹(Qb) + Δ'` (`multiscaleOneFormOperator_add_submatrix_eq`) and the inverse read on
the bonds, at the source read on the bonds, is `T⁻¹ s` (`inv_submatrix_val_mulVec_apply`). -/
theorem exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) (Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField s (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν'), q.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν'), q.2)) x‖ ≤
        C * (Zβ + Z) * layerScale L k Ω y ^ (2 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  obtain ⟨C, lam₀, εs, ϱs, q₀, νs, hC, hlam₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow b τ htr hb hL ha hΦ hγ hε₁ hC₀
      R p Rq hRq hKQ
  refine ⟨C, lam₀, εs, ϱs, q₀, νs, hC, hlam₀, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho
    ho' F hF W ε hε0 hε hW q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ T hT ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have key := H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  rw [hTc] at key
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  refine ⟨(Matrix.isUnit_submatrix_equiv e e).1 key.1,
    fun lam hlam0 hlam c₀ s A' hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  have h := key.2 lam hlam0 hlam c₀ (fun q ↦ s q.1) A' hs β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ
    ν' x w
  simp only [inv_submatrix_val_mulVec_apply] at h
  exact h

attribute [local instance] instDecidableEqLevelBondRows in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) (p : ℤ) :
    ∃ C lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
              ℝ) : ℂ))) →
    ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
    ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
    ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
    ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
    ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      IsUnit T ∧
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField s (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν'), q.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun q ↦ (T⁻¹ *ᵥ s) ((q.1, ν'), q.2)) x‖ ≤
        C * (Zβ + Z) * layerScale L k Ω y ^ (2 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨C, lam₀, εs, ϱs, q₀, νs, hC₀', hlam₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R p (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hC₀', hlam₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_sub_le_zpow

/-- info:
'LatticeGauge.Multiscale.inv_submatrix_val_mulVec_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_submatrix_val_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_torusHessian_add_sub_le_zpow
