/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRegroup
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovarianceCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovariance

/-!
# Pointwise bounds of `(G⁻¹(Qb) + Δ′)⁻¹` and transported Hölder bounds of cut components

T. Bałaban, CMP 99 (1985), 389, (3.43) (p. 398): the ingredients of the bounds of the print's `G₀`
(p. 421) at a source of `X_p` (`MultiscaleGaugeComplementHolderWeighted`). Each class theorem is
followed by its instance at the carrier's objects (an `example`).

* `norm_pathHolonomy_smul_sub_le_of_sq_decay`,
  `norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow`: the transported Hölder bound of a cut
  component from value and covariant-difference bounds;
* `exists_pointwise_inv_hessianCurlDefect_le`: the value and covariant gradient bounds of
  `(G⁻¹(Qb) + Δ')⁻¹` on a source in one cell.

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementHolder` (AGAINST THE PRINT there).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **The transported Hölder bound of a cut field from decaying values at the weight `ℓ²` and
covariant differences at the weight `ℓ`**: on a multiscale geometry separated at `ϱ` with
`2 (R + 1) L ≤ ϱ`, if `‖v(z)‖ ≤ N₁ ℓ(z)² e^{-r D(r(z), c)}` and
`‖U(z, μ) v(z + e_μ) - v(z)‖ ≤ N₂ ℓ(z) e^{-r D(r(z), c)}` at every site `z` and direction `μ`
(`r(z)` the corner of `z`), then for every observation site `y`, cutoff `ζ` (`|ζ| ≤ Z`, support
within `R ℓ(y)` of `y`, Hölder constant `Z_β` at the scale `ℓ(y)`), `0 ≤ β ≤ 1`, site `x` and word
`w`: `‖T_w (ζ v)(x_w) - (ζ v)(x)‖ ≤
(Z_β + Z) (2 N₁ L² + N₂ L) e^{r ((R + 1) L + 2 d)} ℓ(y)^{2-β} |w|^β e^{-r D(r(y), c)}`.
Proof: `norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le` at the scale
`s = ℓ(y)`, with the values and the differences read on the ball of radius `(R + 1) ℓ(y)` by
`layerScale_le_and_exp_neg_layerDist_layerCorner_le`. -/
theorem norm_pathHolonomy_smul_sub_le_of_sq_decay {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (hϱ : 2 * (R + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (v : (ι → ZMod n) → EuclideanSpace ℂ κ) (c : ι → ZMod n) {r N₁ N₂ : ℝ} (hr : 0 ≤ r)
    (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hv : ∀ z, ‖v z‖ ≤ N₁ * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hD : ∀ (z : ι → ZMod n) (μ : ι),
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (v (z + Pi.single μ 1)) - v z‖ ≤
        N₂ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω z) c)))
    (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) {β Z Zβ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hZβ : 0 ≤ Zβ) (hζZ : ∀ z, ‖ζ z‖ ≤ Z)
    (hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y)
    (hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • v x‖ ≤
      (Zβ + Z) * (2 * N₁ * (L : ℝ) ^ 2 + N₂ * L) *
        Real.exp (r * ((R + 1) * L + 2 * Fintype.card ι)) * layerScale L k Ω y ^ (2 - β) *
        (w.length : ℝ) ^ β * Real.exp (-(r * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω y) c)) := by
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hball : ∀ z, torusDist y z ≤ (R + 1) * layerScale L k Ω y →
      layerScale L k Ω z ≤ L * layerScale L k Ω y ∧
        Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤
          Real.exp (r * ((R + 1) * L + 2 * Fintype.card ι)) *
            Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) :=
    fun z hz ↦ layerScale_le_and_exp_neg_layerDist_layerCorner_le hgeom hsep (by linarith) hϱ hr
      c hz
  set E := Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c)) with hE
  set e := Real.exp (r * ((R + 1) * L + 2 * Fintype.card ι)) with he
  set ℓ := layerScale L k Ω y with hℓdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hV : ∀ z, ζ z ≠ 0 → ‖v z‖ ≤ N₁ * (L * ℓ) ^ 2 * (e * E) := by
    intro z hz
    have hz' : torusDist y z ≤ (R + 1) * ℓ :=
      (hζy z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hℓ.le)
    obtain ⟨h1, h2⟩ := hball z hz'
    have hℓz : 0 ≤ layerScale L k Ω z := (layerScale_pos hgeom.one_le z).le
    exact (hv z).trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓz h1 2) hN₁)
      h2 (Real.exp_pos _).le (mul_nonneg hN₁ (sq_nonneg _)))
  have hDb : ∀ (z : ι → ZMod n) (μ : ι), torusDist y z ≤ R * ℓ + ℓ →
      ‖(U ⟨z, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (v (z + Pi.single μ 1)) - v z‖ ≤
        N₂ * (L * ℓ) * (e * E) := by
    intro z μ hz
    obtain ⟨h1, h2⟩ := hball z (hz.trans_eq (by ring))
    exact (hD z μ).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hN₂) h2 (Real.exp_pos _).le
      (mul_nonneg hN₂ (mul_nonneg hL0 hℓ.le)))
  have key := norm_pathHolonomy_smul_sub_le_of_le_of_covariantDiff_of_torusDist_le U v ζ y hℓ
    (V := N₁ * (L * ℓ) ^ 2 * (e * E)) (D := N₂ * (L * ℓ) * (e * E)) hβ0 hβ1
    (mul_nonneg (mul_nonneg hN₁ (sq_nonneg _)) (mul_nonneg he0 hE0))
    (mul_nonneg (mul_nonneg hN₂ (mul_nonneg hL0 hℓ.le)) (mul_nonneg he0 hE0)) hZβ hζy hDb hV
    hζZ hζβ x w
  refine key.trans_eq ?_
  have h2β : ℓ ^ (2 - β) = ℓ * ℓ ^ (1 - β) := by
    rw [show (2 : ℝ) - β = 1 + (1 - β) by ring, Real.rpow_add hℓ, Real.rpow_one]
  have hdiv : 2 * (N₁ * (L * ℓ) ^ 2 * (e * E)) / ℓ = 2 * N₁ * (L : ℝ) ^ 2 * ℓ * (e * E) := by
    rw [div_eq_iff hℓ.ne']
    ring
  rw [h2β, hdiv]
  ring

omit [DecidableEq κ] in
/-- **Cell bounds of a cut transported difference of a linear map on `1`-forms give its bound at
weighted `1`-form sources** (the cell summation of T. Bałaban, CMP 96 (1984), Lemma 2.1, read on
one difference, direction by direction): let `V` be a linear map from the `1`-forms to the fields
of colour vectors (for instance a component of a Green operator of the `1`-forms), `P` a linear map
of the colour space (for instance the transport along a word), `ζ` a scalar cutoff and `x, x', y`
sites. If every `1`-form `f` on the links based in the cell of a corner `c`, with colour vectors
of norm at most `m₀`, has `‖P (ζ(x') V f (x')) - ζ(x) V f (x)‖ ≤ K e^{-δ ρ_c(y)} m₀`, then for
every integer `p`, rate `λ ≥ 0` and `b > 0` with `|p| log L ≤ (δ - λ - b)(ϱ - 1)` and
`2 d log L ≤ (b / 2)(ϱ - 1)`, a `1`-form with `‖t(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}` has
`‖P (ζ(x') V t (x')) - ζ(x) V t (x)‖ ≤
d K L^{|p|} e^{(2λ + b) d} S(d, L, b) A ℓ(y)^p e^{-λ D(y, c₀)}`: `t = ∑_ν t_ν` with `t_ν` its part
in the direction `ν`, and `norm_apply_smul_sub_le_of_forall_cell_zpow` for each map
`g ↦ V (g in the direction ν)`. -/
theorem norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ1 : 1 < ϱ)
    (V : ((((ι → ZMod n) × ι) × κ) → ℂ) →ₗ[ℂ] ((ι → ZMod n) → EuclideanSpace ℂ κ))
    (P : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ζ : (ι → ZMod n) → ℂ)
    (x x' y : ι → ZMod n) {K δ : ℝ} (hK : 0 ≤ K)
    (hcell : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (f : ((ι → ZMod n) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖P (ζ x' • V f x') - ζ x • V f x‖ ≤
          K * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            y)) * m₀)
    (p : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (t : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ (z : ι → ZMod n) (ν : ι), ‖euclideanField t (z, ν)‖ ≤
      A * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z c₀))) :
    ‖P (ζ x' • V t x') - ζ x • V t x‖ ≤
      Fintype.card ι * (K * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  let emb : ι → (((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ)) := fun ν ↦
    { toFun := fun g q ↦ if q.1.2 = ν then g (q.1.1, q.2) else 0
      map_add' := fun g h ↦ by
        funext q
        by_cases hq : q.1.2 = ν <;> simp [hq]
      map_smul' := fun r g ↦ by
        funext q
        by_cases hq : q.1.2 = ν <;> simp [hq] }
  have hemb : ∀ ν g q, emb ν g q = if q.1.2 = ν then g (q.1.1, q.2) else 0 :=
    fun _ _ _ ↦ rfl
  let F : ((((ι → ZMod n) × ι) × κ) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ :=
    { toFun := fun f ↦ P (ζ x' • V f x') - ζ x • V f x
      map_add' := fun f g ↦ by
        simp only [map_add, Pi.add_apply, smul_add]
        abel
      map_smul' := fun r f ↦ by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_comm (ζ x') r,
          smul_comm (ζ x) r, smul_sub] }
  have hdec : t = ∑ ν, emb ν (fun q ↦ t ((q.1, ν), q.2)) := by
    funext q
    rw [Finset.sum_apply]
    simp only [hemb]
    rw [Finset.sum_ite_eq]
    simp
  have hν : ∀ ν : ι, ‖F (emb ν (fun q ↦ t ((q.1, ν), q.2)))‖ ≤
      K * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) := by
    intro ν
    have hcellν : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ), (∀ q, f q ≠ 0 → layerCorner L k Ω q.1 = c) →
        (∀ q, ‖euclideanField f q‖ ≤ m₀) →
          ‖P (ζ x' • (V ∘ₗ emb ν) f x') - ζ x • (V ∘ₗ emb ν) f x‖ ≤
            K * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              y)) * m₀ := by
      intro c hc f m₀ hf hm
      have hs : ∀ q, emb ν f q ≠ 0 → layerCorner L k Ω q.1.1 = c := by
        intro q hq
        rw [hemb] at hq
        by_cases h : q.1.2 = ν
        · simp only [h, ite_true] at hq
          exact hf _ hq
        · simp [h] at hq
      have hn : ∀ q, ‖euclideanField (emb ν f) q‖ ≤ m₀ := by
        intro q
        by_cases h : q.2 = ν
        · have e : euclideanField (emb ν f) q = euclideanField f q.1 := by
            ext i
            simp [euclideanField, hemb, h]
          rw [e]
          exact hm q.1
        · have e : euclideanField (emb ν f) q = 0 := by
            ext i
            simp [euclideanField, hemb, h]
          rw [e, norm_zero]
          exact (norm_nonneg _).trans (hm q.1)
      exact hcell c hc (emb ν f) m₀ hs hn
    exact norm_apply_smul_sub_le_of_forall_cell_zpow hgeom hsep hϱ1 (V ∘ₗ emb ν) P ζ x x' y hK
      hcellν p hlam hb hrate hsum c₀ (fun q ↦ t ((q.1, ν), q.2)) hA (fun z ↦ ht z ν)
  change ‖F t‖ ≤ _
  rw [hdec, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν, ‖F (emb ν (fun q ↦ t ((q.1, ν), q.2)))‖ ≤ ∑ _ν : ι,
        K * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) :=
        sum_le_sum fun ν _ ↦ hν ν
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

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

/-- **The value and covariant gradient bounds of `(G⁻¹(Qb) + Δ')⁻¹` for a uniformly averaging frame
and rows in the class, on a source in one cell** (`T = G⁻¹(Qb) + Δ'` on the bonds, whose inverse is
the print's `G₀` of T. Bałaban, CMP 99 (1985), 389, p. 421, read on the bonds; the print's (3.42),
entries 1 and 2, p. 398, are stated for `G`): for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`,
`R ≥ 2` and `K_Q ≥ 0` there are `C ≥ 0`, a rate `δ₀ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`,
bound before the volume, the depth, the geometry, the separation, the background and the rows, such
that for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`,
`|q| ≤ q₀` and `K_Q`: `T` is invertible and, for every datum `f` supported in the cell of a corner
`c` with `‖f‖ ≤ M`, `‖(T⁻¹ f)(x)‖ ≤ C M ℓ(x)² e^{-δ₀ D(r(x), c)}` and the covariant differences of
`T⁻¹ f` are at most `C M ℓ(x) e^{-δ₀ D(r(x), c)}`. Proof:
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows` at `E = Δ'`, Hermitian with the sup
form of `norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`, the rows at the
parameter of `exists_pos_rowsBudget_smallness`. -/
theorem exists_pointwise_inv_hessianCurlDefect_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ Ms : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ Ms) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * Ms * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * Ms * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨K₀, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, hK₀, hcp, hδ, hcg, hcK, hlam, hlamK, -,
    hεK, H⟩ := hΦ.exists_pointwise_inv_add_le_of_rows hγ hε₁ hC₀ hCad hρ hL ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, hcH0⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH : 0 ≤ cH := by
    rw [hcH0]
    positivity
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    one_pos
  have hεs : 0 < min εK ε₃ := lt_min hεK hε₃
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min εK ε₃) (e₀ := cH * min εK ε₃)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (mul_nonneg hcH hεs.le) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (ν / 2)) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (half_pos hν))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  have hκμ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCad
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (1 + √(Fintype.card ι) * (2 / (4 * K₀)⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
        (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
            Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
            (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
              Real.exp (ν * (((R : ℝ) + 1) * L + Fintype.card ι))) +
          c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * (c_K * layerSumConst (Fintype.card ι) L ν) *
          (c_g * L * layerSumConst (Fintype.card ι) L ν) *
          layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))),
    μ / 4, by positivity, by positivity, min (min εK ε₃) ε₄,
    max (max ϱK ϱν) (max (4 * (L : ℝ))
      (max (2 * ((R : ℝ) + 1) * L) (1 + 16 * Fintype.card ι * Real.log L / μ))),
    q₂, max (max ν₀ M₀) (12 * L + 16 * Fintype.card ι + 16), lt_min hεs hε₄, hq₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs' hW q hq Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hϱK, hϱν⟩, hϱ4, hϱR, hϱμ⟩ := hϱ
  obtain ⟨⟨hN₀, hM₀⟩, hN₃⟩ := hN
  have hε' : ε ≤ min εK ε₃ := hεs'.trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := hεs'.trans (min_le_right _ _)
  have hεK' : ε ≤ εK := hε'.trans (min_le_left _ _)
  have hεε₃ : ε ≤ ε₃ := hε'.trans (min_le_right _ _)
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hM₀L : M₀ ≤ L * N := hM₀.trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hr := hQb.mono (q' := q₂) (hq.trans (le_abs_self q₂))
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hSup : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        cH * ε / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v y.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := (R : ℝ)) hε0 (by omega) hgeom.nested hsep hϱ4 hR2 hW v x).trans_eq
      (by rw [hcH0]; ring)
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have he0 : 0 ≤ cH * ε := mul_nonneg hcH hε0
  have he1 : cH * ε ≤ cH * min εK ε₃ := mul_le_mul_of_nonneg_left hε' hcH
  have key := H N K k Ω o hgeom hkK hM₀L hV.2.2.1 hN₀ ho ho' ϱ hϱK hsep F hF
    W ε hε0 hεK' hW R hϱR ν hν hrc ν hν hνl hνK hrl hrc Qb q₂ KQ hKQ hr.read hr.near hr.entry
    (hessianCurlDefect b τ htr hb W) (cH * ε) he0 (isHermitian_hessianCurlDefect b τ htr hb W) hSup
    (by simpa only [zero_mul, add_zero] using HQ ε 0 hε0 hεε₃ le_rfl hB₀.le) t ht0.le ht1 htν
    (HB ε _ hε0 hε' he0 he1) μ hμ hμt (by linarith) (by linarith) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hεε₄ le_rfl hB₄.le)
  have aux : ∀ x X M s e : ℝ, x * (X * M) * s * e = x * X * M * s * e := fun _ _ _ _ _ ↦ by
    ring
  intro T
  exact ⟨key.1, fun c hc f hf Ms hMs x ν' ↦
    ⟨(key.2 c hc f hf Ms hMs x ν').1.trans_eq (aux _ _ _ _ _),
      fun μ' ↦ ((key.2 c hc f hf Ms hMs x ν').2 μ').trans_eq (aux _ _ _ _ _)⟩⟩

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_pointwise_inv_hessianCurlDefect_le`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν' : ι),
      ‖euclideanField (fun y ↦ (T⁻¹ *ᵥ f) ⟨y, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        C * M₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν'), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        C * M₀ * layerScale L k Ω x *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c)) := by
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
  obtain ⟨C, δ₀, hC₀', hδ₀, H⟩ := exists_pointwise_inv_hessianCurlDefect_le b τ htr hb (by omega) ha
      hΦ hγ hε₁ hC
    (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H'⟩ := H
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨C, δ₀, hC₀', hδ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
      isContourChoice_contourFamily
    W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_sq_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_pathHolonomy_smul_sub_le_of_sq_decay

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow

/-- info:
'LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pointwise_inv_hessianCurlDefect_le
