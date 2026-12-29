/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenCell

/-!
# The weighted bound of the constrained Green operator of the pulled form

T. Bałaban, CMP 99 (1985), 389, (3.42), (3.47), pp. 397–398: "the global inequalities (3.47) are
consequences of the local ones (3.42) and Lemma 2.1" (Lemma 2.1 of T. Bałaban, CMP 96 (1984),
223). The weighted norms are those of (3.41), `|A|_(α) = sup (L^j η)^{-α} |A(b)|`, at `η = 1`:
`|f|_(-3) ≤ F` is `‖f(x, ν)‖ ≤ F ℓ(x)^{-3}` (colour-vector norms), `ℓ(x) = L^{j(x)}`.

* `norm_euclideanField_mulVec_le_of_forall_cell_bond`: a matrix on the bond fields of the torus
  whose value on every source of one cell is bounded by `B ℓ(x)^p e^{-δ D(x, c)}` times the bound
  of the source, the decay read FROM THE SITE `x`, maps `|·|_(-(m+p))` to `|·|_(-m)`:
  `norm_apply_le_of_forall_cell_bondOn` with the decay moved from the site to the corner of its
  cell (`exp_layerDist_layerCorner_le_mul`).
* `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le`: the constrained Green operator
  `(1 - H_π Qb) G - P Pᴴ` of the pulled form at the print's objects maps `|·|_(-3)` to `|·|_(-1)`,
  `|𝔊 f|_(-1) ≤ (B₀ + B₁ ε_J) |f|_(-3)`, the constants chosen before the volume, the depth, the
  geometry, the background, the constant `ε_J ≤ ε_J*` of the current and the source: the cell
  bound `exists_norm_pullbackGauge_constrainedGreen_mulVec_le` at one rate, summed over the cells.
* `pullbackGauge_constrainedGreen_mulVec_weighted_le_flat_witness`: its hypotheses together at the
  flat field with a nonzero source of one bond.

AGAINST THE PRINT, FIRST: as for `exists_norm_pullbackGauge_constrainedGreen_mulVec_le` (all links
of the torus in the place of a domain with Dirichlet conditions, p. 417; the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; the averages of (3.15) a READING of
`Q_j(U)`; `L ≥ 3`; VALUE norms only); the exponent `γ = -3` only (the print: `γ ∈ [-4, 4]`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.41)–(3.47), pp. 397–398.
* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. II*,
  Comm. Math. Phys. 96 (1984), 223–250, Lemma 2.1.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ]

section Global

/-- **Cell bounds of a matrix on bond fields, decaying from the site, give its weighted bounds**
(T. Bałaban, CMP 99 (1985), 389, p. 398: the global inequalities (3.47) from the local ones (3.42)
and Lemma 2.1 of CMP 96 (1984), 223): if a matrix `G` on the bond fields of the torus sends every
source `g` read only on the bonds based in the cell of a corner `c`, with colour vectors of norm
at most `M`, to `‖(G g)(x, ν)‖ ≤ B M ℓ(x)^p e^{-δ D(x, c)}`, then
`‖(G f)(x, ν)‖ ≤ B e^{δ d} W F ℓ(x)^{-m}` whenever `‖f(x, ν)‖ ≤ F ℓ(x)^{-(m+p)}`, with
`W = e^{δ d} L^{m+p} e^{δ d / 2} S(d, L, δ / 2) d`, under `(m + p) log L ≤ (δ / 2)(ϱ - 1)` and
`2 d log L ≤ (δ / 4)(ϱ - 1)`. Proof: `norm_apply_le_of_forall_cell_bondOn` at the colour vectors
of `G` on the bonds of the torus, the decay read at the corner of the cell of the site
(`exp_layerDist_layerCorner_le_mul`, the factor `e^{δ d}`). -/
theorem norm_euclideanField_mulVec_le_of_forall_cell_bond {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ1 : 1 < ϱ) (G : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) {p : ℕ}
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hG : ∀ c : ι → ZMod n, layerCorner L k Ω c = c → ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ)
      (M : ℝ), 0 ≤ M → (∀ e, g e ≠ 0 → layerCorner L k Ω e.1.1 = c) →
      (∀ l, ‖euclideanField g l‖ ≤ M) → ∀ (x : ι → ZMod n) (ν : ι),
        ‖euclideanField (G *ᵥ g) (x, ν)‖ ≤ B * M * layerScale L k Ω x ^ p *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c)))
    (m : ℕ) (hq : ((m + p : ℕ) : ℝ) * Real.log L ≤ δ / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ x ν, ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ (m + p))⁻¹)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (G *ᵥ f) (x, ν)‖ ≤ B * Real.exp (δ * Fintype.card ι) *
      (Real.exp (δ * Fintype.card ι) * (L : ℝ) ^ (m + p) *
        (Real.exp (δ / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2)) *
        Fintype.card ι) * F * (layerScale L k Ω x ^ m)⁻¹ := by
  set ev : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun b ↦
      (⟨b, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ) with hev
  set T : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod n) × ι → EuclideanSpace ℂ κ) :=
    euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ G.mulVecLin ∘ₗ ev with hT
  have hT' : ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, g i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ g ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) →
      ∀ z : (ι → ZMod n) × ι,
        ‖T g z‖ ≤ B * Real.exp (δ * Fintype.card ι) * layerScale L k Ω z.1 ^ p *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z.1) c)) * M := by
    intro c hc g hg M hM z
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z)
    have h1 : ‖euclideanField (G *ᵥ ev g) (z.1, z.2)‖ ≤ B * M * layerScale L k Ω z.1 ^ p *
        Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z.1 c)) :=
      hG c hc (ev g) M hM0 (fun e he ↦ hg ⟨e, Or.inl (mem_univ _)⟩ he) hM z.1 z.2
    have h2 := (exp_layerDist_layerCorner_le_mul hgeom (-δ) c z.1).2
    have h3 : Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z.1 c)) ≤
        Real.exp (δ * Fintype.card ι) * Real.exp (-(δ * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω z.1) c)) := by
      simpa only [neg_mul, abs_neg, abs_of_pos hδ] using h2
    have hℓ : 0 ≤ layerScale L k Ω z.1 ^ p := (pow_pos (layerScale_pos hgeom.one_le _) p).le
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hB hM0) hℓ)
    exact h1.trans (h4.trans_eq (by ring))
  exact norm_apply_le_of_forall_cell_bondOn (p := p) (B := B * Real.exp (δ * Fintype.card ι))
    (δ := δ) hgeom hsep hϱ1 T Prod.fst (mul_nonneg hB (Real.exp_pos _).le) hδ hT' m hq hsum
    (fun i ↦ f i.1) hF hf (x, ν)

end Global

section Regime

variable [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only; the exponent
`γ = -3` only (the print: `γ ∈ [-4, 4]`); the constant is `B₀ + B₁ ε_J` with `ε_J ≤ ε_J*`.

**The weighted bound of the constrained Green operator of the pulled form at the print's objects,
with the constants chosen before the volume, the depth, the geometry, the background, the constant
of the current and the source** (a value bound of the shape of the first entry of (3.47), p. 398,
`|G′(U) λ|_(2+γ) ≤ B₀ |λ|_(γ)`, at `γ = -3`, stated there for `G′`, here for the constrained Green
operator `𝔊 = (1 - H_π Qb) G - P Pᴴ` on `ker Qb ∩ ker (R Dᴴ)` of the pulled form
`G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.126), p. 420): for `L ≥ 3` and `a > 0` there are
`B₀, B₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour
algebra with `b`, `τ`, `proj`, such that on every multiscale geometry `(k, Ω)` of the tower torus
with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with
`Qb`, `Wb`, `Q'`, `D`, `R`, `P` the print's objects of
`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`, every bond field `f` with
`‖f(x, ν)‖ ≤ F ℓ(x)⁻³` (`|f|_(-3) ≤ F`) has `‖(𝔊 f)(x, ν)‖ ≤ (B₀ + B₁ ε_J) F ℓ(x)⁻¹` at every
bond. Proof: the cell bound `exists_norm_pullbackGauge_constrainedGreen_mulVec_le` at its largest
rate `μ₀` (decay `e^{-(μ₀/256) D(x, c₀)}`, weight `ℓ(x)²`) summed over the cells by
`norm_euclideanField_mulVec_le_of_forall_cell_bond` at `m = 1`, `p = 2`, `δ = μ₀/256` (the print,
p. 398: the global inequalities (3.47) are consequences of the local ones (3.42) and Lemma 2.1 of
CMP 96 (1984), 223); `ϱ_*` is that of the cell bound enlarged so that `ϱ > 1`,
`3 log L ≤ (δ/2)(ϱ - 1)` and `2 d log L ≤ (δ/4)(ϱ - 1)`. -/
theorem exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ B₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
          (B₀ + B₁ * εJ) * F * (layerScale L k Ω x)⁻¹ := by
  have hL0 : 0 < L := by omega
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_le b τ htr hb (ι := ι) (κ := κ) hL ha
    proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hδ : 0 < μ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  obtain ⟨Wc, hWc⟩ : ∃ Wc : ℝ, Wc = Real.exp (μ / 8 / 32 * Fintype.card ι) *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) * (L : ℝ) ^ (1 + 2) *
        (Real.exp (μ / 8 / 32 / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2)) * Fintype.card ι) := ⟨_, rfl⟩
  have hWc0 : 0 ≤ Wc := by
    rw [hWc]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (Nat.cast_nonneg L) _)) (mul_nonneg (Real.exp_pos _).le
        (layerSumConst_nonneg _ _ _))) (Nat.cast_nonneg _))
  obtain ⟨ϱ₂, hϱ₂⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop (1 : ℝ)).and
    ((eventually_le_mul_sub_one (((1 + 2 : ℕ) : ℝ) * Real.log L) (half_pos hδ)).and
      (eventually_le_mul_sub_one (2 * Fintype.card ι * Real.log L) (half_pos (half_pos hδ)))))
  refine ⟨C₀ * Wc, C₁ * Wc, εs, εJs, max ϱs ϱ₂, νs, mul_nonneg H.1 hWc0, mul_nonneg H.2.1 hWc0,
    H.2.2.1, H.2.2.2.1, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb
      Wb hWb Q' hQ' Dm hDm Rℓ hRℓ Pm hPm f F hf x ν ↦ ?_⟩
  have e := hϱ₂ ϱ ((le_max_right _ _).trans hϱ)
  have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hF : 0 ≤ F := by
    have h0 := (norm_nonneg _).trans (hf x ν)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (inv_pos.2 (pow_pos hx 3))
  have hB : 0 ≤ C₀ + C₁ * εJ := add_nonneg H.1 (mul_nonneg H.2.1 hεJ)
  have key := norm_euclideanField_mulVec_le_of_forall_cell_bond (p := 2) (B := C₀ + C₁ * εJ)
    (δ := μ / 8 / 32) hgeom hsep e.1 _ hB hδ
    (H.2.2.2.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W ε hε0 hεs hW εJ hεJ
      hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ Pm hPm) 1 e.2.1 e.2.2 f hF hf x ν
  refine key.trans_eq ?_
  rw [hWc, pow_one]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedGreen_mulVec_le_flat_witness` (the whole torus as every domain, the flat
field, `ε = ε_J = 0`, the print's averages at the contour family) and the source
`f = δ_{((z, μ'), i)}` on one bond, one colour.

**The hypotheses of `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le` hold together
at the flat field with a nonzero source**: for `L ≥ 3` and `a > 0` there are `B₀ ≥ 0` and `ν₀`
such that on every tower torus with `N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose
domains are the whole torus, the flat field and `ε = ε_J = 0`, for every bond `(z, μ')` and colour
`i` the source `f = δ_{((z, μ'), i)}` is nonzero and has `‖f(x, ν)‖ ≤ F ℓ(x)⁻³` for some `F`
(`exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow`), and the bound of that theorem
reads `‖(((1 - H_π Qb) G - P Pᴴ) f)(x, ν)‖ ≤ B₀ F ℓ(x)⁻¹`.

Exercises: (i) premise satisfiability, jointly, at one background, with a nonzero source; the
hypotheses of that theorem are on the objects only (the geometry, the separation, the volume, the
plaquettes, the current, the source): its constants are existential and the numeric regime is
compiled in its proof. NOT (ii) and NOT (iii): the field is flat. -/
theorem pullbackGauge_constrainedGreen_mulVec_weighted_le_flat_witness [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₀ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι) (i : κ),
        (Pi.single ((z, μ'), i) 1 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) ≠ 0 ∧
        ∃ F : ℝ, (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (Pi.single ((z, μ'), i) 1 :
            ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x, ν)‖ ≤
              F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (((1 - Matrix.constrainedMinimizer
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
                Qb * Qb) *
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
                P * Pᴴ) *ᵥ Pi.single ((z, μ'), i) 1) (x, ν)‖ ≤
            B₀ * F * (layerScale L k Ω x)⁻¹ := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨B₀, νs, H.1, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP z μ' i ↦
    ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  obtain ⟨F, hF⟩ := exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow (k := k) hL1n
    (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) 3
    (fun e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      (Pi.single ((z, μ'), i) (1 : ℂ) : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) e.1)
  refine ⟨fun h ↦ by simpa using congrFun h ((z, μ'), i), F, hF, fun x ν ↦ ?_⟩
  have key := H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.2.1.le
    hW0 0 le_rfl H.2.2.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP
    (Pi.single ((z, μ'), i) 1) F hF x ν
  exact key.trans_eq (by rw [mul_zero, add_zero])

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`).

**The hypotheses of `exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le` on the
background hold together at a curved background, and its conclusion holds there** for every source
`f` with the weighted bound `F ℓ⁻³` and every site and direction, with the print's objects as
defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0`, a
nonzero source, or a lower bound. -/
theorem pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ) (F : ℝ),
      (∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField f (x, ν)‖ ≤ F * (layerScale L 1 Ω x ^ 3)⁻¹) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
          (B₀ + B₁ * εJ) * F * (layerScale L 1 Ω x)⁻¹ := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun B₀ h ↦ h.elim fun B₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨B₀, B₁, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_forall_cell_bond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_forall_cell_bond

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedGreen_mulVec_weighted_le

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_weighted_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_weighted_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_weighted_le_curved_witness
