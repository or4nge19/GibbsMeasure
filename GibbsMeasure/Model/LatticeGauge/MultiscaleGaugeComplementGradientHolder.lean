/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLaplacianCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHolderExponentUniform

/-!
# The transported Hölder bound of the covariant differences of `(G⁻¹(Qb) + Δ')⁻¹`

T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, first entry:
`‖ζ ∇_U G λ‖_β ≤ B₀(β₀) (L^jη)^{1-β} (‖ζ‖^ξ_β + |ζ|) e^{-δ₀ d(y, y')} |λ|` for
`ζ ∈ C₀^∞(Δ̃(y))`, `supp λ ⊂ Δ(y')`, `0 ≤ β ≤ β₀ < 1`, with the seminorm (3.40) (p. 397) of the
covariant differences transported along a shortest contour. Here it is given at the print's objects
for the operator `T = G⁻¹(Qb) + Δ'` on the bonds (the print's `G₀` of p. 421 read on the bonds), on
a source in one cell and on the weighted sources of `X_p`.

* `covariantDiff_holder_bound_eq_mul`, `covariantDiff_holder_const_nonneg`: the constant of
  `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` is linear in the three pointwise
  bounds of the field, and nonnegative;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`: the first entry of
  (3.43) for `T⁻¹` on a source in one cell, with a constant `C(β)` and a rate chosen before the
  plaquette constant: the value, covariant-gradient and Hodge-Laplace bounds of
  `exists_laplacian_inv_hessianCurlDefect_le`, lifted by
  `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow`: the same at a
  source `s` with `‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`: the bound
  `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p e^{-λ D(y, c₀)}`, by the cell sum
  `norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow`;
* `norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows`: for any `G` and any rows `Q`,
  the same transported difference for the density kernel `H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` from that of
  `G Q_meanᴴ` on one coarse bond and the blocks of `m (Q G Qᴴ)⁻¹ m` (one geometry);
* `exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le`: the bound at the sources
  `Q_meanᴴ g` of one coarse bond, `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β m_u^{-d} e^{-λ₁ D(y, a_u)} ‖g‖`;
* `exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le`: the same for the density kernel
  `H m`, `H = constrainedMinimizer T⁻¹ Qb`, at the print's objects, in the weights of the third
  entry of (3.133): `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-λ₂ D(y, a_c)} ‖g‖`
  (one term of the columns of the constrained minimiser of the pulled form).
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le`,
  `exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le`,
  `exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le`,
  `exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le`: the four bounds at the
  print's objects with one constant `C(β₀)` for all `0 ≤ β ≤ β₀ < 1`, the print's `B₀(β₀)`, from
  `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le`; the four forms above are
  these at `β₀ = β`.

The first two bounds, at a cell and at `X_p`, are stated for a uniformly averaging frame family and
rows in the class (`IsLevelBondRows`), as their sources
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_of_rows`; the print's objects are their
instance (the examples after each), and the last two bounds are stated there.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15); the
constant `C(β)` is finite for every `β < 1`, where the print has one constant `B₀(β₀)` for all
`β ≤ β₀` (stated in the `_of_le` forms); the cutoff `ζ` is a field on the sites vanishing outside
`R ℓ(y)` of `y`, with the Hölder constant `Z_β` at the scale `ℓ(y)`, in the place of
`ζ ∈ C₀^∞(Δ̃(y))` and `‖ζ‖^ξ_β`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), p. 397, (3.43), p. 398, pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The constant of the cut covariant-gradient lift is linear in the three pointwise bounds**:
the constant `Q(N₀, N₁, N₂)` of `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`
(`G = 32 / (1 - γ)`, `d` the dimension, `κ₀` the plaquette constant, `C` its constant, `r` the
rate) at the bounds `N₀ M`, `N₁ M`, `N₂ M`, times `Z ℓ w (e E)`, is `Q(N₀, N₁, N₂) e`, times
`Z ℓ w M E`. -/
theorem covariantDiff_holder_bound_eq_mul (d L κ₀ C r N₀ N₁ N₂ M G Zs S₁ S₂ e E : ℝ) :
    ((G * (((N₀ * M) + d * L ^ 2 * κ₀ *
      Real.exp (r * (2 * d + 2)) * (N₂ * M)) +
      2 * d * (1 + C * (L ^ 2 * κ₀)) * ((N₁ * M) * L) +
      (1 + 2 * d + 2 * d * 1 * (C * (L ^ 2 * κ₀)) +
      d * (C * (L ^ 2 * κ₀) ^ 2) +
      3 * d * (C * (L ^ 2 * κ₀)) ^ 2) * ((N₂ * M) * L ^ 2)) +
      2 * (C * (L ^ 2 * κ₀)) * ((N₁ * M) * L) +
      ((C * (L ^ 2 * κ₀)) ^ 2 + ((2 * d * (G) +
      6 * (1 + 2 * d)) * (C * (L ^ 2 * κ₀)) +
      (d * (G) + 6 * d) *
      (L ^ 2 * κ₀ + 12 * (C * (L ^ 2 * κ₀)) ^ 2))) * ((N₂ * M) * L ^ 2)) +
      2 * ((N₁ * M) * L)) * Zs * S₁ * S₂ * (e * E) =
      ((G * ((N₀ + d * L ^ 2 * κ₀ *
        Real.exp (r * (2 * d + 2)) * N₂) +
        2 * d * (1 + C * (L ^ 2 * κ₀)) * (N₁ * L) +
        (1 + 2 * d + 2 * d * 1 * (C * (L ^ 2 * κ₀)) +
        d * (C * (L ^ 2 * κ₀) ^ 2) +
        3 * d * (C * (L ^ 2 * κ₀)) ^ 2) * (N₂ * L ^ 2)) +
        2 * (C * (L ^ 2 * κ₀)) * (N₁ * L) +
        ((C * (L ^ 2 * κ₀)) ^ 2 + ((2 * d * (G) +
        6 * (1 + 2 * d)) * (C * (L ^ 2 * κ₀)) +
        (d * (G) + 6 * d) *
        (L ^ 2 * κ₀ + 12 * (C * (L ^ 2 * κ₀)) ^ 2))) * (N₂ * L ^ 2)) +
        2 * (N₁ * L)) * e * Zs * S₁ * S₂ * M * E := by
  ring

/-- **The constant of the cut covariant-gradient lift is nonnegative** at nonnegative data and
`G ≥ 0`. -/
theorem covariantDiff_holder_const_nonneg {d L κ₀ C r N₀ N₁ N₂ G : ℝ} (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hκ₀ : 0 ≤ κ₀) (hC : 0 ≤ C) (hN₀ : 0 ≤ N₀) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hG : 0 ≤ G) :
    0 ≤ ((G * ((N₀ + d * L ^ 2 * κ₀ *
      Real.exp (r * (2 * d + 2)) * N₂) +
      2 * d * (1 + C * (L ^ 2 * κ₀)) * (N₁ * L) +
      (1 + 2 * d + 2 * d * 1 * (C * (L ^ 2 * κ₀)) +
      d * (C * (L ^ 2 * κ₀) ^ 2) +
      3 * d * (C * (L ^ 2 * κ₀)) ^ 2) * (N₂ * L ^ 2)) +
      2 * (C * (L ^ 2 * κ₀)) * (N₁ * L) +
      ((C * (L ^ 2 * κ₀)) ^ 2 + ((2 * d * (G) +
      6 * (1 + 2 * d)) * (C * (L ^ 2 * κ₀)) +
      (d * (G) + 6 * d) *
      (L ^ 2 * κ₀ + 12 * (C * (L ^ 2 * κ₀)) ^ 2))) * (N₂ * L ^ 2)) +
      2 * (N₁ * L)) := by
  positivity

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder difference of the cut covariant differences of the density kernel of
the constrained minimiser, for any rows** (one geometry; the convolution of
`norm_le_of_density_mulVec_inv_lineCovariance` at the cut transported difference): for any `G` on
the bonds, any matrix `Q` of averages on the bonds of the levels, `Q_mean = m^{-d-1} Q`,
`m_c = L^{j(c)}`, a unitary field `U` on the links, a cutoff `ζ`, directions `ν`, `μ'`, a site `x`
and a word `w` from `x` (`P_w` the transport along `w`), if for every `g'` living on one coarse bond
`u` (anchor `a_u`)
`‖P_w (ζ D_μ' (G Q_meanᴴ g')_ν)(x_w) - (ζ D_μ' (G Q_meanᴴ g')_ν)(x)‖ ≤
A Z_s ℓ(y)^{1-β} |w|^β m_u^{-d} e^{-δ D(y, a_u)} ‖g'‖` and the colour blocks of `m (Q G Qᴴ)⁻¹ m` are
at most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(a_c, a_{c'})}`, then under `8 θ ≤ r = min δ ρ`,
`θ = log L / (ϱ - 1)`, and the counting condition at `r/2`, for `g` living on one coarse bond `c`
the same difference for the density kernel `H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` is at most
`A B L² (2 d κ_{r/2}) Z_s ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-(r/4) D(y, a_c)} ‖g‖`. Proof:
`H m = (G Q_meanᴴ) m^d (m (Q G Qᴴ)⁻¹ m)` (`constrainedMinimizer_mul_diagonal_eq`) and
`norm_le_of_density_mulVec_inv_lineCovariance` for the cut transported difference, an additive
read-out of the coarse colour vectors. -/
theorem norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (ζ : (ι → ZMod n) → ℂ) (ν μ' : ι) (x : ι → ZMod n) (w : List (ι × Bool))
    {A B δ ρ Zs β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hZs : 0 ≤ Zs) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1)) (y : ι → ZMod n)
    (hG : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
        (g' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
        (∀ r, g' r ≠ 0 → r.1 = u) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            euclideanField (torusDiffMatrix U *ᵥ
              fun q ↦ ((G * ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
                  (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                Q).submatrix id (Subtype.val :
                  BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g')
                ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix U *ᵥ
          fun q ↦ ((G * ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
              (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            Q).submatrix id (Subtype.val :
              BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ) *ᵥ g')
            ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        A * Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g' r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * G *
            (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          euclideanField (torusDiffMatrix U *ᵥ
            fun q ↦ ((constrainedMinimizer G (Q.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
      ζ x • euclideanField (torusDiffMatrix U *ᵥ
        fun q ↦ ((constrainedMinimizer G (Q.submatrix id (Subtype.val :
            BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
          ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) * Zs *
        layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * (layerScale L k Ω y ^ 2)⁻¹ *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) ≠ 0 := fun r ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  set M := G * ((diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      Q).submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ with hM
  have hsub : (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hv := constrainedMinimizer_mul_diagonal_eq G (Q.submatrix id Subtype.val) _ hm
    (Fintype.card ι)
  rw [← hsub, ← hM] at hv
  rw [hv, ← mulVec_mulVec g (M * _), ← mulVec_mulVec _ M]
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hw0 : 0 ≤ Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β :=
    mul_nonneg (mul_nonneg hZs (Real.rpow_nonneg hℓ.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let V : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod n) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod n ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod n) × κ ↦
          (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ)) ∘ₗ
          M.mulVecLin
  exact (norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          V g' (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • V g' x)
    (fun g₁ g₂ ↦ by
      simp only [map_add, Pi.add_apply, smul_add]
      abel)
    _ hrs hrc hfib hA hB hw0 hδ hρ hθ hcond y
    (fun u g' hg' ↦ (hG u g' hg').trans_eq (by ring)) _ hC c hg).trans_eq (by ring)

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

/-- **The first entry of (3.43) for `(G⁻¹(Qb) + Δ')⁻¹` for a uniformly averaging frame and rows in
the class, on a source in one cell, with one constant for all `0 ≤ β ≤ β₀ < 1`** (T. Bałaban, CMP 99
(1985), 389, (3.43), p. 398, for the print's `G₀` of p. 421 read on the bonds; the cutoff `ζ`
vanishes outside `R ℓ(y)` of `y`, with the Hölder constant `Z_β` at the scale `ℓ(y)`): for `Φ`
uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, an observation radius `R`, `R_q ≥ 2` and `K_Q ≥ 0`
there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `δ₀ > 0`, `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`,
bound before the volume, the depth, the geometry, the separation, the background, the rows, `β₀` and
`β`, such that for every order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`,
`R_q`, `|q| ≤ q₀` and `K_Q`: `T = G⁻¹(Qb) + Δ'` is invertible and, for every datum `f` in the cell
of a corner `c` with `‖f‖ ≤ M`, `u = T⁻¹ f` has `‖P_w (ζ D_μ' u_ν)(x_w) - (ζ D_μ' u_ν)(x)‖ ≤ C(β₀)
(Z_β + Z) ℓ(y)^{1-β} |w|^β M e^{-δ₀ D(r(y), c)}`. Proof: the three bounds of
`exists_laplacian_inv_hessianCurlDefect_le`, lifted by
`exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le` at `(β₀, β)`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ Ms : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ Ms) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * Ms *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cv, C₄, δ₀, hCv, hC₄, hδ₀, εs, ϱs, q₀, νs, hεs, hq₀, H⟩ :=
    exists_laplacian_inv_hessianCurlDefect_le b τ htr hb hL ha hΦ hγ hε₁ hC₀ Rq hRq hKQ
  obtain ⟨ε₀, hε₀, Cq, hCq, HL⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le (κ := κ) (ι := ι) R
  obtain ⟨Cρ, hCρ, hρ⟩ : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ u : unitary A,
      ‖(𝒜 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : A) - 1‖ :=
    ⟨_, by positivity, selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb⟩
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨εc, hεc, hεcs, hεc0⟩ : ∃ εc : ℝ, 0 < εc ∧ εc ≤ εs ∧ (L : ℝ) ^ 2 * (Cρ * εc) ≤ ε₀ := by
    have hm0 : 0 < min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))) :=
      lt_min hεs (div_pos hε₀ (by positivity))
    refine ⟨min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))), hm0, min_le_left _ _, ?_⟩
    have hm := min_le_right εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)))
    calc (L : ℝ) ^ 2 * (Cρ * min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)))) ≤
          (L : ℝ) ^ 2 * (Cρ + 1) * min εs (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le)
            hLsq.le
      _ ≤ ε₀ := (le_div_iff₀' (by positivity)).1 hm
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hκr : 0 ≤ Cρ * εc := mul_nonneg hCρ hεc.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β =
      ((32 / (1 - β) * ((C₄ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * εc) *
      Real.exp (δ₀ * (2 * Fintype.card ι + 2)) * Cv) +
      2 * Fintype.card ι * (1 + Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) * (Cv * L) +
      (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) +
      Fintype.card ι * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc)) ^ 2) +
      3 * Fintype.card ι * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) ^ 2) * (Cv * (L : ℝ) ^ 2)) +
      2 * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) * (Cv * L) +
      ((Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
      6 * (1 + 2 * Fintype.card ι)) * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) +
      (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
      ((L : ℝ) ^ 2 * (Cρ * εc) + 12 * (Cq * ((L : ℝ) ^ 2 * (Cρ * εc))) ^ 2))) * (Cv *
        (L : ℝ) ^ 2)) +
      2 * (Cv * L)) *
      Real.exp (δ₀ * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        L + 2 * Fintype.card ι)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀, εc, max ϱs (max 1 (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) +
      6) + 2) : ℕ) : ℝ) * L)), q₀, νs, hδ₀, hεc, hq₀, fun β hβ0 hβ1 ↦ ?_,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg (covariantDiff_holder_const_nonneg hd hL0 hκr hCq hC₄ hCv hCv
      (div_nonneg (by norm_num) (by linarith))) (Real.exp_pos _).le
  intro T
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : 1 ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱr : 2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤
      ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have HT := H N K k Ω hgeom hkK hN ϱ hϱs hsep o ho ho' F hF W ε hε0 (hε.trans hεcs) hW q hq Qb
    hQb
  refine ⟨HT.1, fun c hc f hf Ms hMs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦
    ?_⟩
  have hM0 : 0 ≤ Ms := (norm_nonneg _).trans (hMs (0, Classical.arbitrary ι))
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * εc / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl =
        𝒜 (plaquetteHolonomy (Pi.single · 1) W pl) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ 𝒜 _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ := hρ _
      _ ≤ Cρ * (εc / layerScale L k Ω pl.site ^ 2) :=
          mul_le_mul_of_nonneg_left ((hW pl).trans
            (div_le_div_of_nonneg_right hε (sq_nonneg _))) hCρ
      _ = Cρ * εc / layerScale L k Ω pl.site ^ 2 := by ring
  have hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 :=
    fun x μ ↦ layer_add_single_le hgeom hsep hϱ1 x μ
  have HTc := HT.2 c hc f hf Ms hMs
  have key := HL L β₀ β hβ0 hββ₀ hβ₀1 (towerSize L N K) k Ω ϱ hgeom hadj hϱr hsep
    (fun l ↦ 𝒜 (W l))
    (Cρ * εc) hκr hεc0 hUρ (fun s ↦ (T⁻¹ *ᵥ f) ⟨s, Or.inl (mem_univ _)⟩) c δ₀ (C₄ * Ms)
    (Cv * Ms) (Cv * Ms) hδ₀.le (mul_nonneg hCv hM0) (mul_nonneg hCv hM0)
    (fun z μ ↦ (HTc z μ).1) (fun z ν' μ ↦ (HTc z ν').2.1 μ) (fun z ν' ↦ (HTc z ν').2.2)
    y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  rw [hCf β₀]
  exact key.trans_eq (covariantDiff_holder_bound_eq_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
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
  obtain ⟨Cf, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The first entry of (3.43) for `(G⁻¹(Qb) + Δ')⁻¹` for a uniformly averaging frame and rows in
the class, on a source in one cell**: the bound of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le` at `β₀ = β`, with the
constant `C(β)` finite for every `β < 1`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ Ms : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ Ms) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * Ms *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  obtain ⟨Cf, δ₀, εs, ϱs, q₀, νs, h1, h2, hq₀, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le b τ htr hb
      hL ha hΦ hγ hε₁ hC₀ R Rq hRq hKQ
  refine ⟨Cf, δ₀, εs, ϱs, q₀, νs, h1, h2, hq₀, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F
    hF W ε hε0 hε hW q hq Qb hQb ↦ ?_⟩
  intro T
  exact (H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb).imp_right
    fun h c hc f hf Ms hMs β hβ0 hβ1 ↦ h c hc f hf Ms hMs β β hβ0 le_rfl hβ1

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (T⁻¹ *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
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
  obtain ⟨Cf, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The transported Hölder bound of the cut covariant differences of `T⁻¹ s`, `T = G⁻¹(Qb) + Δ'`,
at a source `s` of `X_p`, for a uniformly averaging frame and rows in the class, with one constant
for all `0 ≤ β ≤ β₀ < 1`**: for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, an observation
radius `R`, an integer `p`, `R_q ≥ 2` and `K_Q ≥ 0` there are `C(β) ≥ 0`, a rate `λ₀ > 0`,
`ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*` such that for every order, contour choice and `Qb` in
`IsLevelBondRows` at the kernel of `Φ`, `R_q`, `|q| ≤ q₀` and `K_Q`: `T` is invertible and, for
every rate `0 ≤ λ ≤ λ₀`, corner `c₀` and source with `‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, `‖P_w
(ζ D_μ' (T⁻¹ s)_ν)(x_w) - (ζ D_μ' (T⁻¹ s)_ν)(x)‖ ≤ C(β₀) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p e^{-λ
D(y, c₀)}`. Proof: the one-cell bound of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le`, read from the sites of
the cell and summed by `norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow` at `b = δ₀ / 4`. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le
    [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) (Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlg0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  obtain ⟨Cf₁, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, hCf₁, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le b τ htr hb
      hL ha hΦ hγ hε₁ hC₀ R Rq hRq hKQ
  have ha₁ : 0 ≤ 2 * (p.natAbs : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hlg0) hδ₀.le
  have ha₂ : 0 ≤ 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hlg0) hδ₀.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Fintype.card ι * (Cf₁ β *
      Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀ / 4, εs,
    max ϱs (2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀), q₀, νs, div_pos hδ₀ (by norm_num), hεs, hq₀,
    fun β hβ0 hβ1 ↦ ?_, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
        ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β hβ0 hβ1)
      (Real.exp_pos _).le) (pow_nonneg hL0 _)) (Real.exp_pos _).le) (layerSumConst_nonneg _ _ _))
  intro T
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith
  have HT := H N K k Ω hgeom hkK hN ϱ hϱs hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb
  refine ⟨HT.1, fun lam hlam0 hlam c₀ s A' hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν
    μ' x w ↦ ?_⟩
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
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
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod (towerSize L N K) ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ :
              BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) ∘ₗ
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
          Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (δ₀ * Fintype.card ι) *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
            m₀ := by
    intro c hc f m₀ hf hm
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm (0, Classical.arbitrary ι))
    have Hc := HT.2 c hc (fun b ↦ f b.1) (fun i hi ↦ hf i.1 hi) m₀ (fun q ↦ hm q) β₀ β hβ0
      hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
    have hX : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
        (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hm0
    calc _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := Hc
      _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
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
  have hK : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
      Real.exp (δ₀ * Fintype.card ι) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf₁ β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
      (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le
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
  have hY : 0 ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
      (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
      layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) :=
    mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (pow_nonneg hL0 _)) (layerSumConst_nonneg _ _ _)) hA') (zpow_nonneg hℓ.le p))
      (Real.exp_pos _).le)
  rw [hCf β₀]
  calc _ = (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * Real.exp (δ₀ * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hex hY
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le`. -/
example
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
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
  obtain ⟨Cf, lam₀, εs, ϱs, q₀, νs, hlam₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R p (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hlam₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

/-- **The transported Hölder bound of the cut covariant differences of `T⁻¹ s`, `T = G⁻¹(Qb) + Δ'`,
at a source `s` of `X_p`, for a uniformly averaging frame and rows in the class**: the bound of
`exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le` at `β₀ = β`, with the
constant `C(β)` finite for every `β < 1`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow
    [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) (Rq : ℕ) (hRq : 2 ≤ Rq) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  obtain ⟨Cf, lam₀, εs, ϱs, q₀, νs, h1, h2, hq₀, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le b τ htr hb hL ha hΦ hγ
      hε₁ hC₀ R p Rq hRq hKQ
  refine ⟨Cf, lam₀, εs, ϱs, q₀, νs, h1, h2, hq₀, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho'
    F hF W ε hε0 hε hW q hq Qb hQb ↦ ?_⟩
  intro T
  exact (H N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hε hW q hq Qb hQb).imp_right
    fun h lam hlam0 hlam c₀ s A' hs β hβ0 hβ1 ↦ h lam hlam0 hlam c₀ s A' hs β β hβ0 le_rfl hβ1

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow`. -/
example
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (T⁻¹ *ᵥ s) ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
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
  obtain ⟨Cf, lam₀, εs, ϱs, q₀, νs, hlam₀, hεs, hq₀, hCf, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R p (2 * (Fintype.card ι + 1) * L) hR hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cf, lam₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hlam₀, lt_min hεs hα₁, hCf,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW Qb hQb ↦ ?_⟩
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW q₀
    (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le` (its
readings of the print), with one constant for all exponents up to `β₀` as the print.

**The transported Hölder bound of the cut covariant differences of `T⁻¹ Q_meanᴴ g`, `g` on one
coarse bond, at the print's averages and small plaquettes, with one constant `B₀(β₀)` for all
`0 ≤ β ≤ β₀ < 1`** (the form of
`exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le` with the one constant of
T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398): for `L ≥ 3`, `a > 0` and
an observation radius `R` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `λ₁ > 0`,
`ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the
background, `β₀` and `β`, such that under the hypotheses of that theorem its bound holds for every
`0 ≤ β ≤ β₀ < 1` with `C(β₀)`. Proof: the proof of that theorem with
`exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le` at `(β₀, β)`. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₁ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₁ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
                  (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                  Qb).submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
              (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
              Qb).submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  have hcbG : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γΦG, εΦG, ϱΦG, hγΦG, hεΦG, hΦG⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbG
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦG : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQG, hKQG, HQG⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hRG : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨Cf₂, lam₀, εs₂', ϱs₂', q₂, νs₂', hlam₀, hεs₂', hq₂, hCf₂, H2⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le b τ htr hb (by omega)
      ha hΦG hγΦG hεΦG hCΦG R 0 (2 * (Fintype.card ι + 1) * L) hRG hKQG
  obtain ⟨αG, ϱqG, νqG, hαG, HQG'⟩ := HQG q₂ hq₂
  obtain ⟨ϱs₂, εs₂, νs₂, hεs₂, gϱ₂, gϱq₂, hεs₂c, hαG₂, mν₂, mνq₂⟩ : ∃ ϱs₂ εs₂ : ℝ, ∃ νs₂ : ℕ,
      0 < εs₂ ∧ ϱs₂' ≤ ϱs₂ ∧ ϱqG ≤ ϱs₂ ∧ εs₂ ≤ εs₂' ∧ εs₂ ≤ αG ∧ νs₂' ≤ νs₂ ∧ νqG ≤ νs₂ :=
    ⟨max ϱs₂' ϱqG, min εs₂' αG, νs₂' + νqG, lt_min hεs₂' hαG, le_max_left _ _, le_max_right _ _,
      min_le_left _ _, min_le_right _ _, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  obtain ⟨KQ, _CΞ, hKQ, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 1 one_pos
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Cf₂ β * (KQ *
      Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
        2 * Fintype.card ι))) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, lam₀, min εs₂ α₂, max (max ϱs₂ ϱ₃)
      (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L), max νs₂ ν₂, hlam₀,
    lt_min hεs₂ hα₂, fun β hβ0 hβ1 ↦ ?_,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg (hCf₂ β hβ0 hβ1) (mul_nonneg hKQ (Real.exp_pos _).le)
  intro T u g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hϱ₂ : ϱs₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱR : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    (le_max_right _ _).trans hϱ
  have hN₂ : νs₂ ≤ N := (le_max_left _ _).trans hN
  have hN₃ : ν₂ ≤ N := (le_max_right _ _).trans hN
  have hεα : ε ≤ α₂ := hε.trans (min_le_right _ _)
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 Qb hQb
  have HT := H2 N K k Ω hgeom hkK (mν₂.trans hN₂) ϱ (gϱ₂.trans hϱ₂) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 ((hε.trans (min_le_left _ _)).trans hεs₂c)
    hW q₂ (abs_of_pos hq₂).le Qb
    (HQG' N K k Ω hgeom hkK (mνq₂.trans hN₂) ϱ (gϱq₂.trans hϱ₂) hsep univ.toList (nodup_toList _)
        (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right
        ((hε.trans (min_le_left _ _)).trans hαG₂) (sq_nonneg _))) Qb hQb)
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm : (0 : ℝ) < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (by exact_mod_cast hL1) _
  have hG0 : 0 ≤ √(∑ r', ‖g r'‖ ^ 2) := Real.sqrt_nonneg _
  have hdg : diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *ᵥ g =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) • g := by
    funext r'
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hr' : g r' = 0
    · simp [hr']
    · rw [hg r' hr']
  have hQm : ∀ q : (ι → ZMod (towerSize L N K)) × ι,
      euclideanField ((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K)))
        L k Ω × κ ↦ (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          Qb)ᴴ *ᵥ g) q =
      (((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
        euclideanField (Qbᴴ *ᵥ g) q := by
    intro q
    rw [conjTranspose_lineMean_eq, ← mulVec_mulVec, hdg, mulVec_smul]
    ext i
    simp [euclideanField]
  have hcol : ∀ q : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Qbᴴ *ᵥ g) q‖ ≤
      KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) *
        Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          2 * Fintype.card ι)) *
        Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
              (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
        √(∑ r', ‖g r'‖ ^ 2) := by
    intro q
    have hpos : 0 ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) := mul_nonneg hKQ hm.le
    by_cases hq : (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * (L : ℝ) ^ (u.1.1.1 : ℕ) <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist q.1 u.1.1.2 : ℝ)
    · have h0 := norm_euclideanField_conjTranspose_mulVec_le_of_block Qb u hg q (K := 0)
        (le_of_eq (by rw [Hc.1 u q hq, _root_.norm_zero]))
      rw [zero_mul] at h0
      exact h0.trans (mul_nonneg (mul_nonneg (mul_nonneg hpos (Real.exp_pos _).le)
        (Real.exp_pos _).le) hG0)
    · have hgeo := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hϱR u
        (not_lt.1 hq)).2
      rw [layerDist_comm hL0] at hgeo
      have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block q.1
      rw [layerDist_comm hL0] at h3
      have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 q.1
        (layerCorner L k Ω q.1) (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
          else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
            (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
      have hD : layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
              (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))) ≤
          (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L + 2 * Fintype.card ι := by
        linarith
      have h1 := norm_euclideanField_conjTranspose_mulVec_le_of_block Qb u hg q (Hc.2.2.1 u q)
      have hlD := mul_le_mul_of_nonneg_left hD hlam₀.le
      have he : 1 ≤ Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
            2 * Fintype.card ι)) *
          Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        linarith
      calc ‖euclideanField (Qbᴴ *ᵥ g) q‖
          ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) := h1
        _ ≤ KQ * (L : ℝ) ^ (u.1.1.1 : ℕ) * √(∑ r', ‖g r'‖ ^ 2) *
            (Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
              2 * Fintype.card ι)) *
            Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q.1
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))))) :=
          le_mul_of_one_le_right (mul_nonneg hpos hG0) he
        _ = _ := by ring
  have hkey : (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ * (L : ℝ) ^ (u.1.1.1 : ℕ) =
      (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hm.ne', mul_one]
  have hs : ∀ (z : ι → ZMod (towerSize L N K)) (ν₀ : ι),
      ‖euclideanField (fun q ↦ ((((diagonal (fun r' : LevelBond (univ : Finset
          (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb).submatrix
              id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ
              g) ⟨q, Or.inl (mem_univ _)⟩) (z, ν₀)‖ ≤
        KQ * Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          2 * Fintype.card ι)) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          √(∑ r', ‖g r'‖ ^ 2) * layerScale L k Ω z ^ (0 : ℤ) *
          Real.exp (-(lam₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) := by
    intro z ν₀
    rw [zpow_zero, mul_one]
    change ‖euclideanField ((diagonal (fun r' : LevelBond (univ : Finset
        (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb)ᴴ *ᵥ g)
      (z, ν₀)‖ ≤ _
    rw [hQm (z, ν₀), norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc := hcol (z, ν₀)
    dsimp only at hc
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
    rw [← hkey]
    ring
  have key := HT.2 lam₀ hlam₀.le le_rfl
    (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
      else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K)))
    ((((diagonal (fun r' : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Qb).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
    (KQ * Real.exp (lam₀ * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
      2 * Fintype.card ι)) * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      √(∑ r', ‖g r'‖ ^ 2)) hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  rw [← mulVec_mulVec, hCf β₀]
  refine key.trans_eq ?_
  rw [zpow_zero, mul_one]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow` (all
links of the torus in the place of a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985),
389, p. 417; the plaquette bound in the place of (3.35); the carrier's reading of the averages
(3.15); `L ≥ 3`; the constant `C(β)`), at the sources `Q_meanᴴ g` of one coarse bond: the first
factor of the columns `H m e_c = G Q_meanᴴ m^d Ĉ⁻¹ m e_c` of the constrained minimiser (3.126),
p. 420.

**The transported Hölder bound of the cut covariant differences of `T⁻¹ Q_meanᴴ g`, `g` on one
coarse bond, at the print's averages and small plaquettes**: for `L ≥ 3`, `a > 0` and an
observation radius `R` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `λ₁ > 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation and the
background, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`, for every `g` living on one
coarse bond `u` (`Q_mean = m^{-d-1} Qb`, `m_u = L^{j(u)}`, `a_u` the anchor of `u`), every
`0 ≤ β < 1`, observation site `y`, cutoff `ζ`, directions `ν`, `μ'`, site `x` and word `w`:
`‖P_w (ζ D_μ' (T⁻¹ Q_meanᴴ g)_ν)(x_w) - (ζ D_μ' (T⁻¹ Q_meanᴴ g)_ν)(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β m_u^{-d} e^{-λ₁ D(y, a_u)} ‖g‖`. Proof: the colour vectors of
`Q_meanᴴ g` are at most `K_Q m_u^{-d} ‖g‖` and vanish off the ball of radius `2 (d + 1) L m_u` of
the row (`norm_euclideanField_conjTranspose_mulVec_le_of_block` at the support and block bounds of
`exists_towerLevelLineSum_rows_of_plaquette`), and within that ball the layer distance to `a_u` is
at most `(2 (d + 1) L + 1) L + 2 d` (`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`,
`layerDist_layerCorner_le`, `layerDist_triangle`): a source of `X_0` decaying from `a_u`; then
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow` at `p = 0` and its
largest rate `λ₁ = λ₀`. -/
theorem exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₁ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₁ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
                  (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
                  Qb).submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((T⁻¹ * ((diagonal (fun r : LevelBond (univ : Finset
              (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
              Qb).submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))ᴴ) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
                else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                  (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨Cf, lam₁, εs, ϱs, νs, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  refine ⟨Cf, lam₁, εs, ϱs, νs, h1, h2, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb
    hQb ↦ ?_⟩
  intro T u g hg β hβ0 hβ1
  exact H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb u g hg β β hβ0 le_rfl hβ1

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le` (its readings of
the print; ONE TERM of the columns of the constrained minimiser of the pulled form), with one
constant for all exponents up to `β₀` as the print.

**The transported Hölder norm of the cut covariant differences of the density kernel `H_m g` at the
print's objects, with one constant `B₀(β₀)` for all `0 ≤ β ≤ β₀ < 1`** (the form of
`exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le` with the one constant of
T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, in the weights of the third entry of (3.133),
p. 422): for `L ≥ 3`, `a > 0` and an observation radius `R` there are constants `C(β) ≥ 0`
(`0 ≤ β < 1`), a rate `λ₂ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the
geometry, the separation, the background, `β₀` and `β`, such that under the hypotheses of that
theorem its bound holds for every `0 ≤ β ≤ β₀ < 1` with `C(β₀)`. Proof: the proof of that theorem
with `exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le` at `(β₀, β)` for
each coarse bond. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₂ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = c) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                    κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨Cf₃, lam₁, εs₃, ϱs₃, νs₃, hlam₁, hεs₃, hCf₃, H3⟩ :=
    exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le b τ htr hb
      (ι := ι) (κ := κ) hL ha R
  obtain ⟨C₉, δ₉, hC₉, hδ₉, Bs₉, εs₉, ϱs₉, νs₉, hBs₉, hεs₉, H9⟩ :=
    exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hr₀ : 0 < min lam₁ δ₉ := lt_min hlam₁ hδ₉
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hXd : 0 ≤ 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlg) hr₀.le
  have hX1 : 0 ≤ 8 * Real.log L / min lam₁ δ₉ :=
    div_nonneg (mul_nonneg (by norm_num) hlg) hr₀.le
  have hB₉ : 0 ≤ C₉ * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| :=
    mul_nonneg hC₉ (Real.rpow_nonneg (Nat.cast_nonneg L) _)
  have hK₉ : 0 ≤ 2 * (Fintype.card ι : ℝ) *
      layerSumConst (Fintype.card ι) L (min lam₁ δ₉ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _)
  refine ⟨fun β ↦ Cf₃ β * (C₉ * (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min lam₁ δ₉ / 2)),
    min lam₁ δ₉ / 4, min εs₃ εs₉,
    max (max ϱs₃ ϱs₉) (2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ +
      8 * Real.log L / min lam₁ δ₉), max νs₃ νs₉, div_pos hr₀ (by norm_num),
    lt_min hεs₃ hεs₉, fun β hβ0 hβ1 ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hCf₃ β hβ0 hβ1) hB₉) (sq_nonneg _)) hK₉,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb ↦ ?_⟩
  intro T c g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₉ : ϱs₉ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱr : 2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ +
      8 * Real.log L / min lam₁ δ₉ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hN₃ : νs₃ ≤ N := (le_max_left _ _).trans hN
  have hN₉ : νs₉ ≤ N := (le_max_right _ _).trans hN
  have hϱ1 : 1 < ϱ := by linarith only [hϱr, hXd, hX1]
  have hpos1 : (0 : ℝ) < ϱ - 1 := by linarith only [hϱ1]
  have h8a : 8 * Real.log L / min lam₁ δ₉ ≤ ϱ - 1 := by linarith only [hϱr, hXd]
  have h8d : 8 * (Fintype.card ι : ℝ) * Real.log L / min lam₁ δ₉ ≤ ϱ - 1 := by
    linarith only [hϱr, hX1]
  have hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min lam₁ δ₉ := by
    rw [← mul_div_assoc, div_le_iff₀ hpos1]
    exact (div_le_iff₀' hr₀).1 h8a
  have hcond : 2 * Fintype.card ι * Real.log L ≤ min lam₁ δ₉ / 2 / 2 * (ϱ - 1) := by
    have h := (div_le_iff₀' hr₀).1 h8d
    calc 2 * (Fintype.card ι : ℝ) * Real.log L = 8 * Fintype.card ι * Real.log L / 4 := by ring
      _ ≤ min lam₁ δ₉ * (ϱ - 1) / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = min lam₁ δ₉ / 2 / 2 * (ϱ - 1) := by ring
  have HT3 := H3 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 (hε.trans (min_le_left _ _)) hW Qb hQb
  have H9' := H9 N K k Ω hgeom hkK hN₉ ϱ hϱ₉ hsep W ε hε0 (hε.trans (min_le_right _ _)) hW Qb
    hQb (fun _ _ ↦ 0) 0 le_rfl hBs₉.le (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) 0
    (by
      ext p q
      simp only [Matrix.zero_apply, Matrix.of_apply, zero_mul, sum_const_zero])
  rw [sub_zero] at H9'
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  exact norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows hgeom hϱ1 hsep T⁻¹ Qb
    (fun l ↦ 𝒜 (W l)) ζ ν μ' x w (β := β) (hCf₃ β₀ hβ₀0 hβ₀1) hB₉ (add_nonneg hZβ hZ) hlam₁ hδ₉
    hθ hcond y (fun u g' hg' ↦ HT3 u g' hg' β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x
      w) H9' c hg

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le` (all links
of the torus in the place of a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; the plaquette bound in the place of (3.35); the carrier's reading of the averages (3.15);
`L ≥ 3`; the constant `C(β)`, where the print has one `B₀(β₀)` for `β ≤ β₀`). The operator is the
un-pulled `T = G⁻¹(Qb) + Δ'`: this bounds ONE TERM of the columns of the constrained minimiser of
the pulled form, the print's `H` of (3.126), p. 420, whose third entry of (3.133), p. 422, is
`‖ζ ∇H(·, y')‖_β ≤ O(1) (‖ζ‖^ξ_β + |ζ|) (L^jη)^{-1-β} (L^{j'}η)^{-d} e^{-(1/2) δ₁ d(y, y')}`; the
bound here is in the weights of that entry, for the density kernel `H m` (`m_c = L^{j(c)}`, the
carrier's normalisation), as
`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`.

**The transported Hölder norm of the cut covariant differences of the density kernel `H_m g` at the
print's objects** (the Hölder form of
`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le`): for `L ≥ 3`, `a > 0` and
an observation radius `R` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `λ₂ > 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation and the
background, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`, with
`H = constrainedMinimizer T⁻¹ Qb` and `T = G⁻¹(Qb) + Δ'`, for every `g` living on one coarse bond
`c`, every `0 ≤ β < 1`, observation site `y`, cutoff `ζ`, directions `ν`, `μ'`, site `x` and word
`w` from `x`: `‖P_w (ζ D_μ' (H m g)_ν)(x_w) - (ζ D_μ' (H m g)_ν)(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-λ₂ D(y, a_c)} ‖g‖`, `a_c` the anchor of `c`:
the weight `ℓ(y)^{-1-β} m_c^{-d}`. Proof: the one-geometry reduction
`norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows` at `G = T⁻¹`, `Q = Qb`, with the
first factor on one coarse bond by
`exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le` (rate `λ₁`) and the blocks of
`m (Qb T⁻¹ Qbᴴ)⁻¹ m` by `exists_blockNorm_scale_inv_lineCovariance_hessianCurlDefect_sub_le` at
`φ = 0` (rate `δ₉`); `λ₂ = min λ₁ δ₉ / 4`; the separation threshold
`2 + 8 d log L / r + 8 log L / r`, `r = min λ₁ δ₉`, gives `8 θ ≤ r` and the counting condition at
`r / 2`. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₂ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₂ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = c) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                    κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ ((constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
                κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(lam₂ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                  (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
            √(∑ r, ‖g r‖ ^ 2) := by
  obtain ⟨Cf, lam₂, εs, ϱs, νs, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  refine ⟨Cf, lam₂, εs, ϱs, νs, h1, h2, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb
    hQb ↦ ?_⟩
  intro T c g hg β hβ0 hβ1
  exact H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb c g hg β β hβ0 le_rfl hβ1

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.covariantDiff_holder_bound_eq_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantDiff_holder_bound_eq_mul

/-- info:
'LatticeGauge.Multiscale.covariantDiff_holder_const_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantDiff_holder_const_nonneg

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_hessianCurlDefect_le_zpow_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_inv_rowMean_hessianCurlDefect_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le
