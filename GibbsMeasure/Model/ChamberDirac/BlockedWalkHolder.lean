/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLocalInverse
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallHolder
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Polymer

/-!
# The Hölder bound of the walk expansion

Reductions (NOT the source statements) of FBM1 Proposition 3.3 (`prop:walk-propagator-bounds`),
the Hölder bound `N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`, through the local inverses, and of its weakened
form in FBM1 Proposition 4.1, `N_γ(δ_{α,A} S_y(s, A)) ≤ 304 a' M^{27 α₀}`. The carrier's row norm
is the `ℓ¹`-weighted pair-row norm and its constants (`C`, the rate, `C_V`, `C_C`) are
existential: neither is calibrated to `N_γ` or to the printed `a'`, `C_V` (Divergences
DEF-W111-SCALE (13)). The short pairs below (sup distance at most `ℓ₁`) cover the source's pairs
`0 < d_X < 1` (QED3.tex 31a47c5 l.7131–7137) and in addition `d_X = 1` and the generic diagonals:
a stronger coverage.

* `weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le` (FBM1
  (local-inverse-bounds), the Hölder bound): the localized operator of links within `δ` and
  phases within `δφ` of a pure gauge `g` on `W` is the gauge conjugate of an operator of data as
  close to the zero field, and
  the Hölder quotient transforms covariantly (`Matrix.holderQuotient_mul_diagonal_mul`): a bound
  for the small-field Hölder quotients with gauged phases `U g(fst) ḡ(snd)` within `θ D` of one
  bounds the Hölder quotient of the local inverse.

* `weightedRowNorm_holderQuotient_mul_cutoffMatrix_chart_le` (any dimension): a matrix `B` of the
  auxiliary torus with `N(B) ≤ b` and chart Hölder quotients at most `D_H` along every short
  family has `N(δ_U (h_k π⁻¹ (B Y) π)) ≤ (D_H + (n + 1) π ℓ₁/s · b) N(Y)` on the torus: the pairs
  meeting the cutoff lie over `W_k` and lift to the window at the same sup distance.

* `exists_holderParametrix_blockedChamberDirac` (three dimensions): in the setting of the walk
  expansion, for every family of short pairs (sup distance at most `ℓ₁`, separation
  `d_X = max(d_∞, 1)/ℓ₁`, QED3.tex 31a47c5 l.6781, 7131–7137) and phases whose gauged values
  `U g_k(fst) ḡ_k(snd)` are within `θ d_X^α` of one on each enlarged cube, the first factors of
  the parametrix have `N(∑ |δ_U h F_k⁻¹ h|) ≤ 8 (2 + 2 θ + 3 π) C ℓ₁`: on a first factor the phases
  may be replaced by those of the cube (the rows meeting the cutoff have both points in `W_k`), the
  cutoff varies by at most `3 π ℓ₁/s · d_X^α` along a short pair
  (`Matrix.weightedRowNorm_holderQuotient_mul_diagonal_mul_le`), and a row meets at most `2³`
  cutoffs.

* `exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk` (FBM1
  Proposition 3.3, the Hölder bound): `N(δ_U F⁻¹) ≤ 16 (2 + 2 θ + 3 π) C ℓ₁`. Only the first factor
  of a walk meets the quotient (`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`).

* `exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le` (FBM1
  Proposition 4.1, the Hölder bound of the weakened family): for polymer supports of at most
  `K_c` cubes per corner, `r ≥ 1` with `2⁵ C_C C ℓ₁ r^{K_c} ≤ s` and `|s_□| ≤ r`,
  `N(δ_U S(s)) ≤ 16 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁` (`Matrix.mul_weakenedSum`,
  `Matrix.mul_polymerKernel`, `Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`).

The pair phases enter through the bound on their gauged values; FBM1's covariant path phases
`U_A` satisfy it, which is not formalized here.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, Proposition 3.3 and the local
  inverses (local-inverse-bounds); §4.1, Proposition 4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Row norms under diagonal phases -/

section Phases

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Diagonal phases preserve the weighted row norms** of rectangular matrices. -/
theorem weightedRowNorm_diagonal_mul_mul_diagonal {c : m → ℂ} {d : n → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hd : ∀ j, ‖d j‖ = 1) (ω : m → n → ℝ≥0) (A : Matrix m n ℂ) :
    weightedRowNorm ω (diagonal c * (A * diagonal d)) = weightedRowNorm ω A := by
  simp only [weightedRowNorm]
  congr 1
  funext i
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : ‖c i‖₊ = 1 := by rw [← NNReal.coe_inj, coe_nnnorm, hc, NNReal.coe_one]
  have h2 : ‖d j‖₊ = 1 := by rw [← NNReal.coe_inj, coe_nnnorm, hd, NNReal.coe_one]
  simp only [diagonal_mul, mul_diagonal, nnnorm_mul, h1, h2, one_mul, mul_one]

end Phases

/-! ### The local inverses -/

section Local

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) [DecidableEq X]
  [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (local-inverse-bounds), the Hölder bound**: if the Hölder quotients, with any phases
`U'` within `θ D` of one, of the blocked inverses of all data with links within `δ` and phases
within `δφ` of the zero field are bounded by `D_H`, then so is the Hölder quotient of the local
inverse of data as close to the pure gauge `g` on `W`, for phases `U` whose gauged values
`U g(fst) ḡ(snd)` are within `θ D` of one. -/
theorem weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le {B B₁ : Type*}
    [DecidableEq B] [DecidableEq B₁] (β : X × SignedPerm (Fin (n + 1)) → B)
    (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ) (Γ : Matrix s s ℂ)
    (φ₁ : X × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ) {Q : Type*} [Fintype Q]
    (fst snd : Q → X × SignedPerm (Fin (n + 1))) (D : Q → ℝ)
    (ω' : Q × s → (X × SignedPerm (Fin (n + 1))) × s → ℝ≥0) {DH δ δφ : ℝ} {θ : ℝ≥0}
    (hsmall : ∀ (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
      (ψ₁ ψL : X × SignedPerm (Fin (n + 1)) → Circle), (∀ e, ‖(v e : ℂ) - 1‖ ≤ δ) →
      (∀ x, ‖(ψ₁ x : ℂ) - φ₁ x‖ ≤ δφ) → (∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δφ) →
      ∀ U' : Q → ℂ, (∀ q, ‖U' q - 1‖ ≤ θ * D q) →
      (weightedRowNorm ω' (holderQuotient (s := s) fst snd D U' *
        (blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c)⁻¹) : ℝ) ≤
          DH)
    (hδ : 0 ≤ δ) (hδφ : 0 ≤ δφ) (W : X → Prop) [DecidablePred W]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle)
    (hu : ∀ x μ, W x → ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ)
    (hφ₁ : ∃ c₁ : B₁ → Circle, ∀ v, W v.1 →
      ‖(φ₁' v : ℂ) - (φ₁ v * g v.1 * c₁ (β₁ v) : Circle)‖ ≤ δφ)
    (hφL : ∃ cL : B → Circle, ∀ v, W v.1 → ‖(φL v : ℂ) - (g v.1 * cL (β v) : Circle)‖ ≤ δφ)
    (U : Q → ℂ)
    (hU : ∀ q, ‖U q * (g (fst q).1 : ℂ) * starRingEnd ℂ (g (snd q).1) - 1‖ ≤ θ * D q) :
    (weightedRowNorm ω' (holderQuotient (s := s) fst snd D U *
      (localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c)⁻¹) : ℝ) ≤ DH := by
  classical
  obtain ⟨c₁, hφ₁⟩ := hφ₁
  obtain ⟨cL, hφL⟩ := hφL
  obtain ⟨ψ₁, c₁', hψ₁, he₁⟩ := exists_localPhase_eq_mul_comp β₁ W φ₁' φ₁ g c₁ hδφ hφ₁
  obtain ⟨ψL, cL', hψL, heL⟩ := exists_localPhase_eq_mul_comp β W φL 1 g cL hδφ
    fun v hv ↦ by simpa using hφL v hv
  set v : CubicalCell X (Fin (n + 1)) 1 → Circle := fun b ↦ if W (linkEquiv.symm b).1 then
    u b * (gaugeLinkField p g b)⁻¹ else 1 with hvdef
  have hloc : localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
    rw [localBlockedChamberDirac, localLinkField_eq_mul, he₁, heL,
      ← blockMean_mul_comp β₁ ψ₁ c₁', ← blockMean_mul_comp β ψL cL',
      ← blockedChamberDirac_mul_gaugeLinkField]
  have hv : ∀ e, ‖(v e : ℂ) - 1‖ ≤ δ := fun e ↦ by
    rw [hvdef]
    beta_reduce
    split_ifs with he
    · rw [← Circle.coe_one, norm_coe_mul_inv_sub, one_mul]
      have h := hu (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
      rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
    · simpa using hδ
  replace hψL : ∀ x, ‖(ψL x : ℂ) - 1‖ ≤ δφ := by simpa using hψL
  set F := blockedChamberDirac γ w ρ p M v (1 ⊗ₖ Γ) (blockMean β₁ ψ₁) (blockMean β ψL) c
  -- the gauge conjugation
  have hne : ∀ x : X × SignedPerm (Fin (n + 1)), (((g x.1)⁻¹ : Circle) : ℂ) ≠ 0 := fun x ↦
    Circle.coe_ne_zero _
  rw [hloc, inv_conj_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1),
    diagonal_conjTranspose, Matrix.mul_assoc]
  have hstar : (star fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ)) =
      fun a ↦ (((g a.1.1)⁻¹ : Circle) : ℂ) := funext fun a ↦ by
    rw [Pi.star_apply, Circle.coe_inv_eq_conj]
    rfl
  rw [hstar, holderQuotient_mul_diagonal_mul fst snd D U
    (c := fun x : X × SignedPerm (Fin (n + 1)) ↦ (((g x.1)⁻¹ : Circle) : ℂ)) hne,
    ← Matrix.mul_assoc (holderQuotient (s := s) fst snd D _) _ (diagonal _),
    weightedRowNorm_diagonal_mul_mul_diagonal (fun _ ↦ Circle.norm_coe _)
      (fun _ ↦ Circle.norm_coe _)]
  refine hsmall v ψ₁ ψL hv hψ₁ hψL _ fun q ↦ ?_
  have e : U q * (((g (snd q).1)⁻¹ : Circle) : ℂ) / (((g (fst q).1)⁻¹ : Circle) : ℂ) =
      U q * (g (fst q).1 : ℂ) * starRingEnd ℂ (g (snd q).1) := by
    rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, div_eq_mul_inv, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
    ring
  rw [e]
  exact hU q

end Local

/-! ### The walk expansion -/

/-- **The chart does not increase sup distances** on its chamber (sup form of
`torusDist_chartSite_le`; home: `ChamberDirac/TorusChart`, after `torusDist_chartSite_le`). -/
theorem torusSupDist_chartSite_le {n N K a J s : ℕ} [NeZero N] [NeZero a]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {k : Fin (n + 1) → ZMod K} {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J) (hy' : y' ∈ chartWindow N a J) :
    ZMod.torusSupDist (chartSite p a J s k y) (chartSite p a J s k y') ≤
      ZMod.torusSupDist y y' :=
  ZMod.torusSupDist_le_iff.2 fun ν ↦ by
    refine le_trans ?_ (ZMod.natAbs_valMinAbs_le_torusSupDist y y' ν)
    rw [valMinAbs_sub_eq_chartOffset_sub (s := s) (k := k) hy hy', chartSite_apply hp,
      chartSite_apply hp, add_sub_add_left_eq_sub, ← Int.cast_sub]
    exact ZMod.natAbs_valMinAbs_intCast_le _

section Walk

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

universe uQ

/-- **The Hölder quotient of a cut-off chart matrix** (an ingredient of a reduction of FBM1
Proposition 3.3, the first factors of the walk; NOT the source statement: the carrier's
`ℓ¹`-weighted pair-row norm `N`, not `N_γ`, Divergences DEF-W111-SCALE (13)): let `4 ℓ₁ ≤ s` and
let the window `J`, `s ≤ a J`, carry the deep sites. For short pairs `Q` (sup distance at most
`ℓ₁`, separation `d_X = max(d_∞, 1)/ℓ₁`; the source's pairs and in addition `d_X = 1`) with
phases `U` whose
gauged values `U g(fst) ḡ(snd)` are within `θ d_X^α` of one on the pairs of `W_k`, and a matrix
`B` of the auxiliary torus of norm at most `b` whose Hölder quotients along every short family,
with the gauge pulled back by the chart, are at most `D_H`, the cut-off transported matrix has
`N(δ_U (h_k π⁻¹ (B Y) π)) ≤ (D_H + (n + 1) π ℓ₁/s · b) N(Y)`: the pairs meeting the cutoff have
both points in `W_k` and lift to the window at the same sup distance, and the cutoff varies by at
most `π/s · d ≤ (n + 1) π ℓ₁/s · d_X^α` along a short pair (`d ≤ (n + 1) d_∞`; in three dimensions
FBM1's coefficient `3 π e/M`, QED3.tex:7416;
`Matrix.weightedRowNorm_holderQuotient_mul_diagonal_mul_le`). -/
theorem weightedRowNorm_holderQuotient_mul_cutoffMatrix_chart_le {n N K sc a J ℓ₁ : ℕ} [NeZero N]
    [NeZero K] [NeZero a] [NeZero ℓ₁] (hNK : sc * K = N)
    (hsc : 4 * ℓ₁ ≤ sc) (hE : 2 * (a * (J + 1)) ≤ N) (hJs : sc ≤ a * J)
    (hR : 3 * sc + 4 * ℓ₁ + 4 * (a * (J + 1)) ≤ 4 * N)
    (hwin0 : 3 * sc + 3 ≤ 4 * (a * J)) {ϑ α : ℝ} (hϑ : 0 ≤ ϑ) (hα1 : α ≤ 1)
    (k : Fin (n + 1) → ZMod K) {Q : Type uQ} [Fintype Q]
    (fst snd : Q → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
    (hshort : ∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) (U : Q → ℂ) (θ : ℝ≥0)
    (gk : (Fin (n + 1) → ZMod N) → Circle)
    (hU : ∀ q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) →
      (snd q).1 ∈ cubeSites sc K (cubeNeighbours k) →
      ‖U q * (gk (fst q).1 : ℂ) * starRingEnd ℂ (gk (snd q).1) - 1‖ ≤
        θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
    (B : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ) {b DH : ℝ}
    (hB : (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide a J)) ×
      SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1)) B : ℝ) ≤ b)
    (hH : ∀ (Q' : Type uQ) [Fintype Q']
      (fst' snd' : Q' → (Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)))
      (U' : Q' → ℂ), (∀ q, ZMod.torusSupDist (fst' q).1 (snd' q).1 ≤ ℓ₁) →
      (∀ q, ‖U' q * (gk (chartSite (ZMod.torusCast N) a J sc k (chartFold a J (fst' q).1)) : ℂ) *
        starRingEnd ℂ (gk (chartSite (ZMod.torusCast N) a J sc k (chartFold a J (snd' q).1))) -
          1‖ ≤ θ * (max (ZMod.torusSupDist (fst' q).1 (snd' q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fst' (r : Q' × s).1).1
        (x' : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s).1.1))
        (holderQuotient (s := s) fst' snd'
          (fun q ↦ (max (ZMod.torusSupDist (fst' q).1 (snd' q).1 : ℝ) 1 / ℓ₁) ^ α) U' * B) :
            ℝ) ≤ DH)
    (Y : Matrix (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fst (r : Q × s).1).1
        (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s).1.1))
      (holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
        (cutoffMatrix sc k * ((cornerChart (s := s) (N := N) a J sc k).symm.toMatrix * (B * Y) *
          (cornerChart (s := s) (N := N) a J sc k).toMatrix))) : ℝ) ≤
      (DH + (n + 1) * Real.pi * ℓ₁ / sc * b) * weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) Y := by
  classical
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0N : 0 < sc := by have := NeZero.pos ℓ₁; omega
  have hN : chartWidth a J ≤ N := by have := chartWidth_add_eq a J; omega
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁) (fun (r : Q × s)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ↦ torusDist (fst r.1).1 x'.1.1)
    with hω'def
  set ωA := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide a J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hωAdef
  have hωAm : ∀ i j l, ωA i l ≤ ωA i j * ωA j l :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hπk : ∀ x y i j, cornerChart (s := s) (N := N) a J sc k x = some i →
      cornerChart (s := s) (N := N) a J sc k y = some j → ω i j ≤ ωA x y :=
    fun x y i j hx hy ↦ expWeight_le_of_cornerChart hϑℓ hx hy
  set Dq := fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α
    with hDqdef
  have hDq : ∀ q, 0 < Dq q := fun q ↦
    Real.rpow_pos_of_pos (div_pos (lt_max_of_lt_right one_pos) hℓ₁0) α
  -- the cutoff near a short pair
  have hW : ∀ (x y : Fin (n + 1) → ZMod N), cosCubePartition sc k x ≠ 0 →
      ZMod.torusSupDist x y ≤ ℓ₁ → y ∈ cubeSites sc K (cubeNeighbours k) := fun x y hx hxy ↦
    mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0N hx (R := ℓ₁) (by omega)
      (by exact_mod_cast hxy)
  have hWself : ∀ (x : Fin (n + 1) → ZMod N), cosCubePartition sc k x ≠ 0 →
      x ∈ cubeSites sc K (cubeNeighbours k) := fun x hx ↦ hW x x hx
          (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
  have hrowzeroZ : ∀ (M : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (i j : ((Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1))) × s), cosCubePartition sc k i.1.1 = 0 →
      (cutoffMatrix (s := s) (N := N) sc k * M) i j = 0 :=
    fun M i j hi ↦ by rw [cutoffMatrix, diagonal_mul, hi, Complex.ofReal_zero, zero_mul]
  set θh : ℝ≥0 := ((n + 1) * Real.pi * ℓ₁ / sc).toNNReal with hθhdef
  have hθh : (θh : ℝ) = (n + 1) * Real.pi * ℓ₁ / sc := Real.coe_toNNReal _ (by positivity)
  rw [← hθh]
  set Mk := (cornerChart (s := s) (N := N) a J sc k).symm.toMatrix * (B * Y) *
    (cornerChart (s := s) (N := N) a J sc k).toMatrix with hMkdef
  rcases isEmpty_or_nonempty s with hs | hs
  · have h0 : weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix sc k * Mk)) = 0 :=
      le_antisymm (weightedRowNorm_le_iff.2 fun i ↦ isEmptyElim i.2) zero_le
    have hY0 : weightedRowNorm ωA Y = 0 :=
      le_antisymm (weightedRowNorm_le_iff.2 fun i ↦ isEmptyElim i.2) zero_le
    simp only [h0, hY0, NNReal.coe_zero, mul_zero, le_refl]
  -- the pairs meeting the cutoff lie over the enlarged cube, and lift to the window
  have hmeet : ∀ q : Q, (cosCubePartition sc k (fst q).1 ≠ 0 ∨
      cosCubePartition sc k (snd q).1 ≠ 0) →
      (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) ∧ (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) := fun q hq ↦ by
    rcases hq with h | h
    · exact ⟨hWself _ h, hW _ _ h (hshort q)⟩
    · exact ⟨hW _ _ h (by rw [ZMod.torusSupDist_comm]; exact hshort q), hWself _ h⟩
  have hmargin : ∀ q : Q, (cosCubePartition sc k (fst q).1 ≠ 0 ∨
      cosCubePartition sc k (snd q).1 ≠ 0) →
      (∀ ν, circleDist ((fst q).1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc) ∧
        ∀ ν, circleDist ((snd q).1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc :=
    fun q hq ↦ by
      have key : ∀ {x y : Fin (n + 1) → ZMod N}, cosCubePartition sc k x ≠ 0 →
          ZMod.torusSupDist x y ≤ ℓ₁ → ∀ ν,
            circleDist (y ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc :=
        fun {x y} hx hxy ν ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0N hx (R := ℓ₁) hsc
          (by exact_mod_cast hxy) ν
      rcases hq with h | h
      · exact ⟨key h (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _), key h (hshort q)⟩
      · exact ⟨key h (by rw [ZMod.torusSupDist_comm]; exact hshort q),
          key h (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)⟩
  have hlift : ∀ x : Fin (n + 1) → ZMod N,
      (∀ ν, circleDist (x ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) < sc) →
      ∃ y ∈ chartWindow N a J, chartSite (ZMod.torusCast N) a J sc k y = x :=
    fun x hx ↦ by
      obtain ⟨y, hy, he, -⟩ := exists_chartSite_eq_of_le (a := a) (J := J) (s := sc)
        (k := k) (ZMod.torusCast_single N) hN x fun ν ↦ by have := hx ν; omega
      exact ⟨y, hy, he⟩
  have hdeepl : ∀ {x : Fin (n + 1) → ZMod N} {y : Fin (n + 1) → ZMod (chartSide a J)},
      cosCubePartition sc k x ≠ 0 → y ∈ chartWindow N a J →
      chartSite (ZMod.torusCast N) a J sc k y = x →
      ∀ ν, 4 * |chartOffset a J sc k y ν| < 3 * sc := fun hx hy hyx ↦ by
    obtain ⟨y', hy', hy'x, hdeep⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
      (a := a) (J := J) hNK (by omega) (R := 0) (by omega) hx
    obtain rfl : _ = y' :=
      injOn_chartSite (ZMod.torusCast_single N) hy hy' (hyx.trans hy'x.symm)
    exact hdeep
  let Qk := {q : Q // cosCubePartition sc k (fst q).1 ≠ 0 ∨
    cosCubePartition sc k (snd q).1 ≠ 0}
  choose fy hfyW hfy using fun q : Qk ↦ hlift _ (hmargin q.1 q.2).1
  choose sy hsyW hsy using fun q : Qk ↦ hlift _ (hmargin q.1 q.2).2
  set fst' : Qk → (Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)) :=
    fun q ↦ (fy q, (fst q.1).2) with hfst'
  set snd' : Qk → (Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1)) :=
    fun q ↦ (sy q, (snd q.1).2) with hsnd'
  have hπf : ∀ (q : Qk) (σ : s), cornerChart (s := s) (N := N) a J sc k (fst' q, σ) =
      some (fst q.1, σ) := fun q σ ↦ by
    rw [cornerChart, chartPEquiv_apply_of_mem (i := (fst' q, σ)) (hfyW q)]
    simp only [chartIndex, hfst', hfy, Prod.mk.eta]
  have hπs : ∀ (q : Qk) (σ : s), cornerChart (s := s) (N := N) a J sc k (snd' q, σ) =
      some (snd q.1, σ) := fun q σ ↦ by
    rw [cornerChart, chartPEquiv_apply_of_mem (i := (snd' q, σ)) (hsyW q)]
    simp only [chartIndex, hsnd', hsy, Prod.mk.eta]
  set ωk : Qk × s → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ≥0 :=
    fun r x' ↦ ω' (r.1.1, r.2) x' with hωk
  set ωa : Qk × s → ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s → ℝ≥0 :=
    expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fst' r.1).1 x'.1.1) with hωa
  set Dk : Qk → ℝ := fun q ↦ Dq q.1 with hDk
  set Uk : Qk → ℂ := fun q ↦ U q.1 with hUk
  -- only the pairs meeting the cutoff contribute
  have hrestrict : (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * Mk)) : ℝ) ≤ weightedRowNorm ωk
        (holderQuotient (s := s) (fun q : Qk ↦ fst q.1) (fun q ↦ snd q.1) Dk Uk *
          (cutoffMatrix sc k * Mk)) := by
    refine NNReal.coe_le_coe.2 (weightedRowNorm_le_iff.2 fun r ↦ ?_)
    by_cases hq : cosCubePartition sc k (fst r.1).1 ≠ 0 ∨ cosCubePartition sc k (snd r.1).1 ≠ 0
    · refine le_trans (le_of_eq ?_) (sum_le_weightedRowNorm ((⟨r.1, hq⟩ : Qk), r.2))
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [holderQuotient_mul_apply, holderQuotient_mul_apply]
    · push Not at hq
      have h0 : ∀ b, (holderQuotient (s := s) fst snd Dq U * (cutoffMatrix sc k * Mk) :
          Matrix (Q × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) r b =
            0 := fun b ↦ by
        rw [holderQuotient_mul_apply, hrowzeroZ _ (snd r.1, r.2) b hq.2,
          hrowzeroZ _ (fst r.1, r.2) b hq.1]
        simp
      simp [h0]
  -- the variation of the cutoff
  have hθ' : ∀ q : Qk, ‖((cosCubePartition sc k (snd q.1).1 : ℝ) : ℂ) -
      ((cosCubePartition sc k (fst q.1).1 : ℝ) : ℂ)‖ ≤ θh * Dk q := fun q ↦ by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hθh]
    refine (abs_cosCubePartition_sub_le sc k _ _).trans ?_
    have hd : ∑ μ, (circleDist ((snd q.1).1 μ - (fst q.1).1 μ) : ℝ) =
        torusDist (fst q.1).1 (snd q.1).1 := by
      rw [← torusDist_eq_sum_circleDist, torusDist_comm]
    rw [hd]
    set d := torusDist (fst q.1).1 (snd q.1).1
    set d' : ℝ := (ZMod.torusSupDist (fst q.1).1 (snd q.1).1 : ℝ) with hd'def
    have hd3 : d ≤ (n + 1) * d' := by
      simp only [d, d', torusDist]
      calc ∑ ν, (((fst q.1).1 ν - (snd q.1).1 ν).valMinAbs.natAbs : ℝ)
          ≤ ∑ _ν : Fin (n + 1), d' := Finset.sum_le_sum fun ν _ ↦ by
            rw [hd'def]
            exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν
        _ = (n + 1) * d' := by simp
    have hx0 : 0 < max d' 1 / ℓ₁ := div_pos (lt_max_of_lt_right one_pos) hℓ₁0
    have hx1 : max d' 1 / ℓ₁ ≤ 1 := by
      rw [div_le_one hℓ₁0]
      exact max_le (by rw [hd'def]; exact_mod_cast hshort q.1) hℓ₁1
    have hxα : max d' 1 / ℓ₁ ≤ (max d' 1 / ℓ₁) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hα1
    calc Real.pi / sc * d ≤ Real.pi / sc * ((n + 1) * d') := by gcongr
      _ = (n + 1) * Real.pi * ℓ₁ / sc * (d' / ℓ₁) := by field_simp
      _ ≤ (n + 1) * Real.pi * ℓ₁ / sc * (max d' 1 / ℓ₁) := by
          gcongr
          exact le_max_left _ _
      _ ≤ (n + 1) * Real.pi * ℓ₁ / sc * (max d' 1 / ℓ₁) ^ α := by gcongr
  have hcut := weightedRowNorm_holderQuotient_mul_diagonal_mul_le (w := ω) (w' := ωk)
    (fun q ↦ hDq q.1) Uk
    (c := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      ((cosCubePartition sc k v.1 : ℝ) : ℂ))
    (fun v ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
      exact cosCubePartition_le_one _ _ _) hθ' (fun q b ↦ le_rfl) Mk
  have hMk : (weightedRowNorm ω Mk : ℝ) ≤ b * weightedRowNorm ωA Y := by
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_toMatrix_symm_mul_mul_toMatrix_le _ _
      hπk)).trans ?_
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_mul_le hωAm _ _)).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hB (NNReal.coe_nonneg _)
  -- the Hölder quotient of `B`, along the chart
  have hU' : ∀ q : Qk, ‖Uk q * (gk (chartSite (ZMod.torusCast N) a J sc k
      (chartFold a J (fst' q).1)) : ℂ) * starRingEnd ℂ (gk (chartSite
        (ZMod.torusCast N) a J sc k (chartFold a J (snd' q).1))) - 1‖ ≤
      θ * Dk q := fun q ↦ by
    simp only [hfst', hsnd', hUk, hDk]
    rw [chartFold_of_mem (hfyW q), chartFold_of_mem (hsyW q), hfy, hsy]
    exact hU q.1 (hmeet q.1 q.2).1 (hmeet q.1 q.2).2
  have hDeq : ∀ q : Qk, ZMod.torusSupDist (fst' q).1 (snd' q).1 =
      ZMod.torusSupDist (fst q.1).1 (snd q.1).1 :=
    fun q ↦ by
      simp only [hfst', hsnd']
      have hle := torusSupDist_chartSite_le (k := k) (s := sc) (ZMod.torusCast_single N) (hfyW q)
        (hsyW q)
      rw [hfy, hsy] at hle
      refine le_antisymm ?_ hle
      rcases q.2 with h | h
      · have hq := hshort q.1
        refine (torusSupDist_le_torusSupDist_chartSite (ZMod.torusCast_single N)
          (R := ℓ₁) (by omega) hN (by omega)
          (hdeepl h (hfyW q) (hfy q)) (hsyW q) ?_).trans ?_
        · rw [hfy, hsy]
          exact hq
        · rw [hfy, hsy]
      · have hq := hshort q.1
        rw [ZMod.torusSupDist_comm, ZMod.torusSupDist_comm (fst q.1).1]
        refine (torusSupDist_le_torusSupDist_chartSite (ZMod.torusCast_single N)
          (R := ℓ₁) (by omega) hN (by omega)
          (hdeepl h (hsyW q) (hsy q)) (hfyW q) ?_).trans ?_
        · rw [hsy, hfy, ZMod.torusSupDist_comm]
          exact hq
        · rw [hsy, hfy]
  have hshortA : ∀ q : Qk, ZMod.torusSupDist (fst' q).1 (snd' q).1 ≤ ℓ₁ := fun q ↦ by
    rw [hDeq]
    exact hshort q.1
  have hDka : Dk = fun q ↦ (max (ZMod.torusSupDist (fst' q).1 (snd' q).1 : ℝ) 1 / ℓ₁) ^ α := by
    funext q
    rw [hDeq]
  have hδA : (weightedRowNorm ωa (holderQuotient (s := s) fst' snd' Dk Uk * B) : ℝ) ≤ DH := by
    rw [hDka]
    exact hH Qk fst' snd' Uk hshortA fun q ↦ (hU' q).trans_eq (by rw [hDka])
  have hωkA : ∀ r y b, cornerChart (s := s) (N := N) a J sc k y = some b →
      ωk r b ≤ ωa r y := fun r y b hyb ↦ by
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hyb
    simp only [hωk, hωa, hω'def]
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ hϑℓ
    have h := torusDist_chartSite_le (k := k) (s := sc) (ZMod.torusCast_single N) (hfyW r.1)
      hyW
    rw [hfy] at h
    exact h
  have hωaA : ∀ q b c, ωa q c ≤ ωa q b * ωA b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hmain : (weightedRowNorm ωk (holderQuotient (s := s) (fun q : Qk ↦ fst q.1)
      (fun q ↦ snd q.1) Dk Uk * Mk) : ℝ) ≤ DH * weightedRowNorm ωA Y := by
    have e : holderQuotient (s := s) (fun q : Qk ↦ fst q.1) (fun q ↦ snd q.1) Dk Uk * Mk =
        holderQuotient (s := s) fst' snd' Dk Uk *
          B * Y * (cornerChart (s := s) (N := N) a J sc k).toMatrix := by
      rw [hMkdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, holderQuotient_mul_toMatrix_symm _ _ _
        fst' snd' Dk Uk hπf hπs]
      simp only [Matrix.mul_assoc]
    rw [e]
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_mul_toMatrix_le _ _ hωkA)).trans ?_
    refine (NNReal.coe_le_coe.2 (weightedRowNorm_mul_le hωaA _ _)).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hδA (NNReal.coe_nonneg _)
  calc (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix sc k * Mk)) : ℝ)
      ≤ weightedRowNorm ωk (holderQuotient (s := s) (fun q : Qk ↦ fst q.1) (fun q ↦ snd q.1)
          Dk Uk * (cutoffMatrix sc k * Mk)) := hrestrict
    _ ≤ weightedRowNorm ωk (holderQuotient (s := s) (fun q : Qk ↦ fst q.1) (fun q ↦ snd q.1)
          Dk Uk * Mk) + θh * weightedRowNorm ω Mk := by exact_mod_cast hcut
    _ ≤ DH * weightedRowNorm ωA Y + θh * (b * weightedRowNorm ωA Y) :=
        add_le_add hmain (mul_le_mul_of_nonneg_left hMk (NNReal.coe_nonneg _))
    _ = (DH + θh * b) * weightedRowNorm ωA Y := by ring

/-- **The Hölder parametrix of the blocked inverse** (reduction of FBM1 Proposition 3.3, the local
part of the Hölder bound, three dimensions; NOT the source statement: the carrier's `ℓ¹`-weighted
pair-row norm and existential `C`, `C_V`, `C_C`, uncalibrated to `N_γ` and the printed `a'`,
Divergences DEF-W111-SCALE (13)): in the setting of the walk expansion, the parametrix
`F ∑ h F_k⁻¹ h = 1 - ∑ ⁅h, F⁆ F_k⁻¹ h` of `exists_parametrix_blockedChamberDirac` has, in the
common weight, `N(∑ |h F_k⁻¹ h|) ≤ 2³ · 2 C ℓ₁` and `N(∑ |⁅h, F⁆ F_k⁻¹ h|) ≤ 2³ C_C/s · 2 C ℓ₁`,
and for every family `Q` of short pairs (sup distance at most `ℓ₁`, separation
`d_X = max(d_∞, 1)/ℓ₁`; the source's pairs `0 < d_X < 1` and in addition `d_X = 1` and the
generic diagonals) and phases `U` whose gauged values `U g_k(fst) ḡ_k(snd)` are within
`θ d_X^α` of one on the pairs of each enlarged cube `W_k`, the Hölder quotients of the first
factors have `N(∑ |δ_U h F_k⁻¹ h|) ≤ 8 (2 + 2 θ + 3 π) C ℓ₁`: on a first factor the phases may
be replaced by those of the cube (the rows meeting the cutoff have both points in `W_k`), the
cutoff varies by at most `3 π ℓ₁/s · d_X^α` along a short pair
(`Matrix.weightedRowNorm_holderQuotient_mul_diagonal_mul_le`), and a row meets at most `2³`
cutoffs. The factor `e^{3ϑ}` of the local Hölder bound
(`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small`) is absorbed in
`C`. The rate may be taken below any prescribed `ϑ₁ > 0` (`ϑ ≤ ϑ₁`): the weighted row norms
decrease with the rate (`weightedRowNorm_expWeight_le_of_le`), at the same `C, C_V, C_C`. This is
the reduction "reduce `γ`, if necessary, so that `γ L ≤ 1/6`" of QED3.tex:7776–7777 at 31a47c5. -/
theorem exists_holderParametrix_blockedChamberDirac
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ϑ₁ : ℝ) (hϑ₁ : 0 < ϑ₁) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑ₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let wt := expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U
      F * ∑ k, cutoffMatrix sc k * G k * cutoffMatrix sc k =
          1 - ∑ k, ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k ∧
        (weightedRowNorm wt (∑ k, (cutoffMatrix sc k * G k * cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤
          2 ^ (2 + 1) * (2 * (C * ℓ₁)) ∧
        (weightedRowNorm wt (∑ k, (⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k *
          cutoffMatrix sc k).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) ∧
        (weightedRowNorm wt' (∑ k : Fin 3 → ZMod K, (HQ * (cutoffMatrix sc k * G k *
          cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤ 8 * ((2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)) ∧
        (∀ k, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) ∧
          (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) (Ring.inverse
              (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2)
                sc k u Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁) ∧
          (weightedRowNorm wt (G k) : ℝ) ≤ 2 * (C * ℓ₁)) ∧
        (∀ k : Fin 3 → ZMod K,
          (weightedRowNorm wt ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ : ℝ) ≤ CC / sc) ∧
        ∀ (k : Fin 3 → ZMod K)
          (Y : Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s)
            (((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
              SignedPerm (Fin 3)) × s) ℂ),
          (weightedRowNorm wt' (HQ * (cutoffMatrix sc k *
            ((cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k).symm.toMatrix *
              (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
                (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) * Y) *
              (cornerChart (s := s) (N := N) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) sc k).toMatrix))) :
              ℝ) ≤
            (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * weightedRowNorm (expWeight (ϑ / ℓ₁)
              (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
                SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) Y := by
  obtain ⟨ϑP, hϑP, CP, hCP, CVP, hCVP, CC, hCC, hcore⟩ :=
    exists_parametrix_blockedChamberDirac γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨ϑH, hϑH, -, CH, hCH, CVH, hCVH, hH⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) hα0 hα1
  have hEH : 1 ≤ Real.exp (3 * ϑH) := Real.one_le_exp (by positivity)
  have hϑ0 : 0 < min (min ϑP ϑH) ϑ₁ := lt_min (lt_min hϑP hϑH) hϑ₁
  refine ⟨min (min ϑP ϑH) ϑ₁, hϑ0, min_le_right _ _, max CP (Real.exp (3 * ϑH) * CH),
    le_max_of_le_left hCP,
    max CVP CVH, le_max_of_le_left hCVP, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁
      hL₁ Γ hΓ
      hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL
        hsmall Q
      _ fst snd hshort U θ hU ↦ ?_⟩
  intro F₀ G₀ wt₀ wt₀' HQ₀
  set ϑ := min (min ϑP ϑH) ϑ₁ with hϑdef
  set C := max CP (Real.exp (3 * ϑH) * CH) with hCdef
  have hϑP' : ϑ ≤ ϑP := (min_le_left _ _).trans (min_le_left _ _)
  have hϑH' : ϑ ≤ ϑH := (min_le_left _ _).trans (min_le_right _ _)
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hCPC : CP ≤ C := le_max_left _ _
  have hCHC : CH ≤ C := (le_mul_of_one_le_left hCH hEH).trans (le_max_right _ _)
  have hCHC' : Real.exp (3 * ϑH) * CH ≤ C := le_max_right _ _
  have hsmallP : CVP * δ * (CP * ℓ₁) ≤ 1 / 2 := le_trans (by gcongr; exact le_max_left _ _) hsmall
  have hsmallH : CVH * δ * (CH * ℓ₁) ≤ 1 / 2 := le_trans (by gcongr; exact le_max_right _ _)
    hsmall
  obtain ⟨hloc, hcomm, hAS, hP, hT⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk
    hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmallP
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hsc4 : 4 * (ℓ₁ : ℝ) ≤ sc := by
    have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L)
    exact_mod_cast (by omega : 4 * ℓ₁ ≤ sc)
  have hscℓ : 2 * (ℓ₁ : ℝ) ≤ sc := by linarith
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  -- the weights
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ0.le hℓ₁0.le
  have hmonoP : ∀ {R : Type} [SeminormedAddCommGroup R]
      (A : Matrix (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) R), weightedRowNorm ω A ≤
        weightedRowNorm (expWeight (ϑP / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1)) A :=
    fun A ↦ weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right hϑP' hℓ₁0.le) (fun _ _ ↦ hdist0 _ _) A
  -- the notation of the walk expansion
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set G := fun k : Fin 3 → ZMod K ↦ blockedLocalInverse γ w ρ
    L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
    with hGdef
  set Dq := fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α
    with hDqdef
  -- the walk bounds in the common weight
  have hrowzero : ∀ (k : Fin 3 → ZMod K) (a b : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      cosCubePartition sc k a.1.1 = 0 → (cutoffMatrix (s := s) (N := N) sc k * G k *
        cutoffMatrix (s := s) (N := N) sc k) a b = 0 :=
    fun k a b ha ↦ by
      rw [Matrix.mul_assoc, cutoffMatrix, diagonal_mul, ha, Complex.ofReal_zero, zero_mul]
  -- the first factors
  set θh : ℝ≥0 := ((((2 : ℕ) : ℝ) + 1) * Real.pi * ℓ₁ / sc).toNNReal with hθhdef
  have hθh : (θh : ℝ) = (((2 : ℕ) : ℝ) + 1) * Real.pi * ℓ₁ / sc :=
    Real.coe_toNNReal _ (by positivity)
  set DH : ℝ := (2 + 2 * θ * Real.exp (3 * ϑH)) * (CH * ℓ₁) with hDHdef
  -- the auxiliary tori
  have hpe : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have has : L * ℓ₁ ≤ sc := by omega
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  obtain ⟨hJ₁, hJ₂⟩ := chartBounds_three_mul_div_two hdvd hodd
  have hEq := two_mul_mul_three_mul_div_two_add_one hdvd hodd
  have hwin0 := window_three_mul_div_two hdvd hodd (R := 0) (by omega)
  -- FBM1's window, as a variable (no unfolding below)
  generalize hJw : 3 * (sc / (L * ℓ₁)) / 2 = J at hloc hJ₁ hJ₂ hEq hwin0 ⊢
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N := hEq.trans_le hN3
  have hJs : sc ≤ L * ℓ₁ * J := by
    have e := hEq
    rw [show L * ℓ₁ * (J + 1) = L * ℓ₁ * J + L * ℓ₁ by ring] at e
    generalize L * ℓ₁ * J = X at e ⊢
    omega
  have hGJ : ∀ k, G k = chartInverse (cornerChart (L * ℓ₁) J sc k)
      (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) :=
    fun k ↦ by subst hJw; rfl
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hTa := isTorusBlocks_val_div (ι := Fin 3) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J dvd_rfl)
  have hT₁a := isTorusBlocks_val_div (ι := Fin 3) (M := chartSide (L * ℓ₁) J)
    (dvd_chartSide J (dvd_mul_left ℓ₁ L))
  have hdiv : ∀ a : ℕ, a / (L * ℓ₁) = a / ℓ₁ / L := fun a ↦ by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  have hL₁a : blockMean (s := s) (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
      SignedPerm (Fin 3) ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 *
        blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) 1 =
      blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1 := by
    have e : (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3) ↦
        fun ν ↦ (v.1 ν).val / (L * ℓ₁)) = (fun j : Fin 3 → ℕ ↦ fun ν ↦ j ν / L) ∘
          (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) := by
      funext v ν
      exact hdiv _
    rw [e]
    exact blockMean_one_comp_mul_blockMean_one _ _
  set ωA := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωAdef
  have hBinv : ∀ k : Fin 3 → ZMod K, (weightedRowNorm ωA (Ring.inverse
      (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c)) : ℝ) ≤
        2 * (CP * ℓ₁) := fun k ↦
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right hϑP' hℓ₁0.le)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)).trans (hloc k).2.1
  have hfirstY : ∀ (k : Fin 3 → ZMod K)
      (Y : Matrix (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin 3)) × s) ℂ),
      (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix sc k * ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix *
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁'
            φL c) * Y) * (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix))) : ℝ) ≤
        (DH + θh * (2 * (CP * ℓ₁))) * weightedRowNorm ωA Y := by
    intro k Y
    rw [hθh]
    refine weightedRowNorm_holderQuotient_mul_cutoffMatrix_chart_le hNK
      (by have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L); omega) hE hJs
      (by have := Nat.le_mul_of_pos_left ℓ₁ (NeZero.pos L); omega) (by omega)
      hϑ0.le hα1.le k fst snd hshort U θ (g k) (hU k) _ (hBinv k)
      (fun Q' _ fst' snd' U' hshort' hU' ↦ ?_) Y
    -- the Hölder quotient of the local inverse, along the chart
    rcases isEmpty_or_nonempty s with hs | hs
    · refine le_trans (le_of_eq ?_) (show (0 : ℝ) ≤ DH by rw [hDHdef]; positivity)
      exact NNReal.coe_eq_zero.2
        (le_antisymm (weightedRowNorm_le_iff.2 fun i ↦ isEmptyElim i.2) zero_le)
    obtain ⟨hu', ⟨c₁, hφ₁'⟩, ⟨cL, hφL'⟩⟩ := chartData_near_gauge hβt hβ₁t hδ hNK hdvd hJ₁ hJ₂ hE u
      φ₁' φ₁ φL hL₁ (g k) (fun x μ hx ↦ by rw [← hpe]; exact hu k x μ hx) (hφ₁ k) (hφL k)
    rw [← nonsing_inv_eq_ringInverse, chartBlockedChamberDirac_eq_localBlockedChamberDirac γ w ρ
      _ u Γ φ₁' φL c (fun y ↦ g k (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k
        (chartFold (L * ℓ₁) J y)))]
    refine weightedRowNorm_holderQuotient_mul_inv_localBlockedChamberDirac_le
      (ZMod.torusCast _) γ w ρ (fun v ↦ fun ν ↦ (v.1 ν).val / (L * ℓ₁))
      (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ₁) (m + ρ / 2 * ∑ i, w i) Γ 1 c fst' snd' _ _
      (θ := θ) (fun v ψ₁ ψL hv hψ₁ hψL U'' hU'' ↦ ?_) hδ ((norm_nonneg _).trans (hφL' (0, 1)))
      (fun _ ↦ True)
      (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u)
      (fun v ↦ φ₁' (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
        v.2))
      (fun v ↦ φL (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k (chartFold (L * ℓ₁) J v.1),
        v.2))
      _ (fun x μ _ ↦ hu' _) ⟨c₁, fun v _ ↦ hφ₁' v⟩ ⟨cL, fun v _ ↦ hφL' v⟩ U' hU'
    obtain ⟨-, hN⟩ := hH (chartSide (L * ℓ₁) J) (ZMod.torusCast _) (ZMod.torusCast_single _)
      ℓ₁ (fun y ν ↦ (y ν).val / (L * ℓ₁))
      (fun x ↦ hTa.exists_photonCube hLℓ0 (ZMod.torusCast_single _) x)
      (fun y ν ↦ (y ν).val / ℓ₁)
      (fun x ↦ hT₁a.exists_photonCube (NeZero.pos ℓ₁) (ZMod.torusCast_single _) x)
      (fun _ _ h' ↦ hTa.nest hT₁a h') 1 hL₁a Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 v ψ₁ ψL
      δ hδ hv hψ₁ hψL hsmallH Q' fst' snd' hshort' U'' θ hU''
    exact (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right hϑH' hℓ₁0.le)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)).trans hN
  have hε0 : 0 ≤ DH + θh * (2 * (CP * ℓ₁)) := by rw [hDHdef]; positivity
  have hfirst : ∀ k, (weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) : ℝ) ≤ DH + θh * (2 * (CP * ℓ₁)) :=
    fun k ↦ by
      set π₀ := cornerChart (s := s) (N := N) (L * ℓ₁) J sc k with hπ₀
      have e : cutoffMatrix sc k * G k * cutoffMatrix sc k = cutoffMatrix sc k *
          (π₀.symm.toMatrix * (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁
            (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) *
              (π₀.toMatrix * cutoffMatrix sc k * π₀.symm.toMatrix)) * π₀.toMatrix) := by
        simp only [hGJ, chartInverse, cutoffMatrix, Matrix.mul_assoc,
          PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm_mul_toMatrix, hπ₀]
      rw [e]
      have h1 : (weightedRowNorm ωA (π₀.toMatrix * cutoffMatrix (s := s) (N := N) sc k *
          π₀.symm.toMatrix) : ℝ) ≤ 1 := by
        have hωAd : ∀ i, ωA i i ≤ 1 := fun i ↦ by
          rw [← NNReal.coe_le_coe, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero,
            NNReal.coe_one]
        rw [cutoffMatrix, PEquiv.toMatrix_mul_diagonal_mul_toMatrix_symm]
        refine NNReal.coe_le_one.2 (weightedRowNorm_diagonal_le_one (fun x ↦ ?_) hωAd)
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        rcases hx : π₀ x with - | a
        · simp [PEquiv.toMatrix_apply, hx]
        · rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [PEquiv.toMatrix_apply, hx, Ne.symm hb])
            (by simp)]
          simp only [PEquiv.toMatrix_apply, hx, Option.mem_def, ↓reduceIte, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (cosCubePartition_nonneg _ _ _)]
          exact cosCubePartition_le_one _ _ _
      exact (hfirstY k _).trans ((mul_le_mul_of_nonneg_left h1 hε0).trans_eq (mul_one _))
  -- at most `2³` first factors meet a row
  have hcard : ∀ i : Q × s, ∃ S : Finset (Fin 3 → ZMod K), S.card ≤ 2 ^ (2 + 1) ∧ ∀ k ∉ S,
      ∀ j, (holderQuotient (s := s) fst snd Dq U *
        (cutoffMatrix (s := s) (N := N) sc k * G k * cutoffMatrix (s := s) (N := N) sc k)) i j =
          0 := fun i ↦ by
    obtain ⟨S, hS, hzero⟩ := exists_card_le_cosCubePartition_eq_zero hNK (by exact_mod_cast hsc0)
      hK (fst i.1).1 hsc4
    refine ⟨S, by simpa using hS, fun k hk j ↦ ?_⟩
    have h1 := hzero k hk (fst i.1).1 fun μ ↦ by simp [circleDist, ZMod.valMinAbs_zero]
    have h2 := hzero k hk (snd i.1).1 fun μ ↦ by
      exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist (fst i.1).1 (snd i.1).1 μ).trans
        (hshort i.1)
    rw [holderQuotient_mul_apply, hrowzero k (snd i.1, i.2) j h2,
      hrowzero k (fst i.1, i.2) j h1]
    simp
  have hεk : ∀ k, weightedRowNorm ω' (holderQuotient (s := s) fst snd Dq U *
      (cutoffMatrix sc k * G k * cutoffMatrix sc k)) ≤ (DH + θh * (2 * (CP * ℓ₁))).toNNReal :=
    fun k ↦ (Real.le_toNNReal_iff_coe_le hε0).2 (hfirst k)
  have hD := weightedRowNorm_sum_map_norm_le_of_card_le hcard hεk
  have hθh1 : (θh : ℝ) * (2 * (CP * ℓ₁)) ≤ 3 * Real.pi * (C * ℓ₁) := by
    rw [hθh, Nat.cast_ofNat]
    calc (2 + 1) * Real.pi * ℓ₁ / sc * (2 * (CP * ℓ₁)) =
          3 * Real.pi * (2 * ℓ₁ / sc) * (CP * ℓ₁) := by ring
      _ ≤ 3 * Real.pi * 1 * (C * ℓ₁) := by
          have h21 : 2 * (ℓ₁ : ℝ) / sc ≤ 1 := by rw [div_le_one hsc0]; exact hscℓ
          exact mul_le_mul (mul_le_mul_of_nonneg_left h21 (by positivity))
            (mul_le_mul_of_nonneg_right hCPC hℓ₁0.le) (by positivity) (by positivity)
      _ = 3 * Real.pi * (C * ℓ₁) := by ring
  have hDH : DH ≤ (2 + 2 * θ) * (C * ℓ₁) := by
    rw [hDHdef]
    have h0 : 2 * CH ≤ 2 * (Real.exp (3 * ϑH) * CH) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hCH hEH) zero_le_two
    have h1 : (2 + 2 * θ * Real.exp (3 * ϑH)) * CH ≤ (2 + 2 * θ) * (Real.exp (3 * ϑH) * CH) := by
      calc (2 + 2 * θ * Real.exp (3 * ϑH)) * CH =
            2 * CH + 2 * θ * (Real.exp (3 * ϑH) * CH) := by ring
        _ ≤ 2 * (Real.exp (3 * ϑH) * CH) + 2 * θ * (Real.exp (3 * ϑH) * CH) :=
            add_le_add h0 le_rfl
        _ = (2 + 2 * θ) * (Real.exp (3 * ϑH) * CH) := by ring
    calc (2 + 2 * θ * Real.exp (3 * ϑH)) * (CH * ℓ₁) =
          ((2 + 2 * θ * Real.exp (3 * ϑH)) * CH) * ℓ₁ := by ring
      _ ≤ ((2 + 2 * θ) * (Real.exp (3 * ϑH) * CH)) * ℓ₁ :=
          mul_le_mul_of_nonneg_right h1 hℓ₁0.le
      _ ≤ ((2 + 2 * θ) * C) * ℓ₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCHC' (by positivity)) hℓ₁0.le
      _ = (2 + 2 * θ) * (C * ℓ₁) := by ring
  have hC2 : 2 * (CP * ℓ₁) ≤ 2 * (C * ℓ₁) := by gcongr
  have hC8 : (2 : ℝ) ^ (2 + 1) * (2 * (CP * ℓ₁)) ≤ 2 ^ (2 + 1) * (2 * (C * ℓ₁)) := by gcongr
  have hCT : (2 : ℝ) ^ (2 + 1) * (CC / sc * (2 * (CP * ℓ₁))) ≤
      2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) := by gcongr
  refine ⟨hAS, (NNReal.coe_le_coe.2 (hmonoP _)).trans (hP.trans hC8),
    (NNReal.coe_le_coe.2 (hmonoP _)).trans (hT.trans hCT), ?_,
    fun k ↦ ⟨(hloc k).1, (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (div_le_div_of_nonneg_right hϑP' hℓ₁0.le)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)).trans ((hloc k).2.1.trans hC2),
      (NNReal.coe_le_coe.2 (hmonoP _)).trans ((hloc k).2.2.trans hC2)⟩,
    fun k ↦ (NNReal.coe_le_coe.2 (hmonoP _)).trans (hcomm k), fun k Y ↦ (hfirstY k Y).trans
      (mul_le_mul_of_nonneg_right ((add_le_add hDH hθh1).trans_eq (by ring))
        (NNReal.coe_nonneg _))⟩
  refine (NNReal.coe_le_coe.2 hD).trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hε0]
  push_cast
  calc _ ≤ (8 : ℝ) * ((2 + 2 * θ) * (C * ℓ₁) + 3 * Real.pi * (C * ℓ₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDH hθh1) (by norm_num)
    _ = 8 * ((2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)) := by ring

/-- **Reduction of FBM1 Proposition 3.3, the Hölder bound** (`N_γ(δ_{α,A} S_y(A)) ≤ 304 a'`; NOT the
source statement: the carrier's `ℓ¹`-weighted pair-row norm and existential `C`, uncalibrated to
`N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13); the short pairs cover the source's and
in addition `d_X = 1`): in the setting of the walk expansion
`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac` (three dimensions), for every family `Q` of
short pairs (sup distance at most `ℓ₁`, `d_X = max(d_∞, 1)/ℓ₁`) and phases `U` whose gauged values
`U g_k(fst) ḡ_k(snd)` are within `θ d_X^α` of one on the pairs of each enlarged cube `W_k`, the
Hölder quotient of the blocked inverse has row norm at most `16 (2 + 2 θ + 3 π) C ℓ₁`: only the
first factor `h_k F_k⁻¹ h_k` of a walk meets the quotient
(`Matrix.hasSum_mul_walkProd_and_weightedRowNorm_le`), and the first factors are bounded by the
Hölder parametrix (`exists_holderParametrix_blockedChamberDirac`). -/
theorem exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_walk
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, -, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
      hα0 hα1 1 one_pos
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
      Q _ fst
    snd hshort U θ hU ↦ ?_⟩
  obtain ⟨hAS, hP, hT, hD, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort
      U θ hU
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (a : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst a.1).1 x'.1.1) with hω'def
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hqq : qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hsc0]
    calc (2 : ℝ) ^ (2 + 1) * (CC * (2 * (C * ℓ₁))) = 1 / 2 * (2 ^ (2 + 3) * CC * (C * ℓ₁)) := by
          ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁)) := by positivity
  obtain ⟨-, hN⟩ := hasSum_mul_walkProd_and_weightedRowNorm_le hω0 hωm hAS
    ((Real.le_toNNReal_iff_coe_le (by positivity)).2 hP) ((Real.le_toNNReal_iff_coe_le hqq0).2 hT)
    hqq1 hω'0 hω'm _ ((Real.le_toNNReal_iff_coe_le hD0).2 hD)
  rw [← nonsing_inv_eq_ringInverse] at hN
  refine (NNReal.coe_le_coe.2 hN).trans ?_
  rw [NNReal.coe_div, NNReal.coe_sub hqq1.le, Real.coe_toNNReal _ hqq0, Real.coe_toNNReal _ hD0,
    NNReal.coe_one, div_le_iff₀ (by linarith only [hqq])]
  calc 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁)) =
        16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 - qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqq]) (by positivity)

/-- **Reduction of FBM1 Proposition 4.1, the Hölder bound of the weakened family**
(`N_γ(δ_{α,A} S_y(s, A)) ≤ 304 a' M^{27 α₀}`, three dimensions; NOT the source statement: the
carrier's `ℓ¹`-weighted pair-row norm and existential `C`, `C_C`, uncalibrated to `N_γ` and the
printed `a'`, Divergences DEF-W111-SCALE (13); the printed display at `a' = 2C` is
`weightedFamilyRows_le_printedFamilyBounds`, PhotonDomainPreservation): in the setting of the walk
expansion with polymer supports `X_ω = X'_{ω₀} ∪ walkSupport X' ω` of at most `K_c` cubes per
corner, for `r ≥ 1` with `2⁵ C_C C ℓ₁ r^{K_c} ≤ s`, every family `Q` of short pairs and phases `U`
as in `exists_holderParametrix_blockedChamberDirac`, and parameters `|s_□| ≤ r`, the Hölder quotient
of the weakened family `S(s) = ∑_Z s^Z S(Z)` has row norm at most `16 r^{K_c} (2 + 2 θ + 3 π) C ℓ₁`:
`δ_U S(s) = ∑_Z s^Z ∑_{X_ω = Z} δ_U G_ω` (`Matrix.mul_weakenedSum`, `Matrix.mul_polymerKernel`) and
only the first factor of a walk meets the quotient
(`Matrix.weightedRowNorm_weakenedSum_polymerKernel_le`). -/
theorem exists_weightedRowNorm_holderQuotient_mul_weakenedSum_blockedChamberDirac_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (2 + 3) * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k : Fin 3 → ZMod K ↦
          blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let wt' := expWeight (ϑ / ℓ₁)
        (fun a x' ↦ torusDist (fst (a : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
          SignedPerm (Fin 3)) × s).1.1)
      let HQ := holderQuotient (s := s) fst snd
        (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U
      (weightedRowNorm wt' (HQ * weakenedSum (polymerKernel
          (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2)
          1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F⁆ * G k * cutoffMatrix sc k)) t) : ℝ) ≤
        16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, -, C, hC, CV, hCV, CC, hCC, hcore⟩ :=
    exists_holderParametrix_blockedChamberDirac γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s)
      hα0 hα1 1 one_pos
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ
    hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁' φL g
      δ hδ hu hφ₁
    hφL hsmall Q _ fst snd hshort U θ hU t ht ↦ ?_⟩
  intro F G wt' HQ
  obtain ⟨hAS, hP, hT, hD, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Q fst snd hshort
      U θ hU
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hsc0 : (0 : ℝ) < sc := by exact_mod_cast (by omega : 0 < sc)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le hℓ₁0.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'0 : ∀ i j, wt' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ q b c, wt' q c ≤ wt' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
  set qq : ℝ := 2 ^ (2 + 1) * (CC / sc * (2 * (C * ℓ₁))) with hqqdef
  have hqq0 : 0 ≤ qq := by positivity
  have hρq : r ^ Kc * qq ≤ 1 / 2 := by
    rw [hqqdef, div_mul_eq_mul_div, ← mul_div_assoc, mul_div_assoc', div_le_iff₀ hsc0]
    calc r ^ Kc * ((2 : ℝ) ^ (2 + 1) * (CC * (2 * (C * ℓ₁)))) =
          1 / 2 * (2 ^ (2 + 3) * CC * (C * ℓ₁) * r ^ Kc) := by ring
      _ ≤ 1 / 2 * (sc : ℝ) := mul_le_mul_of_nonneg_left hM (by norm_num)
  have hqq : qq ≤ 1 / 2 := le_trans (le_mul_of_one_le_left hqq0 hrK) hρq
  have hqq1 : qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  have hP1 := (show (weightedRowNorm ω (∑ k, ((1 : Matrix _ _ ℂ) * (cutoffMatrix sc k * G k *
      cutoffMatrix sc k)).map (‖·‖)) : ℝ) ≤ 2 ^ (2 + 1) * (2 * (C * ℓ₁)) by
    simpa only [Matrix.one_mul] using hP)
  have hP' := (Real.le_toNNReal_iff_coe_le (by positivity)).2 hP1
  have hT' := (Real.le_toNNReal_iff_coe_le hqq0).2 hT
  have hD0 : 0 ≤ 8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁)) := by positivity
  have hD' := (Real.le_toNNReal_iff_coe_le hD0).2 hD
  have hsupp : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : 1 ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    exact hr
  have hpq : r.toNNReal ^ Kc * qq.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ hqq0, NNReal.coe_one]
    linarith
  rw [mul_weakenedSum]
  have hN := weightedRowNorm_weakenedSum_polymerKernel_le hω'0 hω'm hsupp HQ _ _ hD' hT' hr'
    hpq (s := t) fun a ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith)]
      exact ht a
  refine le_trans (le_of_eq (congrArg (fun A ↦ (weightedRowNorm wt' (weakenedSum A t) : ℝ))
    (funext fun Z ↦ (mul_polymerKernel hω0 hωm _ 1 _ _ hP' hT' hqq1 HQ Z).trans
      (congrArg (fun D ↦ polymerKernel _ D _ _ Z) (Matrix.mul_one HQ)))))
    ((NNReal.coe_le_coe.2 hN).trans ?_)
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hpq.le, NNReal.coe_pow, NNReal.coe_mul,
    NNReal.coe_pow, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hD0,
    Real.coe_toNNReal _ hqq0, NNReal.coe_one, div_le_iff₀ (by linarith only [hρq])]
  calc r ^ Kc * (8 * ((2 + 2 * (θ : ℝ) + 3 * Real.pi) * (C * ℓ₁))) =
        16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 / 2) := by ring
    _ ≤ 16 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁) * (1 - r ^ Kc * qq) :=
        mul_le_mul_of_nonneg_left (by linarith only [hρq]) (by positivity)

end Walk

end AffineSignedPerm
