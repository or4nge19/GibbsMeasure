/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPolynomialNormalForm
public import GibbsMeasure.Model.AbelianGauge.BoxIsometryTransport

/-!
# The reflected a priori bounds and the transported reduction on the diagonal tori `D_i`

QED3.tex 31a47c5:3769–3772: "Reflected polynomials have the same kind of bound, since the normal
form identity can be reflected on the reflected torus and the coordinate bounds are preserved by
reflection"; :3967–3984: the outer identity "transports by any `g` … Apply eq:diag-shifted-tilt
and eq:diag-polynomial-apriori on `D_i` itself to obtain the transported `O(t)` estimate. No
invariance of `D_i` or of its tilted array under `g` is used."

* `AbelianGauge.eventually_injOn_mk_diagTorus`: `D_i` is eventually injective on every finite set
  of sites.
* `AbelianGauge.boxApriori_isometryReading_diagTorus`: **the reflected bounds on `D_i`**: for every
  lattice isometry `g` and spin matrices `(S, S')`, the a priori bounds `BoxApriori` of the
  transported readings `isometryReading r pᵢ g S S'` of the box integrands, uniformly in
  `0 ≤ t ≤ 1` (`boxApriori_diagTorus` at the image box `g B`, `BoxApriori.isometryReading`).
* `AbelianGauge.IsBoxSlab.exists_twoLayer_forall_isometry_diagTorus`: **[QED3,
  thm:diag-polynomial-reduction] in the box formalism on `D_i`, for every lattice isometry `g`,
  with no remaining hypothesis on the laws** (box integrands, integer exponents).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField ExteriorAlgebra Matrix
open scoped Pointwise

namespace AbelianGauge

/-- **`D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` is eventually injective on every finite set of sites** (`nᵢ = 2k'ᵢ`
eventually, `nᵢ → ∞`; `injOn_mk_diagTorus`). -/
theorem eventually_injOn_mk_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i)
    {T : Set (Fin 3 → ℤ)} (hT : T.Finite) :
    ∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) T := by
  obtain ⟨R, hR⟩ := exists_natAbs_le hT.toFinset
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (2 * (2 * R + 1))), hk'] with i h1 h2
  exact injOn_mk_diagTorus fun x hx y hy l ↦ by
    have hxl := hR x (hT.mem_toFinset.2 hx) l
    have hyl := hR y (hT.mem_toFinset.2 hy) l
    rw [abs_lt]
    constructor <;> omega

open Classical in
/-- **The reflected a priori bounds on `D_i`** (QED3.tex 31a47c5:3769–3772, "Reflected polynomials
have the same kind of bound"; the hypothesis `BoxApriori` of
`IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt`, discharged): with the standing data of
thm:diag-amplification, the chamber data, the half sides `k'ᵢ` (`nᵢ = 2k'ᵢ` eventually), the tilt
`O` of the base cell of an offset class `A` and every sequence of covering presentations
`(τᵢ, bᵢ)` of `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` eventually trivial on every finite set, for every box `B`,
every lattice isometry `g` and all spin matrices `(S, S')`, every box integrand `P` over `B` and
every finite set `B₀` of plaquettes have a bound `K` with `|μ_i^t(φ_β P^g)| ≤ K` for `0 ≤ t ≤ 1`,
all large `i` and every real exponent `β` on the torus image of `B₀`, where `P^g` is the
transported reading `isometryReading r pᵢ g S S' P`. It is the reading of the box integrand
`isometryTransport r g S S' P` over `g B` (`boxIntegrand_isometryTransport`), bounded by
`boxApriori_diagTorus` at the box `g B`. Box integrands (integer exponents, LP1's box formalism),
NOT the source statement at `𝒫` (real exponents; Divergences C10-DIAG-CONSUMERS). -/
theorem boxApriori_isometryReading_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) (B : Finset (Fin 3 → ℤ))
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    (g : AffineSignedPerm (Fin 3)) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    BoxApriori (B := B) (r := r) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (X := fun i ↦ (Fin 3 → ℤ) ⧸ frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
      (fun i ↦ QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) τ
      (fun i ↦ arrayTilt diagFrame A (2 * h)
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO)
      (fun i ↦ isometryReading r (QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S') :=
  (boxApriori_diagTorus hn h8 h𝒟 hh heven h4 hq hrq hw hρ M hk' hA0 hA1 hA2 cO O hO hsupp
    hOsupp hrOh (g • B) τ bD hτ hbD hb1).isometryReading _ w ρ M
      (eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image _)) S S'

open Classical in
/-- **[QED3, thm:diag-polynomial-reduction] in the LP1 box formalism on `D_i`, for every lattice
isometry `g`, with no remaining hypothesis on the laws** (QED3.tex 31a47c5:3986–4024 for the box
integrands, with its "for every fixed lattice isometry `g`" clause and the transport of
:3967–3984): with the standing data, the tilt `O` of an offset class `A` and every sequence of
covering presentations `(τᵢ, bᵢ)` of `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` eventually trivial on every
finite set (witness `exists_diagTorus_presentations`), a box integrand `Y` of a slab of planes
has a two-layer box integrand `Y'` (the class `𝒫₁(c)` on `ℤ³`), chosen once, such that for every
lattice isometry `g` with a linear spin intertwiner `(S, S')` of its linear part (one exists for
every `g`, `exists_spinIntertwiner_fromBlocks`), `|μ_i^t(Y^g) - μ_i^t(Y'^g)| ≤ C' t` for
`0 ≤ t ≤ 1` and all large `i`, `Y^g = isometryReading r pᵢ g S S' Y` on `D_i` itself. The
transported injectivity and backgrounds come from the presentations, the reflected bounds from
`boxApriori_isometryReading_diagTorus`. Reduction for box integrands (integer exponents), NOT the
source statement at `𝒫` (real exponents; Divergences C10-DIAG-CONSUMERS). -/
theorem IsBoxSlab.exists_twoLayer_forall_isometry_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)} [LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    {μ : Fin 3} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff 2 r) (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r)}
    (hY : IsBoxSlab B (Fin 2 ⊕ Fin 2) μ lo ℓ (D + 8 * 2 + 5 + (ℓ - 1) * (4 * 2 + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) μ (lo + d) D Y' ∧
      ∀ (g : AffineSignedPerm (Fin 3)) {S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ},
        S * S' = 1 →
        (∀ v, S * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * S' =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (g.right • v)) →
        ∃ C' : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
              (arrayTilt diagFrame A (2 * h)
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
              (isometryReading r (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S' Y) -
            tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
              (arrayTilt diagFrame A (2 * h)
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
              (isometryReading r (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S' Y')‖ ≤
            C' * t := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hτg : ∀ g : AffineSignedPerm (Fin 3), ∀ᶠ i in Filter.atTop,
      ∀ b : CubicalCell (Fin 3 → ℤ) (Fin 3) 1, b.site ∈ B →
        τ i ⟨QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
            (cellEquiv g 1 b).site, (cellEquiv g 1 b).dirs⟩ ^
          orientation (R := ℤ) (AffineSignedPerm.dirs g) (AffineSignedPerm.signs g)
            (b.dirs : Finset (Fin 3)) = 1 := fun g ↦ by
    set Q : Finset ((Fin 3 → ℤ) × Fin 3) := (B ×ˢ (Finset.univ : Finset (Fin 3))).image
      fun z ↦ linkEquiv.symm (cellEquiv g 1 (linkEquiv z)) with hQ
    filter_upwards [hτ, hb1 (Q.image Prod.fst ∪ Q.image fun z ↦ z.1 + Pi.single z.2 1)] with
      i hτi hbi b hb
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    have hz : linkEquiv.symm (cellEquiv g 1 (linkEquiv (x, ν))) ∈ Q :=
      Finset.mem_image.2 ⟨(x, ν), Finset.mem_product.2 ⟨hb, Finset.mem_univ _⟩, rfl⟩
    obtain ⟨⟨y, κ⟩, hyκ⟩ : ∃ z, linkEquiv.symm (cellEquiv g 1 (linkEquiv (x, ν))) = z := ⟨_, rfl⟩
    have hc : cellEquiv g 1 (linkEquiv (x, ν)) = linkEquiv (y, κ) := by
      rw [← hyκ, Equiv.apply_symm_apply]
    rw [hyκ] at hz
    have e := hτi y κ
    rw [hbi y (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
      hbi (y + Pi.single κ 1) (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun z : (Fin 3 → ℤ) × Fin 3 ↦ z.1 + Pi.single z.2 1) hz)),
      inv_one, one_mul] at e
    rw [hc]
    change τ i (linkEquiv (QuotientAddGroup.mk' _ y, κ)) ^ _ = 1
    rw [e, _root_.one_zpow]
  refine (IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M 1
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne (by norm_num) (nf := diagFrame) (A := A) (W := 2 * h)
    (per := fun i ↦ ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
    cO τ hr D d hd hY).imp fun _ hY' ↦ ⟨hY'.1, fun g S S' hSS' hS ↦ hY'.2 g hSS' hS
      (eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image _)) (hτg g)
      (boxApriori_isometryReading_diagTorus hn h8 h𝒟 hh heven h4 hq hrq hw hρ M hk' hA0 hA1 hA2
        cO O hO hsupp hOsupp hrOh B τ bD hτ hbD hb1 g S S')⟩

end AbelianGauge
