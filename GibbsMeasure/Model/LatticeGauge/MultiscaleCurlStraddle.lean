/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLayerZero
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurl
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen

/-!
# The curl on the squares that straddle the boundary of a domain, dropped

T. Bałaban, CMP 99 (1985), 389: the operators are on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`
(p. 417), their forms on the fields supported in `Ω₀` those of the principal submatrices
((3.26)–(3.27), p. 395), and the regularity conditions (3.35)–(3.36) "do not impose any
constraints on `U` outside the domain `Ω₀`" (p. 396). The curl of a `1`-form of `S = Ω₀` at a
square with a corner off `S` reads the background on links that the conditions leave free. Its
square is non-negative and is dropped here; the `1`-forms on the links of such a square are
controlled by the term `a ∑_{b ∈ Λ_0} |A(b)|²` of the averaging energy ((3.16), p. 393), since all
four corners of such a square are off `Ω₁` when `Sᶜ` is at graph distance more than `2` from
`Ω₁`. The print's `Ω₀` is the union of the big blocks of `T₁` at distance at most `RM` from `Ω₁`
(p. 396); read as the least distance of their sites, it contains every site at distance at most
`RM` from `Ω₁`.

* `dist_le_two_of_mem_square`: two corners of a square are at graph distance at most `2`;
* `layer_eq_zero_of_mem_square_of_notMem`, `layer_eq_zero_of_link_mem_square_of_notMem`: under
  that separation the corners of a square with a corner off `S`, and the end points of its links,
  have layer `0`;
* `sum_norm_sq_covariantCurl_add_sum_filter_layer_zero_le`: any part of the curl plus the
  level-`0` sum is at most the curl form plus the averaging form on `S`;
* `sum_norm_sq_covariantCurl_interior_add_sum_straddle_le`: the curl on the squares with all four
  corners in `S` plus `a ∑ |v|²` over the bonds of `S` on a square with a corner off `S` is at most
  the curl form plus the averaging form on `S`.

NO PRINTED COUNTERPART: an internal step toward the lower bound of the print's operator on `Ω₀`
with the background asked on the squares of `Ω₀` only. The line sums are a READING of `Q_j(U)` of
(3.15).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Square

variable {n : ℕ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" =>
  SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Two corners of a square are at graph distance at most `2`**: for the corners `x`,
`x + e μ`, `x + e ν` and `x + e μ + e ν` of the square at `x` spanned by `μ` and `ν`, on every
torus (two of its sides, or one). -/
theorem dist_le_two_of_mem_square (x : ι → ZMod n) (μ ν : ι) {c w : ι → ZMod n}
    (hc : c ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single μ 1 + Pi.single ν 1} :
      Finset (ι → ZMod n)))
    (hw : w ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single μ 1 + Pi.single ν 1} :
      Finset (ι → ZMod n))) :
    (𝕋 : SimpleGraph (ι → ZMod n)).dist c w ≤ 2 := by
  have hG := torus_connected (ι := ι) (n := n)
  have d1 : ∀ (y : ι → ZMod n) (α : ι),
      (𝕋 : SimpleGraph (ι → ZMod n)).dist y (y + Pi.single α 1) ≤ 1 :=
    fun y α ↦ dist_add_single_le_one y α
  have d1' : ∀ (y : ι → ZMod n) (α : ι),
      (𝕋 : SimpleGraph (ι → ZMod n)).dist (y + Pi.single α 1) y ≤ 1 := fun y α ↦ by
    rw [SimpleGraph.dist_comm]
    exact d1 y α
  have two : ∀ y z t : ι → ZMod n, (𝕋 : SimpleGraph (ι → ZMod n)).dist y z ≤ 1 →
      (𝕋 : SimpleGraph (ι → ZMod n)).dist z t ≤ 1 →
        (𝕋 : SimpleGraph (ι → ZMod n)).dist y t ≤ 2 := fun y z t h1 h2 ↦
    (hG.dist_triangle (v := z)).trans (by omega)
  have e : x + Pi.single μ 1 + Pi.single ν 1 = x + Pi.single ν 1 + Pi.single μ 1 :=
    add_right_comm _ _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hw
  rcases hc with hc | hc | hc | hc <;> rcases hw with hw | hw | hw | hw <;> rw [hc, hw]
  · simp
  · exact (d1 _ _).trans one_le_two
  · exact (d1 _ _).trans one_le_two
  · exact two _ (x + Pi.single μ 1) _ (d1 _ _) (d1 _ _)
  · exact (d1' _ _).trans one_le_two
  · simp
  · exact two _ x _ (d1' _ _) (d1 _ _)
  · exact (d1 _ _).trans one_le_two
  · exact (d1' _ _).trans one_le_two
  · exact two _ x _ (d1' _ _) (d1 _ _)
  · simp
  · rw [e]
    exact (d1 _ _).trans one_le_two
  · exact two _ (x + Pi.single μ 1) _ (d1' _ _) (d1' _ _)
  · exact (d1' _ _).trans one_le_two
  · rw [e]
    exact (d1' _ _).trans one_le_two
  · simp

/-- **The corners of a square with a corner off a domain have layer `0`** (T. Bałaban, CMP 99
(1985), 389, p. 396: the print's `Ω₀` keeps `Ω₀ᶜ` at distance more than `RM` from `Ω₁`): for
nested domains, if every site off `S` is at graph distance more than `2` from `Ω₁`, a corner `c`
of a square is off `S` and `w` is a corner of the same square, then `w ∉ Ω₁`: its layer is `0`. -/
theorem layer_eq_zero_of_mem_square_of_notMem {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {S : Finset (ι → ZMod n)} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (x : ι → ZMod n) (μ ν : ι) {c w : ι → ZMod n}
    (hc : c ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single μ 1 + Pi.single ν 1} :
      Finset (ι → ZMod n))) (hcS : c ∉ S)
    (hw : w ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single μ 1 + Pi.single ν 1} :
      Finset (ι → ZMod n))) :
    layer k Ω w = 0 := by
  by_contra h
  have hw1 : w ∈ Ω 1 := mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 h)
  have h1 := hsep c hcS w hw1
  have h2 := dist_le_two_of_mem_square x μ ν hc hw
  omega

/-- **The links of a square with a corner off a domain join sites of layer `0`** (T. Bałaban,
CMP 99 (1985), 389, p. 393: `Λ_0 = Ω₀ \ Ω₁`; p. 396: `Ω₀`): for nested domains, if every site off
`S` is at graph distance more than `2` from `Ω₁` and the square at `x` spanned by `μ` and `ν` has
a corner off `S`, then each of its four links `(x, μ)`, `(x, ν)`, `(x + e μ, ν)`, `(x + e ν, μ)`
has both end points of layer `0`. -/
theorem layer_eq_zero_of_link_mem_square_of_notMem {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {S : Finset (ι → ZMod n)} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {x : ι → ZMod n} {μ ν : ι}
    (hx : ¬ (x ∈ S ∧ x + Pi.single μ 1 ∈ S ∧ x + Pi.single ν 1 ∈ S ∧
      x + Pi.single μ 1 + Pi.single ν 1 ∈ S))
    {l : (ι → ZMod n) × ι}
    (hl : l = (x, μ) ∨ l = (x, ν) ∨ l = (x + Pi.single μ 1, ν) ∨ l = (x + Pi.single ν 1, μ)) :
    layer k Ω l.1 = 0 ∧ layer k Ω (l.1 + Pi.single l.2 1) = 0 := by
  have m1 : x ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1, x + Pi.single μ 1 + Pi.single ν 1} :
      Finset (ι → ZMod n)) := Finset.mem_insert_self _ _
  have m2 : x + Pi.single μ 1 ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m3 : x + Pi.single ν 1 ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m4 : x + Pi.single μ 1 + Pi.single ν 1 ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  have m4' : x + Pi.single ν 1 + Pi.single μ 1 ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)) := by
    rw [add_right_comm x (Pi.single ν 1) (Pi.single μ 1)]
    exact m4
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)), c ∉ S := by
    by_contra hne
    exact hx ⟨not_not.1 fun h ↦ hne ⟨_, m1, h⟩, not_not.1 fun h ↦ hne ⟨_, m2, h⟩,
      not_not.1 fun h ↦ hne ⟨_, m3, h⟩, not_not.1 fun h ↦ hne ⟨_, m4, h⟩⟩
  have key : ∀ w ∈ ({x, x + Pi.single μ 1, x + Pi.single ν 1,
      x + Pi.single μ 1 + Pi.single ν 1} : Finset (ι → ZMod n)), layer k Ω w = 0 :=
    fun w hw ↦ layer_eq_zero_of_mem_square_of_notMem hΩ hsep x μ ν hc hcS hw
  rcases hl with h | h | h | h <;> rw [h]
  · exact ⟨key _ m1, key _ m2⟩
  · exact ⟨key _ m1, key _ m3⟩
  · exact ⟨key _ m2, key _ m4⟩
  · exact ⟨key _ m3, key _ m4'⟩

end Square

/-- **Any part of the curl, plus the level-`0` sum, is at most the curl form plus the averaging
form on a domain** (T. Bałaban, CMP 99 (1985), 389: the forms on the fields supported in `Ω₀` are
those of the principal submatrices, (3.26)–(3.27), p. 395; the term `a ∑_{b ∈ Λ_0} |A(b)|²` of
(3.16), p. 393): for the covariant curl `C` of every colour field `V`, the print's line sums `Q`
(the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15)), every `a ≥ 0`, every set `R`
of rows of `C` and every `v` on the `1`-forms of `S`,
`∑_{r ∈ R} |(C v) r|² + ∑ a |v|²` (the second sum over the bonds of `S` with both end points of
layer `0`) is at most `Re ⟨v, (Cᴴ C)↾S v⟩ + Re ⟨v, (Qᴴ W Q)↾S v⟩`, `v` extended by zero. -/
theorem sum_norm_sq_covariantCurl_add_sum_filter_layer_zero_le {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (S : Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (R : Finset (((ι → ZMod (towerSize L N K)) × (ι × ι)) × κ)) (v : BondOn S κ → ℂ) :
    ∑ r ∈ R, ‖(covariantCurlMatrix (Pi.single · 1) V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 +
      ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (((covariantCurlMatrix (Pi.single · 1) V)ᴴ *
          covariantCurlMatrix (Pi.single · 1) V).submatrix Subtype.val Subtype.val *ᵥ v)) +
        RCLike.re (star v ⬝ᵥ ((Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            Subtype.val Subtype.val *ᵥ v)) := by
  have hinj : Function.Injective
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) :=
    Subtype.val_injective
  have h1 := sum_filter_layer_zero_mul_norm_sq_le_re_towerLevelLineSum_submatrix b S U ha Q hQ v
  have h2 : ∑ r ∈ R,
      ‖(covariantCurlMatrix (Pi.single · 1) V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (((covariantCurlMatrix (Pi.single · 1) V)ᴴ *
          covariantCurlMatrix (Pi.single · 1) V).submatrix Subtype.val Subtype.val *ᵥ v)) := by
    rw [Matrix.star_dotProduct_submatrix_mulVec hinj]
    have h := re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec
      (covariantCurlMatrix (Pi.single · 1) V) (fun _ ↦ (1 : ℝ)) (Function.extend Subtype.val v 0)
    simp only [Complex.ofReal_one, diagonal_one, Matrix.mul_one, one_mul] at h
    rw [h]
    exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ sq_nonneg _
  exact add_le_add h2 h1

open Classical in
/-- **The curl on the squares inside a domain plus the boundary layer is at most the curl form
plus the averaging form** (T. Bałaban, CMP 99 (1985), 389: the operators on `Ω₀` with Dirichlet
conditions, p. 417, whose forms are those of the principal submatrices, (3.26)–(3.27), p. 395;
(3.35)–(3.36) constrain `U` on `Ω₀` only, p. 396; the term `a ∑_{b ∈ Λ_0} |A(b)|²` of (3.16),
p. 393). NO PRINTED COUNTERPART: an internal step. For nested domains, every `S` whose
complement is at graph distance more than `2` from `Ω₁`, the covariant curl `C` of every colour
field `V`, the print's line sums `Q` (a READING of `Q_j(U)` of (3.15)), every `a ≥ 0` and every
`v` on the `1`-forms of `S`: the sum of `|(C v) r|²` over the rows `r` whose square has all four
corners in `S`, plus `a ∑ |v|²` over the bonds of `S` that are links of a square with a corner off
`S`, is at most `Re ⟨v, (Cᴴ C)↾S v⟩ + Re ⟨v, (Qᴴ W Q)↾S v⟩`. The curl rows of the squares with a
corner off `S` are dropped, and the bonds they carry have both end points of layer `0`
(`layer_eq_zero_of_link_mem_square_of_notMem`). -/
theorem sum_norm_sq_covariantCurl_interior_add_sum_straddle_le {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (S : Finset (ι → ZMod (towerSize L N K)))
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (v : BondOn S κ → ℂ) :
    ∑ r ∈ univ.filter (fun r : ((ι → ZMod (towerSize L N K)) × (ι × ι)) × κ ↦
        r.1.1 ∈ S ∧ r.1.1 + Pi.single r.1.2.1 1 ∈ S ∧ r.1.1 + Pi.single r.1.2.2 1 ∈ S ∧
          r.1.1 + Pi.single r.1.2.1 1 + Pi.single r.1.2.2 1 ∈ S),
        ‖(covariantCurlMatrix (Pi.single · 1) V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 +
      ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ ∃ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        ¬ (x ∈ S ∧ x + Pi.single μ 1 ∈ S ∧ x + Pi.single ν 1 ∈ S ∧
          x + Pi.single μ 1 + Pi.single ν 1 ∈ S) ∧
        (i.1.1 = (x, μ) ∨ i.1.1 = (x, ν) ∨ i.1.1 = (x + Pi.single μ 1, ν) ∨
          i.1.1 = (x + Pi.single ν 1, μ))), a * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (((covariantCurlMatrix (Pi.single · 1) V)ᴴ *
          covariantCurlMatrix (Pi.single · 1) V).submatrix Subtype.val Subtype.val *ᵥ v)) +
        RCLike.re (star v ⬝ᵥ ((Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            Subtype.val Subtype.val *ᵥ v)) := by
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun i _ _ ↦ ?_)) (sum_norm_sq_covariantCurl_add_sum_filter_layer_zero_le (k := k) (Ω := Ω) b S
      U V ha Q hQ _ v)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨x, μ, ν, hx, hl⟩ := hi.2
    exact ⟨Finset.mem_univ _, layer_eq_zero_of_link_mem_square_of_notMem hΩ hsep hx hl⟩
  · exact mul_nonneg ha (sq_nonneg _)

end LatticeGauge.Multiscale
