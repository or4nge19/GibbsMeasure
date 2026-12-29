/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet

/-!
# The averages of level `0` control the `1`-forms of layer `0` on a domain

T. Bałaban, CMP 99 (1985), 389, (3.16), p. 393:
`⟨A, Q* a Q A⟩ = ∑_{j=0}^k a ∑_{b ∈ Λ_j} (L^j η)^{d-2} |(Q_j(U) A)(b)|²`, with `Λ_0 = Ω₀ \ Ω₁` and
`Q_0(U)` the empty composition of (3.15), the identity. The print's operator is on `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ` (p. 393, p. 417); on the bonds of layer `0` the term `a |A(b)|²` of
level `0` is a lower bound by itself, whatever the field.

* `re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec`: the form of `Qᴴ W Q`, `W` a real
  diagonal, is `∑ W ‖Q w‖²`;
* `pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero`: the entries of the print's line sum of
  level `0` are those of the identity;
* `towerLevelLineSum_mulVec_apply_of_level_zero`: at a row of level `0` the line sum of a
  `1`-form is its coordinate at the bond of the row;
* `isLevelBond_zero_of_layer_eq_zero`: a bond of `S` with both end points of layer `0` is a bond
  of level `0`;
* `sum_filter_layer_zero_mul_norm_sq_le_re_towerLevelLineSum_submatrix`: for the print's line sums
  on the bonds of the levels of a domain `S` (the carrier's block-sum averages, a READING of
  `Q_j(U)` of (3.15)) and every `v` on the `1`-forms of `S`, `a ∑ ‖v(b, c)‖²` over the bonds `b`
  of `S` with both end points of layer `0` is at most `Re ⟨v, (Qᴴ W Q)↾S v⟩`; at every background.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The form of a weighted Gram matrix**: for a real weight `W` on the rows of `Q`,
`Re ⟨w, Qᴴ diag(W) Q w⟩ = ∑_r W r ‖(Q w) r‖²` (the form `⟨A, Q* a Q A⟩` of T. Bałaban, CMP 99
(1985), 389, (3.16), p. 393, with the weights of the levels). -/
theorem re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec {V B : Type*} [Fintype V]
    [Fintype B] [DecidableEq B] (Q : Matrix B V ℂ) (W : B → ℝ) (w : V → ℂ) :
    RCLike.re (star w ⬝ᵥ ((Qᴴ * diagonal (fun r ↦ ((W r : ℝ) : ℂ)) * Q) *ᵥ w)) =
      ∑ r, W r * ‖(Q *ᵥ w) r‖ ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [RCLike.re_to_complex, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- **The print's line sum of level `0` is the identity** (T. Bałaban, CMP 99 (1985), 389,
(3.15), p. 393: `Q_j(U)` is the composition of `j` one-step averages, the identity for `j = 0`;
here the block-sum average of the finest level, `towerBlockSumAverage_self`): at `j = 0` the entry
of the print's line sum at the row `((y, μ), c)` and the column `p` is that of the identity
matrix. -/
theorem pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j = 0)
    (y : ι → ZMod (towerSize L N K)) (μ : ι) (c : κ)
    (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) :
    (L : ℝ) ^ (Fintype.card ι * j) * LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - j))
      (towerBlockSumAverage contourFamily U (K - j)) (⟨towerIndex L N K (K - j) y, μ⟩, c)
        (⟨p.1.1, p.1.2⟩, p.2) =
      LinearMap.toMatrix (levelBasis b K) (levelBasis b K) LinearMap.id (⟨y, μ⟩, c)
        (⟨p.1.1, p.1.2⟩, p.2) := by
  subst hj
  change (L : ℝ) ^ (Fintype.card ι * 0) * LinearMap.toMatrix (levelBasis b K) (levelBasis b K)
      (towerBlockSumAverage contourFamily U K) (⟨towerIndex L N K K y, μ⟩, c)
        (⟨p.1.1, p.1.2⟩, p.2) = _
  rw [towerBlockSumAverage_self, towerIndex_self, mul_zero, pow_zero, one_mul]

/-- **At a row of level `0` the print's line sum of a `1`-form is its coordinate at the bond of
the row** (T. Bałaban, CMP 99 (1985), 389, (3.15)–(3.16), p. 393, `Q_0(U)` the identity on the
bonds of `Λ_0`): for the matrix `Q` of the print's line sums on the bonds of the levels of `S`
(the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15), given by its entries), every
`1`-form `w` of the torus and every row `r` of level `0`, `(Q w) r = w ((y, μ), c)` for the bond
`(y, μ)` and the colour `c` of `r`. At every background. -/
theorem towerLevelLineSum_mulVec_apply_of_level_zero {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (S : Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (r : LevelBond S L k Ω × κ)
    (hr : (r.1.1.1.1 : ℕ) = 0) :
    (Q *ᵥ w) r = w ((r.1.1.1.2, r.1.1.2), r.2) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single ((r.1.1.1.2, r.1.1.2), r.2) fun p hp ↦ ?_]
  · rw [hQ, Matrix.of_apply, pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero b U hr r.1.1.1.2
      r.1.1.2 r.2 ((r.1.1.1.2, r.1.1.2), r.2), LinearMap.toMatrix_id, Matrix.one_apply_eq,
      Complex.ofReal_one, one_mul]
  · have hne : ((⟨r.1.1.1.2, r.1.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), r.2) ≠
        (⟨p.1.1, p.1.2⟩, p.2) := fun h ↦ hp (Prod.ext (Prod.ext
          (congrArg (fun z : LatticeLink (ι → ZMod (towerSize L N K)) ι × κ ↦ z.1.site) h).symm
          (congrArg (fun z : LatticeLink (ι → ZMod (towerSize L N K)) ι × κ ↦ z.1.dir) h).symm)
          (congrArg Prod.snd h).symm)
    rw [hQ, Matrix.of_apply, pow_mul_toMatrix_towerBlockSumAverage_of_eq_zero b U hr r.1.1.1.2
      r.1.1.2 r.2 p, LinearMap.toMatrix_id, Matrix.one_apply_ne hne, Complex.ofReal_zero,
      zero_mul]

omit [Fintype κ] [DecidableEq κ] in
/-- **A bond of a domain with both end points of layer `0` is a bond of level `0`** (T. Bałaban,
CMP 99 (1985), 389, p. 393: `Λ_0 = Ω₀ \ Ω₁`): for every `1`-form coordinate `i` of `S` whose two
end points have layer `0`, its bond is a bond of level `0` of `S`. -/
theorem isLevelBond_zero_of_layer_eq_zero {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)} (i : BondOn S κ)
    (h0 : layer k Ω i.1.1.1 = 0) (h1 : layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0) :
    IsLevelBond S L k Ω 0 i.1.1.1 i.1.1.2 := by
  have hbc : ∀ z : ι → ZMod n, blockCorner L 0 z = z := fun z ↦ by
    ext μ
    simp [blockCorner]
  have he : (L ^ 0 : ℕ) • (Pi.single i.1.1.2 1 : ι → ZMod n) = Pi.single i.1.1.2 1 := by
    rw [pow_zero, one_smul]
  refine ⟨hbc _, fun x hx ↦ ?_, fun x hx ↦ ?_, Or.inl h0, ?_⟩
  · rw [hbc] at hx
    subst hx
    exact h0.le
  · rw [hbc, he] at hx
    subst hx
    exact h1.le
  · rw [he]
    exact i.2

/-- **The averages of level `0` control the `1`-forms of layer `0`** (T. Bałaban, CMP 99 (1985),
389, (3.16), p. 393: the term `a ∑_{b ∈ Λ_0} |A(b)|²` of `⟨A, Q* a Q A⟩`, `Q_0(U)` the identity
by (3.15), `Λ_0 = Ω₀ \ Ω₁`; the print's operator is on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
p. 417): for the matrix `Q` of the print's line sums on the bonds of the levels of `S` (the
carrier's block-sum averages, a READING of `Q_j(U)` of (3.15), given by its entries), every
`a ≥ 0` and every `v` on the `1`-forms of `S`, the sum of `a ‖v(b, c)‖²` over the bonds `b` of `S`
whose two end points have layer `0` is at most `Re ⟨v, (Qᴴ W Q)↾S v⟩`, `W` the weights of the
levels: each such bond is a bond of level `0` (`isLevelBond_zero_of_layer_eq_zero`), whose line
sum is the coordinate of `v` at the bond (`towerLevelLineSum_mulVec_apply_of_level_zero`). At
every background `U`, every domain `S` and every family of domains. -/
theorem sum_filter_layer_zero_mul_norm_sq_le_re_towerLevelLineSum_submatrix {A : Type*}
    [CStarAlgebra A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K : ℕ} [NeZero L] [NeZero N]
    {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (S : Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a : ℝ} (ha : 0 ≤ a)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))))
    (v : BondOn S κ → ℂ) :
    ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ ((Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
          Subtype.val Subtype.val *ᵥ v)) := by
  have hinj : Function.Injective
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) :=
    Subtype.val_injective
  obtain ⟨φ, hφ⟩ : ∃ φ : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
      layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0} → LevelBond S L k Ω × κ,
      ∀ x, φ x = (⟨((⟨0, Nat.succ_pos k⟩, x.1.1.1.1), x.1.1.1.2),
        isLevelBond_zero_of_layer_eq_zero x.1 x.2.1 x.2.2⟩, x.1.1.2) :=
    ⟨_, fun _ ↦ rfl⟩
  have hφinj : Function.Injective φ := by
    intro x x' h
    rw [hφ, hφ] at h
    have h1 := congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.1.2) h
    have h2 := congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.2) h
    have h3 := congrArg Prod.snd h
    exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext h1 h2) h3))
  have hr : ∀ x, ((φ x).1.1.1.1 : ℕ) = 0 := fun x ↦
    (congrArg (fun r : LevelBond S L k Ω × κ ↦ (r.1.1.1.1 : ℕ)) (hφ x)).trans rfl
  have hw : ∀ x, levelBondWeight (Fintype.card ι) L (φ x).1.1.1.1 a = a := fun x ↦ by
    rw [hr x]
    unfold levelBondWeight
    rw [pow_zero, one_pow, div_one]
  have hw0 : ∀ r : LevelBond S L k Ω × κ, 0 ≤ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a :=
    fun r ↦ by
      unfold levelBondWeight
      exact div_nonneg ha (by positivity)
  have hval : ∀ x, (Q *ᵥ Function.extend Subtype.val v 0) (φ x) = v x.1 := fun x ↦ by
    rw [towerLevelLineSum_mulVec_apply_of_level_zero b S U hQ _ (φ x) (hr x), hφ x]
    exact hinj.extend_apply v 0 x.1
  rw [Matrix.star_dotProduct_submatrix_mulVec hinj,
    re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec]
  calc ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2
      = ∑ x : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
          layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0}, a * ‖v x.1‖ ^ 2 :=
        Finset.sum_subtype _ (fun x ↦ Finset.mem_filter.trans (and_iff_right (mem_univ x)))
          (fun i : BondOn S κ ↦ a * ‖v i‖ ^ 2)
    _ = ∑ x : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
          layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0},
          levelBondWeight (Fintype.card ι) L (φ x).1.1.1.1 a *
            ‖(Q *ᵥ Function.extend Subtype.val v 0) (φ x)‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hval x, hw x]
    _ = ∑ r ∈ univ.map ⟨φ, hφinj⟩, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 :=
        (Finset.sum_map univ ⟨φ, hφinj⟩ fun r ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2).symm
    _ ≤ ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun r ↦ mul_nonneg (hw0 r) (sq_nonneg _)

end LatticeGauge.Multiscale
