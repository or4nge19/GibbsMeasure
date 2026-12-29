/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationFieldSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFluctuationCover

/-!
# The level-zero weakened fluctuation field under finite torus covers

At level zero the row smoothing of the weakened fluctuation field `𝒵(s, s')`
(`weakenedFluctuation`, side `n = 1`) is the relabelling minimiser after the diagonal family
`H_0(s) = δ_{b b'} ∏_{a ∋ b} s_a` (`weakenedDiagonal`; QED3.tex 31a47c5
eq:photon-weakened-definitions l.6052–6061 at level zero). For `N = M K ∣ P = M K'`, `K ∣ K'`, at
the pulled-back parameters `p^* s = s ∘ torusReduce` (l.12953), this file proves for the product
`H_0(s) H_1` of the diagonal family and the minimiser of odd side `n` (used at `n = 1`):

* `weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_add`: deck covariance ("parameter
  covariance", l.12959–12960), from the covariance of `H_0(s) H_n` under the cube translations
  (`weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm`);
* `sum_weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_eq`: its fibre sums;
* `weakenedDiagonal_mul_lineLandauMinimizer_mulVec_comp_torusReduce`: the intertwining with its
  periodic image (l.12961–12967 at the character `χ = 1`);
* `periodize_weakenedDiagonal_mul_lineLandauMinimizer_one`: at full strength the periodic image is
  the smaller torus's product (l.12977–12978);

and for the level-zero branch of `𝒵` on covers:

* `weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one`: `𝒵(p^* s, p^* s')` on pulled-back
  coordinates through the periodic images of its factors, at every pair of parameters;
* `weakenedFluctuation_one_mulVec_comp_sliceIndexReduce_of_eq_one`: full strength.

With `weakenedFluctuation_mulVec_comp_sliceIndexReduce` and
`weakenedFluctuation_one_mulVec_comp_sliceIndexReduce` (odd `n ≠ 1`) every odd side is covered.
Away from full strength the periodic image of `H_0(p^* s) H_1` is NOT SHOWN EQUAL to the smaller
torus's own `H_0(s) H_1` (the print claims equality only at full strength, l.12977–12978); not
shown different either.

* `exists_sections_weakenedFluctuation_levelZero_cover_witness`: the hypotheses hold jointly at
  a cover of degree three.
-/

@[expose] public section

open Finset Function Matrix AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Deck

variable {n N M K P K' : ℕ} [NeZero n] [NeZero P] [NeZero K']

/-- **The level-zero family at pulled-back parameters is invariant under the deck translations**
(QED3.tex 31a47c5 l.12959–12960, "parameter covariance"): on the cover `(ℤ/n P)^ι`, `P = M K'`, at
the parameters `s ∘ p` pulled back from the labels of `(ℤ/K)^ι`, `K ∣ K'`, the kernel of the
diagonal family after the minimiser of odd side `n` is unchanged when the row moves by `n M K v`
and the column by `M K v`. WEAKER THAN THE PRINT: nothing; odd `n`, `M` are the odd tori of
l.12926. -/
theorem weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_add (hP : M * K' = P)
    (hn : Odd n) (hM : Odd M) (hK : K ∣ K') (s : (ι → ZMod K) → ℂ) (v : ι → ℤ)
    (b : LatticeLink (ι → ZMod (n * P)) ι) (b' : LatticeLink (ι → ZMod P) ι) :
    (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
        (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
            ((↑) : ℝ → ℂ) :
        Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ)
        ⟨b.site + fun i ↦ ((n * M * K : ℕ) : ZMod (n * P)) * (v i : ZMod (n * P)), b.dir⟩
        ⟨b'.site + fun i ↦ ((M * K : ℕ) : ZMod P) * (v i : ZMod P), b'.dir⟩ =
      (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
        (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
            ((↑) : ℝ → ℂ) :
        Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) b b' := by
  have h := weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm hP hn hM
    (1 : SignedPerm ι) (fun i ↦ (K : ℤ) * v i) (fun x ↦ s (torusReduce ι hK x)) b b'
  simp only [torusReduce_blockSymm_one_one_smul] at h
  simp only [linkMap_apply, MulAction.toPerm_apply, blockSymm_translation_smul,
    SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply, Equiv.Perm.coe_one,
    id_eq, edgeLink, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, one_smul,
    add_sub_cancel_right, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at h
  convert h using 2 <;>
  · congr 1
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring

/-- **The fibre sums of the level-zero family at pulled-back parameters depend on the row only
through its reduction** (QED3.tex 31a47c5 l.12959–12960): for rows `b₁`, `b₂` of the cover with
the same reduction to `(ℤ/n N)^ι`, the sums over the columns above a column `j` of `(ℤ/N)^ι`
agree. WEAKER THAN THE PRINT: nothing. -/
theorem sum_weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_eq (hN : M * K = N)
    (hP : M * K' = P) (hn : Odd n) (hM : Odd M) (hK : K ∣ K') (h : N ∣ P)
    (s : (ι → ZMod K) → ℂ) {b₁ b₂ : LatticeLink (ι → ZMod (n * P)) ι}
    (hb : torusReduce ι (mul_dvd_mul_left n h) b₁.site =
      torusReduce ι (mul_dvd_mul_left n h) b₂.site)
    (hd : b₁.dir = b₂.dir) (j : LatticeLink (ι → ZMod N) ι) :
    ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
          (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
            Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
              ((↑) : ℝ → ℂ) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) b₁ t =
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
          (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
            Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
              ((↑) : ℝ → ℂ) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) b₂ t := by
  subst hN
  obtain ⟨k, hk⟩ := exists_eq_add_of_torusReduce_eq (mul_dvd_mul_left n h) hb
  set D' : ι → ZMod P := fun i ↦ ((M * K : ℕ) : ZMod P) * (((k i : ℤ)) : ZMod P) with hD'
  have hb₁ : b₁ = ⟨b₂.site + fun i ↦ ((n * M * K : ℕ) : ZMod (n * P)) * (((k i : ℤ)) :
      ZMod (n * P)), b₂.dir⟩ := by
    rcases b₁ with ⟨x₁, d₁⟩
    simp only at hk hd
    subst hd
    rw [hk]
    congr 2
    funext i
    push_cast
    ring
  have hred : ∀ x : ι → ZMod P, torusReduce ι h (x - D') = torusReduce ι h x := by
    intro x
    rw [map_sub, sub_eq_self]
    funext i
    simp only [hD', torusReduce_apply, Pi.zero_apply, map_mul, map_natCast, ZMod.natCast_self,
      zero_mul]
  let e : LatticeLink (ι → ZMod P) ι ≃ LatticeLink (ι → ZMod P) ι :=
    { toFun := fun t ↦ ⟨t.site - D', t.dir⟩
      invFun := fun t ↦ ⟨t.site + D', t.dir⟩
      left_inv := fun t ↦ by simp
      right_inv := fun t ↦ by simp }
  rw [hb₁, sum_filter, sum_filter]
  refine Fintype.sum_equiv e _ _ fun t ↦ ?_
  rcases t with ⟨x, d⟩
  have hw := weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_add hP hn hM hK s
    (fun i ↦ (k i : ℤ)) b₂ ⟨x - D', d⟩
  simp only [hD', sub_add_cancel] at hw
  simp only [e, Equiv.coe_fn_mk, hred]
  rw [hw]

/-- **The level-zero family at pulled-back parameters intertwines with its periodic image**
(QED3.tex 31a47c5 l.12953–12967 at `O = H_0(s) H_1`, eq:photon-weakened-definitions l.6052–6061
at level zero): on the cover, at `p^* s = s ∘ torusReduce`, `H_0(p^* s) H_n` maps the pullback of a
coarse field `v` on `(ℤ/N)^ι` to the pullback of `H̃(s) v`,
`H̃(s) = periodize σ π 1 (H_0(p^* s) H_n)` the periodic image kernel at any section `σ` of the
reduction of the fine links
(eq:rgcov-signed-image-kernel l.12963–12967 at `χ = 1`). WEAKER THAN THE PRINT: nothing; odd `n`,
`M` are the odd tori of l.12926. STRONGER: every `K ∣ K'`. NOT SHOWN EQUAL to the smaller
torus's own `H_0(s) H_n` away from `s = 1` (the print claims equality only at full strength,
l.12977–12978); not shown different either; at `s = 1`:
`periodize_weakenedDiagonal_mul_lineLandauMinimizer_one`. -/
theorem weakenedDiagonal_mul_lineLandauMinimizer_mulVec_comp_torusReduce [NeZero N]
    (hN : M * K = N) (hP : M * K' = P) (hn : Odd n) (hM : Odd M) (hK : K ∣ K') (h : N ∣ P)
    (s : (ι → ZMod K) → ℂ)
    (σ : LatticeLink (ι → ZMod (n * N)) ι → LatticeLink (ι → ZMod (n * P)) ι)
    (hσ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n h) (σ l).site, (σ l).dir⟩ :
      LatticeLink (ι → ZMod (n * N)) ι) = l)
    (v : LatticeLink (ι → ZMod N) ι → ℂ) :
    (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
        (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
            ((↑) : ℝ → ℂ) :
        Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) *ᵥ
        (fun t ↦ v ⟨torusReduce ι h t.site, t.dir⟩) =
      fun l ↦ (periodize σ (fun t : LatticeLink (ι → ZMod P) ι ↦
          (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
          (weakenedDiagonal (N := n * P) (n * M) K' (fun x ↦ s (torusReduce ι hK x)) *
            (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
              Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
                ((↑) : ℝ → ℂ) :
            Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) *ᵥ v)
        ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ := by
  refine mulVec_comp_eq_periodize_mulVec_comp σ
    (fun l : LatticeLink (ι → ZMod (n * P)) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (n * N)) ι))
    _ _ (fun b j ↦ ?_) v
  have hb := hσ ⟨torusReduce ι (mul_dvd_mul_left n h) b.site, b.dir⟩
  rw [LatticeLink.mk.injEq] at hb
  exact sum_weakenedDiagonal_mul_lineLandauMinimizer_comp_torusReduce_eq hN hP hn hM hK h s
    hb.1.symm hb.2.symm j

end Deck

section FullStrength

variable {n N M K P K' : ℕ} [NeZero n] [NeZero N] [NeZero K] [NeZero P] [NeZero K']

/-- **At full strength the periodic image of the level-zero family is the smaller torus's
family** (QED3.tex 31a47c5 l.12977–12978, "At full strength its operators are the exact
smaller-torus operators"; eq:photon-weakened-definitions l.6065): `H_0(1) = 1`, and
`periodize σ π 1 H_n = H_n` for every section `σ` of the reduction of the fine links, both sides
being the kernel of the exact minimiser, which commutes with the pullback
(`lineLandauMinimizer_comp_torusReduce`). WEAKER THAN THE PRINT: nothing. STRONGER: every
`N ∣ P`, no relation between the parameter labels `K`, `K'` needed. -/
theorem periodize_weakenedDiagonal_mul_lineLandauMinimizer_one (h : N ∣ P)
    (σ : LatticeLink (ι → ZMod (n * N)) ι → LatticeLink (ι → ZMod (n * P)) ι)
    (hσ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n h) (σ l).site, (σ l).dir⟩ :
      LatticeLink (ι → ZMod (n * N)) ι) = l) :
    periodize σ (fun t : LatticeLink (ι → ZMod P) ι ↦
        (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
        (weakenedDiagonal (N := n * P) (n * M) K' 1 *
          (LinearMap.toMatrix' (lineLandauMinimizer n P 1) :
            Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℝ).map
              ((↑) : ℝ → ℂ) :
          Matrix (LatticeLink (ι → ZMod (n * P)) ι) (LatticeLink (ι → ZMod P) ι) ℂ) =
      (weakenedDiagonal (N := n * N) (n * M) K 1 *
          (LinearMap.toMatrix' (lineLandauMinimizer n N 1) :
            Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℝ).map
              ((↑) : ℝ → ℂ) :
          Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℂ) := by
  rw [weakenedDiagonal_one, weakenedDiagonal_one, Matrix.one_mul, Matrix.one_mul]
  ext l j
  rw [periodize_apply]
  simp only [Pi.one_apply, one_mul, Matrix.map_apply]
  rw [← Complex.ofReal_sum]
  congr 1
  have key : ∀ x : LatticeLink (ι → ZMod (towerSize n P 1)) ι,
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        lineLandauMinimizer n P 1 (Pi.single t 1) x =
      lineLandauMinimizer n P 1 (fun c : LatticeLink (ι → ZMod P) ι ↦
        (Pi.single j (1 : ℝ) : LatticeLink (ι → ZMod N) ι → ℝ)
          ⟨torusReduce ι h c.site, c.dir⟩) x := by
    intro x
    rw [← sum_filter_single_eq_single_comp h j, map_sum, Finset.sum_apply]
  refine (key (σ l)).trans ?_
  refine (congrFun (lineLandauMinimizer_comp_torusReduce h 1 (Pi.single j 1)) (σ l)).trans ?_
  exact congrArg (lineLandauMinimizer n N 1 (Pi.single j 1) :
    LatticeLink (ι → ZMod (n * N)) ι → ℝ) (hσ l)

end FullStrength

section Field

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁'] [NeZero K₂']

/-- **The level-zero branch of the weakened fluctuation field on covers** (QED3.tex 31a47c5
l.12953–12967 at `O = 𝒵(s, s') = H_0(s) H_1 C C^{1/2}(s')`, eq:photon-weakened-definitions
l.6052–6061 at level zero): on the cover `(ℤ/L P)^ι`, at the side `n = 1` of the row smoothing and
the pulled-back parameters `p^* s`, `p^* s'`,
`𝒵(p^* s, p^* s') (ζ ∘ sliceIndexReduce) = (H̃_0(s) (C E)_N C̃(s') ζ) ∘ π`,
`H̃_0(s) = periodize σ₁ π 1 (H_0(p^* s) H_1)`, `C̃(s') = periodize σ₂ (sliceIndexReduce) 1
C^{1/2}(p^* s')` at any sections `σ₁`, `σ₂`. WEAKER THAN THE PRINT: nothing; odd `M`, `L`, `M'`,
`K₂'` are the odd tori of l.12926. STRONGER: every `K₁ ∣ K₁'`, `K₂ ∣ K₂'`. NOT SHOWN EQUAL to
the smaller torus's own `𝒵(s, s')` away from full strength (the print claims equality only at
full strength, l.12977–12978); not shown different either. -/
theorem weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one (hn1 : n = 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hM : Odd M) (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K₁) → ℂ) (s' : (ι → ZMod K₂) → ℂ)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ)
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
        (fun x ↦ s' (torusReduce ι hK₂ x)) *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ ((periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedDiagonal (N := n * (L * P)) (n * M) K₁' (fun x ↦ s (torusReduce ι hK₁ x)) *
            (LinearMap.toMatrix' (lineLandauMinimizer n (L * P) 1) :
              Matrix (LatticeLink (ι → ZMod (n * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
                ℝ).map ((↑) : ℝ → ℂ) :
            Matrix (LatticeLink (ι → ZMod (n * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
              ℂ) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) *ᵥ ζ)
        ⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ := by
  have hn : Odd n := hn1 ▸ odd_one
  have hC := weakenedSliceCovarianceRoot_mulVec_comp_sliceIndexReduce hN₂ hP₂ hL hM' hK₂' hK₂ h
    k b s' σ₂ hσ₂ ζ
  have hE := sliceCoordinate_mul_sliceBasis_map_mulVec_comp_sliceIndexReduce hL h b
    (periodize σ₂ (sliceIndexReduce κ hL h) 1
      (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) *ᵥ ζ)
  have hH := weakenedDiagonal_mul_lineLandauMinimizer_mulVec_comp_torusReduce hN₁ hP₁ hn hM hK₁
    (mul_dvd_mul_left L h) s σ₁ hσ₁
    ((sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ
      (periodize σ₂ (sliceIndexReduce κ hL h) 1
        (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) *ᵥ ζ))
  simp only [← mulVec_mulVec] at hH
  simp only [weakenedFluctuation, ite_eq_left hn1, ← mulVec_mulVec]
  rw [hC, hE, hH]

omit [DecidableEq κ] in
/-- **At full strength the level-zero weakened fluctuation field of the cover acts on pulled-back
coordinates through the smaller torus's field** (QED3.tex 31a47c5 l.12977–12978, "At full
strength its operators are the exact smaller-torus operators"; eq:photon-weakened-definitions
l.6065): at the side `n = 1`, `𝒵_P(1, 1) (ζ ∘ sliceIndexReduce) = (𝒵_N(1, 1) ζ) ∘ π`. WEAKER THAN
THE PRINT: nothing; odd `M`, `L`, `M'`, `K₂'` are the odd tori of l.12926. Unlike the sides
`n ≠ 1` (`weakenedFluctuation_one_mulVec_comp_sliceIndexReduce`), no lower bound on the number of
parameter cubes is needed. -/
theorem weakenedFluctuation_one_mulVec_comp_sliceIndexReduce_of_eq_one (hn1 : n = 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hM : Odd M) (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) [NeZero K₁] [NeZero K₂] (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    weakenedFluctuation n L M K₁' M' K₂' k b 1 1 *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ (weakenedFluctuation n L M K₁ M' K₂ k b 1 1 *ᵥ ζ)
        ⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod (n * (L * N))) → (ι → ZMod (n * (L * P))),
      ∀ x, torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (g x) = x :=
    ⟨Function.surjInv (torusReduce_surjective (mul_dvd_mul_left n (mul_dvd_mul_left L h))),
      Function.surjInv_eq _⟩
  have hs₂ := sliceIndexReduce_surjective (ι := ι) (κ := κ) hL h
  have hZ := weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one hn1 hN₁ hP₁ hM hK₁ hN₂
    hP₂ hL hM' hK₂' hK₂ h k b 1 1 (fun l ↦ ⟨g l.site, l.dir⟩)
    (fun l ↦ LatticeLink.ext (hg l.site) rfl) (Function.surjInv hs₂) (Function.surjInv_eq hs₂) ζ
  have e₁ : (fun x : ι → ZMod K₁' ↦ (1 : (ι → ZMod K₁) → ℂ) (torusReduce ι hK₁ x)) = 1 := rfl
  have e₂ : (fun x : ι → ZMod K₂' ↦ (1 : (ι → ZMod K₂) → ℂ) (torusReduce ι hK₂ x)) = 1 := rfl
  rw [e₁, e₂, periodize_weakenedDiagonal_mul_lineLandauMinimizer_one (K := K₁)
      (mul_dvd_mul_left L h) (fun l ↦ ⟨g l.site, l.dir⟩) (fun l ↦ LatticeLink.ext (hg l.site) rfl),
    periodize_weakenedSliceCovarianceRoot_one (K := K₂) hL h k b (Function.surjInv hs₂)
      (Function.surjInv_eq hs₂)] at hZ
  rw [hZ]
  simp only [weakenedFluctuation, ite_eq_left hn1]

end Field

/-- **Witness: the hypotheses of the level-zero branch on covers hold jointly at a cover of degree
three** (QED3.tex 31a47c5 l.12953–12967, l.12977–12978): `ι = Fin 2`, side `n = 1`, blocks of side
`L = 3`, `M = M' = 3`, the smaller torus `N = 3` with `K₁ = 3`, `K₂ = 1`, the cover `P = 9` with
`K₁' = 9`, `K₂' = 3` (`K₁' ≠ K₁`, `K₂' ≠ K₂`), every level `k` and every basis `b` of `ker τ_0`:
there are sections `σ₁`, `σ₂` of the reductions of the fine links and of the fluctuation indices
(so every hypothesis of `weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one` holds at this
datum, at every pair of parameters), and the full-strength identity holds. It does NOT show: that
the periodic images at `s ≠ 1` equal, or differ from, the smaller torus's own families; any value
of an entry; a cover with `J` odd and `J > 3`. -/
theorem exists_sections_weakenedFluctuation_levelZero_cover_witness {κ : Type*} [Fintype κ]
    (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 2) 3)) :
    ∃ σ₁ : LatticeLink (Fin 2 → ZMod (1 * (3 * 3))) (Fin 2) →
        LatticeLink (Fin 2 → ZMod (1 * (3 * 9))) (Fin 2),
    ∃ σ₂ : (Fin 2 → ZMod 3) × κ ⊕ NoncentralFace (Fin 2) 3 3 →
        (Fin 2 → ZMod 9) × κ ⊕ NoncentralFace (Fin 2) 3 9,
      (∀ l, (⟨torusReduce (Fin 2)
          (mul_dvd_mul_left 1 (mul_dvd_mul_left 3 (⟨3, rfl⟩ : (3 : ℕ) ∣ 9))) (σ₁ l).site,
          (σ₁ l).dir⟩ : LatticeLink (Fin 2 → ZMod (1 * (3 * 3))) (Fin 2)) = l) ∧
      (∀ Υ, sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) (σ₂ Υ) = Υ) ∧
      ∀ ζ : (Fin 2 → ZMod 3) × κ ⊕ NoncentralFace (Fin 2) 3 3 → ℂ,
        weakenedFluctuation 1 3 3 9 3 3 k b 1 1 *ᵥ
            (fun Υ ↦ ζ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) Υ)) =
          fun l ↦ (weakenedFluctuation 1 3 3 3 3 1 k b 1 1 *ᵥ ζ)
            ⟨torusReduce (Fin 2)
              (mul_dvd_mul_left 1 (mul_dvd_mul_left 3 (⟨3, rfl⟩ : (3 : ℕ) ∣ 9))) l.site,
              l.dir⟩ := by
  classical
  have hd : (3 : ℕ) ∣ 9 := ⟨3, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 → ZMod (1 * (3 * 3))) → (Fin 2 → ZMod (1 * (3 * 9))),
      ∀ x, torusReduce (Fin 2) (mul_dvd_mul_left 1 (mul_dvd_mul_left 3 hd)) (g x) = x :=
    ⟨Function.surjInv (torusReduce_surjective (mul_dvd_mul_left 1 (mul_dvd_mul_left 3 hd))),
      Function.surjInv_eq _⟩
  have hs₂ := sliceIndexReduce_surjective (ι := Fin 2) (κ := κ) (⟨1, rfl⟩ : Odd 3) hd
  refine ⟨fun l ↦ ⟨g l.site, l.dir⟩, Function.surjInv hs₂,
    fun l ↦ LatticeLink.ext (hg l.site) rfl, Function.surjInv_eq hs₂, fun ζ ↦ ?_⟩
  exact weakenedFluctuation_one_mulVec_comp_sliceIndexReduce_of_eq_one (L := 3) (N := 3)
    (P := 9) (n := 1) (M := 3) (K₁ := 3) (K₁' := 9) (M' := 3) (K₂ := 1) (K₂' := 3) rfl rfl rfl
    ⟨1, rfl⟩ hd rfl rfl ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ (one_dvd 3) hd k b ζ

end LatticeGauge.Abelian
