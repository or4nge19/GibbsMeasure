/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticInverseKernel
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticExpFamily
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The magnetic inverse for small field

Reduced kernels on an additive group `G` compose by the **twisted convolution**
`(k ⋆_g l)(u) = ∑_v g(v, u - v) k(v) l(u - v)` (`tconv`), the summable extension of the
finitely supported `wconv`. For the magnetic phase `g = e^{iθ}` of a bi-additive `θ`
(a `2`-cocycle, `phase_cocycle`) and a submultiplicative weight `ω ≥ 1` (`SubmulWeight`), the
`ω`-summable kernels form a Banach algebra, the **weighted twisted `ℓ¹` algebra** `TwistedL1 ω θ n`
(`ℓ¹_ω(G, Matrix n n ℂ)` with product `⋆_θ`, unit `δ₀`, norm `∑_v ω(v) ‖k(v)‖`). This file owns
that algebra, the inverse of an exponential family for small field in it, and the second-order
expansion of its trace against the truncated symbol calculus.

## Main results

* `tsum_tconv_le`, `summable_tconv`, `tconv_assoc`, `tconv_single_left`, `tconv_single_right`:
  **the twisted convolution is submultiplicative for the weighted norm, associative for a
  contractive `2`-cocycle, with unit `δ₀`**; `TwistedL1` is a `NormedRing`, `NormedSpace ℂ` and
  `CompleteSpace` (isometric to `ℓ¹` by `TwistedL1.toLp`).
* `IsExpFamily.exists_isUnit_twisted`, `IsExpFamily.exists_twistedInverse`: **the magnetic
  inverse for small field**: if the symbol of an exponential family `h` is invertible at
  `s = 0`, then for `|s| ≤ s₀` and the weight `e^{ε|v|₁}`, `h(s)` is a unit for the phase `s θ`,
  `θ = intPhase Θ`, with a uniformly bounded, exponentially summable two-sided inverse kernel:
  a Neumann series around the zero-field inverse kernel `invKernel (h 0)`.
* `SubmulWeight.expPoly`, `ExpMoments`: exponential-polynomial weights `(1 + |v|₁)^m e^{ε|v|₁}`
  and kernels with all such moments; `ExpMoments.tconv`: twisted convolutions with
  polynomially bounded phases preserve them; `tconv_phase_smul_eq`: **the Taylor expansion of
  `⋆_s` in the field**, `k ⋆_s l = k ⋆₀ l + s k ⋆_{iθ} l + s² k ⋆_{-θ²/2} l + k ⋆_{R_s} l`, with
  `‖R_s‖ ≤ 4|s|³ ‖Θ‖³ (1 + |v|₁)³ (1 + |w|₁)³` (`norm_phaseRem_le`).
* `symbT`: **the symbol of a summable kernel**, its absolutely convergent Fourier series;
  `hasLineDerivAt_symbT`, `symbT_tconv_one`, `symbT_tconv_phaseCoeff₁`, `symbT_tconv_phaseCoeff₂`:
  the partial derivatives are the symbols of the moments, the symbols of `⋆₀`, `⋆_{iθ}`,
  `⋆_{-θ²/2}` are the product and the bidifferentials `B₁`, `B₂` of the truncated product
  (`MagneticSymbol.star`), as in `KJet.symb_mul` but with summable moments;
  `traceCell_symbT_mul_symb`: Fourier inversion against a trigonometric polynomial.
* `KJet.invK₀`, `KJet.invK₁`, `KJet.invK₂`, `KJet.tconv_invK_one`, `KJet.tconv_invK_two`: **the
  kernel jet of the inverse** `b₀ = k₀⁻¹`, `b₁ = -b₀ ⋆₀ (k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀)`, `b₂`;
  `KJet.symbT_invK₀`, `KJet.symbT_invK₁`, `KJet.symbT_invK₂`: **their symbols are the coefficients
  of the truncated `⋆`-inverse** `MagneticSymbol.starInv Θ (KJet.symb J)`;
  `KJet.exists_norm_mul_invJet_sub_one_le`: `J(s) ⋆_s (b₀ + s b₁ + s² b₂) = δ₀ + O(|s|³)`.
* `IsExpFamily.exists_norm_trace_inverse_mul_sub_le`,
  `IsExpFamily.exists_trace_inverse_mul_expansion`: **the second-order trace expansion**: for a
  second exponential family `w`, `tr (h(s)⁻¹ ⋆_s w(s))(0) = ∑_{j ≤ 2} s^j Tr_□ (starInv Θ
  (symb J_h) ⋆ symb J_w)_j + O(|s|³)` (`MagneticSymbol.traceCell`; `KJet.traceCell_star_starInv`).

Searched: Mathlib at the pin (`AddMonoidAlgebra`: finite support only; `lp`: no product for
`p = 1`; no weighted or twisted `ℓ¹` group algebras, Beurling algebras or Wiener's lemma);
the Neumann series and the openness of units are `Units.oneSub`, `NormedRing.inverse_one_sub`;
Fubini for absolutely summable double series is `Summable.tsum_comm`, `Summable.tsum_prod`;
term-by-term differentiation is `hasDerivAt_tsum`. Carrier: `wconv`, `KJet.mul`, `KJet.symb_mul`
(finitely supported), `MagneticSymbol.starInv`, `MagneticSymbol.traceCell_star_c₂`,
`MagneticSymbol.integral_trace_bidiff₁`, `invKernel` (`MagneticInverseKernel`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace MagneticKernel

/-! ### Submultiplicative weights -/

/-- **A submultiplicative weight** on an additive group: `ω ≥ 1` and
`ω(v + w) ≤ ω(v) ω(w)`. -/
structure SubmulWeight (G : Type*) [AddCommGroup G] where
  /-- The weight. -/
  toFun : G → ℝ
  one_le' : ∀ v, 1 ≤ toFun v
  le_mul' : ∀ v w, toFun (v + w) ≤ toFun v * toFun w

namespace SubmulWeight

variable {G : Type*} [AddCommGroup G]

instance : CoeFun (SubmulWeight G) fun _ ↦ G → ℝ :=
  ⟨toFun⟩

theorem one_le (ω : SubmulWeight G) (v : G) : 1 ≤ ω v :=
  ω.one_le' v

theorem le_mul (ω : SubmulWeight G) (v w : G) : ω (v + w) ≤ ω v * ω w :=
  ω.le_mul' v w

theorem pos (ω : SubmulWeight G) (v : G) : 0 < ω v :=
  lt_of_lt_of_le one_pos (ω.one_le v)

theorem nonneg (ω : SubmulWeight G) (v : G) : 0 ≤ ω v :=
  (ω.pos v).le

theorem le_mul_sub (ω : SubmulWeight G) (u v : G) : ω u ≤ ω v * ω (u - v) := by
  simpa using ω.le_mul v (u - v)

/-- **The exponential weight** `e^{ε |v|₁}` on `ℤ^ι`. -/
noncomputable def expL1 {ι : Type*} [Fintype ι] (ε : ℝ≥0) : SubmulWeight (ι → ℤ) where
  toFun v := Real.exp (ε * ∑ a, |(v a : ℝ)|)
  one_le' v := Real.one_le_exp (by positivity)
  le_mul' v w := by
    rw [← Real.exp_add, Real.exp_le_exp, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) ε.coe_nonneg
    simp only [Pi.add_apply, Int.cast_add]
    exact abs_add_le _ _

/-- The trivial weight `1`. -/
def one : SubmulWeight G :=
  ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩

theorem one_apply (v : G) : one v = 1 :=
  rfl

theorem expL1_apply {ι : Type*} [Fintype ι] (ε : ℝ≥0) (v : ι → ℤ) :
    expL1 ε v = Real.exp (ε * ∑ a, |(v a : ℝ)|) :=
  rfl

end SubmulWeight

/-! ### The twisted convolution of summable kernels -/

section Conv

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n]

/-- A kernel is **`ω`-summable** if `∑_v ω(v) ‖k(v)‖ < ∞`. -/
def WSummable (ω : SubmulWeight G) (k : G → Matrix n n ℂ) : Prop :=
  Summable fun v ↦ ω v * ‖k v‖

/-- **The twisted convolution** `(k ⋆_g l)(u) = ∑_v g(v, u - v) k(v) l(u - v)`. -/
noncomputable def tconv (g : G → G → ℂ) (k l : G → Matrix n n ℂ) (u : G) : Matrix n n ℂ :=
  ∑' v, g v (u - v) • (k v * l (u - v))

/-- The reindexing `(u, v) ↦ (v, u - v)` of `G × G`. -/
def antidiagEquiv (G : Type*) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv p := by simp
  right_inv q := by simp

omit [AddCommGroup G] in
theorem summable_norm_of_nonneg {a : G → ℝ} (ha : Summable a) (ha0 : ∀ v, 0 ≤ a v) :
    Summable fun v ↦ ‖a v‖ :=
  ha.congr fun v ↦ (Real.norm_of_nonneg (ha0 v)).symm

theorem summable_mul_sub {a b : G → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) :
    Summable fun p : G × G ↦ a p.2 * b (p.1 - p.2) :=
  (antidiagEquiv G).summable_iff.2 (ha.mul_of_nonneg hb (fun v ↦ ha0 v) fun v ↦ hb0 v)

theorem tsum_mul_sub {a b : G → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ v, 0 ≤ a v) (hb0 : ∀ v, 0 ≤ b v) :
    ∑' p : G × G, a p.2 * b (p.1 - p.2) = (∑' v, a v) * ∑' w, b w := by
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_of_nonneg ha ha0)
    (summable_norm_of_nonneg hb hb0)]
  exact (antidiagEquiv G).tsum_eq fun q ↦ a q.1 * b q.2

variable {ω : SubmulWeight G} {g : G → G → ℂ} {c c' : G → ℝ} {k l m : G → Matrix n n ℂ}

theorem norm_tconv_term_le (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, 0 ≤ c' v)
    (hg : ∀ v w, ‖g v w‖ ≤ c v * c' w) (u v : G) :
    ‖g v (u - v) • (k v * l (u - v))‖ ≤
      ω v * (c v * ‖k v‖) * (ω (u - v) * (c' (u - v) * ‖l (u - v)‖)) := by
  rw [norm_smul]
  have h1 : 0 ≤ c v * ‖k v‖ := mul_nonneg (hc v) (norm_nonneg _)
  have h2 : 0 ≤ c' (u - v) * ‖l (u - v)‖ := mul_nonneg (hc' _) (norm_nonneg _)
  calc ‖g v (u - v)‖ * ‖k v * l (u - v)‖
      ≤ (c v * c' (u - v)) * (‖k v‖ * ‖l (u - v)‖) :=
        mul_le_mul (hg _ _) (norm_mul_le _ _) (norm_nonneg _) (mul_nonneg (hc _) (hc' _))
    _ = (c v * ‖k v‖) * (c' (u - v) * ‖l (u - v)‖) := by ring
    _ ≤ ω v * (c v * ‖k v‖) * (ω (u - v) * (c' (u - v) * ‖l (u - v)‖)) :=
        mul_le_mul (le_mul_of_one_le_left h1 (ω.one_le v))
          (le_mul_of_one_le_left h2 (ω.one_le _)) h2 (mul_nonneg (ω.nonneg v) h1)

/-- The terms of a twisted convolution are summable. -/
theorem summable_tconv_term (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, 0 ≤ c' v)
    (hg : ∀ v w, ‖g v w‖ ≤ c v * c' w) (hk : Summable fun v ↦ ω v * (c v * ‖k v‖))
    (hl : Summable fun v ↦ ω v * (c' v * ‖l v‖)) (u : G) :
    Summable fun v ↦ g v (u - v) • (k v * l (u - v)) :=
  Summable.of_norm_bounded ((summable_mul_sub hk hl
    (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc v) (norm_nonneg _)))
    (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc' v) (norm_nonneg _)))).prod_factor u)
    fun v ↦ norm_tconv_term_le hc hc' hg u v

/-- **The pointwise weighted bound of a twisted convolution.** -/
theorem norm_tconv_le (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, 0 ≤ c' v)
    (hg : ∀ v w, ‖g v w‖ ≤ c v * c' w) (hk : Summable fun v ↦ ω v * (c v * ‖k v‖))
    (hl : Summable fun v ↦ ω v * (c' v * ‖l v‖)) (u : G) :
    ω u * ‖tconv g k l u‖ ≤
      ∑' v, ω v * (c v * ‖k v‖) * (ω (u - v) * (c' (u - v) * ‖l (u - v)‖)) := by
  have hs := (summable_mul_sub hk hl
    (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc v) (norm_nonneg _)))
    (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc' v) (norm_nonneg _)))).prod_factor u
  have hn : Summable fun v ↦ ‖g v (u - v) • (k v * l (u - v))‖ :=
    Summable.of_nonneg_of_le (fun v ↦ norm_nonneg _)
      (fun v ↦ norm_tconv_term_le hc hc' hg u v) hs
  calc ω u * ‖tconv g k l u‖ ≤ ω u * ∑' v, ‖g v (u - v) • (k v * l (u - v))‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (ω.nonneg u)
    _ = ∑' v, ω u * ‖g v (u - v) • (k v * l (u - v))‖ := (hn.tsum_mul_left _).symm
    _ ≤ _ := by
        refine Summable.tsum_le_tsum (fun v ↦ ?_) (hn.mul_left _) hs
        have h1 : 0 ≤ c v * ‖k v‖ := mul_nonneg (hc v) (norm_nonneg _)
        have h2 : 0 ≤ c' (u - v) * ‖l (u - v)‖ := mul_nonneg (hc' _) (norm_nonneg _)
        rw [norm_smul]
        calc ω u * (‖g v (u - v)‖ * ‖k v * l (u - v)‖)
            ≤ (ω v * ω (u - v)) * ((c v * ‖k v‖) * (c' (u - v) * ‖l (u - v)‖)) := by
              refine mul_le_mul (ω.le_mul_sub u v) ?_ (by positivity)
                (mul_nonneg (ω.nonneg _) (ω.nonneg _))
              calc ‖g v (u - v)‖ * ‖k v * l (u - v)‖
                  ≤ (c v * c' (u - v)) * (‖k v‖ * ‖l (u - v)‖) :=
                    mul_le_mul (hg _ _) (norm_mul_le _ _) (norm_nonneg _)
                      (mul_nonneg (hc _) (hc' _))
                _ = _ := by ring
          _ = _ := by ring

/-- **The twisted convolution is `ω`-summable.** -/
theorem summable_tconv (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, 0 ≤ c' v)
    (hg : ∀ v w, ‖g v w‖ ≤ c v * c' w) (hk : Summable fun v ↦ ω v * (c v * ‖k v‖))
    (hl : Summable fun v ↦ ω v * (c' v * ‖l v‖)) :
    Summable fun u ↦ ω u * ‖tconv g k l u‖ :=
  Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (ω.nonneg u) (norm_nonneg _))
    (norm_tconv_le hc hc' hg hk hl) (summable_mul_sub hk hl
      (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc v) (norm_nonneg _)))
      (fun v ↦ mul_nonneg (ω.nonneg v) (mul_nonneg (hc' v) (norm_nonneg _)))).prod

/-- **The weighted norm of a twisted convolution is submultiplicative**:
`∑_u ω(u) ‖(k ⋆_g l)(u)‖ ≤ (∑ ω c ‖k‖) (∑ ω c' ‖l‖)` when `‖g(v, w)‖ ≤ c(v) c'(w)`. -/
theorem tsum_tconv_le (hc : ∀ v, 0 ≤ c v) (hc' : ∀ v, 0 ≤ c' v)
    (hg : ∀ v w, ‖g v w‖ ≤ c v * c' w) (hk : Summable fun v ↦ ω v * (c v * ‖k v‖))
    (hl : Summable fun v ↦ ω v * (c' v * ‖l v‖)) :
    ∑' u, ω u * ‖tconv g k l u‖ ≤
      (∑' v, ω v * (c v * ‖k v‖)) * ∑' w, ω w * (c' w * ‖l w‖) := by
  have h0 (v : G) : 0 ≤ ω v * (c v * ‖k v‖) :=
    mul_nonneg (ω.nonneg v) (mul_nonneg (hc v) (norm_nonneg _))
  have h0' (v : G) : 0 ≤ ω v * (c' v * ‖l v‖) :=
    mul_nonneg (ω.nonneg v) (mul_nonneg (hc' v) (norm_nonneg _))
  have hF := summable_mul_sub hk hl h0 h0'
  calc ∑' u, ω u * ‖tconv g k l u‖
      ≤ ∑' u, ∑' v, ω v * (c v * ‖k v‖) * (ω (u - v) * (c' (u - v) * ‖l (u - v)‖)) :=
        Summable.tsum_le_tsum (norm_tconv_le hc hc' hg hk hl) (summable_tconv hc hc' hg hk hl)
          hF.prod
    _ = ∑' p : G × G, ω p.2 * (c p.2 * ‖k p.2‖) *
          (ω (p.1 - p.2) * (c' (p.1 - p.2) * ‖l (p.1 - p.2)‖)) := hF.tsum_prod.symm
    _ = _ := tsum_mul_sub hk hl h0 h0'

theorem wSummable_iff_one (k : G → Matrix n n ℂ) :
    WSummable ω k ↔ Summable fun v ↦ ω v * ((fun _ ↦ (1 : ℝ)) v * ‖k v‖) := by
  simp only [one_mul, WSummable]

theorem tsum_one_mul (k : G → Matrix n n ℂ) :
    ∑' v, ω v * ((fun _ ↦ (1 : ℝ)) v * ‖k v‖) = ∑' v, ω v * ‖k v‖ := by
  simp only [one_mul]

/-- The terms of a twisted convolution with a contractive phase are summable. -/
theorem summable_tconv_term_of_norm_le_one (hg : ∀ v w, ‖g v w‖ ≤ 1) (hk : WSummable ω k)
    (hl : WSummable ω l) (u : G) : Summable fun v ↦ g v (u - v) • (k v * l (u - v)) :=
  summable_tconv_term (c := fun _ ↦ 1) (c' := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun v w ↦ (hg v w).trans (by norm_num))
    ((wSummable_iff_one k).1 hk) ((wSummable_iff_one l).1 hl) u

/-- A twisted convolution of `ω`-summable kernels with a contractive phase is `ω`-summable. -/
theorem WSummable.tconv (hg : ∀ v w, ‖g v w‖ ≤ 1) (hk : WSummable ω k) (hl : WSummable ω l) :
    WSummable ω (tconv g k l) :=
  summable_tconv (c := fun _ ↦ 1) (c' := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun v w ↦ (hg v w).trans (by norm_num))
    ((wSummable_iff_one k).1 hk) ((wSummable_iff_one l).1 hl)

/-- **The submultiplicative bound** for a contractive phase. -/
theorem tsum_tconv_le_of_norm_le_one (hg : ∀ v w, ‖g v w‖ ≤ 1) (hk : WSummable ω k)
    (hl : WSummable ω l) :
    ∑' u, ω u * ‖tconv g k l u‖ ≤ (∑' v, ω v * ‖k v‖) * ∑' w, ω w * ‖l w‖ := by
  have := tsum_tconv_le (ω := ω) (c := fun _ ↦ 1) (c' := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) (fun v w ↦ (hg v w).trans (by norm_num))
    ((wSummable_iff_one k).1 hk) ((wSummable_iff_one l).1 hl)
  rwa [tsum_one_mul, tsum_one_mul] at this

theorem tconv_add_left (hg : ∀ v w, ‖g v w‖ ≤ 1) {k' : G → Matrix n n ℂ} (hk : WSummable ω k)
    (hk' : WSummable ω k') (hl : WSummable ω l) :
    tconv g (k + k') l = tconv g k l + tconv g k' l := by
  funext u
  simp only [tconv, Pi.add_apply, add_mul, smul_add]
  exact (summable_tconv_term_of_norm_le_one hg hk hl u).tsum_add
    (summable_tconv_term_of_norm_le_one hg hk' hl u)

theorem tconv_add_right (hg : ∀ v w, ‖g v w‖ ≤ 1) {l' : G → Matrix n n ℂ} (hk : WSummable ω k)
    (hl : WSummable ω l) (hl' : WSummable ω l') :
    tconv g k (l + l') = tconv g k l + tconv g k l' := by
  funext u
  simp only [tconv, Pi.add_apply, mul_add, smul_add]
  exact (summable_tconv_term_of_norm_le_one hg hk hl u).tsum_add
    (summable_tconv_term_of_norm_le_one hg hk hl' u)

omit [DecidableEq n] in
theorem tconv_zero_left (g : G → G → ℂ) (l : G → Matrix n n ℂ) : tconv g 0 l = 0 := by
  funext u
  simp [tconv]

omit [DecidableEq n] in
theorem tconv_zero_right (g : G → G → ℂ) (k : G → Matrix n n ℂ) : tconv g k 0 = 0 := by
  funext u
  simp [tconv]

/-- `δ₀` is a left unit when `g(0, w) = 1`. -/
theorem tconv_single_left (hg : ∀ w, g 0 w = 1) (l : G → Matrix n n ℂ) :
    tconv g ⇑(Finsupp.single 0 1) l = l := by
  classical
  funext u
  rw [tconv, tsum_eq_single 0 fun v hv ↦ by simp [Ne.symm hv]]
  simp [hg]

/-- `δ₀` is a right unit when `g(v, 0) = 1`. -/
theorem tconv_single_right (hg : ∀ v, g v 0 = 1) (k : G → Matrix n n ℂ) :
    tconv g k ⇑(Finsupp.single 0 1) = k := by
  classical
  funext u
  rw [tconv, tsum_eq_single u fun v hv ↦ by simp [sub_eq_zero, Ne.symm hv]]
  simp [hg]

/-- **Associativity of the twisted convolution** for a contractive `2`-cocycle `g`:
`g(a, b) g(a + b, c) = g(b, c) g(a, b + c)`. -/
theorem tconv_assoc (hg : ∀ v w, ‖g v w‖ ≤ 1)
    (hcoc : ∀ a b c, g a b * g (a + b) c = g b c * g a (b + c)) (hk : WSummable ω k)
    (hl : WSummable ω l) (hm : WSummable ω m) :
    tconv g (tconv g k l) m = tconv g k (tconv g l m) := by
  funext u
  set F : G → G → Matrix n n ℂ :=
    fun x v ↦ (g x (u - x) * g v (x - v)) • (k v * l (x - v) * m (u - x)) with hFdef
  -- a bound of `m`
  set Mm := ∑' w, ω w * ‖m w‖
  have hmle (w : G) : ‖m w‖ ≤ Mm :=
    (le_mul_of_one_le_left (norm_nonneg _) (ω.one_le w)).trans
      (hm.le_tsum w fun w _ ↦ mul_nonneg (ω.nonneg w) (norm_nonneg _))
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded ((summable_mul_sub hk hl
      (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
      (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))).mul_right Mm) fun p ↦ ?_
    simp only [Function.uncurry, hFdef]
    rw [norm_smul, norm_mul]
    have h1 : ‖g p.1 (u - p.1)‖ * ‖g p.2 (p.1 - p.2)‖ ≤ 1 := by
      simpa using mul_le_mul (hg p.1 (u - p.1)) (hg p.2 (p.1 - p.2)) (norm_nonneg _) zero_le_one
    have h2 : ‖k p.2 * l (p.1 - p.2) * m (u - p.1)‖ ≤
        ω p.2 * ‖k p.2‖ * (ω (p.1 - p.2) * ‖l (p.1 - p.2)‖) * Mm := by
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hmle _) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (ω.nonneg _) (norm_nonneg _))
          (mul_nonneg (ω.nonneg _) (norm_nonneg _)))
      exact mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (ω.one_le _))
        (le_mul_of_one_le_left (norm_nonneg _) (ω.one_le _)) (norm_nonneg _)
        (mul_nonneg (ω.nonneg _) (norm_nonneg _))
    calc ‖g p.1 (u - p.1)‖ * ‖g p.2 (p.1 - p.2)‖ * ‖k p.2 * l (p.1 - p.2) * m (u - p.1)‖
        ≤ 1 * ‖k p.2 * l (p.1 - p.2) * m (u - p.1)‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2
  have hL : tconv g (tconv g k l) m u = ∑' x, ∑' v, F x v := by
    simp only [tconv]
    refine tsum_congr fun x ↦ ?_
    have hs := summable_tconv_term_of_norm_le_one hg hk hl x
    rw [← hs.tsum_mul_right, ← (hs.mul_right _).tsum_const_smul]
    refine tsum_congr fun v ↦ ?_
    simp only [hFdef, smul_mul_assoc, smul_smul]
  have hR : tconv g k (tconv g l m) u = ∑' v, ∑' x, F x v := by
    simp only [tconv]
    refine tsum_congr fun v ↦ ?_
    have hs := summable_tconv_term_of_norm_le_one hg hl hm (u - v)
    rw [← hs.tsum_mul_left, ← (hs.mul_left _).tsum_const_smul]
    refine ((Equiv.subRight v).tsum_eq fun y ↦ g v (u - v) • (k v *
      (g y (u - v - y) • (l y * m (u - v - y))))).symm.trans (tsum_congr fun x ↦ ?_)
    simp only [Equiv.subRight_apply, hFdef, sub_sub_sub_cancel_right, mul_smul_comm, smul_smul,
      mul_assoc]
    congr 1
    have h := hcoc v (x - v) (u - x)
    rw [add_sub_cancel, show x - v + (u - x) = u - v by abel] at h
    rw [mul_comm (g x (u - x)), h, mul_comm]
  rw [hL, hR]
  exact (hF.tsum_comm).symm

omit [DecidableEq n] in
/-- A twisted convolution with a finitely supported left factor is a finite sum. -/
theorem tconv_finsupp_left (g : G → G → ℂ) (k : G →₀ Matrix n n ℂ) (l : G → Matrix n n ℂ)
    (u : G) : tconv g ⇑k l u = ∑ v ∈ k.support, g v (u - v) • (k v * l (u - v)) :=
  tsum_eq_sum fun v hv ↦ by simp [Finsupp.notMem_support_iff.1 hv]

omit [DecidableEq n] in
/-- A twisted convolution with a finitely supported right factor is a finite sum. -/
theorem tconv_finsupp_right (g : G → G → ℂ) (k : G → Matrix n n ℂ) (l : G →₀ Matrix n n ℂ)
    (u : G) : tconv g k ⇑l u = ∑ w ∈ l.support, g (u - w) w • (k (u - w) * l w) := by
  have e : tconv g k ⇑l u =
      ∑' v, (fun w ↦ g (u - w) w • (k (u - w) * l w)) (Equiv.subLeft u v) := by
    simp only [tconv, Equiv.subLeft_apply, sub_sub_cancel]
  rw [e]
  refine ((Equiv.subLeft u).tsum_eq fun w ↦ g (u - w) w • (k (u - w) * l w)).trans ?_
  exact tsum_eq_sum fun w hw ↦ by simp [Finsupp.notMem_support_iff.1 hw]

theorem tconv_sub_phase {g' : G → G → ℂ} (hg : ∀ v w, ‖g v w‖ ≤ 1)
    (hg' : ∀ v w, ‖g' v w‖ ≤ 1) (hk : WSummable ω k) (hl : WSummable ω l) :
    tconv g k l - tconv g' k l = tconv (fun v w ↦ g v w - g' v w) k l := by
  funext u
  simp only [tconv, Pi.sub_apply, sub_smul]
  exact ((summable_tconv_term_of_norm_le_one hg hk hl u).tsum_sub
    (summable_tconv_term_of_norm_le_one hg' hk hl u)).symm

theorem WSummable.summable (hk : WSummable ω k) : Summable fun v ↦ ω v * ‖k v‖ :=
  hk

theorem WSummable.of_norm_le (hk : WSummable ω k) (h : ∀ v, ‖l v‖ ≤ ‖k v‖) : WSummable ω l :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
    (fun v ↦ mul_le_mul_of_nonneg_left (h v) (ω.nonneg v)) hk

theorem WSummable.zero : WSummable ω (0 : G → Matrix n n ℂ) := by
  simp [WSummable]

theorem WSummable.add (hk : WSummable ω k) (hl : WSummable ω l) : WSummable ω (k + l) :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
    (fun v ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le (k v) (l v)) (ω.nonneg v))
    (Summable.add hk hl)

theorem WSummable.neg (hk : WSummable ω k) : WSummable ω (-k) :=
  hk.of_norm_le fun v ↦ by simp

theorem WSummable.sub (hk : WSummable ω k) (hl : WSummable ω l) : WSummable ω (k - l) := by
  simpa [sub_eq_add_neg] using hk.add hl.neg

theorem WSummable.nsmul (hk : WSummable ω k) (N : ℕ) : WSummable ω (N • k) :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
    (fun v ↦ by
      calc ω v * ‖(N • k) v‖ ≤ ω v * (N * ‖k v‖) :=
            mul_le_mul_of_nonneg_left norm_nsmul_le (ω.nonneg v)
        _ = N * (ω v * ‖k v‖) := by ring) (hk.summable.mul_left (N : ℝ))

theorem WSummable.zsmul (hk : WSummable ω k) (N : ℤ) : WSummable ω (N • k) :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
    (fun v ↦ by
      calc ω v * ‖(N • k) v‖ ≤ ω v * (‖N‖ * ‖k v‖) :=
            mul_le_mul_of_nonneg_left (norm_zsmul_le N (k v)) (ω.nonneg v)
        _ = ‖N‖ * (ω v * ‖k v‖) := by ring) (hk.summable.mul_left ‖N‖)

theorem WSummable.smul (hk : WSummable ω k) (c : ℂ) : WSummable ω (c • k) :=
  Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
    (fun v ↦ le_of_eq (by rw [Pi.smul_apply, norm_smul]; ring)) (hk.summable.mul_left ‖c‖)

theorem tconv_smul_left (hg : ∀ v w, ‖g v w‖ ≤ 1) (hk : WSummable ω k) (hl : WSummable ω l)
    (c : ℂ) : tconv g (c • k) l = c • tconv g k l := by
  funext u
  simp only [tconv, Pi.smul_apply, smul_mul_assoc, smul_comm (g _ _) c]
  exact (summable_tconv_term_of_norm_le_one hg hk hl u).tsum_const_smul c

theorem tconv_smul_right (hg : ∀ v w, ‖g v w‖ ≤ 1) (hk : WSummable ω k) (hl : WSummable ω l)
    (c : ℂ) : tconv g k (c • l) = c • tconv g k l := by
  funext u
  simp only [tconv, Pi.smul_apply, mul_smul_comm, smul_comm (g _ _) c]
  exact (summable_tconv_term_of_norm_le_one hg hk hl u).tsum_const_smul c

theorem wSummable_finsupp (k : G →₀ Matrix n n ℂ) : WSummable ω ⇑k :=
  summable_of_ne_finset_zero (s := k.support) fun v hv ↦ by
    simp [Finsupp.notMem_support_iff.1 hv]

end Conv

/-! ### The phase as a `2`-cocycle -/

section Phase

variable {G : Type*} [AddCommGroup G]

theorem phase_zero_left (θ : G →+ G →+ ℝ) (w : G) : phase θ 0 w = 1 := by
  simp [phase]

theorem phase_zero_right (θ : G →+ G →+ ℝ) (v : G) : phase θ v 0 = 1 := by
  simp [phase]

/-- **The phase is a `2`-cocycle**: `e^{iθ(a,b)} e^{iθ(a+b,c)} = e^{iθ(b,c)} e^{iθ(a,b+c)}`. -/
theorem phase_cocycle (θ : G →+ G →+ ℝ) (a b c : G) :
    phase θ a b * phase θ (a + b) c = phase θ b c * phase θ a (b + c) := by
  have h : θ a b + θ (a + b) c = θ b c + θ a (b + c) := by
    simp only [map_add, AddMonoidHom.add_apply]
    ring
  rw [phase_mul_phase, phase_mul_phase, h]

theorem norm_phase_le_one (θ : G →+ G →+ ℝ) (v w : G) : ‖phase θ v w‖ ≤ 1 :=
  (norm_phase θ v w).le

end Phase

/-! ### The weighted twisted `ℓ¹` algebra -/

section Algebra

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The weighted twisted `ℓ¹` algebra** `ℓ¹_ω(G, Matrix n n ℂ)`: the `ω`-summable reduced
kernels, with the twisted convolution of phase `e^{iθ}` as product. -/
@[ext]
structure TwistedL1 (ω : SubmulWeight G) (θ : G →+ G →+ ℝ) (n : Type*) [Fintype n]
    [DecidableEq n] where
  /-- The reduced kernel. -/
  kernel : G → Matrix n n ℂ
  wSummable : WSummable ω kernel

namespace TwistedL1

variable {ω : SubmulWeight G} {θ : G →+ G →+ ℝ}

instance : Zero (TwistedL1 ω θ n) :=
  ⟨⟨0, WSummable.zero⟩⟩

instance : Add (TwistedL1 ω θ n) :=
  ⟨fun x y ↦ ⟨x.kernel + y.kernel, x.wSummable.add y.wSummable⟩⟩

instance : Neg (TwistedL1 ω θ n) :=
  ⟨fun x ↦ ⟨-x.kernel, x.wSummable.neg⟩⟩

instance : Sub (TwistedL1 ω θ n) :=
  ⟨fun x y ↦ ⟨x.kernel - y.kernel, x.wSummable.sub y.wSummable⟩⟩

instance : SMul ℕ (TwistedL1 ω θ n) :=
  ⟨fun N x ↦ ⟨N • x.kernel, x.wSummable.nsmul N⟩⟩

instance : SMul ℤ (TwistedL1 ω θ n) :=
  ⟨fun N x ↦ ⟨N • x.kernel, x.wSummable.zsmul N⟩⟩

theorem kernel_injective : Function.Injective (kernel : TwistedL1 ω θ n → G → Matrix n n ℂ) :=
  fun _ _ h ↦ TwistedL1.ext h

instance : AddCommGroup (TwistedL1 ω θ n) :=
  kernel_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[simp] theorem kernel_zero : (0 : TwistedL1 ω θ n).kernel = 0 :=
  rfl

@[simp] theorem kernel_add (x y : TwistedL1 ω θ n) : (x + y).kernel = x.kernel + y.kernel :=
  rfl

@[simp] theorem kernel_neg (x : TwistedL1 ω θ n) : (-x).kernel = -x.kernel :=
  rfl

@[simp] theorem kernel_sub (x y : TwistedL1 ω θ n) : (x - y).kernel = x.kernel - y.kernel :=
  rfl

/-- The kernel as an additive map. -/
def kernelHom : TwistedL1 ω θ n →+ G → Matrix n n ℂ where
  toFun := kernel
  map_zero' := rfl
  map_add' _ _ := rfl

theorem kernel_sum {β : Type*} (S : Finset β) (x : β → TwistedL1 ω θ n) :
    (∑ b ∈ S, x b).kernel = ∑ b ∈ S, (x b).kernel :=
  map_sum (kernelHom (ω := ω) (θ := θ)) x S

theorem memℓp_weighted (x : TwistedL1 ω θ n) :
    Memℓp (fun v ↦ ((ω v : ℝ) : ℂ) • x.kernel v) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine x.wSummable.congr fun v ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ω.nonneg v)]

/-- The weighted kernel `v ↦ ω(v) k(v)`, an element of `ℓ¹`. -/
noncomputable def toLp : TwistedL1 ω θ n →+ lp (fun _ : G ↦ Matrix n n ℂ) 1 where
  toFun x := ⟨fun v ↦ ((ω v : ℝ) : ℂ) • x.kernel v, memℓp_weighted x⟩
  map_zero' := lp.ext <| funext fun v ↦ smul_zero (((ω v : ℝ) : ℂ))
  map_add' x y := lp.ext <| funext fun v ↦ smul_add (((ω v : ℝ) : ℂ)) (x.kernel v) (y.kernel v)

theorem toLp_apply (x : TwistedL1 ω θ n) (v : G) :
    (toLp x : G → Matrix n n ℂ) v = ((ω v : ℝ) : ℂ) • x.kernel v :=
  rfl

theorem norm_toLp (x : TwistedL1 ω θ n) : ‖toLp x‖ = ∑' v, ω v * ‖x.kernel v‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  refine tsum_congr fun v ↦ ?_
  rw [toLp_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (ω.nonneg v)]

theorem toLp_injective : Function.Injective (toLp : TwistedL1 ω θ n → _) := by
  intro x y h
  refine TwistedL1.ext (funext fun v ↦ ?_)
  have h' := congrArg (fun f : lp (fun _ : G ↦ Matrix n n ℂ) 1 ↦ (f : G → Matrix n n ℂ) v) h
  simp only [toLp_apply] at h'
  exact smul_right_injective _ (ofReal_ne_zero.2 (ω.pos v).ne') h'

theorem toLp_surjective : Function.Surjective (toLp : TwistedL1 ω θ n → _) := by
  intro f
  have hf : Summable fun v ↦ ‖f v‖ := by
    have h := lp.memℓp f
    rw [memℓp_gen_iff (by simp)] at h
    simpa using h
  refine ⟨⟨fun v ↦ (((ω v)⁻¹ : ℝ) : ℂ) • f v, hf.congr fun v ↦ ?_⟩, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (ω.nonneg v)),
      ← mul_assoc, mul_inv_cancel₀ (ω.pos v).ne', one_mul]
  · refine lp.ext (funext fun v ↦ ?_)
    rw [toLp_apply, smul_smul, ← ofReal_mul, mul_inv_cancel₀ (ω.pos v).ne', ofReal_one, one_smul]

noncomputable instance : NormedAddCommGroup (TwistedL1 ω θ n) :=
  NormedAddCommGroup.induced _ _ (toLp : TwistedL1 ω θ n →+ _) toLp_injective

/-- **The norm is the weighted `ℓ¹` norm** `∑_v ω(v) ‖k(v)‖`. -/
theorem norm_def (x : TwistedL1 ω θ n) : ‖x‖ = ∑' v, ω v * ‖x.kernel v‖ :=
  norm_toLp x

instance : CompleteSpace (TwistedL1 ω θ n) :=
  (IsometryEquiv.mk (Equiv.ofBijective _ ⟨toLp_injective, toLp_surjective⟩)
    (Isometry.of_dist_eq fun _ _ ↦ rfl)).completeSpace

noncomputable instance : One (TwistedL1 ω θ n) :=
  ⟨⟨⇑(Finsupp.single 0 (1 : Matrix n n ℂ)), wSummable_finsupp _⟩⟩

noncomputable instance : Mul (TwistedL1 ω θ n) :=
  ⟨fun x y ↦ ⟨tconv (phase θ) x.kernel y.kernel,
    x.wSummable.tconv (norm_phase_le_one θ) y.wSummable⟩⟩

@[simp] theorem kernel_one : (1 : TwistedL1 ω θ n).kernel = ⇑(Finsupp.single 0 1) :=
  rfl

@[simp] theorem kernel_mul (x y : TwistedL1 ω θ n) :
    (x * y).kernel = tconv (phase θ) x.kernel y.kernel :=
  rfl

noncomputable instance : Ring (TwistedL1 ω θ n) :=
  { (inferInstance : AddCommGroup (TwistedL1 ω θ n)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun x y z ↦ TwistedL1.ext (tconv_assoc (norm_phase_le_one θ) (phase_cocycle θ)
      x.wSummable y.wSummable z.wSummable)
    one_mul := fun x ↦ TwistedL1.ext (tconv_single_left (phase_zero_left θ) _)
    mul_one := fun x ↦ TwistedL1.ext (tconv_single_right (phase_zero_right θ) _)
    left_distrib := fun x y z ↦ TwistedL1.ext (tconv_add_right (norm_phase_le_one θ)
      x.wSummable y.wSummable z.wSummable)
    right_distrib := fun x y z ↦ TwistedL1.ext (tconv_add_left (norm_phase_le_one θ)
      x.wSummable y.wSummable z.wSummable)
    zero_mul := fun x ↦ TwistedL1.ext (tconv_zero_left _ _)
    mul_zero := fun x ↦ TwistedL1.ext (tconv_zero_right _ _) }

/-- **The weighted twisted `ℓ¹` algebra is a Banach algebra.** -/
noncomputable instance : NormedRing (TwistedL1 ω θ n) :=
  { (inferInstance : NormedAddCommGroup (TwistedL1 ω θ n)),
    (inferInstance : Ring (TwistedL1 ω θ n)) with
    norm_mul_le := fun x y ↦ by
      rw [norm_def, norm_def, norm_def]
      exact tsum_tconv_le_of_norm_le_one (norm_phase_le_one θ) x.wSummable y.wSummable }

instance : SMul ℂ (TwistedL1 ω θ n) :=
  ⟨fun c x ↦ ⟨c • x.kernel, x.wSummable.smul c⟩⟩

@[simp] theorem kernel_smul (c : ℂ) (x : TwistedL1 ω θ n) : (c • x).kernel = c • x.kernel :=
  rfl

noncomputable instance : Module ℂ (TwistedL1 ω θ n) :=
  kernel_injective.module ℂ kernelHom fun _ _ ↦ rfl

noncomputable instance : NormedSpace ℂ (TwistedL1 ω θ n) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, ← tsum_mul_left]
    refine le_of_eq (tsum_congr fun v ↦ ?_)
    rw [kernel_smul, Pi.smul_apply, norm_smul]
    ring

instance : IsScalarTower ℂ (TwistedL1 ω θ n) (TwistedL1 ω θ n) :=
  ⟨fun c x y ↦ TwistedL1.ext (tconv_smul_left (norm_phase_le_one θ) x.wSummable y.wSummable c)⟩

instance : SMulCommClass ℂ (TwistedL1 ω θ n) (TwistedL1 ω θ n) :=
  ⟨fun c x y ↦ TwistedL1.ext
    (tconv_smul_right (norm_phase_le_one θ) x.wSummable y.wSummable c).symm⟩

/-- A finitely supported kernel as an element of the algebra. -/
def ofFinsupp (k : G →₀ Matrix n n ℂ) : TwistedL1 ω θ n :=
  ⟨⇑k, wSummable_finsupp k⟩

@[simp] theorem kernel_ofFinsupp (k : G →₀ Matrix n n ℂ) :
    (ofFinsupp k : TwistedL1 ω θ n).kernel = ⇑k :=
  rfl

theorem norm_ofFinsupp (k : G →₀ Matrix n n ℂ) :
    ‖(ofFinsupp k : TwistedL1 ω θ n)‖ = ∑ v ∈ k.support, ω v * ‖k v‖ := by
  rw [norm_def]
  exact tsum_eq_sum fun v hv ↦ by simp [Finsupp.notMem_support_iff.1 hv]

theorem norm_ofFinsupp_single (v : G) (A : Matrix n n ℂ) :
    ‖(ofFinsupp (Finsupp.single v A) : TwistedL1 ω θ n)‖ = ω v * ‖A‖ := by
  classical
  rw [norm_def, tsum_eq_single v fun w hw ↦ by simp [Ne.symm hw]]
  simp

theorem ofFinsupp_sub (k l : G →₀ Matrix n n ℂ) :
    (ofFinsupp (k - l) : TwistedL1 ω θ n) = ofFinsupp k - ofFinsupp l :=
  TwistedL1.ext (by simp)

theorem ofFinsupp_sum {β : Type*} (S : Finset β) (k : β → G →₀ Matrix n n ℂ) :
    (ofFinsupp (∑ b ∈ S, k b) : TwistedL1 ω θ n) = ∑ b ∈ S, ofFinsupp (k b) :=
  TwistedL1.ext (by rw [kernel_sum]; simp)

theorem norm_one_eq : ‖(1 : TwistedL1 ω θ n)‖ = ω 0 * ‖(1 : Matrix n n ℂ)‖ :=
  norm_ofFinsupp_single 0 1

theorem ofFinsupp_add (k l : G →₀ Matrix n n ℂ) :
    (ofFinsupp (k + l) : TwistedL1 ω θ n) = ofFinsupp k + ofFinsupp l :=
  TwistedL1.ext (by simp)

theorem ofFinsupp_smul (c : ℂ) (k : G →₀ Matrix n n ℂ) :
    (ofFinsupp (c • k) : TwistedL1 ω θ n) = c • ofFinsupp k :=
  TwistedL1.ext (by simp)

/-- The kernel at a point is bounded by the norm. -/
theorem norm_kernel_le (x : TwistedL1 ω θ n) (v : G) : ‖x.kernel v‖ ≤ ‖x‖ := by
  rw [norm_def]
  exact (le_mul_of_one_le_left (norm_nonneg _) (ω.one_le v)).trans
    (x.wSummable.summable.le_tsum v fun w _ ↦ mul_nonneg (ω.nonneg w) (norm_nonneg _))

/-- A kernel as an element of the algebra (`0` if it is not `ω`-summable). -/
noncomputable def ofKernel (x : G → Matrix n n ℂ) : TwistedL1 ω θ n := by
  classical
  exact if h : WSummable ω x then ⟨x, h⟩ else 0

theorem kernel_ofKernel {x : G → Matrix n n ℂ} (hx : WSummable ω x) :
    (ofKernel x : TwistedL1 ω θ n).kernel = x := by
  classical
  simp [ofKernel, hx]

theorem norm_ofKernel {x : G → Matrix n n ℂ} (hx : WSummable ω x) :
    ‖(ofKernel x : TwistedL1 ω θ n)‖ = ∑' v, ω v * ‖x v‖ := by
  rw [norm_def, kernel_ofKernel hx]

end TwistedL1

end Algebra

/-! ### The inverse for small field -/

/-- **A two-sided unit criterion**: if `x y` and `y x` are units, so is `x`. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {R : Type*} [Monoid R] {x y : R}
    (h₁ : IsUnit (x * y)) (h₂ : IsUnit (y * x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have hr : x * (y * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have hl : (↑w⁻¹ * y) * x = 1 := by rw [mul_assoc, ← hw, Units.inv_mul]
  have he : ↑w⁻¹ * y = y * ↑u⁻¹ := by
    calc ↑w⁻¹ * y = ↑w⁻¹ * y * (x * (y * ↑u⁻¹)) := by rw [hr, mul_one]
      _ = (↑w⁻¹ * y * x) * (y * ↑u⁻¹) := by simp only [mul_assoc]
      _ = y * ↑u⁻¹ := by rw [hl, one_mul]
  exact ⟨⟨x, y * ↑u⁻¹, hr, by rw [← he, hl]⟩, rfl⟩

theorem ringInverse_eq_mul_ringInverse_mul {R : Type*} [MonoidWithZero R] {x y : R}
    (hx : IsUnit x) (hxy : IsUnit (x * y)) : Ring.inverse x = y * Ring.inverse (x * y) :=
  calc Ring.inverse x = Ring.inverse x * ((x * y) * Ring.inverse (x * y)) := by
        rw [Ring.mul_inverse_cancel _ hxy, mul_one]
    _ = (Ring.inverse x * x) * y * Ring.inverse (x * y) := by simp only [mul_assoc]
    _ = y * Ring.inverse (x * y) := by rw [Ring.inverse_mul_cancel _ hx, one_mul]

section SmallField

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- The `ℓ¹` length `rad v` is `∑_a |v_a|`. -/
theorem cast_rad (v : ι → ℤ) : (rad v : ℝ) = ∑ a, |(v a : ℝ)| := by
  simp only [rad, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

/-- `|e^{isθ(v, w)} - 1| ≤ |s| ‖Θ‖ |v|₁ |w|₁`. -/
theorem norm_phase_smul_sub_one_le (Θ : ι → ι → ℝ) (s : ℝ) (v w : ι → ℤ) :
    ‖phase (s • intPhase Θ) v w - 1‖ ≤
      |s| * ((∑ a, ∑ b, |Θ a b|) * ∑ a, |(v a : ℝ)|) * ∑ b, |(w b : ℝ)| := by
  have h := norm_exp_I_mul_sub_one_le' (s * intPhase Θ v w)
  simp only [phase, AddMonoidHom.smul_apply, smul_eq_mul]
  rw [mul_comm _ I]
  refine h.trans ?_
  rw [abs_mul]
  calc |s| * |intPhase Θ v w|
      ≤ |s| * ((∑ a, ∑ b, |Θ a b|) * ((∑ a, |(v a : ℝ)|) * ∑ b, |(w b : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [cast_rad, mul_assoc] using abs_intPhase_le Θ v w) (abs_nonneg s)
    _ = _ := by ring

/-- **The inverse kernel convolves `k` to `δ₀`** at zero field (`sum_mul_invKernel`). -/
theorem tconv_one_invKernel {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) :
    tconv (fun _ _ ↦ (1 : ℂ)) ⇑k (invKernel k) = ⇑(Finsupp.single 0 1) := by
  classical
  funext u
  rw [tconv_finsupp_left]
  simp only [one_smul]
  rw [sum_mul_invKernel hk u, Finsupp.single_apply]
  simp [eq_comm]

/-- **`k ⋆ k⁻¹ = δ₀`** from the left (`sum_invKernel_mul`). -/
theorem tconv_invKernel_one {k : (ι → ℤ) →₀ Matrix n n ℂ}
    (hk : ∀ κ, IsUnit (symb k κ).det) :
    tconv (fun _ _ ↦ (1 : ℂ)) (invKernel k) ⇑k = ⇑(Finsupp.single 0 1) := by
  classical
  funext u
  rw [tconv_finsupp_right]
  simp only [one_smul]
  rw [sum_invKernel_mul hk u, Finsupp.single_apply]
  simp [eq_comm]

/-- **The magnetic inverse for small field, with an explicit weight**: if the symbol of an
exponential family `h` is invertible at `s = 0` and `‖k⁻¹(v)‖ ≤ C₁ e^{-ε₁|v|₁}`, then for the
weight `e^{ε₁|v|₁/2}` and `|s| ≤ s₀`, `h(s)` is a unit of the weighted twisted `ℓ¹` algebra of
phase `s θ`, `θ = intPhase Θ`, with a uniformly bounded inverse. The inverse is a Neumann series
around the zero-field inverse kernel `b₀ = k⁻¹`: `‖h(s) ⋆_s b₀ - δ₀‖ ≤ C |s|` and
`‖b₀ ⋆_s h(s) - δ₀‖ ≤ C |s|`. -/
theorem IsExpFamily.exists_isUnit_twisted_of_le (Θ : ι → ι → ℝ)
    {h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hh : IsExpFamily h) {C₁ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (h0 : ∀ κ, IsUnit (symb (h 0) κ).det)
    (hb : ∀ v, ‖invKernel (h 0) v‖ ≤ C₁ * Real.exp (-ε₁ * ∑ a, |(v a : ℝ)|)) :
    ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      IsUnit (TwistedL1.ofFinsupp (h s) : TwistedL1
        (SubmulWeight.expL1 ⟨ε₁ / 2, (half_pos hε₁).le⟩) (s • intPhase Θ) n) ∧
      ‖Ring.inverse (TwistedL1.ofFinsupp (h s) : TwistedL1
        (SubmulWeight.expL1 ⟨ε₁ / 2, (half_pos hε₁).le⟩) (s • intPhase Θ) n)‖ ≤ C := by
  classical
  set b₀ := invKernel (h 0) with hb₀
  set ε : ℝ≥0 := ⟨ε₁ / 2, (half_pos hε₁).le⟩ with hεdef
  set ω := SubmulWeight.expL1 (ι := ι) ε with hω
  set V : (ι → ℤ) → ℝ := fun v ↦ ∑ a, |(v a : ℝ)| with hV
  have hV0 (v : ι → ℤ) : 0 ≤ V v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set MΘ := ∑ a, ∑ b, |Θ a b| with hMΘ
  have hMΘ0 : 0 ≤ MΘ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- moments of `b₀`
  have hmom : Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) ^ 1 * ‖((ω v : ℝ) : ℂ) • b₀ v‖ := by
    refine summable_pow_mul_norm_of_le (C := C₁) (half_pos hε₁) (fun v ↦ ?_) 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ω.nonneg v)]
    calc ω v * ‖b₀ v‖ ≤ ω v * (C₁ * Real.exp (-ε₁ * ∑ a, |(v a : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hb v) (ω.nonneg v)
      _ = C₁ * Real.exp (-(ε₁ / 2) * ∑ a, |(v a : ℝ)|) := by
          have hωv : ω v = Real.exp (ε₁ / 2 * ∑ a, |(v a : ℝ)|) := rfl
          rw [hωv, mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hmom' (v : ι → ℤ) : ‖((ω v : ℝ) : ℂ) • b₀ v‖ = ω v * ‖b₀ v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ω.nonneg v)]
  have hb0w : WSummable ω b₀ :=
    Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _))
      (fun v ↦ by
        rw [← hmom' v, pow_one]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [hV0 v])) hmom
  have hb0m (c : ℝ) (hc : 0 ≤ c) : Summable fun w ↦ ω w * (c * V w * ‖b₀ w‖) := by
    refine Summable.of_nonneg_of_le (fun w ↦ by
        have := hV0 w
        have := ω.nonneg w
        positivity)
      (fun w ↦ ?_) (hmom.mul_left c)
    rw [pow_one, hmom' w]
    have := hV0 w
    have := ω.nonneg w
    have : V w ≤ 1 + ∑ a, |(w a : ℝ)| := by rw [hV]; linarith
    calc ω w * (c * V w * ‖b₀ w‖) = c * (V w * (ω w * ‖b₀ w‖)) := by ring
      _ ≤ c * ((1 + ∑ a, |(w a : ℝ)|) * (ω w * ‖b₀ w‖)) := by gcongr
  have hh0m (c : ℝ) : Summable fun w ↦ ω w * (c * V w * ‖h 0 w‖) :=
    summable_of_ne_finset_zero (s := (h 0).support) fun w hw ↦ by
      simp [Finsupp.notMem_support_iff.1 hw]
  -- the exponential family
  obtain ⟨K, _, α, vk, M, e⟩ := hh
  set L := ∑ k, ω (vk k) * (|α k| * ‖M k‖) with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (ω.nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hdiff (s : ℝ) : h s - h 0 = ∑ k, Finsupp.single (vk k)
      ((exp (I * ((α k * s : ℝ) : ℂ)) - 1) • M k) := by
    rw [e s, e 0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finsupp.single_sub, sub_smul]
    simp
  set Y := ∑' v, ω v * ‖b₀ v‖ with hY
  have hY0 : 0 ≤ Y := tsum_nonneg fun v ↦ mul_nonneg (ω.nonneg v) (norm_nonneg _)
  set K₁ := (∑' w, ω w * (MΘ * V w * ‖h 0 w‖)) * ∑' w, ω w * (1 * V w * ‖b₀ w‖) with hK₁
  set K₂ := (∑' w, ω w * (MΘ * V w * ‖b₀ w‖)) * ∑' w, ω w * (1 * V w * ‖h 0 w‖) with hK₂
  have hK₁0 : 0 ≤ K₁ := mul_nonneg (tsum_nonneg fun w ↦ by
      have := hV0 w; have := ω.nonneg w; positivity)
    (tsum_nonneg fun w ↦ by have := hV0 w; have := ω.nonneg w; positivity)
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (tsum_nonneg fun w ↦ by
      have := hV0 w; have := ω.nonneg w; positivity)
    (tsum_nonneg fun w ↦ by have := hV0 w; have := ω.nonneg w; positivity)
  set M₁ := ‖(1 : Matrix n n ℂ)‖ + 1 with hM₁
  have hM₁0 : 0 < M₁ := by positivity
  set D := L * Y + K₁ + K₂ + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨1 / (2 * M₁ * D), by positivity, Y * (2 * M₁), fun s hs ↦ ?_⟩
  -- the algebra of phase `s θ`
  set x : TwistedL1 ω (s • intPhase Θ) n := TwistedL1.ofFinsupp (h s) with hx
  set x₀ : TwistedL1 ω (s • intPhase Θ) n := TwistedL1.ofFinsupp (h 0) with hx₀
  set y : TwistedL1 ω (s • intPhase Θ) n := ⟨b₀, hb0w⟩ with hy
  have hyn : ‖y‖ = Y := TwistedL1.norm_def y
  have hsD : |s| * D ≤ 1 / (2 * M₁) := by
    calc |s| * D ≤ 1 / (2 * M₁ * D) * D := mul_le_mul_of_nonneg_right hs hD0.le
      _ = 1 / (2 * M₁) := by field_simp
  -- `‖x - x₀‖ ≤ |s| L`
  have hxx₀ : ‖x - x₀‖ ≤ |s| * L := by
    rw [hx, hx₀, ← TwistedL1.ofFinsupp_sub, hdiff, TwistedL1.ofFinsupp_sum, hL, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [TwistedL1.norm_ofFinsupp_single, norm_smul]
    have h1 := norm_exp_I_mul_sub_one_le' (α k * s)
    rw [abs_mul] at h1
    calc ω (vk k) * (‖exp (I * ((α k * s : ℝ) : ℂ)) - 1‖ * ‖M k‖)
        ≤ ω (vk k) * ((|α k| * |s|) * ‖M k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (ω.nonneg _)
      _ = |s| * (ω (vk k) * (|α k| * ‖M k‖)) := by ring
  -- the zero-field identities
  have hone : (1 : TwistedL1 ω (s • intPhase Θ) n).kernel =
      tconv (fun _ _ ↦ (1 : ℂ)) ⇑(h 0) b₀ := (tconv_one_invKernel h0).symm
  have hone' : (1 : TwistedL1 ω (s • intPhase Θ) n).kernel =
      tconv (fun _ _ ↦ (1 : ℂ)) b₀ ⇑(h 0) := (tconv_invKernel_one h0).symm
  have hone_le : ∀ v w : ι → ℤ, ‖(fun _ _ ↦ (1 : ℂ)) v w‖ ≤ 1 := fun _ _ ↦ by simp
  -- `‖x₀ y - 1‖ ≤ |s| K₁`
  have hx₀y : ‖x₀ * y - 1‖ ≤ |s| * K₁ := by
    rw [TwistedL1.norm_def]
    have hk : (x₀ * y - 1).kernel = tconv (fun v w ↦ phase (s • intPhase Θ) v w - 1)
        ⇑(h 0) b₀ := by
      rw [TwistedL1.kernel_sub, TwistedL1.kernel_mul, hone]
      exact tconv_sub_phase (norm_phase_le_one _) hone_le (wSummable_finsupp _) hb0w
    rw [hk]
    have := tsum_tconv_le (ω := ω) (c := fun v ↦ |s| * MΘ * V v) (c' := fun w ↦ 1 * V w)
      (fun v ↦ by have := hV0 v; positivity) (fun v ↦ by have := hV0 v; positivity)
      (fun v w ↦ by
        have := norm_phase_smul_sub_one_le Θ s v w
        simp only [one_mul]
        calc _ ≤ _ := this
          _ = |s| * MΘ * V v * V w := by rw [hV, hMΘ]; ring)
      (by simpa [mul_assoc] using hh0m (|s| * MΘ)) (by simpa using hb0m 1 zero_le_one)
    refine this.trans (le_of_eq ?_)
    rw [hK₁, ← mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun w ↦ by ring
  -- `‖y x₀ - 1‖ ≤ |s| K₂`
  have hyx₀ : ‖y * x₀ - 1‖ ≤ |s| * K₂ := by
    rw [TwistedL1.norm_def]
    have hk : (y * x₀ - 1).kernel = tconv (fun v w ↦ phase (s • intPhase Θ) v w - 1)
        b₀ ⇑(h 0) := by
      rw [TwistedL1.kernel_sub, TwistedL1.kernel_mul, hone']
      exact tconv_sub_phase (norm_phase_le_one _) hone_le hb0w (wSummable_finsupp _)
    rw [hk]
    have := tsum_tconv_le (ω := ω) (c := fun v ↦ |s| * MΘ * V v) (c' := fun w ↦ 1 * V w)
      (fun v ↦ by have := hV0 v; positivity) (fun v ↦ by have := hV0 v; positivity)
      (fun v w ↦ by
        have := norm_phase_smul_sub_one_le Θ s v w
        simp only [one_mul]
        calc _ ≤ _ := this
          _ = |s| * MΘ * V v * V w := by rw [hV, hMΘ]; ring)
      (by simpa [mul_assoc] using hb0m (|s| * MΘ) (by positivity)) (by simpa using hh0m 1)
    refine this.trans (le_of_eq ?_)
    rw [hK₂, ← mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun w ↦ by ring
  -- `x y` and `y x` are close to `1`
  have hxy : ‖x * y - 1‖ ≤ |s| * D := by
    have e1 : x * y - 1 = (x - x₀) * y + (x₀ * y - 1) := by noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    calc ‖(x - x₀) * y‖ + ‖x₀ * y - 1‖ ≤ ‖x - x₀‖ * ‖y‖ + |s| * K₁ :=
          add_le_add (norm_mul_le _ _) hx₀y
      _ ≤ |s| * L * Y + |s| * K₁ := by rw [hyn]; gcongr
      _ ≤ |s| * D := by
          rw [hD]
          nlinarith [abs_nonneg s, mul_nonneg hL0 hY0]
  have hyx : ‖y * x - 1‖ ≤ |s| * D := by
    have e1 : y * x - 1 = y * (x - x₀) + (y * x₀ - 1) := by noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    calc ‖y * (x - x₀)‖ + ‖y * x₀ - 1‖ ≤ ‖y‖ * ‖x - x₀‖ + |s| * K₂ :=
          add_le_add (norm_mul_le _ _) hyx₀
      _ ≤ Y * (|s| * L) + |s| * K₂ := by rw [hyn]; gcongr
      _ ≤ |s| * D := by
          rw [hD]
          nlinarith [abs_nonneg s, mul_nonneg hL0 hY0]
  have h1 : ‖Ring.inverse (1 : TwistedL1 ω (s • intPhase Θ) n)‖ ≤ M₁ := by
    rw [Ring.inverse_one, TwistedL1.norm_one_eq, hω, SubmulWeight.expL1_apply]
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, mul_zero,
      Real.exp_zero, one_mul]
    linarith
  have hsmall (z : TwistedL1 ω (s • intPhase Θ) n) (hz : ‖z - 1‖ ≤ |s| * D) :
      M₁ * ‖z - 1‖ ≤ 1 / 2 := by
    calc M₁ * ‖z - 1‖ ≤ M₁ * (1 / (2 * M₁)) := by gcongr; exact hz.trans hsD
      _ = 1 / 2 := by field_simp
  obtain ⟨hu₁, hn₁⟩ := isUnit_and_norm_ringInverse_le isUnit_one h1 (hsmall _ hxy)
  obtain ⟨hu₂, -⟩ := isUnit_and_norm_ringInverse_le isUnit_one h1 (hsmall _ hyx)
  have hux : IsUnit x := isUnit_of_isUnit_mul_of_isUnit_mul hu₁ hu₂
  refine ⟨hux, ?_⟩
  rw [ringInverse_eq_mul_ringInverse_mul hux hu₁]
  calc ‖y * Ring.inverse (x * y)‖ ≤ ‖y‖ * ‖Ring.inverse (x * y)‖ := norm_mul_le _ _
    _ ≤ Y * (2 * M₁) := by rw [hyn]; gcongr

/-- **The magnetic inverse for small field**: if the symbol of an exponential family `h` is
invertible at `s = 0`, then for some exponential weight `e^{ε|v|₁}` and `|s| ≤ s₀`, `h(s)` is a
unit of the weighted twisted `ℓ¹` algebra of phase `s θ`, with a uniformly bounded inverse. -/
theorem IsExpFamily.exists_isUnit_twisted (Θ : ι → ι → ℝ) {h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ}
    (hh : IsExpFamily h) (h0 : ∀ κ, IsUnit (symb (h 0) κ).det) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      IsUnit (TwistedL1.ofFinsupp (h s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) ∧
      ‖Ring.inverse (TwistedL1.ofFinsupp (h s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)‖ ≤ C := by
  obtain ⟨C₁, ε₁, hε₁, hb⟩ := exists_norm_invKernel_le h0
  obtain ⟨s₀, hs₀, C, H⟩ := hh.exists_isUnit_twisted_of_le Θ hε₁ h0 hb
  exact ⟨⟨ε₁ / 2, (half_pos hε₁).le⟩, NNReal.coe_pos.1 (half_pos hε₁), s₀, hs₀, C, H⟩

/-- **The magnetic inverse kernel for small field**: under the hypotheses of
`IsExpFamily.exists_isUnit_twisted`, for `|s| ≤ s₀` there is an `ε`-exponentially summable kernel
`b`, with weighted norm at most `C`, which is a two-sided inverse of `h(s)` for the twisted
convolution of phase `s θ`. -/
theorem IsExpFamily.exists_twistedInverse (Θ : ι → ι → ℝ) {h : ℝ → (ι → ℤ) →₀ Matrix n n ℂ}
    (hh : IsExpFamily h) (h0 : ∀ κ, IsUnit (symb (h 0) κ).det) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ → ∃ b : (ι → ℤ) → Matrix n n ℂ,
      WSummable (SubmulWeight.expL1 ε) b ∧ ∑' v, SubmulWeight.expL1 ε v * ‖b v‖ ≤ C ∧
      tconv (phase (s • intPhase Θ)) ⇑(h s) b = ⇑(Finsupp.single 0 1) ∧
      tconv (phase (s • intPhase Θ)) b ⇑(h s) = ⇑(Finsupp.single 0 1) := by
  obtain ⟨ε, hε, s₀, hs₀, C, H⟩ := hh.exists_isUnit_twisted Θ h0
  refine ⟨ε, hε, s₀, hs₀, C, fun s hs ↦ ?_⟩
  obtain ⟨hu, hC⟩ := H s hs
  set x : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n := TwistedL1.ofFinsupp (h s)
  refine ⟨(Ring.inverse x).kernel, (Ring.inverse x).wSummable,
    (TwistedL1.norm_def _).symm.trans_le hC, ?_, ?_⟩
  · have h1 := congrArg TwistedL1.kernel (Ring.mul_inverse_cancel x hu)
    simpa [x] using h1
  · have h1 := congrArg TwistedL1.kernel (Ring.inverse_mul_cancel x hu)
    simpa [x] using h1

end SmallField

/-! ### Exponential-polynomial weights -/

section Moments

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

theorem one_add_sum_abs_nonneg (v : ι → ℤ) : 0 ≤ 1 + ∑ a, |(v a : ℝ)| := by
  have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (v a : ℝ)
  linarith

namespace SubmulWeight

/-- **The exponential-polynomial weight** `(1 + |v|₁)^m e^{ε |v|₁}` on `ℤ^ι`. -/
noncomputable def expPoly (ε : ℝ≥0) (m : ℕ) : SubmulWeight (ι → ℤ) where
  toFun v := (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (ε * ∑ a, |(v a : ℝ)|)
  one_le' v := by
    have h0 : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp (by positivity))
  le_mul' v w := by
    have hv : 0 ≤ ∑ a, |(v a : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hw : 0 ≤ ∑ a, |(w a : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hvw : ∑ a, |((v + w) a : ℝ)| ≤ ∑ a, |(v a : ℝ)| + ∑ a, |(w a : ℝ)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp only [Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    have h1 : (1 + ∑ a, |((v + w) a : ℝ)|) ^ m ≤
        (1 + ∑ a, |(v a : ℝ)|) ^ m * (1 + ∑ a, |(w a : ℝ)|) ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (one_add_sum_abs_nonneg _) ?_ m
      nlinarith
    have h2 : Real.exp (ε * ∑ a, |((v + w) a : ℝ)|) ≤
        Real.exp (ε * ∑ a, |(v a : ℝ)|) * Real.exp (ε * ∑ a, |(w a : ℝ)|) :=
      (expL1 ε).le_mul v w
    calc _ ≤ ((1 + ∑ a, |(v a : ℝ)|) ^ m * (1 + ∑ a, |(w a : ℝ)|) ^ m) *
          (Real.exp (ε * ∑ a, |(v a : ℝ)|) * Real.exp (ε * ∑ a, |(w a : ℝ)|)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring

theorem expPoly_apply (ε : ℝ≥0) (m : ℕ) (v : ι → ℤ) :
    expPoly ε m v = (1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (ε * ∑ a, |(v a : ℝ)|) :=
  rfl

theorem expPoly_zero_apply (ε : ℝ≥0) (v : ι → ℤ) : expPoly ε 0 v = expL1 ε v := by
  rw [expPoly_apply, expL1_apply, pow_zero, one_mul]

theorem expPoly_mul_pow (ε : ℝ≥0) (m c : ℕ) (v : ι → ℤ) :
    expPoly ε m v * (1 + ∑ a, |(v a : ℝ)|) ^ c = expPoly ε (m + c) v := by
  rw [expPoly_apply, expPoly_apply, pow_add]
  ring

theorem pow_le_expPoly (ε : ℝ≥0) (m : ℕ) (v : ι → ℤ) :
    (1 + ∑ a, |(v a : ℝ)|) ^ m ≤ expPoly ε m v := by
  rw [expPoly_apply]
  exact le_mul_of_one_le_right (pow_nonneg (one_add_sum_abs_nonneg v) _)
    (Real.one_le_exp (by positivity))

end SubmulWeight

/-- A kernel has **exponential moments of rate `ε`**:
`∑_v (1 + |v|₁)^m e^{ε |v|₁} ‖k(v)‖ < ∞` for every `m`. -/
def ExpMoments (ε : ℝ≥0) (k : (ι → ℤ) → Matrix n n ℂ) : Prop :=
  ∀ m, WSummable (SubmulWeight.expPoly ε m) k

variable {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}

theorem ExpMoments.wSummable (hk : ExpMoments ε k) : WSummable (SubmulWeight.expL1 ε) k :=
  (hk 0).summable.congr fun v ↦ by rw [SubmulWeight.expPoly_zero_apply]

/-- A kernel with exponential moments has polynomial moments. -/
theorem ExpMoments.summable_pow (hk : ExpMoments ε k) (m : ℕ) :
    Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) ^ m * ‖k v‖ :=
  Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg (pow_nonneg (one_add_sum_abs_nonneg v) _) (norm_nonneg _))
    (fun v ↦ mul_le_mul_of_nonneg_right (SubmulWeight.pow_le_expPoly ε m v) (norm_nonneg _))
    (hk m).summable

theorem ExpMoments.of_norm_le (hk : ExpMoments ε k) {C : ℝ} (c : ℕ)
    (h : ∀ v, ‖l v‖ ≤ C * ((1 + ∑ a, |(v a : ℝ)|) ^ c * ‖k v‖)) : ExpMoments ε l := fun m ↦
  Summable.of_nonneg_of_le
    (fun v ↦ mul_nonneg ((SubmulWeight.expPoly ε m).nonneg v) (norm_nonneg _))
    (fun v ↦ by
      calc SubmulWeight.expPoly ε m v * ‖l v‖
          ≤ SubmulWeight.expPoly ε m v * (C * ((1 + ∑ a, |(v a : ℝ)|) ^ c * ‖k v‖)) :=
            mul_le_mul_of_nonneg_left (h v) ((SubmulWeight.expPoly ε m).nonneg v)
        _ = C * (SubmulWeight.expPoly ε (m + c) v * ‖k v‖) := by
            rw [← SubmulWeight.expPoly_mul_pow]
            ring) ((hk (m + c)).summable.mul_left C)

theorem ExpMoments.add (hk : ExpMoments ε k) (hl : ExpMoments ε l) : ExpMoments ε (k + l) :=
  fun m ↦ (hk m).add (hl m)

theorem ExpMoments.neg (hk : ExpMoments ε k) : ExpMoments ε (-k) :=
  fun m ↦ (hk m).neg

theorem ExpMoments.sub (hk : ExpMoments ε k) (hl : ExpMoments ε l) : ExpMoments ε (k - l) :=
  fun m ↦ (hk m).sub (hl m)

theorem ExpMoments.smul (hk : ExpMoments ε k) (c : ℂ) : ExpMoments ε (c • k) :=
  fun m ↦ (hk m).smul c

theorem expMoments_finsupp (k : (ι → ℤ) →₀ Matrix n n ℂ) : ExpMoments ε ⇑k :=
  fun _ ↦ wSummable_finsupp k

theorem ExpMoments.summable_mul (hk : ExpMoments ε k) (m c : ℕ) {K : ℝ} :
    Summable fun v ↦ SubmulWeight.expPoly ε m v *
      (K * (1 + ∑ a, |(v a : ℝ)|) ^ c * ‖k v‖) :=
  ((hk (m + c)).summable.mul_left K).congr fun v ↦ by
    rw [← SubmulWeight.expPoly_mul_pow]
    ring

variable {g : (ι → ℤ) → (ι → ℤ) → ℂ} {K : ℝ} {c : ℕ}

/-- **Twisted convolutions with polynomially bounded phases preserve exponential moments**:
if `‖g(v, w)‖ ≤ K (1 + |v|₁)^c (1 + |w|₁)^c`. -/
theorem ExpMoments.tconv (hK : 0 ≤ K)
    (hg : ∀ v w, ‖g v w‖ ≤ K * ((1 + ∑ a, |(v a : ℝ)|) ^ c * (1 + ∑ a, |(w a : ℝ)|) ^ c))
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) : ExpMoments ε (tconv g k l) := fun m ↦
  summable_tconv (ω := SubmulWeight.expPoly ε m)
    (c := fun v ↦ K * (1 + ∑ a, |(v a : ℝ)|) ^ c) (c' := fun w ↦ (1 + ∑ a, |(w a : ℝ)|) ^ c)
    (fun v ↦ mul_nonneg hK (pow_nonneg (one_add_sum_abs_nonneg v) _))
    (fun v ↦ pow_nonneg (one_add_sum_abs_nonneg v) _)
    (fun v w ↦ (hg v w).trans (le_of_eq (by ring))) (hk.summable_mul m c)
    (by simpa using hl.summable_mul m c (K := 1))

/-- The terms of a twisted convolution with a polynomially bounded phase are summable. -/
theorem ExpMoments.summable_tconv_term (hK : 0 ≤ K)
    (hg : ∀ v w, ‖g v w‖ ≤ K * ((1 + ∑ a, |(v a : ℝ)|) ^ c * (1 + ∑ a, |(w a : ℝ)|) ^ c))
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) (u : ι → ℤ) :
    Summable fun v ↦ g v (u - v) • (k v * l (u - v)) :=
  MagneticKernel.summable_tconv_term (ω := SubmulWeight.expPoly ε 0)
    (c := fun v ↦ K * (1 + ∑ a, |(v a : ℝ)|) ^ c) (c' := fun w ↦ (1 + ∑ a, |(w a : ℝ)|) ^ c)
    (fun v ↦ mul_nonneg hK (pow_nonneg (one_add_sum_abs_nonneg v) _))
    (fun v ↦ pow_nonneg (one_add_sum_abs_nonneg v) _)
    (fun v w ↦ (hg v w).trans (le_of_eq (by ring))) (hk.summable_mul 0 c)
    (by simpa using hl.summable_mul 0 c (K := 1)) u

/-- **The weighted norm bound** for a polynomially bounded phase. -/
theorem tsum_tconv_le_expPoly (hK : 0 ≤ K)
    (hg : ∀ v w, ‖g v w‖ ≤ K * ((1 + ∑ a, |(v a : ℝ)|) ^ c * (1 + ∑ a, |(w a : ℝ)|) ^ c))
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) (m : ℕ) :
    ∑' u, SubmulWeight.expPoly ε m u * ‖tconv g k l u‖ ≤
      K * ((∑' v, SubmulWeight.expPoly ε (m + c) v * ‖k v‖) *
        ∑' w, SubmulWeight.expPoly ε (m + c) w * ‖l w‖) := by
  have h := tsum_tconv_le (ω := SubmulWeight.expPoly ε m)
    (c := fun v ↦ K * (1 + ∑ a, |(v a : ℝ)|) ^ c) (c' := fun w ↦ (1 + ∑ a, |(w a : ℝ)|) ^ c)
    (fun v ↦ mul_nonneg hK (pow_nonneg (one_add_sum_abs_nonneg v) _))
    (fun v ↦ pow_nonneg (one_add_sum_abs_nonneg v) _)
    (fun v w ↦ (hg v w).trans (le_of_eq (by ring))) (hk.summable_mul m c)
    (by simpa using hl.summable_mul m c (K := 1))
  refine h.trans (le_of_eq ?_)
  have e1 : ∑' v, SubmulWeight.expPoly ε m v * (K * (1 + ∑ a, |(v a : ℝ)|) ^ c * ‖k v‖) =
      K * ∑' v, SubmulWeight.expPoly ε (m + c) v * ‖k v‖ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun v ↦ by rw [← SubmulWeight.expPoly_mul_pow]; ring
  have e2 : ∑' w, SubmulWeight.expPoly ε m w * ((1 + ∑ a, |(w a : ℝ)|) ^ c * ‖l w‖) =
      ∑' w, SubmulWeight.expPoly ε (m + c) w * ‖l w‖ :=
    tsum_congr fun w ↦ by rw [← SubmulWeight.expPoly_mul_pow]; ring
  rw [e1, e2]
  ring

end Moments

/-! ### The Taylor expansion of the phase -/

section PhaseJet

variable {G : Type*} [AddCommGroup G]

/-- The coefficient `iθ(v, w)` of `s` in `e^{isθ(v, w)}`. -/
noncomputable def phaseCoeff₁ (θ : G →+ G →+ ℝ) (v w : G) : ℂ :=
  I * θ v w

/-- The coefficient `-θ(v, w)²/2` of `s²` in `e^{isθ(v, w)}`. -/
noncomputable def phaseCoeff₂ (θ : G →+ G →+ ℝ) (v w : G) : ℂ :=
  -(θ v w : ℂ) ^ 2 / 2

/-- The Taylor remainder of order three of `e^{isθ(v, w)}`. -/
noncomputable def phaseRem (θ : G →+ G →+ ℝ) (s : ℝ) (v w : G) : ℂ :=
  phase (s • θ) v w - 1 - (s : ℂ) * phaseCoeff₁ θ v w - (s : ℂ) ^ 2 * phaseCoeff₂ θ v w

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

theorem abs_intPhase_le_one_add (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    |intPhase Θ v w| ≤
      (∑ a, ∑ b, |Θ a b|) * ((1 + ∑ a, |(v a : ℝ)|) * (1 + ∑ a, |(w a : ℝ)|)) := by
  have h := abs_intPhase_le Θ v w
  rw [cast_rad, cast_rad, mul_assoc] at h
  have hM : 0 ≤ ∑ a, ∑ b, |Θ a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (v a : ℝ)
  have hw := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (w a : ℝ)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact mul_le_mul (by linarith) (by linarith) hw (by linarith)

theorem norm_phaseCoeff₁_le (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    ‖phaseCoeff₁ (intPhase Θ) v w‖ ≤
      (∑ a, ∑ b, |Θ a b|) * ((1 + ∑ a, |(v a : ℝ)|) ^ 1 * (1 + ∑ a, |(w a : ℝ)|) ^ 1) := by
  rw [phaseCoeff₁, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one,
    pow_one]
  exact abs_intPhase_le_one_add Θ v w

theorem norm_phaseCoeff₂_le (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    ‖phaseCoeff₂ (intPhase Θ) v w‖ ≤
      (∑ a, ∑ b, |Θ a b|) ^ 2 * ((1 + ∑ a, |(v a : ℝ)|) ^ 2 * (1 + ∑ a, |(w a : ℝ)|) ^ 2) := by
  rw [phaseCoeff₂, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_two]
  have h := abs_intPhase_le_one_add Θ v w
  have h0 := abs_nonneg (intPhase Θ v w)
  calc |intPhase Θ v w| ^ 2 / 2 ≤ |intPhase Θ v w| ^ 2 := by
        linarith [sq_nonneg |intPhase Θ v w|]
    _ ≤ ((∑ a, ∑ b, |Θ a b|) * ((1 + ∑ a, |(v a : ℝ)|) * (1 + ∑ a, |(w a : ℝ)|))) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by ring

theorem norm_phaseRem_le (Θ : ι → ι → ℝ) (s : ℝ) (v w : ι → ℤ) :
    ‖phaseRem (intPhase Θ) s v w‖ ≤ 4 * |s| ^ 3 * (∑ a, ∑ b, |Θ a b|) ^ 3 *
      ((1 + ∑ a, |(v a : ℝ)|) ^ 3 * (1 + ∑ a, |(w a : ℝ)|) ^ 3) := by
  have h := norm_exp_I_mul_sub_taylor_le (s * intPhase Θ v w)
  have e : phaseRem (intPhase Θ) s v w = exp (I * ((s * intPhase Θ v w : ℝ) : ℂ)) - 1 -
      I * ((s * intPhase Θ v w : ℝ) : ℂ) - (I * ((s * intPhase Θ v w : ℝ) : ℂ)) ^ 2 / 2 := by
    simp only [phaseRem, phase, phaseCoeff₁, phaseCoeff₂, AddMonoidHom.smul_apply, smul_eq_mul]
    rw [mul_comm _ I]
    push_cast
    linear_combination ((s : ℂ) ^ 2 * (intPhase Θ v w : ℂ) ^ 2 / 2) * I_sq
  rw [e]
  refine h.trans ?_
  have hθ := abs_intPhase_le_one_add Θ v w
  have h0 := abs_nonneg (intPhase Θ v w)
  rw [abs_mul, mul_pow]
  calc 4 * (|s| ^ 3 * |intPhase Θ v w| ^ 3)
      ≤ 4 * (|s| ^ 3 *
        ((∑ a, ∑ b, |Θ a b|) * ((1 + ∑ a, |(v a : ℝ)|) * (1 + ∑ a, |(w a : ℝ)|))) ^ 3) := by
        gcongr
    _ = _ := by ring

theorem sum_abs_Θ_nonneg (Θ : ι → ι → ℝ) : 0 ≤ ∑ a, ∑ b, |Θ a b| :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

variable {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}

/-- **The Taylor expansion of the twisted convolution in the field**:
`k ⋆_s l = k ⋆₀ l + s (k ⋆_{iθ} l) + s² (k ⋆_{-θ²/2} l) + k ⋆_{R_s} l`. -/
theorem tconv_phase_smul_eq (Θ : ι → ι → ℝ) (s : ℝ) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) :
    tconv (phase (s • intPhase Θ)) k l = tconv (fun _ _ ↦ 1) k l +
      (s : ℂ) • tconv (phaseCoeff₁ (intPhase Θ)) k l +
      (s : ℂ) ^ 2 • tconv (phaseCoeff₂ (intPhase Θ)) k l + tconv (phaseRem (intPhase Θ) s) k l := by
  have hM := sum_abs_Θ_nonneg Θ
  have h0 := hk.summable_tconv_term (g := fun _ _ ↦ (1 : ℂ)) (K := 1) (c := 0) zero_le_one
    (fun v w ↦ by simp) hl
  have h1 := hk.summable_tconv_term (c := 1) hM (norm_phaseCoeff₁_le Θ) hl
  have h2 := hk.summable_tconv_term (c := 2) (by positivity) (norm_phaseCoeff₂_le Θ) hl
  have h3 := hk.summable_tconv_term (c := 3) (by positivity) (norm_phaseRem_le Θ s) hl
  funext u
  simp only [tconv, Pi.add_apply, Pi.smul_apply]
  rw [← (h1 u).tsum_const_smul, ← (h2 u).tsum_const_smul,
    ← (h0 u).tsum_add ((h1 u).const_smul _),
    ← ((h0 u).add ((h1 u).const_smul _)).tsum_add ((h2 u).const_smul _),
    ← (((h0 u).add ((h1 u).const_smul _)).add ((h2 u).const_smul _)).tsum_add (h3 u)]
  refine tsum_congr fun v ↦ ?_
  simp only [smul_smul, ← add_smul]
  congr 1
  simp only [phaseRem]
  ring

end PhaseJet

/-! ### Symbols of summable kernels -/

section SymbolT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The symbol of a summable kernel**: the absolutely convergent Fourier series
`symbT k κ = ∑_v e^{-iκ·v} k(v)`. -/
noncomputable def symbT (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) : Matrix n n ℂ :=
  ∑' v, monoSymbol v (k v) κ

omit [DecidableEq ι] in
theorem summable_monoSymbol {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (κ : ι → ℝ) : Summable fun v ↦ monoSymbol v (k v) κ :=
  Summable.of_norm_bounded hk fun v ↦ (norm_monoSymbol v (k v) κ).le

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- The symbol of a finitely supported kernel is its symbol `symb`. -/
theorem symbT_finsupp (k : (ι → ℤ) →₀ Matrix n n ℂ) : symbT ⇑k = symb k := by
  funext κ
  rw [symbT, symb_eq_sum_exp]
  exact tsum_eq_sum fun v hv ↦ by simp [monoSymbol, Finsupp.notMem_support_iff.1 hv]

omit [DecidableEq ι] in
theorem symbT_add {k l : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hl : Summable fun v ↦ ‖l v‖) (κ : ι → ℝ) :
    symbT (k + l) κ = symbT k κ + symbT l κ := by
  simp only [symbT, Pi.add_apply, monoSymbol_add_right]
  exact (summable_monoSymbol hk κ).tsum_add (summable_monoSymbol hl κ)

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symbT_smul (c : ℂ) (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) :
    symbT (c • k) κ = c • symbT k κ := by
  simp only [symbT, Pi.smul_apply, monoSymbol_smul]
  exact tsum_const_smul'' c

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem symbT_neg (k : (ι → ℤ) → Matrix n n ℂ) (κ : ι → ℝ) : symbT (-k) κ = -symbT k κ := by
  simpa using symbT_smul (-1) k κ

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem hasDerivAt_monoSymbol_line [Finite n] (v : ι → ℤ) (A : Matrix n n ℂ) (κ : ι → ℝ) (a : ι)
    (t : ℝ) [DecidableEq ι] : HasDerivAt (fun r : ℝ ↦ monoSymbol v A (κ + r • Pi.single a 1))
      ((-(v a : ℂ) * I) • monoSymbol v A (κ + t • Pi.single a 1)) t := by
  classical
  have := Fintype.ofFinite n
  have hd (r : ℝ) : dotInt (κ + r • (Pi.single a 1 : ι → ℝ)) v = dotInt κ v + r * v a := by
    simp only [dotInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [monoSymbol, hd]
  have h₁ : HasDerivAt (fun r : ℝ ↦ -((dotInt κ v + r * v a : ℝ) : ℂ) * I)
      (-(v a : ℂ) * I) t := by
    have := ((((hasDerivAt_id t).mul_const (v a : ℝ)).const_add (dotInt κ v)).ofReal_comp.neg
      |>.mul_const I)
    simpa using this
  refine ((h₁.cexp).smul_const A).congr_deriv ?_
  rw [smul_smul, mul_comm]

/-- **The partial derivative of the symbol of a kernel with a first moment** is the symbol of
`-i v_a k(v)`. -/
theorem hasLineDerivAt_symbT {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) * ‖k v‖) (κ : ι → ℝ) (a : ι) :
    HasLineDerivAt ℝ (symbT k) (symbT (fun v ↦ (-(v a : ℂ) * I) • k v) κ) κ
      (Pi.single a 1) := by
  have hk0 : Summable fun v ↦ ‖k v‖ :=
    Summable.of_nonneg_of_le (fun v ↦ norm_nonneg _)
      (fun v ↦ le_mul_of_one_le_left (norm_nonneg _) (by
        have := Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ abs_nonneg (v b : ℝ)
        linarith)) hk
  have hb (v : ι → ℤ) (r : ℝ) :
      ‖(-(v a : ℂ) * I) • monoSymbol v (k v) (κ + r • Pi.single a 1)‖ ≤
        (1 + ∑ a, |(v a : ℝ)|) * ‖k v‖ := by
    rw [norm_smul, norm_monoSymbol, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : |(v a : ℝ)| ≤ ∑ b, |(v b : ℝ)| :=
      Finset.single_le_sum (f := fun b ↦ |(v b : ℝ)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ a)
    linarith
  have h := hasDerivAt_tsum hk (fun v r ↦ hasDerivAt_monoSymbol_line v (k v) κ a r) hb
    (y₀ := 0) (by simpa using summable_monoSymbol hk0 κ) 0
  unfold HasLineDerivAt symbT
  simp only [zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  exact tsum_congr fun v ↦ (monoSymbol_smul _ _ _ _).symm

theorem pderiv_symbT {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) * ‖k v‖) (a : ι) :
    MagneticSymbol.pderiv a (symbT k) = symbT (fun v ↦ (-(v a : ℂ) * I) • k v) :=
  funext fun κ ↦ MagneticSymbol.pderiv_eq (hasLineDerivAt_symbT hk κ a)

omit [DecidableEq ι] in
theorem symbT_finset_sum {β : Type*} (S : Finset β) (f : β → (ι → ℤ) → Matrix n n ℂ)
    (hf : ∀ i ∈ S, Summable fun v ↦ ‖f i v‖) (κ : ι → ℝ) :
    symbT (∑ i ∈ S, f i) κ = ∑ i ∈ S, symbT (f i) κ := by
  simp only [symbT, Finset.sum_apply, monoSymbol, Finset.smul_sum]
  exact Summable.tsum_finsetSum fun i hi ↦ summable_monoSymbol (hf i hi) κ

omit [DecidableEq ι] [Fintype n] in
/-- **The symbol of `δ₀` is `1`.** -/
theorem symbT_single_zero_one (κ : ι → ℝ) :
    symbT ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) κ = 1 := by
  rw [symbT_finsupp, symb_single]
  simp [monoSymbol, dotInt]

omit [DecidableEq ι] in
/-- The symbol is continuous. -/
theorem continuous_symbT {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖) :
    Continuous (symbT k) :=
  continuous_tsum (fun v ↦ continuous_monoSymbol v (k v)) hk fun v κ ↦
    (norm_monoSymbol v (k v) κ).le

omit [DecidableEq ι] in
/-- **The symbol of a twisted convolution with a product phase** `g(v, w) = p(v) q(w)` is the
product of the symbols of `p k` and `q l`. -/
theorem symbT_tconv_mul {p q : (ι → ℤ) → ℂ} {k l : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ ‖p v‖ * ‖k v‖) (hl : Summable fun w ↦ ‖q w‖ * ‖l w‖)
    (κ : ι → ℝ) :
    symbT (tconv (fun v w ↦ p v * q w) k l) κ =
      symbT (fun v ↦ p v • k v) κ * symbT (fun w ↦ q w • l w) κ := by
  set X : (ι → ℤ) → Matrix n n ℂ := fun v ↦ monoSymbol v (p v • k v) κ with hXdef
  set Y : (ι → ℤ) → Matrix n n ℂ := fun w ↦ monoSymbol w (q w • l w) κ with hYdef
  have hX : Summable fun v ↦ ‖X v‖ := hk.congr fun v ↦ by
    rw [hXdef, norm_monoSymbol, norm_smul]
  have hY : Summable fun w ↦ ‖Y w‖ := hl.congr fun w ↦ by
    rw [hYdef, norm_monoSymbol, norm_smul]
  have hXY : Summable fun z : (ι → ℤ) × (ι → ℤ) ↦ X z.1 * Y z.2 :=
    summable_mul_of_summable_norm hX hY
  have hF : Summable fun z : (ι → ℤ) × (ι → ℤ) ↦ X z.2 * Y (z.1 - z.2) :=
    (antidiagEquiv _).summable_iff.2 hXY
  have hin (u : ι → ℤ) : Summable fun v ↦ (p v * q (u - v)) • (k v * l (u - v)) :=
    summable_tconv_term (ω := SubmulWeight.one) (c := fun v ↦ ‖p v‖) (c' := fun w ↦ ‖q w‖)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun v w ↦ (norm_mul _ _).le)
      (by simpa [SubmulWeight.one_apply] using hk) (by simpa [SubmulWeight.one_apply] using hl) u
  have hterm (u v : ι → ℤ) :
      monoSymbol u ((p v * q (u - v)) • (k v * l (u - v))) κ = X v * Y (u - v) := by
    rw [hXdef, hYdef, monoSymbol_mul, add_sub_cancel, smul_mul_smul_comm]
  change ∑' u, monoSymbol u (∑' v, (p v * q (u - v)) • (k v * l (u - v))) κ =
    (∑' v, X v) * ∑' w, Y w
  rw [tsum_mul_tsum_of_summable_norm hX hY, ← (antidiagEquiv _).tsum_eq]
  change _ = ∑' z : (ι → ℤ) × (ι → ℤ), X z.2 * Y (z.1 - z.2)
  rw [hF.tsum_prod]
  refine tsum_congr fun u ↦ ?_
  simp only [monoSymbol]
  rw [← (hin u).tsum_const_smul]
  refine tsum_congr fun v ↦ ?_
  exact hterm u v

omit [DecidableEq ι] in
/-- **The symbol of the zero-field product is the product of the symbols.** -/
theorem symbT_tconv_one {k l : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hl : Summable fun w ↦ ‖l w‖) (κ : ι → ℝ) :
    symbT (tconv (fun _ _ ↦ 1) k l) κ = symbT k κ * symbT l κ := by
  have h := symbT_tconv_mul (p := fun _ ↦ 1) (q := fun _ ↦ 1) (k := k) (l := l)
    (by simpa using hk) (by simpa using hl) κ
  simpa using h

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tconv_finset_sum_phase {β : Type*} (S : Finset β) (g : β → (ι → ℤ) → (ι → ℤ) → ℂ)
    {k l : (ι → ℤ) → Matrix n n ℂ}
    (hs : ∀ i ∈ S, ∀ u, Summable fun v ↦ g i v (u - v) • (k v * l (u - v))) :
    tconv (fun v w ↦ ∑ i ∈ S, g i v w) k l = ∑ i ∈ S, tconv (g i) k l := by
  funext u
  simp only [tconv, Finset.sum_apply, Finset.sum_smul]
  exact Summable.tsum_finsetSum fun i hi ↦ hs i hi u

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tconv_const_mul_phase (c : ℂ) (g : (ι → ℤ) → (ι → ℤ) → ℂ)
    (k l : (ι → ℤ) → Matrix n n ℂ) :
    tconv (fun v w ↦ c * g v w) k l = c • tconv g k l := by
  funext u
  simp only [tconv, Pi.smul_apply, ← smul_smul]
  exact tsum_const_smul'' c

/-- `∑_v v_a e^{-iκ·v} k(v) = i ∂_a symbT k`. -/
theorem symbT_coord_smul {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) * ‖k v‖) (a : ι) (κ : ι → ℝ) :
    symbT (fun v ↦ (v a : ℂ) • k v) κ = I • MagneticSymbol.pderiv a (symbT k) κ := by
  rw [pderiv_symbT hk, ← symbT_smul]
  congr 1
  funext v
  simp only [Pi.smul_apply, smul_smul]
  congr 1
  linear_combination (v a : ℂ) * I_sq

omit [DecidableEq ι] in
theorem ExpMoments.summable_one_add {ε : ℝ≥0} {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) : Summable fun v ↦ (1 + ∑ a, |(v a : ℝ)|) * ‖k v‖ := by
  simpa using hk.summable_pow 1

omit [DecidableEq ι] in
theorem ExpMoments.summable_norm {ε : ℝ≥0} {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) : Summable fun v ↦ ‖k v‖ := by
  simpa using hk.summable_pow 0

omit [DecidableEq ι] in
theorem norm_coord_le (v : ι → ℤ) (a : ι) : ‖(v a : ℂ)‖ ≤ 1 + ∑ b, |(v b : ℝ)| := by
  rw [Complex.norm_intCast]
  have h1 : |(v a : ℝ)| ≤ ∑ b, |(v b : ℝ)| :=
    Finset.single_le_sum (f := fun b ↦ |(v b : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)
  linarith

omit [DecidableEq ι] in
/-- A coordinate moment `v_a k(v)` of a kernel with exponential moments has exponential
moments. -/
theorem ExpMoments.coord_smul {ε : ℝ≥0} {k : (ι → ℤ) → Matrix n n ℂ} (hk : ExpMoments ε k)
    (c : ℂ) (a : ι) : ExpMoments ε fun v ↦ (c * v a) • k v :=
  hk.of_norm_le (C := ‖c‖) 1 fun v ↦ by
    rw [norm_smul, norm_mul, pow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_coord_le v a) (norm_nonneg _)) (norm_nonneg _)

/-- `∑_v v_a v_c e^{-iκ·v} k(v) = -∂_c ∂_a symbT k`. -/
theorem symbT_coord_coord_smul {ε : ℝ≥0} {k : (ι → ℤ) → Matrix n n ℂ} (hk : ExpMoments ε k)
    (a c : ι) (κ : ι → ℝ) :
    symbT (fun v ↦ ((v a : ℂ) * v c) • k v) κ =
      -MagneticSymbol.pderiv c (MagneticSymbol.pderiv a (symbT k)) κ := by
  have h1 : ExpMoments ε fun v ↦ (-(v a : ℂ) * I) • k v :=
    hk.of_norm_le (C := 1) 1 fun v ↦ by
      rw [norm_smul, norm_mul, norm_neg, norm_I, mul_one, pow_one, one_mul]
      exact mul_le_mul_of_nonneg_right (norm_coord_le v a) (norm_nonneg _)
  rw [pderiv_symbT hk.summable_one_add, pderiv_symbT h1.summable_one_add, ← symbT_neg]
  congr 1
  funext v
  simp only [Pi.neg_apply, smul_smul, ← neg_smul]
  congr 1
  linear_combination ((v a : ℂ) * v c) * I_sq

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- `iθ(v, w) = ∑_{ab} iΘ_{ab} v_a w_b`. -/
theorem phaseCoeff₁_eq_sum (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    phaseCoeff₁ (intPhase Θ) v w =
      ∑ p : ι × ι, (I * Θ p.1 p.2) * ((v p.1 : ℂ) * (w p.2 : ℂ)) := by
  rw [phaseCoeff₁, intPhase_apply, Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
/-- `-θ(v, w)²/2 = ∑ -½ Θ_{ab} Θ_{cd} v_a v_c w_b w_d`. -/
theorem phaseCoeff₂_eq_sum (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    phaseCoeff₂ (intPhase Θ) v w =
      ∑ p : (ι × ι) × (ι × ι), (-(1 / 2 : ℂ) * ((Θ p.1.1 p.1.2 * Θ p.2.1 p.2.2 : ℝ) : ℂ)) *
        (((v p.1.1 : ℂ) * v p.2.1) * ((w p.1.2 : ℂ) * w p.2.2)) := by
  have hθ : (intPhase Θ v w : ℂ) =
      ∑ q : ι × ι, (Θ q.1 q.2 : ℂ) * ((v q.1 : ℂ) * (w q.2 : ℂ)) := by
    rw [intPhase_apply, Fintype.sum_prod_type]
    push_cast
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [phaseCoeff₂, hθ, sq, Finset.sum_mul_sum, neg_div, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  ring

omit [DecidableEq ι] in
theorem norm_coord_mul_le (v : ι → ℤ) (a c : ι) :
    ‖(v a : ℂ) * v c‖ ≤ (1 + ∑ b, |(v b : ℝ)|) ^ 2 := by
  rw [norm_mul, sq]
  exact mul_le_mul (norm_coord_le v a) (norm_coord_le v c) (norm_nonneg _)
    (one_add_sum_abs_nonneg v)

omit [DecidableEq ι] in
theorem ExpMoments.summable_tconv_term_prod {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) {p q : (ι → ℤ) → ℂ} (c : ℂ) {m : ℕ}
    (hp : ∀ v, ‖p v‖ ≤ (1 + ∑ a, |(v a : ℝ)|) ^ m)
    (hq : ∀ w, ‖q w‖ ≤ (1 + ∑ a, |(w a : ℝ)|) ^ m) (u : ι → ℤ) :
    Summable fun v ↦ (c * (p v * q (u - v))) • (k v * l (u - v)) :=
  hk.summable_tconv_term (g := fun v w ↦ c * (p v * q w)) (K := ‖c‖) (c := m) (norm_nonneg _)
    (fun v w ↦ by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hp v) (hq w) (norm_nonneg _)
        (pow_nonneg (one_add_sum_abs_nonneg v) _)) (norm_nonneg _)) hl u

omit [DecidableEq ι] in
theorem ExpMoments.tconv_prod {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) {p q : (ι → ℤ) → ℂ} {m : ℕ}
    (hp : ∀ v, ‖p v‖ ≤ (1 + ∑ a, |(v a : ℝ)|) ^ m)
    (hq : ∀ w, ‖q w‖ ≤ (1 + ∑ a, |(w a : ℝ)|) ^ m) :
    ExpMoments ε (MagneticKernel.tconv (fun v w ↦ p v * q w) k l) :=
  ExpMoments.tconv (K := 1) (c := m) zero_le_one (fun v w ↦ by
      rw [norm_mul, one_mul]
      exact mul_le_mul (hp v) (hq w) (norm_nonneg _)
        (pow_nonneg (one_add_sum_abs_nonneg v) _)) hk hl

omit [DecidableEq ι] in
/-- **A twisted convolution with a sum of product phases** is the sum of the twisted
convolutions. -/
theorem tconv_sum_smul_prod {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ} (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) {β : Type*} (S : Finset β) (c : β → ℂ) (p q : β → (ι → ℤ) → ℂ)
    {m : ℕ} (hp : ∀ i v, ‖p i v‖ ≤ (1 + ∑ a, |(v a : ℝ)|) ^ m)
    (hq : ∀ i w, ‖q i w‖ ≤ (1 + ∑ a, |(w a : ℝ)|) ^ m) :
    tconv (fun v w ↦ ∑ i ∈ S, c i * (p i v * q i w)) k l =
      ∑ i ∈ S, c i • tconv (fun v w ↦ p i v * q i w) k l := by
  rw [tconv_finset_sum_phase S (fun i v w ↦ c i * (p i v * q i w)) fun i _ u ↦
    hk.summable_tconv_term_prod hl (c i) (hp i) (hq i) u]
  exact Finset.sum_congr rfl fun i _ ↦ tconv_const_mul_phase _ _ _ _

omit [DecidableEq ι] in
theorem ExpMoments.summable_norm_mul {ε : ℝ≥0} {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) {p : (ι → ℤ) → ℂ} {m : ℕ}
    (hp : ∀ v, ‖p v‖ ≤ (1 + ∑ a, |(v a : ℝ)|) ^ m) :
    Summable fun v ↦ ‖p v‖ * ‖k v‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun v ↦ mul_le_mul_of_nonneg_right (hp v) (norm_nonneg _)) (hk.summable_pow m)

/-- **The symbol of the first-order twisted product is the bidifferential `B₁`**:
`symbT (k ⋆_{iθ} l) = -iθ_{ab} ∂_a symbT k ∂_b symbT l`. -/
theorem symbT_tconv_phaseCoeff₁ (Θ : ι → ι → ℝ) {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) (κ : ι → ℝ) :
    symbT (tconv (phaseCoeff₁ (intPhase Θ)) k l) κ =
      MagneticSymbol.bidiff₁ Θ (symbT k) (symbT l) κ := by
  have hp (a : ι) (v : ι → ℤ) : ‖(v a : ℂ)‖ ≤ (1 + ∑ b, |(v b : ℝ)|) ^ 1 := by
    rw [pow_one]
    exact norm_coord_le v a
  have hdecomp : tconv (phaseCoeff₁ (intPhase Θ)) k l =
      ∑ p : ι × ι, (I * Θ p.1 p.2) • tconv (fun v w ↦ (v p.1 : ℂ) * (w p.2 : ℂ)) k l := by
    have e : phaseCoeff₁ (intPhase Θ) = fun v w ↦
        ∑ p : ι × ι, (I * Θ p.1 p.2) * ((v p.1 : ℂ) * (w p.2 : ℂ)) :=
      funext₂ (phaseCoeff₁_eq_sum Θ)
    rw [e]
    exact tconv_sum_smul_prod hk hl (Finset.univ : Finset (ι × ι))
      (fun p : ι × ι ↦ I * Θ p.1 p.2) (fun (p : ι × ι) v ↦ (v p.1 : ℂ))
      (fun (p : ι × ι) w ↦ (w p.2 : ℂ)) (fun p ↦ hp p.1) (fun p ↦ hp p.2)
  have hT (p : ι × ι) : ExpMoments ε (tconv (fun v w ↦ (v p.1 : ℂ) * (w p.2 : ℂ)) k l) :=
    hk.tconv_prod hl (p := fun v ↦ (v p.1 : ℂ)) (q := fun w ↦ (w p.2 : ℂ)) (hp p.1) (hp p.2)
  rw [hdecomp, symbT_finset_sum _ _ fun p _ ↦ ((hT p).smul _).summable_norm]
  simp only [symbT_smul]
  have hprod (p : ι × ι) : symbT (tconv (fun v w ↦ (v p.1 : ℂ) * (w p.2 : ℂ)) k l) κ =
      (I • MagneticSymbol.pderiv p.1 (symbT k) κ) *
        (I • MagneticSymbol.pderiv p.2 (symbT l) κ) := by
    rw [symbT_tconv_mul (hk.summable_norm_mul (hp p.1)) (hl.summable_norm_mul (hp p.2)),
      symbT_coord_smul hk.summable_one_add, symbT_coord_smul hl.summable_one_add]
  simp only [hprod, MagneticSymbol.bidiff₁, Fintype.sum_prod_type, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul, smul_smul, ← neg_smul]
  congr 1
  linear_combination (I * (Θ a b : ℂ)) * I_sq

/-- **The symbol of the second-order twisted product is the bidifferential `B₂`**:
`symbT (k ⋆_{-θ²/2} l) = -½ θ_{ab} θ_{cd} ∂_c ∂_a symbT k ∂_d ∂_b symbT l`. -/
theorem symbT_tconv_phaseCoeff₂ (Θ : ι → ι → ℝ) {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}
    (hk : ExpMoments ε k) (hl : ExpMoments ε l) (κ : ι → ℝ) :
    symbT (tconv (phaseCoeff₂ (intPhase Θ)) k l) κ =
      MagneticSymbol.bidiff₂ Θ (symbT k) (symbT l) κ := by
  have hdecomp : tconv (phaseCoeff₂ (intPhase Θ)) k l = ∑ p : (ι × ι) × (ι × ι),
      (-(1 / 2 : ℂ) * ((Θ p.1.1 p.1.2 * Θ p.2.1 p.2.2 : ℝ) : ℂ)) •
        tconv (fun v w ↦ ((v p.1.1 : ℂ) * v p.2.1) * ((w p.1.2 : ℂ) * w p.2.2)) k l := by
    have e : phaseCoeff₂ (intPhase Θ) = fun v w ↦ ∑ p : (ι × ι) × (ι × ι),
        (-(1 / 2 : ℂ) * ((Θ p.1.1 p.1.2 * Θ p.2.1 p.2.2 : ℝ) : ℂ)) *
          (((v p.1.1 : ℂ) * v p.2.1) * ((w p.1.2 : ℂ) * w p.2.2)) :=
      funext₂ (phaseCoeff₂_eq_sum Θ)
    rw [e]
    exact tconv_sum_smul_prod hk hl (Finset.univ : Finset ((ι × ι) × (ι × ι)))
      (fun p : (ι × ι) × (ι × ι) ↦ -(1 / 2 : ℂ) * ((Θ p.1.1 p.1.2 * Θ p.2.1 p.2.2 : ℝ) : ℂ))
      (fun (p : (ι × ι) × (ι × ι)) v ↦ (v p.1.1 : ℂ) * v p.2.1)
      (fun (p : (ι × ι) × (ι × ι)) w ↦ (w p.1.2 : ℂ) * w p.2.2)
      (fun p v ↦ norm_coord_mul_le v p.1.1 p.2.1) (fun p w ↦ norm_coord_mul_le w p.1.2 p.2.2)
  have hT (p : (ι × ι) × (ι × ι)) : ExpMoments ε
      (tconv (fun v w ↦ ((v p.1.1 : ℂ) * v p.2.1) * ((w p.1.2 : ℂ) * w p.2.2)) k l) :=
    hk.tconv_prod hl (p := fun v ↦ (v p.1.1 : ℂ) * v p.2.1)
      (q := fun w ↦ (w p.1.2 : ℂ) * w p.2.2) (fun v ↦ norm_coord_mul_le v p.1.1 p.2.1)
      (fun w ↦ norm_coord_mul_le w p.1.2 p.2.2)
  rw [hdecomp, symbT_finset_sum _ _ fun p _ ↦ ((hT p).smul _).summable_norm]
  simp only [symbT_smul]
  have hprod (p : (ι × ι) × (ι × ι)) :
      symbT (tconv (fun v w ↦ ((v p.1.1 : ℂ) * v p.2.1) * ((w p.1.2 : ℂ) * w p.2.2)) k l) κ =
        (-MagneticSymbol.pderiv p.2.1 (MagneticSymbol.pderiv p.1.1 (symbT k)) κ) *
          (-MagneticSymbol.pderiv p.2.2 (MagneticSymbol.pderiv p.1.2 (symbT l)) κ) := by
    rw [symbT_tconv_mul (hk.summable_norm_mul fun v ↦ norm_coord_mul_le v p.1.1 p.2.1)
      (hl.summable_norm_mul fun w ↦ norm_coord_mul_le w p.1.2 p.2.2), symbT_coord_coord_smul hk,
      symbT_coord_coord_smul hl]
  simp only [hprod, MagneticSymbol.bidiff₂, Fintype.sum_prod_type, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [neg_mul_neg, smul_smul, ← neg_smul]
  congr 1
  ring

/-! ### The trace pairing and Fourier inversion -/

/-- **The pairing** `∑_u tr (k(-u) l(u))` of a kernel with a finitely supported one: the trace of
`(k ⋆ l)(0)`. -/
noncomputable def tracePair (k : (ι → ℤ) → Matrix n n ℂ) (l : (ι → ℤ) →₀ Matrix n n ℂ) : ℂ :=
  ∑ u ∈ l.support, (k (-u) * l u).trace

omit [DecidableEq ι] in
/-- **Fourier inversion**: `∫_{[-π,π]^ι} e^{-iκ·u} symbT k κ dκ = (2π)^d k(-u)`. -/
theorem integral_exp_smul_symbT {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (u : ι → ℤ) :
    ∫ κ in brillouinZone ι, exp (-(dotInt κ u : ℂ) * I) • symbT k κ =
      ((2 * Real.pi : ℂ) ^ Fintype.card ι) • k (-u) := by
  have he (w : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp (-(dotInt κ w : ℂ) * I) := by
    unfold dotInt
    fun_prop
  have hF (v : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp (-(dotInt κ (u + v) : ℂ) * I) • k v :=
    (he (u + v)).smul continuous_const
  have hpt (κ : ι → ℝ) : exp (-(dotInt κ u : ℂ) * I) • symbT k κ =
      ∑' v, exp (-(dotInt κ (u + v) : ℂ) * I) • k v := by
    rw [symbT, ← (summable_monoSymbol hk κ).tsum_const_smul]
    refine tsum_congr fun v ↦ ?_
    rw [monoSymbol, smul_smul, ← Complex.exp_add]
    congr 2
    simp only [dotInt, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    push_cast
    ring
  have hn (v : ι → ℤ) : ∫ κ in brillouinZone ι, ‖exp (-(dotInt κ (u + v) : ℂ) * I) • k v‖ =
      volume.real (brillouinZone ι) * ‖k v‖ := by
    have : (fun κ : ι → ℝ ↦ ‖exp (-(dotInt κ (u + v) : ℂ) * I) • k v‖) = fun _ ↦ ‖k v‖ :=
      funext fun κ ↦ by rw [norm_smul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    rw [this, setIntegral_const, smul_eq_mul]
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm
    (fun v ↦ (hF v).continuousOn.integrableOn_compact isCompact_brillouinZone)
    (by simp_rw [hn]; exact hk.mul_left _)]
  simp_rw [integral_smul_const, integral_brillouinZone_exp_neg_dotInt]
  rw [tsum_eq_single (-u) fun v hv ↦ ?_]
  · simp
  · have : u + v ≠ 0 := fun h ↦ hv (by rw [← neg_add_cancel_left u v, h, add_zero])
    simp [this]

omit [DecidableEq ι] in
/-- **The trace per cell of `symbT k · symb l` is the pairing** `∑_u tr (k(-u) l(u))`. -/
theorem traceCell_symbT_mul_symb {k : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (l : (ι → ℤ) →₀ Matrix n n ℂ) :
    MagneticSymbol.traceCell (fun κ ↦ symbT k κ * symb l κ) = tracePair k l := by
  have hS := continuous_symbT hk
  have he (w : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp (-(dotInt κ w : ℂ) * I) := by
    unfold dotInt
    fun_prop
  have hc (u : ι → ℤ) : Continuous fun κ : ι → ℝ ↦ exp (-(dotInt κ u : ℂ) * I) • symbT k κ :=
    (he u).smul hS
  have hpt (κ : ι → ℝ) : (symbT k κ * symb l κ).trace =
      ∑ u ∈ l.support, ((exp (-(dotInt κ u : ℂ) * I) • symbT k κ) * l u).trace := by
    rw [symb_eq_sum_exp, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
  have hint (u : ι → ℤ) : Integrable
      (fun κ ↦ ((exp (-(dotInt κ u : ℂ) * I) • symbT k κ) * l u).trace)
      (volume.restrict (brillouinZone ι)) :=
    (((hc u).mul continuous_const).matrix_trace).continuousOn.integrableOn_compact
      isCompact_brillouinZone
  unfold MagneticSymbol.traceCell tracePair
  simp_rw [hpt]
  rw [integral_finsetSum _ fun u _ ↦ hint u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hI := (hc u).continuousOn.integrableOn_compact (μ := volume) isCompact_brillouinZone
  rw [MagneticSymbol.integral_trace (hI.mul_const (l u)), integral_mul_const_of_integrable hI,
    integral_exp_smul_symbT hk u, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_pi_pow_ne_zero, one_mul]

end SymbolT

/-! ### The kernel jet of the inverse -/

section InvJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
variable {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ}

omit [DecidableEq ι] in
theorem ExpMoments.tconv_one (hk : ExpMoments ε k) (hl : ExpMoments ε l) :
    ExpMoments ε (MagneticKernel.tconv (fun _ _ ↦ 1) k l) :=
  ExpMoments.tconv (K := 1) (c := 0) zero_le_one (fun v w ↦ by simp) hk hl

omit [DecidableEq ι] in
theorem ExpMoments.tconv_phaseCoeff₁ (Θ : ι → ι → ℝ) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) :
    ExpMoments ε (MagneticKernel.tconv (phaseCoeff₁ (intPhase Θ)) k l) :=
  ExpMoments.tconv (sum_abs_Θ_nonneg Θ) (norm_phaseCoeff₁_le Θ) hk hl

omit [DecidableEq ι] in
theorem ExpMoments.tconv_phaseCoeff₂ (Θ : ι → ι → ℝ) (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) :
    ExpMoments ε (MagneticKernel.tconv (phaseCoeff₂ (intPhase Θ)) k l) :=
  ExpMoments.tconv (by have := sum_abs_Θ_nonneg Θ; positivity) (norm_phaseCoeff₂_le Θ) hk hl

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tconv_neg_right (g : (ι → ℤ) → (ι → ℤ) → ℂ) (k l : (ι → ℤ) → Matrix n n ℂ) :
    tconv g k (-l) = -tconv g k l := by
  funext u
  simp only [tconv, Pi.neg_apply, mul_neg, smul_neg]
  exact tsum_neg

omit [DecidableEq ι] in
/-- Associativity of the zero-field product. -/
theorem tconv_one_assoc {m : (ι → ℤ) → Matrix n n ℂ} (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) (hm : ExpMoments ε m) :
    tconv (fun _ _ ↦ 1) (tconv (fun _ _ ↦ 1) k l) m =
      tconv (fun _ _ ↦ 1) k (tconv (fun _ _ ↦ 1) l m) :=
  tconv_assoc (fun _ _ ↦ by simp) (fun _ _ _ ↦ rfl) hk.wSummable hl.wSummable hm.wSummable

namespace KJet

variable (Θ : ι → ι → ℝ) (J : KJet ι n)

/-- The kernel of order zero of the inverse jet: `b₀ = k₀⁻¹`. -/
noncomputable def invK₀ : (ι → ℤ) → Matrix n n ℂ :=
  invKernel J.k₀

/-- The source of order one of the inverse jet: `k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀`. -/
noncomputable def invX₁ : (ι → ℤ) → Matrix n n ℂ :=
  tconv (fun _ _ ↦ 1) ⇑J.k₁ J.invK₀ + tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₀ J.invK₀

/-- The kernel of order one of the inverse jet: `b₁ = -b₀ ⋆₀ (k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀)`. -/
noncomputable def invK₁ : (ι → ℤ) → Matrix n n ℂ :=
  -tconv (fun _ _ ↦ 1) J.invK₀ (J.invX₁ Θ)

/-- The source of order two of the inverse jet:
`k₁ ⋆₀ b₁ + k₂ ⋆₀ b₀ + k₀ ⋆_{iθ} b₁ + k₁ ⋆_{iθ} b₀ + k₀ ⋆_{-θ²/2} b₀`. -/
noncomputable def invX₂ : (ι → ℤ) → Matrix n n ℂ :=
  tconv (fun _ _ ↦ 1) ⇑J.k₁ (J.invK₁ Θ) + tconv (fun _ _ ↦ 1) ⇑J.k₂ J.invK₀ +
    tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₀ (J.invK₁ Θ) +
    tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₁ J.invK₀ + tconv (phaseCoeff₂ (intPhase Θ)) ⇑J.k₀ J.invK₀

/-- The kernel of order two of the inverse jet: `b₂ = -b₀ ⋆₀ X₂`. -/
noncomputable def invK₂ : (ι → ℤ) → Matrix n n ℂ :=
  -tconv (fun _ _ ↦ 1) J.invK₀ (J.invX₂ Θ)

omit [DecidableEq ι] in
theorem expMoments_invX₁ (hb : ExpMoments ε J.invK₀) : ExpMoments ε (J.invX₁ Θ) :=
  ((expMoments_finsupp J.k₁).tconv_one hb).add ((expMoments_finsupp J.k₀).tconv_phaseCoeff₁ Θ hb)

omit [DecidableEq ι] in
theorem expMoments_invK₁ (hb : ExpMoments ε J.invK₀) : ExpMoments ε (J.invK₁ Θ) :=
  (hb.tconv_one (J.expMoments_invX₁ Θ hb)).neg

omit [DecidableEq ι] in
theorem expMoments_invX₂ (hb : ExpMoments ε J.invK₀) : ExpMoments ε (J.invX₂ Θ) := by
  have h₁ := J.expMoments_invK₁ Θ hb
  have hf := fun (k : (ι → ℤ) →₀ Matrix n n ℂ) ↦ expMoments_finsupp k (ε := ε)
  have e1 := (hf J.k₁).tconv_one h₁
  have e2 := (hf J.k₂).tconv_one hb
  have e3 := (hf J.k₀).tconv_phaseCoeff₁ Θ h₁
  have e4 := (hf J.k₁).tconv_phaseCoeff₁ Θ hb
  have e5 := (hf J.k₀).tconv_phaseCoeff₂ Θ hb
  exact (((e1.add e2).add e3).add e4).add e5

omit [DecidableEq ι] in
theorem expMoments_invK₂ (hb : ExpMoments ε J.invK₀) : ExpMoments ε (J.invK₂ Θ) :=
  (hb.tconv_one (J.expMoments_invX₂ Θ hb)).neg

omit [DecidableEq ι] in
/-- `k₀ ⋆₀ (b₀ ⋆₀ X) = X`. -/
theorem tconv_k₀_invK₀ (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) {X : (ι → ℤ) → Matrix n n ℂ} (hX : ExpMoments ε X) :
    tconv (fun _ _ ↦ 1) ⇑J.k₀ (tconv (fun _ _ ↦ 1) J.invK₀ X) = X := by
  rw [← tconv_one_assoc (expMoments_finsupp J.k₀) hb hX, invK₀, tconv_one_invKernel hk₀]
  exact tconv_single_left (fun _ ↦ rfl) X

omit [DecidableEq ι] in
/-- **The inverse jet, order one**: `k₀ ⋆₀ b₁ + k₁ ⋆₀ b₀ + k₀ ⋆_{iθ} b₀ = 0`. -/
theorem tconv_invK_one (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) :
    tconv (fun _ _ ↦ 1) ⇑J.k₀ (J.invK₁ Θ) + tconv (fun _ _ ↦ 1) ⇑J.k₁ J.invK₀ +
      tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₀ J.invK₀ = 0 := by
  rw [invK₁, tconv_neg_right, J.tconv_k₀_invK₀ hk₀ hb (J.expMoments_invX₁ Θ hb), invX₁]
  abel

omit [DecidableEq ι] in
/-- **The inverse jet, order two**. -/
theorem tconv_invK_two (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) :
    tconv (fun _ _ ↦ 1) ⇑J.k₀ (J.invK₂ Θ) + tconv (fun _ _ ↦ 1) ⇑J.k₁ (J.invK₁ Θ) +
      tconv (fun _ _ ↦ 1) ⇑J.k₂ J.invK₀ + tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₀ (J.invK₁ Θ) +
      tconv (phaseCoeff₁ (intPhase Θ)) ⇑J.k₁ J.invK₀ +
      tconv (phaseCoeff₂ (intPhase Θ)) ⇑J.k₀ J.invK₀ = 0 := by
  rw [invK₂, tconv_neg_right, J.tconv_k₀_invK₀ hk₀ hb (J.expMoments_invX₂ Θ hb), invX₂]
  abel

/-! ### The symbols of the inverse jet -/

omit [DecidableEq ι] in
/-- **The symbol of `b₀` is the inverse symbol**: `symbT b₀ = (symb k₀)⁻¹`. -/
theorem symbT_invK₀ (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) : symbT J.invK₀ = MagneticSymbol.invC₀ (KJet.symb J) := by
  funext κ
  have h := symbT_tconv_one (expMoments_finsupp J.k₀ (ε := ε)).summable_norm hb.summable_norm κ
  rw [invK₀, tconv_one_invKernel hk₀, symbT_single_zero_one, symbT_finsupp] at h
  have hu : IsUnit (MagneticKernel.symb J.k₀ κ) := (Matrix.isUnit_iff_isUnit_det _).2 (hk₀ κ)
  change symbT (invKernel J.k₀) κ = Ring.inverse (MagneticKernel.symb J.k₀ κ)
  calc symbT (invKernel J.k₀) κ = (Ring.inverse (MagneticKernel.symb J.k₀ κ) *
        MagneticKernel.symb J.k₀ κ) * symbT (invKernel J.k₀) κ := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (MagneticKernel.symb J.k₀ κ) := by rw [mul_assoc, ← h, mul_one]

/-- **The symbol of `b₁` is the coefficient of order one of the `⋆`-inverse.** -/
theorem symbT_invK₁ (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) :
    symbT (J.invK₁ Θ) = MagneticSymbol.invC₁ Θ (KJet.symb J) := by
  have h₀ := J.symbT_invK₀ hk₀ hb
  have hf := fun (k : (ι → ℤ) →₀ Matrix n n ℂ) ↦ expMoments_finsupp k (ε := ε)
  funext κ
  rw [invK₁, symbT_neg, symbT_tconv_one hb.summable_norm (J.expMoments_invX₁ Θ hb).summable_norm,
    invX₁, symbT_add ((hf J.k₁).tconv_one hb).summable_norm
      ((hf J.k₀).tconv_phaseCoeff₁ Θ hb).summable_norm,
    symbT_tconv_one (hf J.k₁).summable_norm hb.summable_norm,
    symbT_tconv_phaseCoeff₁ Θ (hf J.k₀) hb, symbT_finsupp, symbT_finsupp, h₀]
  rfl

/-- **The symbol of `b₂` is the coefficient of order two of the `⋆`-inverse.** -/
theorem symbT_invK₂ (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det)
    (hb : ExpMoments ε J.invK₀) :
    symbT (J.invK₂ Θ) = MagneticSymbol.invC₂ Θ (KJet.symb J) := by
  have h₀ := J.symbT_invK₀ hk₀ hb
  have h₁ := J.symbT_invK₁ Θ hk₀ hb
  have hb₁ := J.expMoments_invK₁ Θ hb
  have hf := fun (k : (ι → ℤ) →₀ Matrix n n ℂ) ↦ expMoments_finsupp k (ε := ε)
  have e1 := (hf J.k₁).tconv_one hb₁
  have e2 := (hf J.k₂).tconv_one hb
  have e3 := (hf J.k₀).tconv_phaseCoeff₁ Θ hb₁
  have e4 := (hf J.k₁).tconv_phaseCoeff₁ Θ hb
  have e5 := (hf J.k₀).tconv_phaseCoeff₂ Θ hb
  funext κ
  rw [invK₂, symbT_neg, symbT_tconv_one hb.summable_norm (J.expMoments_invX₂ Θ hb).summable_norm,
    invX₂, symbT_add (((e1.add e2).add e3).add e4).summable_norm e5.summable_norm,
    symbT_add ((e1.add e2).add e3).summable_norm e4.summable_norm,
    symbT_add (e1.add e2).summable_norm e3.summable_norm,
    symbT_add e1.summable_norm e2.summable_norm,
    symbT_tconv_one (hf J.k₁).summable_norm hb₁.summable_norm,
    symbT_tconv_one (hf J.k₂).summable_norm hb.summable_norm,
    symbT_tconv_phaseCoeff₁ Θ (hf J.k₀) hb₁, symbT_tconv_phaseCoeff₁ Θ (hf J.k₁) hb,
    symbT_tconv_phaseCoeff₂ Θ (hf J.k₀) hb]
  simp only [symbT_finsupp, h₀, h₁]
  rfl

end KJet

end InvJet

/-! ### The second-order trace expansion -/

section TraceExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- An exponentially decaying kernel has exponential moments of half the rate. -/
theorem expMoments_of_norm_le {f : (ι → ℤ) → Matrix n n ℂ} {C ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hf : ∀ v, ‖f v‖ ≤ C * Real.exp (-ε₁ * ∑ a, |(v a : ℝ)|)) :
    ExpMoments ⟨ε₁ / 2, (half_pos hε₁).le⟩ f := fun m ↦ by
  have h := summable_pow_mul_norm_of_le
    (f := fun v ↦ ((Real.exp (ε₁ / 2 * ∑ a, |(v a : ℝ)|) : ℝ) : ℂ) • f v) (C := C)
    (half_pos hε₁) (fun v ↦ ?_) m
  · refine h.congr fun v ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    change _ = ((1 + ∑ a, |(v a : ℝ)|) ^ m * Real.exp (ε₁ / 2 * ∑ a, |(v a : ℝ)|)) * ‖f v‖
    ring
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (ε₁ / 2 * ∑ a, |(v a : ℝ)|) * ‖f v‖
        ≤ Real.exp (ε₁ / 2 * ∑ a, |(v a : ℝ)|) * (C * Real.exp (-ε₁ * ∑ a, |(v a : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hf v) (Real.exp_pos _).le
      _ = C * Real.exp (-(ε₁ / 2) * ∑ a, |(v a : ℝ)|) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

omit [DecidableEq ι] in
theorem ExpMoments.tconv_phaseRem {ε : ℝ≥0} {k l : (ι → ℤ) → Matrix n n ℂ} (Θ : ι → ι → ℝ)
    (s : ℝ) (hk : ExpMoments ε k) (hl : ExpMoments ε l) :
    ExpMoments ε (MagneticKernel.tconv (phaseRem (intPhase Θ) s) k l) :=
  ExpMoments.tconv (by have := sum_abs_Θ_nonneg Θ; positivity) (norm_phaseRem_le Θ s) hk hl

omit [DecidableEq ι] in
/-- **The product of a finitely supported kernel and a kernel with exponential moments, expanded
in the field**. -/
theorem ofFinsupp_mul_ofKernel_eq (Θ : ι → ι → ℝ) (s : ℝ) {ε : ℝ≥0}
    (k : (ι → ℤ) →₀ Matrix n n ℂ) {x : (ι → ℤ) → Matrix n n ℂ} (hx : ExpMoments ε x) :
    (TwistedL1.ofFinsupp k * TwistedL1.ofKernel x :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      TwistedL1.ofKernel (tconv (fun _ _ ↦ 1) ⇑k x) +
        (s : ℂ) • TwistedL1.ofKernel (tconv (phaseCoeff₁ (intPhase Θ)) ⇑k x) +
        (s : ℂ) ^ 2 • TwistedL1.ofKernel (tconv (phaseCoeff₂ (intPhase Θ)) ⇑k x) +
        TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) ⇑k x) := by
  have hk := expMoments_finsupp k (ε := ε)
  refine TwistedL1.ext ?_
  simp only [TwistedL1.kernel_mul, TwistedL1.kernel_ofFinsupp, TwistedL1.kernel_add,
    TwistedL1.kernel_smul, TwistedL1.kernel_ofKernel hx.wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_one hx).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseCoeff₁ Θ hx).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseCoeff₂ Θ hx).wSummable,
    TwistedL1.kernel_ofKernel (hk.tconv_phaseRem Θ s hx).wSummable]
  exact tconv_phase_smul_eq Θ s hk hx

omit [DecidableEq ι] in
theorem tsum_expPoly_zero (ε : ℝ≥0) (x : (ι → ℤ) → Matrix n n ℂ) :
    ∑' v, SubmulWeight.expPoly ε 0 v * ‖x v‖ = ∑' v, SubmulWeight.expL1 ε v * ‖x v‖ :=
  tsum_congr fun v ↦ by rw [SubmulWeight.expPoly_zero_apply]

omit [DecidableEq ι] in
/-- The remainder of the field expansion is cubic in the field. -/
theorem norm_ofKernel_tconv_phaseRem_le (Θ : ι → ι → ℝ) (s : ℝ) {ε : ℝ≥0}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {k l : (ι → ℤ) → Matrix n n ℂ} (hk : ExpMoments ε k)
    (hl : ExpMoments ε l) :
    ‖(TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) k l) :
        TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤
      |s| ^ 3 * (4 * (∑ a, ∑ b, |Θ a b|) ^ 3 * ((∑' v, SubmulWeight.expPoly ε 3 v * ‖k v‖) *
        ∑' w, SubmulWeight.expPoly ε 3 w * ‖l w‖)) := by
  rw [TwistedL1.norm_ofKernel (hk.tconv_phaseRem Θ s hl).wSummable, ← tsum_expPoly_zero]
  refine (tsum_tconv_le_expPoly (by have := sum_abs_Θ_nonneg Θ; positivity)
    (norm_phaseRem_le Θ s) hk hl 0).trans (le_of_eq ?_)
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem KJet.eval_eq (J : KJet ι n) (s : ℝ) :
    J.eval s = J.k₀ + (s : ℂ) • J.k₁ + (s : ℂ) ^ 2 • J.k₂ := by
  simp [KJet.eval, KJet.comp, Fin.sum_univ_three]

omit [DecidableEq ι] in
theorem norm_ofFinsupp_le_of_rad {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (ε : ℝ≥0)
    {k : (ι → ℤ) →₀ Matrix n n ℂ} {r : ℕ} (hk : ∀ v ∈ k.support, rad v ≤ r) :
    ‖(TwistedL1.ofFinsupp k : TwistedL1 (SubmulWeight.expL1 ε) θ n)‖ ≤
      Real.exp (ε * r) * l1 k := by
  rw [TwistedL1.norm_ofFinsupp, l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [SubmulWeight.expL1_apply, Real.exp_le_exp, ← cast_rad]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk v hv) ε.coe_nonneg

omit [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem rad_le_of_mem_support_sub_eval {f : (ι → ℤ) →₀ Matrix n n ℂ} {J : KJet ι n} {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r) (hf : ∀ v ∈ f.support, rad v ≤ r)
    (s : ℝ) : ∀ v ∈ (f - J.eval s).support, rad v ≤ r := by
  classical
  intro v hv
  rcases Finset.mem_union.1 (Finsupp.support_sub hv) with h | h
  · exact hf v h
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    exact hJ i v (Finsupp.support_smul hi)

omit [Fintype ι] [DecidableEq ι] in
theorem eq_zero_of_l1_eq_zero {k : (ι → ℤ) →₀ Matrix n n ℂ} (hk : l1 k ≤ 0) : k = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun v (_ : v ∈ k.support) ↦ norm_nonneg (k v)).1
    (le_antisymm hk (l1_nonneg k))
  refine Finsupp.ext fun v ↦ ?_
  by_cases hv : v ∈ k.support
  · simpa using h v hv
  · simpa using Finsupp.notMem_support_iff.1 hv

omit [DecidableEq ι] in
/-- **The remainder of the jet of the inverse**: the product of the kernel jet `J(s)` with the
inverse jet `b₀ + s b₁ + s² b₂`, in the twisted algebra of phase `s θ`, is `1 + O(|s|³)`. -/
theorem KJet.exists_norm_mul_invJet_sub_one_le (Θ : ι → ι → ℝ) (J : KJet ι n)
    (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det) {ε : ℝ≥0} (hb : ExpMoments ε J.invK₀) :
    ∃ K, ∀ s, |s| ≤ 1 →
      ‖(TwistedL1.ofFinsupp (J.eval s) * TwistedL1.ofKernel
          (J.invK₀ + (s : ℂ) • J.invK₁ Θ + (s : ℂ) ^ 2 • J.invK₂ Θ) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) - 1‖ ≤ K * |s| ^ 3 := by
  set bj : Fin 3 → (ι → ℤ) → Matrix n n ℂ := ![J.invK₀, J.invK₁ Θ, J.invK₂ Θ] with hbj
  set φ : Fin 3 → (ι → ℤ) → (ι → ℤ) → ℂ :=
    ![fun _ _ ↦ 1, phaseCoeff₁ (intPhase Θ), phaseCoeff₂ (intPhase Θ)] with hφ
  have hbm (b : Fin 3) : ExpMoments ε (bj b) := by
    fin_cases b
    · exact hb
    · exact J.expMoments_invK₁ Θ hb
    · exact J.expMoments_invK₂ Θ hb
  have hkm (a : Fin 3) : ExpMoments ε ⇑(J.comp a) := expMoments_finsupp _
  have hPm (c a b : Fin 3) : ExpMoments ε (tconv (φ c) ⇑(J.comp a) (bj b)) := by
    fin_cases c
    · exact (hkm a).tconv_one (hbm b)
    · exact (hkm a).tconv_phaseCoeff₁ Θ (hbm b)
    · exact (hkm a).tconv_phaseCoeff₂ Θ (hbm b)
  set M := ∑ a, ∑ b, |Θ a b| with hM
  set N : Fin 3 → Fin 3 → ℝ := fun a b ↦ (∑' v, SubmulWeight.expPoly ε 3 v * ‖J.comp a v‖) *
    ∑' w, SubmulWeight.expPoly ε 3 w * ‖bj b w‖ with hN
  refine ⟨∑ a, ∑ b, ∑ c, (∑' v, SubmulWeight.expL1 ε v * ‖tconv (φ c) ⇑(J.comp a) (bj b) v‖) +
    ∑ a, ∑ b, 4 * M ^ 3 * N a b, fun s hs ↦ ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → Fin 3 → Fin 3 →
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      P = fun c a b ↦ TwistedL1.ofKernel (tconv (φ c) ⇑(J.comp a) (bj b)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → Fin 3 → TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n,
      R = fun a b ↦ TwistedL1.ofKernel (tconv (phaseRem (intPhase Θ) s) ⇑(J.comp a) (bj b)) :=
    ⟨_, rfl⟩
  have hXB (a b : Fin 3) : (TwistedL1.ofFinsupp (J.comp a) * TwistedL1.ofKernel (bj b) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      ∑ c : Fin 3, (s : ℂ) ^ (c : ℕ) • P c a b + R a b := by
    rw [ofFinsupp_mul_ofKernel_eq Θ s _ (hbm b), hP, hR, Fin.sum_univ_three]
    simp [hφ]
  have hHj : (TwistedL1.ofFinsupp (J.eval s) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      ∑ a : Fin 3, (s : ℂ) ^ (a : ℕ) • TwistedL1.ofFinsupp (J.comp a) := by
    rw [KJet.eval, TwistedL1.ofFinsupp_sum]
    simp only [TwistedL1.ofFinsupp_smul]
  have hJb : (TwistedL1.ofKernel (J.invK₀ + (s : ℂ) • J.invK₁ Θ + (s : ℂ) ^ 2 • J.invK₂ Θ) :
      TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) =
      ∑ b : Fin 3, (s : ℂ) ^ (b : ℕ) • TwistedL1.ofKernel (bj b) := by
    refine TwistedL1.ext ?_
    rw [TwistedL1.kernel_ofKernel ((hb.add ((J.expMoments_invK₁ Θ hb).smul _)).add
      ((J.expMoments_invK₂ Θ hb).smul _)).wSummable, TwistedL1.kernel_sum, Fin.sum_univ_three]
    simp only [TwistedL1.kernel_smul, TwistedL1.kernel_ofKernel (hbm _).wSummable]
    simp [hbj]
  have hI0 : P 0 0 0 = 1 := by
    rw [hP]
    refine TwistedL1.ext ?_
    rw [TwistedL1.kernel_ofKernel (hPm 0 0 0).wSummable, TwistedL1.kernel_one]
    simpa [hφ, hbj, KJet.comp, KJet.invK₀] using tconv_one_invKernel hk₀
  have hI1 : P 0 0 1 + P 0 1 0 + P 1 0 0 = 0 := by
    rw [hP]
    refine TwistedL1.ext ?_
    simp only [TwistedL1.kernel_add, TwistedL1.kernel_zero,
      TwistedL1.kernel_ofKernel (hPm _ _ _).wSummable]
    simpa [hφ, hbj, KJet.comp] using J.tconv_invK_one Θ hk₀ hb
  have hI2 : P 0 0 2 + P 0 1 1 + P 0 2 0 + P 1 0 1 + P 1 1 0 + P 2 0 0 = 0 := by
    rw [hP]
    refine TwistedL1.ext ?_
    simp only [TwistedL1.kernel_add, TwistedL1.kernel_zero,
      TwistedL1.kernel_ofKernel (hPm _ _ _).wSummable]
    simpa [hφ, hbj, KJet.comp] using J.tconv_invK_two Θ hk₀ hb
  have hexp : (TwistedL1.ofFinsupp (J.eval s) * TwistedL1.ofKernel
      (J.invK₀ + (s : ℂ) • J.invK₁ Θ + (s : ℂ) ^ 2 • J.invK₂ Θ) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) - 1 =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (if (a : ℕ) + b + c ≤ 2 then 0 else (s : ℂ) ^ ((a : ℕ) + b + c)) • P c a b +
      ∑ a : Fin 3, ∑ b : Fin 3, (s : ℂ) ^ ((a : ℕ) + b) • R a b := by
    rw [hHj, hJb, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, hXB]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, pow_one, one_smul, zero_add, add_zero, Nat.reduceAdd, Nat.reduceLeDiff,
      ite_true, ite_false, zero_smul]
    linear_combination (norm := module) hI0 + (s : ℂ) • hI1 + (s : ℂ) ^ 2 • hI2
  rw [hexp]
  have hs0 := abs_nonneg s
  have hPn (c a b : Fin 3) : ‖P c a b‖ =
      ∑' v, SubmulWeight.expL1 ε v * ‖tconv (φ c) ⇑(J.comp a) (bj b) v‖ := by
    rw [hP]
    exact TwistedL1.norm_ofKernel (hPm c a b).wSummable
  have hRn (a b : Fin 3) : ‖R a b‖ ≤ |s| ^ 3 * (4 * M ^ 3 * N a b) := by
    rw [hR]
    exact norm_ofKernel_tconv_phaseRem_le Θ s (hkm a) (hbm b)
  have hite (d : ℕ) : ‖(if d ≤ 2 then (0 : ℂ) else (s : ℂ) ^ d)‖ ≤ |s| ^ 3 := by
    split_ifs with h
    · simp only [norm_zero]
      positivity
    · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_of_le_one hs0 hs (by omega)
  calc _ ≤ ‖∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (if (a : ℕ) + b + c ≤ 2 then 0 else (s : ℂ) ^ ((a : ℕ) + b + c)) • P c a b‖ +
        ‖∑ a : Fin 3, ∑ b : Fin 3, (s : ℂ) ^ ((a : ℕ) + b) • R a b‖ := norm_add_le _ _
    _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, |s| ^ 3 * ‖P c a b‖ +
        ∑ a : Fin 3, ∑ b : Fin 3, |s| ^ 3 * (4 * M ^ 3 * N a b) := by
      refine add_le_add ?_ ?_
      · refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦
          norm_sum_le_of_le _ fun c _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hite _) (norm_nonneg _)
      · refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ ?_
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hRn a b)
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_one₀ hs0 hs
    _ = _ := by
      simp only [hPn, ← Finset.mul_sum]
      ring

/-! ### The trace pairing -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_eq_sum_of_subset (k : (ι → ℤ) → Matrix n n ℂ) {l : (ι → ℤ) →₀ Matrix n n ℂ}
    {S : Finset (ι → ℤ)} (hS : l.support ⊆ S) :
    tracePair k l = ∑ u ∈ S, (k (-u) * l u).trace := by
  rw [tracePair]
  exact Finset.sum_subset hS fun u _ hu ↦ by simp [Finsupp.notMem_support_iff.1 hu]

omit [Fintype ι] [DecidableEq ι] in
/-- `|∑_u tr (k(-u) l(u))| ≤ |n| sup ‖k‖ ‖l‖₁`. -/
theorem norm_tracePair_le {k : (ι → ℤ) → Matrix n n ℂ} {X : ℝ} (hk : ∀ v, ‖k v‖ ≤ X)
    (l : (ι → ℤ) →₀ Matrix n n ℂ) : ‖tracePair k l‖ ≤ Fintype.card n * X * l1 l := by
  rw [tracePair, l1, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  refine (norm_trace_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _))) (Nat.cast_nonneg _)

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_add_left (k k' : (ι → ℤ) → Matrix n n ℂ) (l : (ι → ℤ) →₀ Matrix n n ℂ) :
    tracePair (k + k') l = tracePair k l + tracePair k' l := by
  simp only [tracePair, Pi.add_apply, add_mul, Matrix.trace_add, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_sub_left (k k' : (ι → ℤ) → Matrix n n ℂ) (l : (ι → ℤ) →₀ Matrix n n ℂ) :
    tracePair (k - k') l = tracePair k l - tracePair k' l := by
  simp only [tracePair, Pi.sub_apply, sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_smul_left (c : ℂ) (k : (ι → ℤ) → Matrix n n ℂ) (l : (ι → ℤ) →₀ Matrix n n ℂ) :
    tracePair (c • k) l = c * tracePair k l := by
  simp only [tracePair, Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_add_right (k : (ι → ℤ) → Matrix n n ℂ) (l l' : (ι → ℤ) →₀ Matrix n n ℂ) :
    tracePair k (l + l') = tracePair k l + tracePair k l' := by
  classical
  rw [tracePair_eq_sum_of_subset k (Finsupp.support_add (g₁ := l) (g₂ := l')),
    tracePair_eq_sum_of_subset k (Finset.subset_union_left (s₂ := l'.support)),
    tracePair_eq_sum_of_subset k (Finset.subset_union_right (s₁ := l.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.add_apply, mul_add, Matrix.trace_add]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_smul_right (k : (ι → ℤ) → Matrix n n ℂ) (c : ℂ)
    (l : (ι → ℤ) →₀ Matrix n n ℂ) : tracePair k (c • l) = c * tracePair k l := by
  rw [tracePair_eq_sum_of_subset k (Finsupp.support_smul (b := c) (g := l)), tracePair,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finsupp.smul_apply, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem tracePair_sub_right (k : (ι → ℤ) → Matrix n n ℂ) (l l' : (ι → ℤ) →₀ Matrix n n ℂ) :
    tracePair k (l - l') = tracePair k l - tracePair k l' := by
  have h := tracePair_add_right k (l - l') l'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

omit [DecidableEq ι] in
/-- **The trace of the product at the origin is the pairing**: `tr (x ⋆_s k)(0) =
∑_u tr (x(-u) k(u))`, the phase `e^{isθ(-u, u)}` being `1` for antisymmetric `Θ`. -/
theorem trace_kernel_mul_ofFinsupp_zero (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b) (s : ℝ)
    {ε : ℝ≥0} (x : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    ((x * TwistedL1.ofFinsupp k).kernel 0).trace = tracePair x.kernel k := by
  rw [TwistedL1.kernel_mul, TwistedL1.kernel_ofFinsupp, tconv_finsupp_right, Matrix.trace_sum,
    tracePair]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hph : phase (s • intPhase Θ) (0 - u) u = 1 := by
    simp only [phase, AddMonoidHom.smul_apply, zero_sub, map_neg, AddMonoidHom.neg_apply,
      intPhase_self Θ hΘ u, neg_zero, smul_eq_mul, mul_zero, ofReal_zero, zero_mul,
      Complex.exp_zero]
  rw [hph, one_smul, zero_sub]

/-! ### The truncated calculus against the inverse jet -/

omit [DecidableEq ι] in
theorem KJet.smooth_symb (J : KJet ι n) : (KJet.symb J).Smooth :=
  ⟨contDiff_symbOn _ _, contDiff_symbOn _ _, contDiff_symbOn _ _⟩

theorem KJet.periodic_symb (J : KJet ι n) : (KJet.symb J).Periodic :=
  ⟨isPeriodic_symbOn _ _, isPeriodic_symbOn _ _, isPeriodic_symbOn _ _⟩

/-- **The truncated calculus against the inverse jet**: the traces per cell of the coefficients
of `starInv Θ (symb J) ⋆ symb W` are the pairings `∑_u tr (b_i(-u) W_j(u))` of the inverse jet
`b₀, b₁, b₂` with `W`, `i + j = 0, 1, 2`. -/
theorem KJet.traceCell_star_starInv (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b)
    (J W : KJet ι n) (hk₀ : ∀ κ, IsUnit (MagneticKernel.symb J.k₀ κ).det) {ε : ℝ≥0}
    (hb : ExpMoments ε J.invK₀) :
    MagneticSymbol.traceCell (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (KJet.symb J))
        (KJet.symb W)).c₀ = tracePair J.invK₀ W.k₀ ∧
    MagneticSymbol.traceCell (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (KJet.symb J))
        (KJet.symb W)).c₁ = tracePair J.invK₀ W.k₁ + tracePair (J.invK₁ Θ) W.k₀ ∧
    MagneticSymbol.traceCell (MagneticSymbol.star Θ (MagneticSymbol.starInv Θ (KJet.symb J))
        (KJet.symb W)).c₂ =
      tracePair J.invK₀ W.k₂ + tracePair (J.invK₁ Θ) W.k₁ + tracePair (J.invK₂ Θ) W.k₀ := by
  set G := MagneticSymbol.starInv Θ (KJet.symb J) with hGdef
  set S := KJet.symb W with hSdef
  have hu (κ : ι → ℝ) : IsUnit ((KJet.symb J).c₀ κ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (hk₀ κ)
  have hG : G.Smooth := (J.smooth_symb).starInv hu
  have hGp : G.Periodic := (J.periodic_symb).starInv
  have hS : S.Smooth := W.smooth_symb
  have hSp : S.Periodic := W.periodic_symb
  have h₀ : G.c₀ = symbT J.invK₀ := (J.symbT_invK₀ hk₀ hb).symm
  have h₁ : G.c₁ = symbT (J.invK₁ Θ) := (J.symbT_invK₁ Θ hk₀ hb).symm
  have h₂ : G.c₂ = symbT (J.invK₂ Θ) := (J.symbT_invK₂ Θ hk₀ hb).symm
  have hb₁ := J.expMoments_invK₁ Θ hb
  have hb₂ := J.expMoments_invK₂ Θ hb
  have hpair (b : (ι → ℤ) → Matrix n n ℂ) (hbm : ExpMoments ε b)
      (l : (ι → ℤ) →₀ Matrix n n ℂ) :
      MagneticSymbol.traceCell (fun κ ↦ symbT b κ * MagneticKernel.symb l κ) = tracePair b l :=
    traceCell_symbT_mul_symb hbm.summable_norm l
  have hc (F H : (ι → ℝ) → Matrix n n ℂ) (hF : Continuous F) (hH : Continuous H) :
      Continuous fun κ ↦ F κ * H κ := hF.mul hH
  refine ⟨?_, ?_, ?_⟩
  · rw [MagneticSymbol.star_c₀_eq, h₀]
    exact hpair _ hb W.k₀
  · rw [MagneticSymbol.star_c₁_eq,
      MagneticSymbol.traceCell_add (F := fun κ ↦ G.c₀ κ * S.c₁ κ + G.c₁ κ * S.c₀ κ)
        (G := fun κ ↦ MagneticSymbol.bidiff₁ Θ G.c₀ S.c₀ κ)
        ((hc _ _ hG.1.continuous hS.2.1.continuous).add (hc _ _ hG.2.1.continuous hS.1.continuous))
        (MagneticSymbol.contDiff_bidiff₁ hG.1 hS.1).continuous,
      MagneticSymbol.traceCell_add (F := fun κ ↦ G.c₀ κ * S.c₁ κ)
        (G := fun κ ↦ G.c₁ κ * S.c₀ κ) (hc _ _ hG.1.continuous hS.2.1.continuous)
        (hc _ _ hG.2.1.continuous hS.1.continuous)]
    have hB : MagneticSymbol.traceCell (fun κ ↦ MagneticSymbol.bidiff₁ Θ G.c₀ S.c₀ κ) = 0 := by
      unfold MagneticSymbol.traceCell
      rw [MagneticSymbol.integral_trace_bidiff₁ hΘ (fun _ ↦ mul_one _) hG.1 hS.1
        hGp.1.isQPeriodic hSp.1.isQPeriodic, mul_zero]
    rw [hB, add_zero, h₀, h₁]
    exact congrArg₂ (· + ·) (hpair _ hb W.k₁) (hpair _ hb₁ W.k₀)
  · rw [MagneticSymbol.traceCell_star_c₂ hΘ hG hS hGp hSp,
      MagneticSymbol.traceCell_add (F := fun κ ↦ G.c₀ κ * S.c₂ κ + G.c₁ κ * S.c₁ κ)
        (G := fun κ ↦ G.c₂ κ * S.c₀ κ)
        ((hc _ _ hG.1.continuous hS.2.2.continuous).add
          (hc _ _ hG.2.1.continuous hS.2.1.continuous)) (hc _ _ hG.2.2.continuous hS.1.continuous),
      MagneticSymbol.traceCell_add (F := fun κ ↦ G.c₀ κ * S.c₂ κ)
        (G := fun κ ↦ G.c₁ κ * S.c₁ κ) (hc _ _ hG.1.continuous hS.2.2.continuous)
        (hc _ _ hG.2.1.continuous hS.2.1.continuous), h₀, h₁, h₂]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hpair _ hb W.k₂) (hpair _ hb₁ W.k₁))
      (hpair _ hb₂ W.k₀)

omit [DecidableEq ι] in
theorem KJet.ofKernel_invJet_eq (Θ : ι → ι → ℝ) (J : KJet ι n) {ε : ℝ≥0}
    (hb : ExpMoments ε J.invK₀) (s : ℝ) {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} :
    (TwistedL1.ofKernel (J.invK₀ + (s : ℂ) • J.invK₁ Θ + (s : ℂ) ^ 2 • J.invK₂ Θ) :
        TwistedL1 (SubmulWeight.expL1 ε) θ n) =
      TwistedL1.ofKernel J.invK₀ + (s : ℂ) • TwistedL1.ofKernel (J.invK₁ Θ) +
        (s : ℂ) ^ 2 • TwistedL1.ofKernel (J.invK₂ Θ) := by
  have h₁ := J.expMoments_invK₁ Θ hb
  have h₂ := J.expMoments_invK₂ Θ hb
  refine TwistedL1.ext ?_
  rw [TwistedL1.kernel_ofKernel ((hb.add (h₁.smul _)).add (h₂.smul _)).wSummable]
  simp only [TwistedL1.kernel_add, TwistedL1.kernel_smul,
    TwistedL1.kernel_ofKernel hb.wSummable, TwistedL1.kernel_ofKernel h₁.wSummable,
    TwistedL1.kernel_ofKernel h₂.wSummable]

/-- **The second-order trace expansion of the magnetic inverse**: for an exponential family `h`
with invertible symbol at `s = 0`, kernel jet `J_h` (supports in a ball, cubic remainder) and a
finitely supported family `w` with kernel jet `J_w` (cubic remainder), the inverse `b(s)` of
`h(s)` in the weighted twisted `ℓ¹` algebra of phase `s θ`, `θ = intPhase Θ` with `Θ`
antisymmetric, satisfies
`tr (b(s) ⋆_s w(s))(0) = ∑_{j ≤ 2} s^j Tr_□ ((J_h⁻¹)_⋆ ⋆ J_w)_j + O(|s|³)`,
with `(J_h⁻¹)_⋆ = starInv Θ (symb J_h)` the truncated `⋆`-inverse of the symbol jet. -/
theorem IsExpFamily.exists_norm_trace_inverse_mul_sub_le (Θ : ι → ι → ℝ)
    (hΘ : ∀ a b, Θ b a = -Θ a b) {h w : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hh : IsExpFamily h)
    (h0 : ∀ κ, IsUnit (symb (h 0) κ).det) {Jh Jw : KJet ι n} {r : ℕ} {Bh Mw Bw : ℝ}
    (hJr : ∀ i, ∀ v ∈ (Jh.comp i).support, rad v ≤ r) (hhr : ∀ s, ∀ v ∈ (h s).support, rad v ≤ r)
    (hJh : ∀ s, |s| ≤ 1 → l1 (h s - Jh.eval s) ≤ Bh * |s| ^ 3) (hwM : ∀ s, l1 (w s) ≤ Mw)
    (hJw : ∀ s, |s| ≤ 1 → l1 (w s - Jw.eval s) ≤ Bw * |s| ^ 3) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
      IsUnit (TwistedL1.ofFinsupp (h s) :
        TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) ∧
      ‖((Ring.inverse (TwistedL1.ofFinsupp (h s) :
          TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) *
          TwistedL1.ofFinsupp (w s)).kernel 0).trace -
        (MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₀ +
          (s : ℂ) * MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₁ +
          (s : ℂ) ^ 2 * MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₂)‖ ≤ C * |s| ^ 3 := by
  classical
  -- the jet at `s = 0` is `h 0`
  have hJ0 : h 0 = Jh.k₀ := by
    have h1 := hJh 0 (by simp)
    rw [abs_zero, zero_pow (by norm_num), mul_zero] at h1
    have h2 := eq_zero_of_l1_eq_zero h1
    rw [sub_eq_zero, KJet.eval_eq] at h2
    simpa using h2
  have hk₀ : ∀ κ, IsUnit (symb Jh.k₀ κ).det := hJ0 ▸ h0
  obtain ⟨C₁, ε₁, hε₁, hb⟩ := exists_norm_invKernel_le h0
  set ε : ℝ≥0 := ⟨ε₁ / 2, (half_pos hε₁).le⟩ with hεdef
  have hbm : ExpMoments ε Jh.invK₀ := by
    have := expMoments_of_norm_le hε₁ hb
    rwa [hJ0] at this
  have hb₁ := Jh.expMoments_invK₁ Θ hbm
  have hb₂ := Jh.expMoments_invK₂ Θ hbm
  obtain ⟨s₁, hs₁, Cb, Hb⟩ := hh.exists_isUnit_twisted_of_le Θ hε₁ h0 hb
  obtain ⟨K, HK⟩ := Jh.exists_norm_mul_invJet_sub_one_le Θ hk₀ hbm
  -- the constants
  set N₀ := ∑' v, SubmulWeight.expL1 ε v * ‖Jh.invK₀ v‖ with hN₀
  set N₁ := ∑' v, SubmulWeight.expL1 ε v * ‖Jh.invK₁ Θ v‖ with hN₁
  set N₂ := ∑' v, SubmulWeight.expL1 ε v * ‖Jh.invK₂ Θ v‖ with hN₂
  set NJ := N₀ + N₁ + N₂ with hNJ
  set D := Real.exp (ε * r) * Bh * NJ + K with hD
  set T := ‖tracePair (Jh.invK₁ Θ) Jw.k₂‖ + ‖tracePair (Jh.invK₂ Θ) Jw.k₁‖ +
    ‖tracePair (Jh.invK₂ Θ) Jw.k₂‖ with hT
  refine ⟨ε, NNReal.coe_pos.1 (half_pos hε₁), min s₁ 1, lt_min hs₁ one_pos,
    Fintype.card n * (Cb * D) * Mw + Fintype.card n * NJ * Bw + T, fun s hs ↦ ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  have hs0 := abs_nonneg s
  obtain ⟨hu, hCb⟩ := Hb s (hs.trans (min_le_left _ _))
  refine ⟨hu, ?_⟩
  set x : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n := TwistedL1.ofFinsupp (h s)
    with hx
  set Hj : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n :=
    TwistedL1.ofFinsupp (Jh.eval s) with hHj
  set Jb : TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n :=
    TwistedL1.ofKernel (Jh.invK₀ + (s : ℂ) • Jh.invK₁ Θ + (s : ℂ) ^ 2 • Jh.invK₂ Θ) with hJb
  set b := Ring.inverse x with hbdef
  -- `‖Jb‖ ≤ NJ`
  have hJbn : ‖Jb‖ ≤ NJ := by
    rw [hJb, Jh.ofKernel_invJet_eq Θ hbm s]
    have e₀ := TwistedL1.norm_ofKernel (ω := SubmulWeight.expL1 ε) (θ := s • intPhase Θ)
      hbm.wSummable
    have e₁ := TwistedL1.norm_ofKernel (ω := SubmulWeight.expL1 ε) (θ := s • intPhase Θ)
      hb₁.wSummable
    have e₂ := TwistedL1.norm_ofKernel (ω := SubmulWeight.expL1 ε) (θ := s • intPhase Θ)
      hb₂.wSummable
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [e₀]
    · rw [norm_smul, e₁, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (tsum_nonneg fun v ↦ mul_nonneg
        ((SubmulWeight.expL1 ε).nonneg v) (norm_nonneg _)) hs1
    · rw [norm_smul, e₂, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (tsum_nonneg fun v ↦ mul_nonneg
        ((SubmulWeight.expL1 ε).nonneg v) (norm_nonneg _)) (pow_le_one₀ hs0 hs1)
  have hNJ0 : 0 ≤ NJ := (norm_nonneg _).trans hJbn
  -- `‖x - Hj‖ ≤ e^{εr} B |s|³`
  have hxH : ‖x - Hj‖ ≤ Real.exp (ε * r) * (Bh * |s| ^ 3) := by
    rw [hx, hHj, ← TwistedL1.ofFinsupp_sub]
    exact (norm_ofFinsupp_le_of_rad ε (rad_le_of_mem_support_sub_eval hJr (hhr s) s)).trans
      (mul_le_mul_of_nonneg_left (hJh s hs1) (Real.exp_pos _).le)
  -- `‖x Jb - 1‖ ≤ D |s|³`
  have hxJ : ‖x * Jb - 1‖ ≤ D * |s| ^ 3 := by
    have e : x * Jb - 1 = (x - Hj) * Jb + (Hj * Jb - 1) := by noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := HK s hs1
    calc ‖(x - Hj) * Jb‖ + ‖Hj * Jb - 1‖ ≤ ‖x - Hj‖ * ‖Jb‖ + K * |s| ^ 3 :=
          add_le_add (norm_mul_le _ _) h1
      _ ≤ Real.exp (ε * r) * (Bh * |s| ^ 3) * NJ + K * |s| ^ 3 :=
          add_le_add (mul_le_mul hxH hJbn (norm_nonneg _) (by
            exact (norm_nonneg _).trans hxH)) le_rfl
      _ = D * |s| ^ 3 := by rw [hD]; ring
  -- `‖b - Jb‖ ≤ Cb D |s|³`
  have hbJ : ‖b - Jb‖ ≤ Cb * D * |s| ^ 3 := by
    have e : b - Jb = b * (1 - x * Jb) := by
      rw [mul_sub, mul_one, ← mul_assoc, hbdef, Ring.inverse_mul_cancel x hu, one_mul]
    rw [e, mul_assoc]
    refine (norm_mul_le _ _).trans (mul_le_mul hCb ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hCb))
    rwa [norm_sub_rev]
  -- the trace as a pairing
  rw [trace_kernel_mul_ofFinsupp_zero Θ hΘ s b (w s)]
  obtain ⟨c₀, c₁, c₂⟩ := Jh.traceCell_star_starInv Θ hΘ Jw hk₀ hbm
  rw [c₀, c₁, c₂]
  have hJbk : Jb.kernel = Jh.invK₀ + (s : ℂ) • Jh.invK₁ Θ + (s : ℂ) ^ 2 • Jh.invK₂ Θ :=
    TwistedL1.kernel_ofKernel ((hbm.add (hb₁.smul _)).add (hb₂.smul _)).wSummable
  have hsplit : tracePair b.kernel (w s) = tracePair (b - Jb).kernel (w s) +
      tracePair Jb.kernel (w s - Jw.eval s) + tracePair Jb.kernel (Jw.eval s) := by
    rw [TwistedL1.kernel_sub, tracePair_sub_left, tracePair_sub_right]
    ring
  have hexp : tracePair Jb.kernel (Jw.eval s) =
      (tracePair Jh.invK₀ Jw.k₀ + (s : ℂ) * (tracePair Jh.invK₀ Jw.k₁ +
        tracePair (Jh.invK₁ Θ) Jw.k₀) + (s : ℂ) ^ 2 * (tracePair Jh.invK₀ Jw.k₂ +
        tracePair (Jh.invK₁ Θ) Jw.k₁ + tracePair (Jh.invK₂ Θ) Jw.k₀)) +
      ((s : ℂ) ^ 3 * (tracePair (Jh.invK₁ Θ) Jw.k₂ + tracePair (Jh.invK₂ Θ) Jw.k₁) +
        (s : ℂ) ^ 4 * tracePair (Jh.invK₂ Θ) Jw.k₂) := by
    rw [hJbk, KJet.eval_eq]
    simp only [tracePair_add_left, tracePair_smul_left, tracePair_add_right,
      tracePair_smul_right]
    ring
  rw [hsplit, hexp]
  have hrest : ‖(s : ℂ) ^ 3 * (tracePair (Jh.invK₁ Θ) Jw.k₂ + tracePair (Jh.invK₂ Θ) Jw.k₁) +
      (s : ℂ) ^ 4 * tracePair (Jh.invK₂ Θ) Jw.k₂‖ ≤ T * |s| ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, hT]
    have h4 : |s| ^ 4 ≤ |s| ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
    have hT1 := norm_add_le (tracePair (Jh.invK₁ Θ) Jw.k₂) (tracePair (Jh.invK₂ Θ) Jw.k₁)
    have hn := norm_nonneg (tracePair (Jh.invK₂ Θ) Jw.k₂)
    nlinarith [pow_nonneg hs0 3, pow_nonneg hs0 4]
  have h1 : ‖tracePair (b - Jb).kernel (w s)‖ ≤ Fintype.card n * (Cb * D * |s| ^ 3) * Mw :=
    (norm_tracePair_le (fun v ↦ ((b - Jb).norm_kernel_le v).trans hbJ) (w s)).trans
      (mul_le_mul_of_nonneg_left (hwM s) (mul_nonneg (Nat.cast_nonneg _)
        ((norm_nonneg _).trans hbJ)))
  have h2 : ‖tracePair Jb.kernel (w s - Jw.eval s)‖ ≤ Fintype.card n * NJ * (Bw * |s| ^ 3) :=
    (norm_tracePair_le (fun v ↦ (Jb.norm_kernel_le v).trans hJbn) _).trans
      (mul_le_mul_of_nonneg_left (hJw s hs1) (mul_nonneg (Nat.cast_nonneg _) hNJ0))
  calc _ = ‖tracePair (b - Jb).kernel (w s) + tracePair Jb.kernel (w s - Jw.eval s) +
        ((s : ℂ) ^ 3 * (tracePair (Jh.invK₁ Θ) Jw.k₂ + tracePair (Jh.invK₂ Θ) Jw.k₁) +
          (s : ℂ) ^ 4 * tracePair (Jh.invK₂ Θ) Jw.k₂)‖ := by ring_nf
    _ ≤ ‖tracePair (b - Jb).kernel (w s)‖ + ‖tracePair Jb.kernel (w s - Jw.eval s)‖ +
        ‖(s : ℂ) ^ 3 * (tracePair (Jh.invK₁ Θ) Jw.k₂ + tracePair (Jh.invK₂ Θ) Jw.k₁) +
          (s : ℂ) ^ 4 * tracePair (Jh.invK₂ Θ) Jw.k₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ Fintype.card n * (Cb * D * |s| ^ 3) * Mw + Fintype.card n * NJ * (Bw * |s| ^ 3) +
        T * |s| ^ 3 := add_le_add (add_le_add h1 h2) hrest
    _ = _ := by ring

/-- **The second-order trace expansion with the jets of the families**: the kernel jets of two
exponential families (`IsExpFamily.exists_jet`) give the expansion
`tr (h(s)⁻¹ ⋆_s w(s))(0) = ∑_{j ≤ 2} s^j Tr_□ (starInv Θ (symb J_h) ⋆ symb J_w)_j + O(|s|³)`. -/
theorem IsExpFamily.exists_trace_inverse_mul_expansion (Θ : ι → ι → ℝ)
    (hΘ : ∀ a b, Θ b a = -Θ a b) {h w : ℝ → (ι → ℤ) →₀ Matrix n n ℂ} (hh : IsExpFamily h)
    (hw : IsExpFamily w) (h0 : ∀ κ, IsUnit (symb (h 0) κ).det) :
    ∃ (Jh Jw : KJet ι n) (Bh Bw : ℝ), (∀ s, |s| ≤ 1 → l1 (h s - Jh.eval s) ≤ Bh * |s| ^ 3) ∧
      (∀ s, |s| ≤ 1 → l1 (w s - Jw.eval s) ≤ Bw * |s| ^ 3) ∧
      ∃ ε : ℝ≥0, 0 < ε ∧ ∃ s₀ > 0, ∃ C, ∀ s, |s| ≤ s₀ →
        IsUnit (TwistedL1.ofFinsupp (h s) :
          TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) ∧
        ‖((Ring.inverse (TwistedL1.ofFinsupp (h s) :
            TwistedL1 (SubmulWeight.expL1 ε) (s • intPhase Θ) n) *
            TwistedL1.ofFinsupp (w s)).kernel 0).trace -
          (MagneticSymbol.traceCell (MagneticSymbol.star Θ
              (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₀ +
            (s : ℂ) * MagneticSymbol.traceCell (MagneticSymbol.star Θ
              (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₁ +
            (s : ℂ) ^ 2 * MagneticSymbol.traceCell (MagneticSymbol.star Θ
              (MagneticSymbol.starInv Θ (KJet.symb Jh)) (KJet.symb Jw)).c₂)‖ ≤
          C * |s| ^ 3 := by
  obtain ⟨Jh, r, -, Bh, -, hJr, hhr, -, hJh, -⟩ := hh.exists_jet
  obtain ⟨Jw, -, Mw, Bw, -, -, -, hwM, hJw, -⟩ := hw.exists_jet
  exact ⟨Jh, Jw, Bh, Bw, hJh, hJw,
    hh.exists_norm_trace_inverse_mul_sub_le Θ hΘ h0 hJr hhr hJh hwM hJw⟩

end TraceExpansion

end MagneticKernel
