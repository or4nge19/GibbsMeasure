/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauGreenDecay

/-!
# Pointwise bounds of the Landau propagator of block means, uniformly in the level

On the fine torus `(ℤ/L^k N)^ι` (`d = #ι`, `L` odd, `L ≥ 3`) with blocks of side `ℓ = L^k`, the
inverse of the Landau form `𝒜 = curlᵀ curl + ∇ R ∇ᵀ + a ℓ^{d-4} QᵀQ` (`lineLandauForm`) has the
block form of the first bound of T. Bałaban, CMP 99 (1985), 389, (3.42) on `1`-forms at `U = 1`
(`exists_abs_inv_lineLandauForm_mulVec_le_of_block`): for `f` supported on the links based in
one block `z'` with `|f| ≤ m`,

  `|(𝒜⁻¹ f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m`,

`B`, `δ` depending on `d`, `L` and `a` only. In the physical units of the lattice of spacing `η`
this is `|(G λ)(x)| ≤ B (L^k η)² e^{-δ d(y, y')} |λ|`: the first bound of CMP 95 (1984),
Proposition 1.2, (1.127), uniformly in `k`.

**Proof** (CMP 95 (1.132)–(1.133)). With the componentwise block-mean Green function
`G = linkDiag G′` and `Y = G⁻¹ - 𝒜`,
`𝒜⁻¹ f = G f + G Y G f + ⟨(G Y)(l, ·), 𝒜⁻¹ Y G f⟩`
(`Matrix.inv_mulVec_apply_eq_add_add_dotProduct`). `G` has the block form of the scalar
`G′` (`exists_abs_linkDiag_inv_meanForm_mulVec_le_of_block`), `Y` has entries
`C ℓ^{-2-d} e^{-δ d / ℓ}` (`exists_abs_linkDiag_meanForm_sub_lineLandauForm_apply_le`), so
`G Y G f` and `Y G f` decay from the block `z'` and the rows of `G Y` decay with amplitude
`ℓ^{-d}` (`abs_mulVec_le_of_coarse`, `abs_mulVec_le_of_block_of_coarse`, through
`Matrix.abs_mulVec_le_sum_of_fibre`); the last pairing is the weighted `L²` estimate
`exists_abs_dotProduct_inv_lineLandauForm_mulVec_le` with the weight `-(ε / ℓ) d(·, l)`
(`sum_sq_exp_mul_abs_div_le_of_row`, `sum_sq_exp_mul_abs_div_le_of_coarse`).

The proof runs for any `D 𝒜⁻¹` whose comparison `D linkDiag G′` has the block form of order `p`
(`exists_abs_mul_inv_lineLandauForm_mulVec_le_of_block`, with
`Matrix.mul_inv_mulVec_apply_eq_add_add_dotProduct`): `D = 1`, `p = 2` gives the bound above, and
the componentwise difference `D = linkDiag N_ν` (`linkDiag_diffMatrix_mulVec_apply`), `p = 1`,
with the difference bound of `G′` (`exists_abs_inv_meanForm_mulVec_sub_le_of_block`), gives the
second bound of (3.42), `|(𝒜⁻¹ f)(l + e_ν) - (𝒜⁻¹ f)(l)| ≤ B ℓ e^{-δ d(⌊l⌋, z')} m`
(`exists_abs_inv_lineLandauForm_mulVec_sub_le_of_block`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### Blocks of links and exponential sums -/

section Coarse

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

variable (n N) in
/-- The block of side `n` of the base of a link. -/
abbrev linkBlock (l : LatticeLink (ι → ZMod (n * N)) ι) : ι → ZMod N :=
  torusBlockIndex n N l.site

/-- The fibres of the blocking of the links have `d n^d` links:
`∑_l F(⌊l⌋) = d n^d ∑_z F(z)`. -/
theorem sum_comp_linkBlock (F : (ι → ZMod N) → ℝ) :
    ∑ l : LatticeLink (ι → ZMod (n * N)) ι, F (linkBlock n N l) =
      (Fintype.card ι * (n : ℝ) ^ Fintype.card ι) * ∑ z, F z := by
  rw [sum_latticeLink_eq]
  simp only [linkBlock, sum_comp_torusBlockIndex, sum_const, card_univ, nsmul_eq_mul]
  ring

omit [LinearOrder ι] in
/-- **Fine decay at the block scale is coarse decay**:
`e^{-(c / n) d(x, y)} ≤ e^{c d} e^{-c d(⌊x⌋, ⌊y⌋)}`. -/
theorem exp_neg_div_mul_torusDist_le (x y : ι → ZMod (n * N)) {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-(c / n * torusDist x y)) ≤ Real.exp (c * Fintype.card ι) *
      Real.exp (-(c * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y))) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h := mul_torusDist_torusBlockIndex_le (n := n) (N := N) x y
  have h' : torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) ≤
      torusDist x y / n + Fintype.card ι := by
    have e : torusDist x y / n + Fintype.card ι -
        torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) =
        (torusDist x y + Fintype.card ι * n -
          n * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y)) / n := by
      field_simp
    have : 0 ≤ (torusDist x y + Fintype.card ι * n -
        n * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y)) / n :=
      div_nonneg (by nlinarith) hn.le
    linarith
  have e2 : c / n * torusDist x y = c * (torusDist x y / n) := by ring
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left h' hc]

omit [LinearOrder ι] in
/-- **Fine growth at the block scale is coarse growth**:
`e^{(c / n) d(x, y)} ≤ e^{c d} e^{c d(⌊x⌋, ⌊y⌋)}`. -/
theorem exp_div_mul_torusDist_le (x y : ι → ZMod (n * N)) {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (c / n * torusDist x y) ≤ Real.exp (c * Fintype.card ι) *
      Real.exp (c * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h := torusDist_le_mul_torusDist_torusBlockIndex (n := n) (N := N) x y
  have h' : torusDist x y / n ≤
      torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) + Fintype.card ι := by
    rw [div_le_iff₀ hn]
    nlinarith
  have e2 : c / n * torusDist x y = c * (torusDist x y / n) := by ring
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left h' hc]

/-- Two exponentials through a coarse site:
`∑_z e^{-δ d(a, z)} e^{-δ d(z, b)} ≤ T(δ/2) e^{-(δ/2) d(a, b)}`. -/
theorem sum_exp_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (a b : ι → ZMod N) :
    ∑ z, Real.exp (-(δ * torusDist a z)) * Real.exp (-(δ * torusDist z b)) ≤
      (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι * Real.exp (-(δ / 2 * torusDist a b)) := by
  refine le_trans (le_of_eq ?_) (sum_exp_neg_mul_torusDist_add_le hδ a b)
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← Real.exp_add, torusDist_comm a z]
  ring_nf

/-- **Coarse entries on a coarse decay**: if `|Y(j, j')| ≤ c₁ e^{-δ d(⌊j⌋, ⌊j'⌋)}` and
`|v(j')| ≤ c₂ e^{-δ d(⌊j'⌋, z')}`, then
`|(Y v)(j)| ≤ c₁ c₂ d n^d T(δ/2) e^{-(δ/2) d(⌊j⌋, z')}`. -/
theorem abs_mulVec_le_of_coarse {Y : Matrix (LatticeLink (ι → ZMod (n * N)) ι)
    (LatticeLink (ι → ZMod (n * N)) ι) ℝ} {v : LatticeLink (ι → ZMod (n * N)) ι → ℝ}
    {c₁ c₂ δ : ℝ} (hδ : 0 < δ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (z' : ι → ZMod N)
    (hY : ∀ j j', |Y j j'| ≤ c₁ * Real.exp (-(δ * torusDist (linkBlock n N j) (linkBlock n N j'))))
    (hv : ∀ j', |v j'| ≤ c₂ * Real.exp (-(δ * torusDist (linkBlock n N j') z')))
    (j : LatticeLink (ι → ZMod (n * N)) ι) :
    |(Y *ᵥ v) j| ≤ c₁ * c₂ * (Fintype.card ι * (n : ℝ) ^ Fintype.card ι) *
      (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
        Real.exp (-(δ / 2 * torusDist (linkBlock n N j) z')) := by
  calc |(Y *ᵥ v) j| ≤ ∑ j', |Y j j'| * |v j'| := by
        rw [mulVec, dotProduct]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j' _ ↦ ?_))
        rw [abs_mul]
    _ ≤ ∑ j', c₁ * c₂ * (Real.exp (-(δ * torusDist (linkBlock n N j) (linkBlock n N j'))) *
          Real.exp (-(δ * torusDist (linkBlock n N j') z'))) := by
        refine sum_le_sum fun j' _ ↦ ?_
        calc |Y j j'| * |v j'| ≤ (c₁ * Real.exp (-(δ * torusDist (linkBlock n N j)
              (linkBlock n N j')))) * (c₂ * Real.exp (-(δ * torusDist (linkBlock n N j') z'))) :=
              mul_le_mul (hY j j') (hv j') (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = c₁ * c₂ * ((Fintype.card ι * (n : ℝ) ^ Fintype.card ι) *
          ∑ z, Real.exp (-(δ * torusDist (linkBlock n N j) z)) *
            Real.exp (-(δ * torusDist z z'))) := by
        rw [← mul_sum, ← sum_comp_linkBlock (n := n)
          (fun z ↦ Real.exp (-(δ * torusDist (linkBlock n N j) z)) *
            Real.exp (-(δ * torusDist z z')))]
    _ ≤ c₁ * c₂ * ((Fintype.card ι * (n : ℝ) ^ Fintype.card ι) *
          ((2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
            Real.exp (-(δ / 2 * torusDist (linkBlock n N j) z')))) := by
        gcongr
        exact sum_exp_mul_exp_le hδ _ _
    _ = _ := by ring

/-- **An operator with the block form, on a coarse decay**: for any index `J` blocked by
`π : J → (ℤ/N)^ι`, if `G` maps `f` supported on `π⁻¹ z` with `|f| ≤ m` to
`|G f| ≤ B e^{-δ d(π ·, z)} m`, and `|h(j)| ≤ c e^{-δ d(π j, z')}`, then
`|(G h)(i)| ≤ B c T(δ/2) e^{-(δ/2) d(π i, z')}`. -/
theorem abs_mulVec_le_of_fibre_of_coarse {J : Type*} [Fintype J] (π : J → ι → ZMod N)
    {G : Matrix J J ℝ} {B δ c : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hG : ∀ (z : ι → ZMod N) (f : J → ℝ) (m : ℝ), (∀ j, f j ≠ 0 → π j = z) → (∀ j, |f j| ≤ m) →
      ∀ i, |(G *ᵥ f) i| ≤ B * Real.exp (-(δ * torusDist (π i) z)) * m)
    (z' : ι → ZMod N) (h : J → ℝ) (hh : ∀ j, |h j| ≤ c * Real.exp (-(δ * torusDist (π j) z')))
    (i : J) :
    |(G *ᵥ h) i| ≤ B * c * (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
      Real.exp (-(δ / 2 * torusDist (π i) z')) := by
  have h1 := Matrix.abs_mulVec_le_sum_of_fibre π G
    (fun i z ↦ B * Real.exp (-(δ * torusDist (π i) z))) hG h
    (fun z ↦ c * Real.exp (-(δ * torusDist z z'))) (fun z ↦ by positivity) hh i
  refine h1.trans ?_
  calc ∑ z, B * Real.exp (-(δ * torusDist (π i) z)) * (c * Real.exp (-(δ * torusDist z z')))
      = B * c * ∑ z, Real.exp (-(δ * torusDist (π i) z)) * Real.exp (-(δ * torusDist z z')) := by
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring
    _ ≤ B * c * ((2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
          Real.exp (-(δ / 2 * torusDist (π i) z'))) := by
        gcongr
        exact sum_exp_mul_exp_le hδ _ _
    _ = _ := by ring

/-- **A block operator on a coarse decay**, on the links: if `G` maps `f` supported on the block
`z` with `|f| ≤ m` to `|G f| ≤ B e^{-δ d(⌊·⌋, z)} m`, and `|h(j)| ≤ c e^{-δ d(⌊j⌋, z')}`, then
`|(G h)(i)| ≤ B c T(δ/2) e^{-(δ/2) d(⌊i⌋, z')}`. -/
theorem abs_mulVec_le_of_block_of_coarse {G : Matrix (LatticeLink (ι → ZMod (n * N)) ι)
    (LatticeLink (ι → ZMod (n * N)) ι) ℝ} {B δ c : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hG : ∀ (z : ι → ZMod N) (f : LatticeLink (ι → ZMod (n * N)) ι → ℝ) (m : ℝ),
      (∀ j, f j ≠ 0 → linkBlock n N j = z) → (∀ j, |f j| ≤ m) →
      ∀ i, |(G *ᵥ f) i| ≤ B * Real.exp (-(δ * torusDist (linkBlock n N i) z)) * m)
    (z' : ι → ZMod N) (h : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
    (hh : ∀ j, |h j| ≤ c * Real.exp (-(δ * torusDist (linkBlock n N j) z')))
    (i : LatticeLink (ι → ZMod (n * N)) ι) :
    |(G *ᵥ h) i| ≤ B * c * (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
      Real.exp (-(δ / 2 * torusDist (linkBlock n N i) z')) :=
  abs_mulVec_le_of_fibre_of_coarse (linkBlock n N) hδ hB hc hG z' h hh i

/-- **The weighted norm of a row decaying at the block scale**: if
`|r(j)| ≤ C n^{p-2-d} e^{-δ₂ d(⌊j⌋, ⌊l⌋)}` and `w = -(ε₁ / n) d(·, l)` with `ε₁ ≤ δ₂ / 2`, then
`∑_j (e^{-w(j)} |r(j)|)² / (γ n⁻²) ≤ e^{2 ε₁ d} C² d T(δ₂) γ⁻¹ n^{2p-2-d}`. -/
theorem sum_sq_exp_mul_abs_div_le_of_row {γ ε₁ δ₂ C : ℝ} (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hδ₂ : 0 < δ₂) (hεδ : ε₁ ≤ δ₂ / 2) (hC : 0 ≤ C) (p : ℕ)
    (l : LatticeLink (ι → ZMod (n * N)) ι) (r w : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
    (hw : ∀ j, w j = -(ε₁ / n * torusDist j.site l.site))
    (hr : ∀ j, |r j| ≤ C * (n : ℝ) ^ p / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) *
      Real.exp (-(δ₂ * torusDist (linkBlock n N j) (linkBlock n N l)))) :
    ∑ j, (Real.exp (-w j) * |r j|) ^ 2 / (γ / (n : ℝ) ^ 2) ≤
      Real.exp (2 * (ε₁ * Fintype.card ι)) * C ^ 2 * Fintype.card ι *
        (2 / (1 - Real.exp (-δ₂))) ^ Fintype.card ι / γ *
        (n : ℝ) ^ (2 * p) / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set T₃ := (2 / (1 - Real.exp (-δ₂))) ^ Fintype.card ι
  have hT₃ : 0 ≤ T₃ := (torusExpSum_pos _ hδ₂).le
  have hterm : ∀ j, (Real.exp (-w j) * |r j|) ^ 2 / (γ / (n : ℝ) ^ 2) ≤
      (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C ^ 2 * (n : ℝ) ^ (2 * p) /
        ((n : ℝ) ^ 4 * (n : ℝ) ^ (2 * Fintype.card ι))) *
        Real.exp (-(δ₂ * torusDist (linkBlock n N j) (linkBlock n N l))) := by
    intro j
    have hw' : Real.exp (-w j) ≤ Real.exp (ε₁ * d) *
        Real.exp (ε₁ * torusDist (linkBlock n N j) (linkBlock n N l)) := by
      rw [hw j, neg_neg]
      exact exp_div_mul_torusDist_le (n := n) (N := N) j.site l.site hε₁.le
    have hprod : Real.exp (-w j) * |r j| ≤ Real.exp (ε₁ * d) *
        (C * (n : ℝ) ^ p / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι)) *
        Real.exp (-(δ₂ / 2 * torusDist (linkBlock n N j) (linkBlock n N l))) := by
      calc Real.exp (-w j) * |r j|
          ≤ (Real.exp (ε₁ * d) * Real.exp (ε₁ * torusDist (linkBlock n N j) (linkBlock n N l))) *
            (C * (n : ℝ) ^ p / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι) *
              Real.exp (-(δ₂ * torusDist (linkBlock n N j) (linkBlock n N l)))) :=
            mul_le_mul hw' (hr j) (abs_nonneg _) (by positivity)
        _ = Real.exp (ε₁ * d) * (C * (n : ℝ) ^ p / ((n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι)) *
            Real.exp ((ε₁ - δ₂) * torusDist (linkBlock n N j) (linkBlock n N l)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add]
            ring_nf
        _ ≤ _ := by
            gcongr
            nlinarith [torusDist_nonneg' (linkBlock n N j) (linkBlock n N l)]
    have hsq := pow_le_pow_left₀ (by positivity) hprod 2
    rw [div_le_iff₀ (by positivity)]
    refine hsq.trans (le_of_eq ?_)
    simp only [mul_pow, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, ← pow_mul]
    field_simp
    ring_nf
  calc ∑ j, (Real.exp (-w j) * |r j|) ^ 2 / (γ / (n : ℝ) ^ 2)
      ≤ ∑ j, (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C ^ 2 * (n : ℝ) ^ (2 * p) /
          ((n : ℝ) ^ 4 * (n : ℝ) ^ (2 * Fintype.card ι))) *
          Real.exp (-(δ₂ * torusDist (linkBlock n N j) (linkBlock n N l))) :=
        sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C ^ 2 * (n : ℝ) ^ (2 * p) /
          ((n : ℝ) ^ 4 * (n : ℝ) ^ (2 * Fintype.card ι))) *
          ((d * (n : ℝ) ^ Fintype.card ι) * ∑ z, Real.exp (-(δ₂ * torusDist z
            (linkBlock n N l)))) := by
        rw [← mul_sum, ← sum_comp_linkBlock (n := n)
          (fun z ↦ Real.exp (-(δ₂ * torusDist z (linkBlock n N l))))]
    _ ≤ (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C ^ 2 * (n : ℝ) ^ (2 * p) /
          ((n : ℝ) ^ 4 * (n : ℝ) ^ (2 * Fintype.card ι))) *
          ((d * (n : ℝ) ^ Fintype.card ι) * T₃) := by
        gcongr
        refine le_trans (le_of_eq (sum_congr rfl fun z _ ↦ by rw [torusDist_comm]))
          (sum_exp_neg_mul_torusDist_le _ hδ₂)
    _ = _ := by
        field_simp
        ring

/-- **The weighted norm of a vector decaying from a block**: if
`|h(j)| ≤ C₂ m e^{-δ₂ d(⌊j⌋, z')}` and `w = -(ε₁ / n) d(·, l)` with `ε₁ ≤ δ₂`, then
`∑_j (e^{w(j)} |h(j)|)² / (γ n⁻²) ≤ e^{2 ε₁ d} C₂² d T(ε₁) γ⁻¹ n^{2+d} m² e^{-ε₁ d(⌊l⌋, z')}`. -/
theorem sum_sq_exp_mul_abs_div_le_of_coarse {γ ε₁ δ₂ C₂ m : ℝ} (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hεδ : ε₁ ≤ δ₂) (hC₂ : 0 ≤ C₂) (hm : 0 ≤ m) (l : LatticeLink (ι → ZMod (n * N)) ι)
    (z' : ι → ZMod N) (h w : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
    (hw : ∀ j, w j = -(ε₁ / n * torusDist j.site l.site))
    (hh : ∀ j, |h j| ≤ C₂ * m * Real.exp (-(δ₂ * torusDist (linkBlock n N j) z'))) :
    ∑ j, (Real.exp (w j) * |h j|) ^ 2 / (γ / (n : ℝ) ^ 2) ≤
      Real.exp (2 * (ε₁ * Fintype.card ι)) * C₂ ^ 2 * Fintype.card ι *
        (2 / (1 - Real.exp (-(2 * ε₁ / 2)))) ^ Fintype.card ι / γ *
        (n : ℝ) ^ 2 * (n : ℝ) ^ Fintype.card ι * m ^ 2 *
        Real.exp (-(ε₁ * torusDist (linkBlock n N l) z')) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set T₄ := (2 / (1 - Real.exp (-(2 * ε₁ / 2)))) ^ Fintype.card ι
  have hT₄ : 0 ≤ T₄ := (torusExpSum_pos _ (by positivity)).le
  have hterm : ∀ j, (Real.exp (w j) * |h j|) ^ 2 / (γ / (n : ℝ) ^ 2) ≤
      (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C₂ ^ 2 * m ^ 2) *
        (Real.exp (-(2 * ε₁ * torusDist (linkBlock n N l) (linkBlock n N j))) *
          Real.exp (-(2 * ε₁ * torusDist (linkBlock n N j) z'))) := by
    intro j
    have hw' : Real.exp (w j) ≤ Real.exp (ε₁ * d) *
        Real.exp (-(ε₁ * torusDist (linkBlock n N j) (linkBlock n N l))) := by
      rw [hw j]
      exact exp_neg_div_mul_torusDist_le (n := n) (N := N) j.site l.site hε₁.le
    have hδε : Real.exp (-(δ₂ * torusDist (linkBlock n N j) z')) ≤
        Real.exp (-(ε₁ * torusDist (linkBlock n N j) z')) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hεδ (torusDist_nonneg' _ _)))
    have hprod : Real.exp (w j) * |h j| ≤ Real.exp (ε₁ * d) * (C₂ * m) *
        (Real.exp (-(ε₁ * torusDist (linkBlock n N l) (linkBlock n N j))) *
          Real.exp (-(ε₁ * torusDist (linkBlock n N j) z'))) := by
      rw [torusDist_comm (linkBlock n N l)]
      calc Real.exp (w j) * |h j|
          ≤ (Real.exp (ε₁ * d) *
              Real.exp (-(ε₁ * torusDist (linkBlock n N j) (linkBlock n N l)))) *
            (C₂ * m * Real.exp (-(ε₁ * torusDist (linkBlock n N j) z'))) :=
            mul_le_mul hw' ((hh j).trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (by positivity) hprod 2
    rw [div_le_iff₀ (by positivity)]
    refine hsq.trans (le_of_eq ?_)
    simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    field_simp
  calc ∑ j, (Real.exp (w j) * |h j|) ^ 2 / (γ / (n : ℝ) ^ 2)
      ≤ ∑ j, (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C₂ ^ 2 * m ^ 2) *
          (Real.exp (-(2 * ε₁ * torusDist (linkBlock n N l) (linkBlock n N j))) *
            Real.exp (-(2 * ε₁ * torusDist (linkBlock n N j) z'))) :=
        sum_le_sum fun j _ ↦ hterm j
    _ = (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C₂ ^ 2 * m ^ 2) *
          ((d * (n : ℝ) ^ Fintype.card ι) * ∑ z, Real.exp (-(2 * ε₁ * torusDist
            (linkBlock n N l) z)) * Real.exp (-(2 * ε₁ * torusDist z z'))) := by
        rw [← mul_sum, ← sum_comp_linkBlock (n := n)
          (fun z ↦ Real.exp (-(2 * ε₁ * torusDist (linkBlock n N l) z)) *
            Real.exp (-(2 * ε₁ * torusDist z z')))]
    _ ≤ (n : ℝ) ^ 2 / γ * (Real.exp (2 * (ε₁ * d)) * C₂ ^ 2 * m ^ 2) *
          ((d * (n : ℝ) ^ Fintype.card ι) * (T₄ *
            Real.exp (-(2 * ε₁ / 2 * torusDist (linkBlock n N l) z')))) := by
        gcongr
        exact sum_exp_mul_exp_le (by positivity) _ _
    _ = _ := by
        field_simp

end Coarse

/-! ### The componentwise block-mean Green function -/

section Componentwise

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The componentwise block-mean Green function has the block form**:
`|(linkDiag G′ f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m` for `f` supported on the links based in the
block `z'` with `|f| ≤ m`, `ℓ = L^k`, uniformly in `k` and `N`. -/
theorem exists_abs_linkDiag_inv_meanForm_mulVec_le_of_block [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |(linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹ *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  obtain ⟨B, δ, hB, hδ, h⟩ := exists_abs_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  refine ⟨B, δ, hB, hδ, fun k N _ z' f m hf hm l ↦ ?_⟩
  rw [linkDiag_mulVec]
  exact h k N l.site z' (fun x ↦ f ⟨x, l.dir⟩) m (fun x hx ↦ hf _ hx) (fun x ↦ hm _)

end Componentwise

/-! ### The pointwise bound -/

section Pointwise

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `√P √Q ≤ s` from `P ≤ p`, `Q ≤ q` and `p q ≤ s²`, `s ≥ 0`. -/
theorem sqrt_mul_sqrt_le_of_le {P Q p q s : ℝ} (hP : P ≤ p) (hQ : Q ≤ q) (hp : 0 ≤ p)
    (hs : 0 ≤ s) (hpq : p * q ≤ s ^ 2) : Real.sqrt P * Real.sqrt Q ≤ s := by
  calc Real.sqrt P * Real.sqrt Q ≤ Real.sqrt p * Real.sqrt q :=
        mul_le_mul (Real.sqrt_le_sqrt hP) (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (p * q) := (Real.sqrt_mul hp q).symm
    _ ≤ Real.sqrt (s ^ 2) := Real.sqrt_le_sqrt hpq
    _ = s := Real.sqrt_sq hs

variable (ι) in
/-- **A derivative of the Landau propagator of block means has the block form of its comparison
operator**: if `D linkDiag G′` maps `g` supported on the links based in the block `z` with
`|g| ≤ m'` to `|D linkDiag G′ g| ≤ B_D ℓ^p e^{-δ_D d(⌊·⌋, z)} m'`, then
`|(D 𝒜⁻¹ f)(l)| ≤ B ℓ^p e^{-δ d(⌊l⌋, z')} m` for `f` supported on the block `z'` with `|f| ≤ m`,
with `B`, `δ` depending on `d`, `L`, `a`, `p`, `B_D`, `δ_D` only. With `D = 1`, `p = 2` this is the
first bound of CMP 99 (3.42) on `1`-forms at `U = 1`; with `D` a difference, `p = 1`, the
second. -/
theorem exists_abs_mul_inv_lineLandauForm_mulVec_le_of_block [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) (p : ℕ) {BD δD : ℝ} (hBD : 0 ≤ BD)
    (hδD : 0 < δD) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N]
      (D : Matrix (LatticeLink (ι → ZMod (L ^ k * N)) ι) (LatticeLink (ι → ZMod (L ^ k * N)) ι) ℝ),
      (∀ (z : ι → ZMod N) (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m' : ℝ),
        (∀ j, g j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |g j| ≤ m') →
        ∀ i, |((D * linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹) *ᵥ g) i| ≤
          BD * ((L : ℝ) ^ k) ^ p * Real.exp (-(δD * torusDist (linkBlock (L ^ k) N i) z)) *
            m') →
      ∀ (z' : ι → ZMod N) (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |((D * (lineLandauForm ι (L ^ k) N a)⁻¹) *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ p * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  classical
  obtain ⟨B₁, δ₁, hB₁, hδ₁, hG⟩ := exists_abs_linkDiag_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  obtain ⟨CY, δY, hCY, hδY, hY⟩ :=
    exists_abs_linkDiag_meanForm_sub_lineLandauForm_apply_le ι hL hLo ha
  obtain ⟨γ, ε, hγ, hε, hD⟩ := exists_abs_dotProduct_inv_lineLandauForm_mulVec_le ι hL hLo ha
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set δ₀ := min (min δ₁ δY) δD
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδY) hδD
  set δ₂ := δ₀ / 2
  have hδ₂ : 0 < δ₂ := half_pos hδ₀
  set ε₁ := min ε (δ₂ / 2)
  have hε₁ : 0 < ε₁ := lt_min hε (half_pos hδ₂)
  set T₀ := (2 / (1 - Real.exp (-(δ₀ / 2)))) ^ Fintype.card ι
  set T₂ := (2 / (1 - Real.exp (-(δ₂ / 2)))) ^ Fintype.card ι
  set T₃ := (2 / (1 - Real.exp (-δ₂))) ^ Fintype.card ι
  set T₄ := (2 / (1 - Real.exp (-(2 * ε₁ / 2)))) ^ Fintype.card ι
  have hT₀ : 0 ≤ T₀ := (torusExpSum_pos _ (half_pos hδ₀)).le
  have hT₂ : 0 ≤ T₂ := (torusExpSum_pos _ (half_pos hδ₂)).le
  have hT₃ : 0 ≤ T₃ := (torusExpSum_pos _ hδ₂).le
  have hT₄ : 0 ≤ T₄ := (torusExpSum_pos _ (by positivity)).le
  set CY' := CY * Real.exp (δY * d)
  set C₂ := CY' * B₁ * d * T₀
  set C₄ := BD * CY' * T₀
  set Cg := Real.exp (2 * (ε₁ * d)) * C₄ ^ 2 * d * T₃ / γ
  set Cf := Real.exp (2 * (ε₁ * d)) * C₂ ^ 2 * d * T₄ / γ
  set δf := min (min δD (δ₂ / 2)) (ε₁ / 2)
  have hδf : 0 < δf := lt_min (lt_min hδD (half_pos hδ₂)) (half_pos hε₁)
  refine ⟨BD + BD * C₂ * T₂ + 2 * Real.sqrt (Cg * Cf), δf, by positivity, hδf,
    fun k N _ D hDG z' f m hf hm l ↦ ?_⟩
  -- the scale
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm l)
  have hexp : ∀ {r r' : ℝ} (t : ℝ), 0 ≤ t → r' ≤ r → Real.exp (-(r * t)) ≤ Real.exp (-(r' * t)) :=
    fun t ht h ↦ Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht))
  -- the operators
  set 𝒜 := lineLandauForm ι (L ^ k) N a
  set G := linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹
  have hmf : IsUnit (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))).det :=
    (posDef_meanForm (n := L ^ k) (N := N) (ι := ι) ha).det_pos.ne'.isUnit
  have hGdet : IsUnit G.det := isUnit_det_linkDiag (isUnit_nonsing_inv_det _ hmf)
  have hGinv : G⁻¹ = linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))) := by
    rw [linkDiag_inv (isUnit_nonsing_inv_det _ hmf), nonsing_inv_nonsing_inv _ hmf]
  have ha' : 0 < a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4 := by
    rw [hcast]
    positivity
  have h𝒜 : IsUnit 𝒜.det :=
    ((isAveragedComplex_torusLineAverage (ι := ι) (L := L ^ k) (N := N)).posDef_landauFormOf
      ha').det_pos.ne'.isUnit
  set Y := linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k))) - 𝒜
  have hYG : G⁻¹ - 𝒜 = Y := by rw [hGinv]
  -- the block form of `G`
  have hGb : ∀ (z : ι → ZMod N) (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m' : ℝ),
      (∀ j, g j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |g j| ≤ m') →
      ∀ i, |(G *ᵥ g) i| ≤ B₁ * ℓ ^ 2 * Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N i) z)) *
        m' := fun z g m' hg hg' i ↦ by
    have hm' : 0 ≤ m' := (abs_nonneg _).trans (hg' i)
    exact (hG k N z g m' hg hg' i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _)
        ((min_le_left (min δ₁ δY) δD).trans (min_le_left δ₁ δY))) (by positivity)) hm')
  have hDGb : ∀ (z : ι → ZMod N) (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m' : ℝ),
      (∀ j, g j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |g j| ≤ m') →
      ∀ i, |((D * G) *ᵥ g) i| ≤ (BD * ℓ ^ p) *
        Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N i) z)) * m' := fun z g m' hg hg' i ↦ by
    have hm' : 0 ≤ m' := (abs_nonneg _).trans (hg' i)
    exact (hDG z g m' hg hg' i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (min_le_right _ _))
        (by positivity)) hm')
  -- the entries of `Y`, coarse
  have hYc : ∀ j j', |Y j j'| ≤ CY' / (ℓ ^ 2 * ℓ ^ Fintype.card ι) *
      Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N j) (linkBlock (L ^ k) N j'))) := by
    intro j j'
    refine (hY k N j j').trans ?_
    have h2 := exp_neg_div_mul_torusDist_le (n := L ^ k) (N := N) j.site j'.site hδY.le
    rw [hcast] at h2
    have h3 : Real.exp (-(δY * torusDist (linkBlock (L ^ k) N j) (linkBlock (L ^ k) N j'))) ≤
        Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N j) (linkBlock (L ^ k) N j'))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) (torusDist_nonneg' _ _)))
    calc CY / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * Real.exp (-(δY / ℓ * torusDist j.site j'.site))
        ≤ CY / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * (Real.exp (δY * d) *
            Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N j) (linkBlock (L ^ k) N j')))) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by simp only [CY']; ring
  -- the first term
  have hGf : ∀ j, |(G *ᵥ f) j| ≤
      B₁ * ℓ ^ 2 * m * Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N j) z')) := fun j ↦ by
    refine (hGb z' f m hf hm j).trans (le_of_eq ?_)
    ring
  -- the vector `Y G f`
  have hYGf : ∀ j, |(Y *ᵥ (G *ᵥ f)) j| ≤
      C₂ * m * Real.exp (-(δ₂ * torusDist (linkBlock (L ^ k) N j) z')) := fun j ↦ by
    have h := abs_mulVec_le_of_coarse (n := L ^ k) (N := N) hδ₀ (by positivity)
      (by positivity : 0 ≤ B₁ * ℓ ^ 2 * m) z' hYc hGf j
    rw [hcast] at h
    refine h.trans (le_of_eq ?_)
    simp only [C₂, T₀, δ₂, d]
    field_simp
  -- the second term
  have hGYGf : |((D * G) *ᵥ (Y *ᵥ (G *ᵥ f))) l| ≤
      BD * C₂ * T₂ * ℓ ^ p * m * Real.exp (-(δ₂ / 2 * torusDist (linkBlock (L ^ k) N l) z')) := by
    have hDGb' : ∀ (z : ι → ZMod N) (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m' : ℝ),
        (∀ j, g j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |g j| ≤ m') →
        ∀ i, |((D * G) *ᵥ g) i| ≤ (BD * ℓ ^ p) *
          Real.exp (-(δ₂ * torusDist (linkBlock (L ^ k) N i) z)) * m' :=
      fun z g m' hg hg' i ↦ by
        have hm' : 0 ≤ m' := (abs_nonneg _).trans (hg' i)
        exact (hDGb z g m' hg hg' i).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp _ (torusDist_nonneg' _ _) (half_le_self hδ₀.le))
            (by positivity)) hm')
    have h := abs_mulVec_le_of_block_of_coarse hδ₂ (by positivity) (by positivity) hDGb' z' _
      hYGf l
    refine h.trans (le_of_eq ?_)
    simp only [T₂]
    ring
  -- the rows of `D G Y`
  have hrow : ∀ j, |(D * G * Y) l j| ≤
      C₄ * ℓ ^ p / (ℓ ^ 2 * ℓ ^ Fintype.card ι) * Real.exp (-(δ₂ * torusDist (linkBlock (L ^ k) N l)
        (linkBlock (L ^ k) N j))) := fun j ↦ by
    have hcol : (D * G * Y) l j = ((D * G) *ᵥ fun j' ↦ Y j' j) l := by
      rw [mul_apply, mulVec, dotProduct]
    have hYcol : ∀ j', |Y j' j| ≤ CY' / (ℓ ^ 2 * ℓ ^ Fintype.card ι) *
        Real.exp (-(δ₀ * torusDist (linkBlock (L ^ k) N j') (linkBlock (L ^ k) N j))) :=
      fun j' ↦ hYc j' j
    have h := abs_mulVec_le_of_block_of_coarse hδ₀ (by positivity) (by positivity) hDGb
      (linkBlock (L ^ k) N j) _ hYcol l
    rw [hcol]
    refine h.trans (le_of_eq ?_)
    simp only [C₄, T₀, δ₂]
    field_simp
  -- the third term
  set w : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ :=
    fun j ↦ -(ε₁ / ℓ * torusDist j.site l.site)
  have hw : ∀ j j', |w j - w j'| ≤ ε / ℓ * torusDist j.site j'.site := fun j j' ↦ by
    simp only [w]
    rw [show -(ε₁ / ℓ * torusDist j.site l.site) - -(ε₁ / ℓ * torusDist j'.site l.site) =
      ε₁ / ℓ * (torusDist j'.site l.site - torusDist j.site l.site) by ring, abs_mul,
      abs_of_pos (by positivity)]
    have h1 : |torusDist j'.site l.site - torusDist j.site l.site| ≤ torusDist j.site j'.site := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [torusDist_triangle j'.site j.site l.site, torusDist_comm j.site j'.site]
      · linarith [torusDist_triangle j.site j'.site l.site]
    calc ε₁ / ℓ * |torusDist j'.site l.site - torusDist j.site l.site|
        ≤ ε / ℓ * torusDist j.site j'.site := by
          gcongr
          · exact min_le_left _ _
    _ = _ := rfl
  have hthird := hD k N w hw (Y *ᵥ (G *ᵥ f)) (fun j ↦ (D * G * Y) l j)
  -- the `g`-norm
  have hgnorm : ∑ j, (Real.exp (-w j) * |(D * G * Y) l j|) ^ 2 / (γ / ℓ ^ 2) ≤
      Cg * ℓ ^ (2 * p) / (ℓ ^ 2 * ℓ ^ Fintype.card ι) := by
    have h := sum_sq_exp_mul_abs_div_le_of_row (n := L ^ k) (N := N) hγ hε₁ hδ₂
      (min_le_right _ _) (by positivity : 0 ≤ C₄) p l (fun j ↦ (D * G * Y) l j) w
      (fun j ↦ by simp only [w, hcast])
      (fun j ↦ by rw [hcast, torusDist_comm (linkBlock (L ^ k) N j)]; exact hrow j)
    rw [hcast] at h
    exact h
  -- the `f`-norm
  have hfnorm : ∑ j, (Real.exp (w j) * |(Y *ᵥ (G *ᵥ f)) j|) ^ 2 / (γ / ℓ ^ 2) ≤
      Cf * ℓ ^ 2 * ℓ ^ Fintype.card ι * m ^ 2 *
        Real.exp (-(ε₁ * torusDist (linkBlock (L ^ k) N l) z')) := by
    have h := sum_sq_exp_mul_abs_div_le_of_coarse (n := L ^ k) (N := N) hγ hε₁
      ((min_le_right _ _).trans (half_le_self hδ₂.le)) (by positivity : 0 ≤ C₂) hm0 l z'
      (Y *ᵥ (G *ᵥ f)) w (fun j ↦ by simp only [w, hcast]) hYGf
    rw [hcast] at h
    exact h
  -- the product of the norms
  set D₀ := torusDist (linkBlock (L ^ k) N l) z'
  have hD₀ : 0 ≤ D₀ := torusDist_nonneg' _ _
  have hprod : Real.sqrt (∑ j, (Real.exp (-w j) * |(D * G * Y) l j|) ^ 2 / (γ / ℓ ^ 2)) *
      Real.sqrt (∑ j, (Real.exp (w j) * |(Y *ᵥ (G *ᵥ f)) j|) ^ 2 / (γ / ℓ ^ 2)) ≤
      Real.sqrt (Cg * Cf) * ℓ ^ p * m * Real.exp (-(ε₁ / 2 * D₀)) := by
    refine sqrt_mul_sqrt_le_of_le hgnorm hfnorm (by positivity) (by positivity) (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    field_simp
    ring_nf
  -- assembly
  rw [Matrix.mul_inv_mulVec_apply_eq_add_add_dotProduct h𝒜 hGdet D f l]
  have hthird' : |(fun j ↦ (D * G * Y) l j) ⬝ᵥ (𝒜⁻¹ *ᵥ (Y *ᵥ (G *ᵥ f)))| ≤
      2 * (Real.sqrt (Cg * Cf) * ℓ ^ p * m * Real.exp (-(ε₁ / 2 * D₀))) :=
    hthird.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))
  have hmono : ∀ r, δf ≤ r → Real.exp (-(r * D₀)) ≤ Real.exp (-(δf * D₀)) := fun r hr ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hr hD₀))
  have h1 : δf ≤ δD := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δf ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : δf ≤ ε₁ / 2 := min_le_right _ _
  have hfirst := hDG z' f m hf hm l
  rw [hYG]
  calc |((D * G) *ᵥ f) l + ((D * G) *ᵥ (Y *ᵥ (G *ᵥ f))) l +
        (fun j ↦ (D * G * Y) l j) ⬝ᵥ (𝒜⁻¹ *ᵥ (Y *ᵥ (G *ᵥ f)))|
      ≤ |((D * G) *ᵥ f) l| + |((D * G) *ᵥ (Y *ᵥ (G *ᵥ f))) l| +
          |(fun j ↦ (D * G * Y) l j) ⬝ᵥ (𝒜⁻¹ *ᵥ (Y *ᵥ (G *ᵥ f)))| := abs_add_three _ _ _
    _ ≤ BD * ℓ ^ p * Real.exp (-(δf * D₀)) * m +
          BD * C₂ * T₂ * ℓ ^ p * m * Real.exp (-(δf * D₀)) +
          2 * (Real.sqrt (Cg * Cf) * ℓ ^ p * m * Real.exp (-(δf * D₀))) := by
        refine add_le_add (add_le_add (hfirst.trans ?_) (hGYGf.trans ?_)) (hthird'.trans ?_)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmono _ h1)
            (by positivity)) hm0
        · exact mul_le_mul_of_nonneg_left (hmono _ h2) (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono _ h3)
            (by positivity)) (by norm_num)
    _ = _ := by ring

variable (ι) in
/-- **The Landau propagator of block means has the block form** (CMP 99 (1985), (3.42), first
bound, on `1`-forms at `U = 1`; CMP 95 (1.127), uniformly in the level): for odd `L ≥ 3` and
`a > 0` there are `B`, `δ > 0` such that for every `k`, `N`, every `f` supported on the links based
in the block `z'` with `|f| ≤ m` and every link `l`,
`|(𝒜⁻¹ f)(l)| ≤ B ℓ² e^{-δ d(⌊l⌋, z')} m`, `ℓ = L^k`. -/
theorem exists_abs_inv_lineLandauForm_mulVec_le_of_block [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l, |((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) l| ≤
        B * ((L : ℝ) ^ k) ^ 2 * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  obtain ⟨B₁, δ₁, hB₁, hδ₁, hG⟩ := exists_abs_linkDiag_inv_meanForm_mulVec_le_of_block ι hL hLo ha
  obtain ⟨B, δ, hB, hδ, h⟩ :=
    exists_abs_mul_inv_lineLandauForm_mulVec_le_of_block ι hL hLo ha 2 hB₁ hδ₁
  refine ⟨B, δ, hB, hδ, fun k N _ z' f m hf hm l ↦ ?_⟩
  have h1 := h k N 1 (fun z g m' hg hg' i ↦ by
    rw [Matrix.one_mul]
    exact hG k N z g m' hg hg' i) z' f m hf hm l
  rwa [Matrix.one_mul] at h1

omit [LinearOrder ι] in
/-- The componentwise difference in the direction `ν`:
`(linkDiag N_ν u)(l) = u(l.site + e_ν, l.dir) - u(l)`. -/
theorem linkDiag_diffMatrix_mulVec_apply [DecidableEq ι] {M : ℕ} [NeZero M] (ν : ι)
    (u : LatticeLink (ι → ZMod M) ι → ℝ) (l : LatticeLink (ι → ZMod M) ι) :
    (linkDiag ι (diffMatrix (X := ι → ZMod M) (Pi.single · 1) ν) *ᵥ u) l =
      u ⟨l.site + Pi.single ν 1, l.dir⟩ - u l := by
  rw [linkDiag_mulVec, diffMatrix_mulVec, gradient_apply]
  rfl

variable (ι) in
/-- **The differences of the Landau propagator of block means have the block form** (CMP 99
(1985), (3.42), second bound, on `1`-forms at `U = 1`, uniformly in the level): for `f` supported
on the links based in the block `z'` with `|f| ≤ m`, every direction `ν` and link `l`,
`|(𝒜⁻¹ f)(l + e_ν) - (𝒜⁻¹ f)(l)| ≤ B ℓ e^{-δ d(⌊l⌋, z')} m`, `ℓ = L^k`. -/
theorem exists_abs_inv_lineLandauForm_mulVec_sub_le_of_block [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (k N : ℕ) [NeZero N] (ν : ι) (z' : ι → ZMod N)
      (f : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m : ℝ),
      (∀ l, f l ≠ 0 → linkBlock (L ^ k) N l = z') → (∀ l, |f l| ≤ m) →
      ∀ l : LatticeLink (ι → ZMod (L ^ k * N)) ι,
        |((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) ⟨l.site + Pi.single ν 1, l.dir⟩ -
          ((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) l| ≤
        B * (L : ℝ) ^ k * Real.exp (-(δ * torusDist (linkBlock (L ^ k) N l) z')) * m := by
  classical
  obtain ⟨B₁, δ₁, hB₁, hδ₁, h₁⟩ := exists_abs_inv_meanForm_mulVec_sub_le_of_block ι hL hLo ha
  obtain ⟨B, δ, hB, hδ, h⟩ :=
    exists_abs_mul_inv_lineLandauForm_mulVec_le_of_block ι hL hLo ha 1 hB₁ hδ₁
  refine ⟨B, δ, hB, hδ, fun k N _ ν z' f m hf hm l ↦ ?_⟩
  set Dν := linkDiag ι (diffMatrix (X := ι → ZMod (L ^ k * N)) (Pi.single · 1) ν)
  have hD : ∀ (M : Matrix (ι → ZMod (L ^ k * N)) (ι → ZMod (L ^ k * N)) ℝ)
      (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (i : LatticeLink (ι → ZMod (L ^ k * N)) ι),
      ((Dν * linkDiag ι M) *ᵥ g) i =
        (M *ᵥ fun x ↦ g ⟨x, i.dir⟩) (i.site + Pi.single ν 1) -
          (M *ᵥ fun x ↦ g ⟨x, i.dir⟩) i.site := fun M g i ↦ by
    rw [linkDiag_mul, linkDiag_mulVec, ← mulVec_mulVec, diffMatrix_mulVec, gradient_apply]
    rfl
  have hDG : ∀ (z : ι → ZMod N) (g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ) (m' : ℝ),
      (∀ j, g j ≠ 0 → linkBlock (L ^ k) N j = z) → (∀ j, |g j| ≤ m') →
      ∀ i, |((Dν * linkDiag ι (meanForm (L ^ k) N ι (meanWeight ι a (L ^ k)))⁻¹) *ᵥ g) i| ≤
        B₁ * ((L : ℝ) ^ k) ^ 1 * Real.exp (-(δ₁ * torusDist (linkBlock (L ^ k) N i) z)) * m' :=
    fun z g m' hg hg' i ↦ by
      rw [hD, pow_one]
      exact h₁ k N i.site ν z (fun x ↦ g ⟨x, i.dir⟩) m' (fun x hx ↦ hg _ hx) (fun x ↦ hg' _)
  have h2 := h k N Dν hDG z' f m hf hm l
  have hl : ((Dν * (lineLandauForm ι (L ^ k) N a)⁻¹) *ᵥ f) l =
      ((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) ⟨l.site + Pi.single ν 1, l.dir⟩ -
        ((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f) l := by
    rw [← mulVec_mulVec, linkDiag_diffMatrix_mulVec_apply]
  rw [hl, pow_one] at h2
  exact h2

end Pointwise

end LatticeGauge.Abelian
