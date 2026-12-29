/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoefficientMoment
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# The moment tensor of a bond kernel with the signed bond law and the Ward identity

`YM3/YM3_main.tex` @5d883a6, "Gauge cancellation and the moment tensor" (L43166–43234), the
proof of (II-129-75) and (II-56-18) for a kernel `Π(c, c')` of two bonds of `ℤ^ι` from three
identities:

* **the signed bond law** (II-129-77, L43196–43204, with the translations of L43170–43171): for
  every lattice isometry `g` (`AffineSignedPerm ι`, carrying a bond to the positive representative
  of its image, `linkMap`, and reversing it when `g` reverses its direction),
  `Π(g c, g c') = ς_g(c) ς_g(c') Π(c, c')`;
* **the Ward identity** (II-129-76, L43176–43181) at `χ = δ_x`, in the second bond:
  `∑_ν (Π(c, ⟨x - e_ν, ν⟩) - Π(c, ⟨x, ν⟩)) = 0`;
* **the exchange** `Π(c', c) = Π(c, c')` of a Hessian.

Main results:

* `tensorAct4_moment2_of_covariant`: a kernel `K_{μν}(u)` with vanishing zeroth and first moments,
  covariant under the signed permutations up to a shift of the displacement
  (`K_{σμ, σν}(r u + w) = ς_μ ς_ν K_{μν}(u)`), has a second-moment tensor invariant under them (the
  source: "the second moments in `u` and `ũ` agree", L43207–43208);
* `bondKernel_translate`, `bondKernel_signedPerm`: the translation and linear parts of the bond
  law (`Π(c, c') = Π_{μν}(c'₋ - c₋)`, and II-129-77 for `K_{μν}(u) = Π(⟨u, μ⟩, ⟨0, ν⟩)` with the
  shift of the positive representatives);
* `isPolarizationKernel_of_signedBondLaw`: `K` is a polarization kernel (Ward, reflection of all
  the directions at `r = -1`, exchange);
* `tensorAct4_moment2_of_signedBondLaw`: with finite third moments its second-moment tensor is
  invariant under the signed permutations;
* `moment2_eq_of_signedBondLaw` (**reduction of II-129-75**): the source displacement kernel
  `Π_{μν}(u) = Π(⟨0, μ⟩, ⟨u, ν⟩)` has
  `∑_u Π_{μν}(u) u_ρ u_σ = 𝖼𝖿 (δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ} - 2 δ_{μν} δ_{ρσ})`,
  `𝖼𝖿 = ∑_u Π_{ab}(u) u_a u_b` for any `a ≠ b`; `betaCoefficient_eq_of_signedBondLaw`: the
  coefficient does not depend on the distinct pair (II-56-18).

The identities are hypotheses here: at the regular companion of YM3 they are the owed source
steps (the limit (II-129-74) of the covariant finite totals, the gauge cancellation of the local
Hessians, II-129-31), Divergences row YM3-STEP-PROGRAMME.
-/

@[expose] public section

noncomputable section

open Finset SignedPerm

namespace LatticeGauge

/-! ### Covariance of a kernel under the signed permutations -/

section Moments

variable {ι : Type*} [Fintype ι]

theorem HasMoments3.summable_coord {K : ι → ι → (ι → ℤ) → ℝ} (hm : HasMoments3 K) (μ ν κ : ι) :
    Summable fun x ↦ K μ ν x * (x κ : ℝ) :=
  hm.summable_mul (C := 1) (fun x ↦ by
    rw [one_mul]
    exact (abs_le_latticeWeight x κ).trans
      (le_self_pow₀ (one_le_latticeWeight x) (by norm_num))) μ ν

theorem HasMoments3.summable_coord_coord {K : ι → ι → (ι → ℤ) → ℝ} (hm : HasMoments3 K)
    (μ ν κ l : ι) : Summable fun x ↦ K μ ν x * (x κ : ℝ) * (x l : ℝ) := by
  have h := hm.summable_mul (P := fun x ↦ (x κ : ℝ) * (x l : ℝ)) (C := 1) (fun x ↦ by
    rw [one_mul, abs_mul]
    have h1 := one_le_latticeWeight x
    calc |(x κ : ℝ)| * |(x l : ℝ)| ≤ latticeWeight x * latticeWeight x :=
          mul_le_mul (abs_le_latticeWeight x κ) (abs_le_latticeWeight x l) (abs_nonneg _)
            (by linarith)
      _ = latticeWeight x ^ 2 := by ring
      _ ≤ latticeWeight x ^ 3 := pow_le_pow_right₀ h1 (by norm_num)) μ ν
  simpa only [mul_assoc] using h

theorem HasMoments3.summable {K : ι → ι → (ι → ℤ) → ℝ} (hm : HasMoments3 K) (μ ν : ι) :
    Summable fun x ↦ K μ ν x := by
  simpa only [mul_one] using hm.summable_mul (P := fun _ ↦ 1) (C := 1) (fun x ↦ by
    rw [abs_one, one_mul]
    exact one_le_pow₀ (one_le_latticeWeight x)) μ ν

/-- **A kernel covariant under the signed permutations has an invariant second-moment tensor**
(YM3 L43204–43208): if `K` has finite third moments, vanishing zeroth and first moments, and for
every signed permutation `r` (`r e_α = ς_α e_{σ α}` with `ς_α = r.left (σ α)`) and directions
`μ, ν` there is a shift `w` with `K_{σμ, σν}(r u + w) = ς_μ ς_ν K_{μν}(u)` for all `u`, then
`tensorAct4 r (moment2 K) = moment2 K`. The shift is the difference of the bond midpoints; it
does not enter, because the zeroth and first moments vanish. -/
theorem tensorAct4_moment2_of_covariant {K : ι → ι → (ι → ℤ) → ℝ} (hm : HasMoments3 K)
    (h0 : ∀ μ ν, moment0 K μ ν = 0) (h1 : ∀ μ ν κ, moment1 K μ ν κ = 0)
    (hK : ∀ (r : SignedPerm ι) (μ ν : ι), ∃ w : ι → ℤ, ∀ u,
      K (r.right μ) (r.right ν) (r • u + w) =
        ((r.left (r.right μ) : ℤ) : ℝ) * ((r.left (r.right ν) : ℤ) : ℝ) * K μ ν u)
    (r : SignedPerm ι) : tensorAct4 r (moment2 K) = moment2 K := by
  funext α β γ δ
  obtain ⟨w, hw⟩ := hK r (r.right⁻¹ α) (r.right⁻¹ β)
  have hα : r.right (r.right⁻¹ α) = α := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hβ : r.right (r.right⁻¹ β) = β := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hα, hβ] at hw
  have hsq (i : ι) : ((r.left i : ℤ) : ℝ) * ((r.left i : ℤ) : ℝ) = 1 := left_cast_mul_self r i
  let e : (ι → ℤ) ≃ (ι → ℤ) := (MulAction.toPerm r).trans (Equiv.addRight w)
  have he (u : ι → ℤ) : e u = r • u + w := rfl
  have hcoord (u : ι → ℤ) (i : ι) :
      ((u (r.right⁻¹ i) : ℤ) : ℝ) = ((r.left i : ℤ) : ℝ) * (((e u i - w i : ℤ)) : ℝ) := by
    rw [he, Pi.add_apply, add_sub_cancel_right, SignedPerm.smul_apply, Units.smul_def,
      smul_eq_mul, Int.cast_mul, ← mul_assoc, hsq, one_mul]
  have hu (u : ι → ℤ) : K (r.right⁻¹ α) (r.right⁻¹ β) u =
      ((r.left α : ℤ) : ℝ) * ((r.left β : ℤ) : ℝ) * K α β (e u) := by
    rw [he, hw u]
    linear_combination (-(((r.left β : ℤ) : ℝ) * ((r.left β : ℤ) : ℝ)) *
      K (r.right⁻¹ α) (r.right⁻¹ β) u) * hsq α - K (r.right⁻¹ α) (r.right⁻¹ β) u * hsq β
  set G : (ι → ℤ) → ℝ := fun v ↦ K α β v * (((v γ - w γ : ℤ)) : ℝ) * (((v δ - w δ : ℤ)) : ℝ)
    with hG
  have hF (u : ι → ℤ) :
      K (r.right⁻¹ α) (r.right⁻¹ β) u * ((u (r.right⁻¹ γ) : ℤ) : ℝ) *
        ((u (r.right⁻¹ δ) : ℤ) : ℝ) =
      ((r.left α : ℤ) : ℝ) * ((r.left β : ℤ) : ℝ) * ((r.left γ : ℤ) : ℝ) *
        ((r.left δ : ℤ) : ℝ) * G (e u) := by
    rw [hu, hcoord u γ, hcoord u δ, hG]
    ring
  have hsum : ∑' v, G v = moment2 K α β γ δ := by
    have hGv (v : ι → ℤ) : G v = K α β v * (v γ : ℝ) * (v δ : ℝ) -
        (w δ : ℝ) * (K α β v * (v γ : ℝ)) - (w γ : ℝ) * (K α β v * (v δ : ℝ)) +
          (w γ : ℝ) * (w δ : ℝ) * K α β v := by
      rw [hG]
      push_cast
      ring
    rw [tsum_congr hGv, Summable.tsum_add (((hm.summable_coord_coord α β γ δ).sub
        ((hm.summable_coord α β γ).mul_left _)).sub ((hm.summable_coord α β δ).mul_left _))
        ((hm.summable α β).mul_left _),
      Summable.tsum_sub ((hm.summable_coord_coord α β γ δ).sub
        ((hm.summable_coord α β γ).mul_left _)) ((hm.summable_coord α β δ).mul_left _),
      Summable.tsum_sub (hm.summable_coord_coord α β γ δ) ((hm.summable_coord α β γ).mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have e0 := h0 α β
    have e1 := h1 α β γ
    have e2 := h1 α β δ
    simp only [moment0, moment1] at e0 e1 e2
    rw [e0, e1, e2]
    simp only [moment2, mul_zero, sub_zero, add_zero]
  simp only [tensorAct4, moment2]
  rw [tsum_congr hF, tsum_mul_left, Equiv.tsum_eq e G]
  change _ * (_ * ∑' v, G v) = _
  rw [hsum]
  have h4 := hsq α
  have h5 := hsq β
  have h6 := hsq γ
  have h7 := hsq δ
  simp only [moment2] at *
  linear_combination (((r.left β : ℤ) : ℝ) * ((r.left β : ℤ) : ℝ) * ((r.left γ : ℤ) : ℝ) *
      ((r.left γ : ℤ) : ℝ) * ((r.left δ : ℤ) : ℝ) * ((r.left δ : ℤ) : ℝ) *
        ∑' x, K α β x * (x γ : ℝ) * (x δ : ℝ)) * h4 +
    (((r.left γ : ℤ) : ℝ) * ((r.left γ : ℤ) : ℝ) * ((r.left δ : ℤ) : ℝ) *
      ((r.left δ : ℤ) : ℝ) * ∑' x, K α β x * (x γ : ℝ) * (x δ : ℝ)) * h5 +
    (((r.left δ : ℤ) : ℝ) * ((r.left δ : ℤ) : ℝ) * ∑' x, K α β x * (x γ : ℝ) * (x δ : ℝ)) * h6 +
    (∑' x, K α β x * (x γ : ℝ) * (x δ : ℝ)) * h7

end Moments

/-! ### The signed bond law of a kernel of two bonds -/

section BondKernel

variable {ι : Type*} [LinearOrder ι] {Pk : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}

/-- **The translations of the signed bond law** (YM3 L43170–43171, "Translations give
`Π(c, c') = Π_{μν}(c'₋ - c₋)`"): `Π(⟨a + x, μ⟩, ⟨a + y, ν⟩) = Π(⟨x, μ⟩, ⟨y, ν⟩)`. -/
theorem bondKernel_translate
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (a x y : ι → ℤ) (μ ν : ι) : Pk ⟨a + x, μ⟩ ⟨a + y, ν⟩ = Pk ⟨x, μ⟩ ⟨y, ν⟩ := by
  have h := hcov (SemidirectProduct.inl (Multiplicative.ofAdd a)) ⟨x, μ⟩ ⟨y, ν⟩
  simpa [linkMap_apply, edgeLink, AffineSignedPerm.inl_smul] using h

/-- **The linear part of the signed bond law** (II-129-77, L43196–43204): for a signed
permutation `r`, `r e_α = ς_α e_{σ α}` (`ς_α = r.left (σ α)`), the kernel
`K_{μν}(u) = Π(⟨u, μ⟩, ⟨0, ν⟩)` satisfies `K_{σμ, σν}(r u + δ_ν - δ_μ) = ς_μ ς_ν K_{μν}(u)`, with
`δ_μ = e_{σ μ}` if `r` reverses `e_μ` and `0` otherwise: the positive representative of
`r ⟨x, x + e_μ⟩` starts at `r x - δ_μ` (L43201–43202). -/
theorem bondKernel_signedPerm
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (r : SignedPerm ι) (μ ν : ι) (u : ι → ℤ) :
    Pk ⟨r • u + ((if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1) -
        (if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1)), r.right μ⟩
      ⟨0, r.right ν⟩ =
    ((r.left (r.right μ) : ℤ) : ℝ) * ((r.left (r.right ν) : ℤ) : ℝ) * Pk ⟨u, μ⟩ ⟨0, ν⟩ := by
  have h := hcov (SemidirectProduct.inr r) ⟨u, μ⟩ ⟨0, ν⟩
  simp only [SemidirectProduct.right_inr] at h
  rw [linkMap_inr, linkMap_inr] at h
  set δμ : ι → ℤ := if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1 with hδμ
  set δν : ι → ℤ := if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1 with hδν
  have e1 : (⟨r • u + (δν - δμ), r.right μ⟩ : LatticeLink (ι → ℤ) ι) =
      ⟨δν + (r • u - δμ), r.right μ⟩ := by
    congr 1
    abel
  have e2 : (⟨0, r.right ν⟩ : LatticeLink (ι → ℤ) ι) =
      ⟨δν + (r • (0 : ι → ℤ) - δν), r.right ν⟩ := by
    congr 1
    rw [smul_zero]
    abel
  rw [e1, e2, bondKernel_translate hcov]
  exact h

variable [Fintype ι]

/-- **A kernel with the signed bond law and the Ward identity is a polarization kernel**
(YM3 L43166–43206): `K_{μν}(u) = Π(⟨u, μ⟩, ⟨0, ν⟩)` satisfies the lattice Ward identity
(II-129-76 at `χ = δ_x`, with the exchange), the reflection of all the directions (II-129-77 at
`r = -1`) and the bond exchange (the exchange and the translations). -/
theorem isPolarizationKernel_of_signedBondLaw
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (hsymm : ∀ c c', Pk c' c = Pk c c')
    (hward : ∀ (c : LatticeLink (ι → ℤ) ι) (x : ι → ℤ),
      ∑ ν, (Pk c ⟨x - Pi.single ν 1, ν⟩ - Pk c ⟨x, ν⟩) = 0) :
    IsPolarizationKernel (Pi.single · 1) fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩ where
  ward ν x := by
    change ∑ μ, (Pk ⟨x - Pi.single μ 1, μ⟩ ⟨0, ν⟩ - Pk ⟨x, μ⟩ ⟨0, ν⟩) = 0
    rw [← hward ⟨0, ν⟩ x]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [hsymm ⟨0, ν⟩, hsymm ⟨0, ν⟩]
  reflect μ ν x := by
    have h := bondKernel_signedPerm hcov (SemidirectProduct.inl fun _ ↦ -1) μ ν x
    have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [SemidirectProduct.right_inl, SemidirectProduct.left_inl, Equiv.Perm.one_apply,
      h1, ↓reduceIte, SignedPerm.inl_smul, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, mul_neg, mul_one, neg_neg, one_mul] at h
    change Pk ⟨-x - Pi.single μ 1 + Pi.single ν 1, μ⟩ ⟨0, ν⟩ = Pk ⟨x, μ⟩ ⟨0, ν⟩
    rw [← h]
    congr 2
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Units.neg_smul, one_smul]
    ring
  exchange μ ν x := by
    have h := bondKernel_translate hcov x (-x) 0 μ ν
    rw [add_neg_cancel, add_zero] at h
    change Pk ⟨-x, μ⟩ ⟨0, ν⟩ = Pk ⟨x, ν⟩ ⟨0, μ⟩
    rw [← h]
    exact hsymm ⟨x, ν⟩ ⟨0, μ⟩

/-- **The second moments of a kernel with the signed bond law are invariant** under the signed
permutations (YM3 L43204–43208), when its third moments are finite. -/
theorem tensorAct4_moment2_of_signedBondLaw
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (hsymm : ∀ c c', Pk c' c = Pk c c')
    (hward : ∀ (c : LatticeLink (ι → ℤ) ι) (x : ι → ℤ),
      ∑ ν, (Pk c ⟨x - Pi.single ν 1, ν⟩ - Pk c ⟨x, ν⟩) = 0)
    (hm : HasMoments3 fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) (r : SignedPerm ι) :
    tensorAct4 r (moment2 fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) =
      moment2 fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩ :=
  have hK := isPolarizationKernel_of_signedBondLaw hcov hsymm hward
  tensorAct4_moment2_of_covariant hm (hK.moment0_eq_zero hm) (hK.moment1_eq_zero hm)
    (fun r μ ν ↦ ⟨_, bondKernel_signedPerm hcov r μ ν⟩) r

omit [Fintype ι] in
/-- **The source displacement** (YM3 L42772–42776: `Π(c, c') = Π_{μν}(u)`, `u = c'₋ - c₋`): by the
translations, `Π(⟨0, μ⟩, ⟨u, ν⟩) = Π(⟨-u, μ⟩, ⟨0, ν⟩)`, so the source kernel and the host kernel
`Π(⟨u, μ⟩, ⟨0, ν⟩)` have the same coefficient `∑_u Π_{ab}(u) u_a u_b`. -/
theorem betaCoefficient_displacement_eq
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (a b : ι) :
    betaCoefficient (fun u ↦ Pk ⟨0, a⟩ ⟨u, b⟩) a b =
      betaCoefficient (fun u ↦ Pk ⟨u, a⟩ ⟨0, b⟩) a b := by
  have hdisp : (fun μ ν u ↦ Pk ⟨0, μ⟩ ⟨u, ν⟩) =
      fun μ ν u ↦ (fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) μ ν (-u) := by
    funext μ ν u
    have h := bondKernel_translate hcov (-u) 0 u μ ν
    rw [add_zero, neg_add_cancel] at h
    exact h.symm
  change moment2 (fun μ ν u ↦ Pk ⟨0, μ⟩ ⟨u, ν⟩) a b a b =
    moment2 (fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) a b a b
  rw [hdisp, moment2_comp_neg (fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩)]

/-- **Reduction of (II-129-75)** (YM3 L42772–42784; proof L43166–43229) to the signed bond law
(II-129-77, with the translations), the Ward identity (II-129-76 at `χ = δ_x`), the exchange and
finite third moments: the source displacement kernel `Π_{μν}(u) = Π(⟨0, μ⟩, ⟨u, ν⟩)` has
`∑_u Π_{μν}(u) u_ρ u_σ = 𝖼𝖿 (δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ} - 2 δ_{μν} δ_{ρσ})` with
`𝖼𝖿 = ∑_u Π_{ab}(u) u_a u_b` (II-56-18) for any `a ≠ b`. -/
theorem moment2_eq_of_signedBondLaw
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (hsymm : ∀ c c', Pk c' c = Pk c c')
    (hward : ∀ (c : LatticeLink (ι → ℤ) ι) (x : ι → ℤ),
      ∑ ν, (Pk c ⟨x - Pi.single ν 1, ν⟩ - Pk c ⟨x, ν⟩) = 0)
    (hm : HasMoments3 fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) {a b : ι} (hab : a ≠ b) (μ ν ρ σ : ι) :
    moment2 (fun μ ν u ↦ Pk ⟨0, μ⟩ ⟨u, ν⟩) μ ν ρ σ =
      betaCoefficient (fun u ↦ Pk ⟨0, a⟩ ⟨u, b⟩) a b *
        ((1 : Matrix ι ι ℝ) μ ρ * (1 : Matrix ι ι ℝ) ν σ +
          (1 : Matrix ι ι ℝ) μ σ * (1 : Matrix ι ι ℝ) ν ρ -
            2 * (1 : Matrix ι ι ℝ) μ ν * (1 : Matrix ι ι ℝ) ρ σ) := by
  have hdisp : (fun μ ν u ↦ Pk ⟨0, μ⟩ ⟨u, ν⟩) =
      fun μ ν u ↦ (fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) μ ν (-u) := by
    funext μ ν u
    have h := bondKernel_translate hcov (-u) 0 u μ ν
    rw [add_zero, neg_add_cancel] at h
    exact h.symm
  have hK := isPolarizationKernel_of_signedBondLaw hcov hsymm hward
  have hinv := tensorAct4_moment2_of_signedBondLaw hcov hsymm hward hm
  rw [hdisp, moment2_comp_neg (fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩), hK.moment2_apply_eq hm hinv hab,
    betaCoefficient_displacement_eq hcov]

/-- **The coefficient does not depend on the distinct pair** (II-56-18, L42786–42792, "independent
of the distinct pair `μ, ν`", L43226), reduced as in `moment2_eq_of_signedBondLaw`. -/
theorem betaCoefficient_eq_of_signedBondLaw
    (hcov : ∀ (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι),
      Pk (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * Pk c c')
    (hsymm : ∀ c c', Pk c' c = Pk c c')
    (hward : ∀ (c : LatticeLink (ι → ℤ) ι) (x : ι → ℤ),
      ∑ ν, (Pk c ⟨x - Pi.single ν 1, ν⟩ - Pk c ⟨x, ν⟩) = 0)
    (hm : HasMoments3 fun μ ν u ↦ Pk ⟨u, μ⟩ ⟨0, ν⟩) {μ ν ρ σ : ι} (hμν : μ ≠ ν) (hρσ : ρ ≠ σ) :
    betaCoefficient (fun u ↦ Pk ⟨0, μ⟩ ⟨u, ν⟩) μ ν =
      betaCoefficient (fun u ↦ Pk ⟨0, ρ⟩ ⟨u, σ⟩) ρ σ := by
  rw [betaCoefficient_displacement_eq hcov, betaCoefficient_displacement_eq hcov]
  exact (isPolarizationKernel_of_signedBondLaw hcov hsymm hward).betaCoefficient_eq hm
    (tensorAct4_moment2_of_signedBondLaw hcov hsymm hward hm) hμν hρσ

end BondKernel

end LatticeGauge
