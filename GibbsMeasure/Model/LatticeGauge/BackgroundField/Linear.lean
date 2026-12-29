/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Map

/-!
# The linearised background field

The derivative at the flat field of a chart `ψ = (Z, λ)` of the constrained critical points of
the holomorphic Wilson action (`IsBackgroundFieldChart`) solves the linearised problem: for coarse
data `B`, `(h, m) = ψ′(0) B` satisfies

* `Q h = B`, `Q` the linearised block average (`IsBackgroundFieldChart.linearAverageC_fderiv`);
* `f″(0) (h, k) = m (Q k)` for every axial `k`, `f″(0) (h, k) = ∑_p τ (curl h (p) curl k (p))`
  the Hessian at the flat field (`IsBackgroundFieldChart.hessian_fderiv`),

and is its only solution (`IsBackgroundFieldChart.fderiv_eq_of_linear`), the bordered Hessian
being invertible. The multiplier is `m = f″(0) (h, face ·)` (`IsBackgroundFieldChart.fderiv_snd`).
For Hermitian `B` the field `h` is Hermitian and is the unique minimiser of the abelian quadratic
form `∑_p Re τ (curl k (p)²)` on the Hermitian axial fields with `Q k = B`
(`IsBackgroundFieldChart.isMinOn_fderiv`): the abelian background field, the linearisation left
open by the flat Hessian of the plaquette action (`isLeast_hessian_plaquetteAction`).
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι} {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

namespace IsBackgroundFieldChart

/-- **The linearised background field has block average `B`**: `Q ((ψ′(0) B).1) = B`. -/
theorem linearAverageC_fderiv (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (B : LatticeLink (ι → ZMod N) ι → A) :
    linearAverageC L N ((fderiv ℂ ψ 0 B).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = B := by
  have hψd : HasFDerivAt ψ (fderiv ℂ ψ 0) 0 := hψ.2.1.differentiableAt.hasFDerivAt
  have h₁ : HasFDerivAt (fun b ↦ (ψ b).1)
      ((ContinuousLinearMap.fst ℂ _ _) ∘L fderiv ℂ ψ 0) 0 := hψd.fst
  have hg : HasFDerivAt (axialConstraint A L N o (coarseLogC L N))
      (fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) 0) (ψ 0).1 := by
    rw [hψ.1]
    exact (analyticAt_axialConstraint_zero o
      analyticAt_coarseLogC_zero).differentiableAt.hasFDerivAt
  have h₂ := hg.comp 0 h₁
  have h₃ : HasFDerivAt (fun b ↦ axialConstraint A L N o (coarseLogC L N) (ψ b).1)
      (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id (0 : LatticeLink (ι → ZMod N) ι → A)).congr_of_eventuallyEq
      (hψ.2.2.1.mono fun b hb ↦ hb.1)
  have h := congrArg (fun T ↦ T B) (h₂.unique h₃)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_id', id_eq] at h
  rwa [fderiv_axialConstraint_zero_apply _ analyticAt_coarseLogC_zero
    hasDerivAt_coarseLogC_smul_zero] at h

/-- **The linearised background field is critical for the Hessian on the constraint**:
`f″(0) ((ψ′(0) B).1, k) = (ψ′(0) B).2 (Q k)` for every axial `k`. -/
theorem hessian_fderiv (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (B : LatticeLink (ι → ZMod N) ι → A) (k : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 (fderiv ℂ ψ 0 B).1 k =
      (fderiv ℂ ψ 0 B).2 (linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A)) := by
  set D := fderiv ℂ ψ 0 with hD
  have hψd : HasFDerivAt ψ D 0 := hψ.2.1.differentiableAt.hasFDerivAt
  have h₁ : HasFDerivAt (fun b ↦ (ψ b).1) ((ContinuousLinearMap.fst ℂ _ _) ∘L D) 0 := hψd.fst
  have h₂ : HasFDerivAt (fun b ↦ (ψ b).2) ((ContinuousLinearMap.snd ℂ _ _) ∘L D) 0 := hψd.snd
  have hf : HasFDerivAt (fderiv ℂ (axialWilson A L N o τ))
      (fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0) (ψ 0).1 := by
    rw [hψ.1]
    exact (analyticAt_axialWilson (L := L) (N := N) o τ 0).fderiv.differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (fderiv ℂ (axialConstraint A L N o (coarseLogC L N)))
      (fderiv ℂ (fderiv ℂ (axialConstraint A L N o (coarseLogC L N))) 0) (ψ 0).1 := by
    rw [hψ.1]
    exact (analyticAt_axialConstraint_zero o
      analyticAt_coarseLogC_zero).fderiv.differentiableAt.hasFDerivAt
  have hF₁ := HasFDerivAt.comp (g := fderiv ℂ (axialWilson A L N o τ))
    (f := fun b ↦ (ψ b).1) 0 hf h₁
  have hF₂ := h₂.clm_comp
    (HasFDerivAt.comp (g := fderiv ℂ (axialConstraint A L N o (coarseLogC L N)))
      (f := fun b ↦ (ψ b).1) 0 hg h₁)
  have hΦ := hF₁.sub hF₂
  have hΦ0 : HasFDerivAt (fun b ↦ fderiv ℂ (axialWilson A L N o τ) (ψ b).1 -
      (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (ψ b).1) 0 0 :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : axialFields A L N o →L[ℂ] ℂ)
      (0 : LatticeLink (ι → ZMod N) ι → A)).congr_of_eventuallyEq
      (hψ.2.2.1.mono fun b hb ↦ by
        beta_reduce
        rw [hb.2]
        exact sub_self ((ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (ψ b).1))
  have h := congrArg (fun T ↦ T B k) (hΦ.unique hΦ0)
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    zero_apply, hψ.1, ContinuousLinearMap.zero_comp, zero_add] at h
  rw [sub_eq_zero, fderiv_axialConstraint_zero_apply _ analyticAt_coarseLogC_zero
    hasDerivAt_coarseLogC_smul_zero] at h
  exact h

/-- The linearised block average is additive on the axial fields. -/
theorem linearAverageC_sub_axial (h k : axialFields A L N o) :
    linearAverageC L N ((h - k : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      linearAverageC L N (h : LatticeLink (ι → ZMod (L * N)) ι → A) -
        linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A) := by
  have hQ := fderiv_axialConstraint_zero_apply (L := L) (N := N) o
    (analyticAt_coarseLogC_zero (A := A)) hasDerivAt_coarseLogC_smul_zero
  rw [← hQ, ← hQ, ← hQ, map_sub]

/-- **The multiplier of the linearised background field**: `m = f″(0) (h, face ·)`. -/
theorem fderiv_snd [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (B w : LatticeLink (ι → ZMod N) ι → A) :
    (fderiv ℂ ψ 0 B).2 w =
      fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 (fderiv ℂ ψ 0 B).1
        ⟨faceFieldC L N w, faceFieldC_mem_axialFields o w⟩ := by
  rw [hessian_fderiv hψ]
  congr 1
  exact (linearAverageC_faceFieldC w).symm

open scoped ComplexOrder in
/-- **The linearised problem has a unique solution**: if `Q h = B` and `f″(0) (h, k) = m (Q k)`
for every axial `k`, then `(h, m) = ψ′(0) B` (the bordered Hessian is invertible). -/
theorem fderiv_eq_of_linear [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {B : LatticeLink (ι → ZMod N) ι → A} {h : axialFields A L N o}
    {m : StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hQ : linearAverageC L N (h : LatticeLink (ι → ZMod (L * N)) ι → A) = B)
    (hH : ∀ k : axialFields A L N o, fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 h k =
      m (linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A))) :
    fderiv ℂ ψ 0 B = (h, m) := by
  set D := fderiv ℂ ψ 0 with hD
  set H := fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 with hHdef
  have h₁ : h - (D B).1 = 0 := by
    have hQ0 := fderiv_axialConstraint_zero_apply (L := L) (N := N) o
      (analyticAt_coarseLogC_zero (A := A)) hasDerivAt_coarseLogC_smul_zero
    refine axial_nondegenerate o τ hτ hpos hfaith analyticAt_coarseLogC_zero
      hasDerivAt_coarseLogC_smul_zero
      (fun _ hh hc hQ ↦ eq_zero_of_curlC_eq_zero ho ho' hh hc hQ) _ ?_ fun k hk ↦ ?_
    · rw [hQ0, linearAverageC_sub_axial, hQ, linearAverageC_fderiv hψ, sub_self]
    · rw [hQ0] at hk
      rw [map_sub, sub_apply, hH, hessian_fderiv hψ, hk, map_zero, map_zero,
        sub_self]
  have h₁' : h = (D B).1 := sub_eq_zero.1 h₁
  have h₂ : m = (D B).2 := by
    ext1 w
    rw [fderiv_snd hψ, ← h₁', hH]
    congr 1
    exact (linearAverageC_faceFieldC w).symm
  rw [h₁', h₂]

/-- The Hessian at the flat field, as a sum over plaquettes. -/
theorem hessian_eq_sum (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h k : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 h k =
      ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        τ (curlC (Pi.single · 1) (h : LatticeLink (ι → ZMod (L * N)) ι → A) p *
          curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) p) :=
  fderiv_fderiv_axialWilson_zero_apply_apply o τ hτ h k

open scoped ComplexOrder in
/-- **For Hermitian data the linearised background field is the abelian minimiser**: for
Hermitian `B`, `h = (ψ′(0) B).1` is Hermitian, and among the Hermitian axial fields `k` with
`Q k = B` it is the unique minimiser of `Re ∑_p τ (curl k (p)²)`. -/
theorem isMinOn_fderiv [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {B : LatticeLink (ι → ZMod N) ι → A} (hB : fieldStar B = B) :
    axialStar o (fderiv ℂ ψ 0 B).1 = (fderiv ℂ ψ 0 B).1 ∧
      ∀ k : axialFields A L N o, axialStar o k = k →
        linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A) = B →
        (∑ p, τ (curlC (Pi.single · 1)
            ((fderiv ℂ ψ 0 B).1 : LatticeLink (ι → ZMod (L * N)) ι → A) p *
          curlC (Pi.single · 1)
            ((fderiv ℂ ψ 0 B).1 : LatticeLink (ι → ZMod (L * N)) ι → A) p)).re ≤
          (∑ p, τ (curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) p *
            curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) p)).re ∧
        ((∑ p, τ (curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) p *
            curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) p)).re =
          (∑ p, τ (curlC (Pi.single · 1)
              ((fderiv ℂ ψ 0 B).1 : LatticeLink (ι → ZMod (L * N)) ι → A) p *
            curlC (Pi.single · 1)
              ((fderiv ℂ ψ 0 B).1 : LatticeLink (ι → ZMod (L * N)) ι → A) p)).re →
          k = (fderiv ℂ ψ 0 B).1) := by
  have hτstar := map_star_of_forall_mul_star_nonneg τ hpos
  set D := fderiv ℂ ψ 0 with hD
  set h := (D B).1 with hh
  set H := fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 with hHdef
  set c := fun k : axialFields A L N o ↦
    curlC (Pi.single · 1) (k : LatticeLink (ι → ZMod (L * N)) ι → A) with hc
  have hcs (k : axialFields A L N o) (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      c (axialStar o k) p = star (c k p) := by
    simp only [hc, coe_axialStar]
    exact curlC_star _ _ p
  -- the adjoint solves the same linear problem
  have hsol : D B = (axialStar o h, conjDual (D B).2) := by
    refine fderiv_eq_of_linear hψ ho ho' hτ hpos hfaith ?_ fun k ↦ ?_
    · rw [coe_axialStar]
      change linearAverageC L N (fun l ↦ star ((h : LatticeLink (ι → ZMod (L * N)) ι → A) l)) = B
      rw [linearAverageC_star, linearAverageC_fderiv hψ]
      exact hB
    · rw [hessian_eq_sum hτ, conjDual_apply]
      have hk : fieldStar (linearAverageC L N (k : LatticeLink (ι → ZMod (L * N)) ι → A)) =
          linearAverageC L N ((axialStar o k : axialFields A L N o) :
            LatticeLink (ι → ZMod (L * N)) ι → A) := by
        rw [coe_axialStar]
        exact (linearAverageC_star _).symm
      rw [hk, ← hessian_fderiv hψ, hessian_eq_sum hτ, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change τ (c (axialStar o h) p * c k p) = conj (τ (c h p * c (axialStar o k) p))
      rw [hcs, hcs, ← hτstar, star_mul, star_star, hτ]
  have hhs : axialStar o h = h := (Prod.ext_iff.1 hsol).1.symm
  refine ⟨hhs, fun k hks hkB ↦ ?_⟩
  set d := k - h with hd
  have hds : axialStar o d = d := by rw [hd, map_sub, hks, hhs]
  have hdQ : linearAverageC L N (d : LatticeLink (ι → ZMod (L * N)) ι → A) = 0 := by
    rw [hd, linearAverageC_sub_axial, hkB, linearAverageC_fderiv hψ, sub_self]
  have hcross : ∑ p, τ (c h p * c d p) = 0 := by
    rw [← hessian_eq_sum hτ, hessian_fderiv hψ, hdQ, map_zero]
  have hcd (p : LatticePlaquette (ι → ZMod (L * N)) ι) : star (c d p) = c d p := by
    rw [← hcs, hds]
  have hk : k = h + d := by rw [hd, add_sub_cancel]
  have hexp : ∑ p, τ (c k p * c k p) =
      ∑ p, τ (c h p * c h p) + 2 * ∑ p, τ (c h p * c d p) + ∑ p, τ (c d p * c d p) := by
    rw [hk]
    simp only [hc, Submodule.coe_add, curlC_add, add_mul, mul_add, map_add,
      Finset.sum_add_distrib]
    have hsw : ∑ p, τ (curlC (Pi.single · 1) (d : LatticeLink (ι → ZMod (L * N)) ι → A) p *
        curlC (Pi.single · 1) (h : LatticeLink (ι → ZMod (L * N)) ι → A) p) =
        ∑ p, τ (curlC (Pi.single · 1) (h : LatticeLink (ι → ZMod (L * N)) ι → A) p *
          curlC (Pi.single · 1) (d : LatticeLink (ι → ZMod (L * N)) ι → A) p) :=
      Finset.sum_congr rfl fun p _ ↦ hτ _ _
    rw [hsw]
    ring
  have hpd (p : LatticePlaquette (ι → ZMod (L * N)) ι) : 0 ≤ (τ (c d p * c d p)).re := by
    have h0 := Complex.nonneg_iff.1 (hpos (c d p))
    rw [hcd] at h0
    exact h0.1
  have hdd : 0 ≤ (∑ p, τ (c d p * c d p)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun p _ ↦ hpd p
  have hre : (∑ p, τ (c k p * c k p)).re =
      (∑ p, τ (c h p * c h p)).re + (∑ p, τ (c d p * c d p)).re := by
    rw [hexp, hcross, mul_zero, add_zero, Complex.add_re]
  refine ⟨by change (∑ p, τ (c h p * c h p)).re ≤ (∑ p, τ (c k p * c k p)).re; linarith,
    fun heq ↦ ?_⟩
  change (∑ p, τ (c k p * c k p)).re = (∑ p, τ (c h p * c h p)).re at heq
  have h0 : (∑ p, τ (c d p * c d p)).re = 0 := by linarith
  rw [Complex.re_sum] at h0
  have hz (p : LatticePlaquette (ι → ZMod (L * N)) ι) : c d p = 0 := by
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hpd q).1 h0 p (Finset.mem_univ p)
    have him := (Complex.nonneg_iff.1 (hpos (c d p))).2
    rw [hcd] at him
    exact hfaith _ (by rw [hcd]; exact Complex.ext hp him.symm)
  have hd0 : (d : LatticeLink (ι → ZMod (L * N)) ι → A) = 0 :=
    eq_zero_of_curlC_eq_zero ho ho' d.2 hz hdQ
  have hd0' : d = 0 := Subtype.ext hd0
  rw [hk, hd0', add_zero]

end IsBackgroundFieldChart

end LatticeGauge
