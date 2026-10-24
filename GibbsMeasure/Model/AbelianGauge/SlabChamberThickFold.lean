/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberThick

/-!
# The reflection-symmetric thick slab integrand and the fold inequality for thick insertions

The thick slab integrands `thickChamberIntegrand` carry the Maxwell weights of the lower mirror
and the site-plane weights at the lower end. Splitting the weights of the two mirrors in halves
between the adjacent thick slabs leaves the trace unchanged
(`trace_prod_thickChamberIntegrand_eq_sym`), and the resulting **symmetric thick slab
integrand** `thickSymIntegrand` is carried by the reflection of the thick slab to the symmetric
integrand of the reflected insertion: the reflected chain matrix is the chain matrix of the
reflected data (`thickBlock_reflectSlabData`, `thickCross_reflectSlabData`) and
`𝔗[e^{G(C')} Θ x] = 𝔗[e^{G(C)} x]ᴴ`, so
`Θ G♯[X] = G♯[Θ X]` (`reflectIntegrand_thickSymIntegrand`, [LP] `eq:slab-operator-rules`,
`eq:slab-matrix-adjoint` for slabs of several steps). For fixed insertions the matrix part is a
continuous function on the compact tori of the link fields and the temporal phases
(`thickSymMatrix`), hence bounded, and the slab operator is Hilbert–Schmidt
(`lintegral_slabAbsKernel_thickSymIntegrand_const_sq_ne_top`, through the bound of the slab
kernels of several steps). The chamber functional with insertions in thick slabs is the slab
trace of the symmetric thick integrands (`chamberFunctional_thick_eq_integral_trace_sym`), and the
slab Hölder inequality gives the **fold inequality for thick insertions**
(`norm_chamberFunctional_thick_pow_le_prod_fold`, [LP] `eq:slab-fold-holder`): for fixed even
insertions `X J` of `2N + 2` thick slabs of `L + 1` steps not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`.

The insertions are arbitrary even elements of the thick slabs: polynomials in the fermion fields
of a cell of several steps.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-matrix-adjoint`, `eq:slab-operator-rules`, `eq:slab-kernel-bound`,
  `eq:slab-trace`, Proposition `prop:slab-fold-holder`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {L : ℕ}

variable (s) in
/-- **The reflection-symmetric thick slab integrand**: the Maxwell weights of the interior slices
and of the electric fields, the halves of the Maxwell weights of the two mirrors, and the thick slab
fermion matrix of the chain matrix with the insertion `X D` between the square roots of the
site-plane weights of the two mirrors. -/
noncomputable def thickSymIntegrand (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r L) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
      (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
      ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) : ℝ) : ℂ) •
    (fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) *
      thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
        (thickBlock τ e' s γ w ρ M bgs D) (thickCross e' s w ρ ev D))) * X D) *
      fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)))

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric thick slab integrands have the trace of the thick slab integrands**: around a
cycle of thick slabs whose mirrors match, the halves of the Maxwell weights of the mirrors and of
the site-plane weights recombine. -/
theorem trace_prod_thickChamberIntegrand_eq_sym {K : ℕ} {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {ev : s → ℝ} (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (K + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (D : Fin (K + 2) → SlabData e' r L)
    (hD : ∀ J, (D (finRotate (K + 2) J)).1 (Fin.last (L + 1)) = (D J).1 0) :
    trace (List.ofFn fun J ↦ thickChamberIntegrand τ e' s γ w ρ M ev bgs (X J) (D J)).prod =
      trace (List.ofFn fun J ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs (X J) (D J)).prod := by
  set S := fockWeight (fun m : SlabIndex s n Y ×ₗ Fin 2 ↦ (√(siteWeight w ρ ev m) : ℂ))
  have hSS : S * S = fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) :=
    fockWeight_sqrt_mul_self (siteWeight_nonneg hw0 hρ hev)
  set Tm := fun J ↦ thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
    (thickBlock τ e' s γ w ρ M bgs (D J)) (thickCross e' s w ρ ev (D J)))) * X J (D J))
  set g : Configuration e' r 1 → ℝ := fun x ↦ Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)
  set h : SlabData e' r L → ℝ := fun D ↦
    (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
      ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)
  have hg2 (x : Configuration e' r 1) :
      g x * g x = Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2) := by
    simp only [g, ← Real.exp_add]
    congr 1
    ring
  have hl (J : Fin (K + 2)) : thickChamberIntegrand τ e' s γ w ρ M ev bgs (X J) (D J) =
      ((g ((D J).1 0) * g ((D J).1 0) * h (D J) : ℝ) : ℂ) • (Tm J * (S * S)) := by
    rw [hSS, hg2]
    simp only [thickChamberIntegrand, Tm, h]
    congr 2
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, mul_assoc]
  have hr (J : Fin (K + 2)) : thickSymIntegrand τ e' s γ w ρ M ev bgs (X J) (D J) =
      ((g ((D J).1 (Fin.last (L + 1))) * g ((D J).1 0) * h (D J) : ℝ) : ℂ) • (S * Tm J * S) := by
    simp only [thickSymIntegrand, Tm, h, g, S, mul_assoc]
  simp only [hl, hr, List.prod_ofFn_smul, trace_smul]
  rw [trace_list_ofFn_prod_mul_mul]
  congr 1
  have hgc : ∏ J, ((g ((D J).1 (Fin.last (L + 1))) : ℝ) : ℂ) = ∏ J, ((g ((D J).1 0) : ℝ) : ℂ) := by
    rw [← Fintype.prod_equiv (finRotate (K + 2))
      (fun J ↦ ((g ((D (finRotate (K + 2) J)).1 (Fin.last (L + 1))) : ℝ) : ℂ))
      (fun J ↦ ((g ((D J).1 (Fin.last (L + 1))) : ℝ) : ℂ)) fun _ ↦ rfl]
    simp only [hD]
  simp only [Complex.ofReal_mul, Finset.prod_mul_distrib, hgc]

/-! ### The reflection rule -/

theorem thickHalf_rev (p : Fin (L + 1)) (h : Fin 2) :
    (thickHalf L (p, h)).rev = thickHalf L (p.rev, h.rev) := by
  ext
  rw [Fin.val_rev, val_thickHalf, val_thickHalf, Fin.val_rev, Fin.val_rev]
  have := p.isLt
  have := h.isLt
  omega

theorem finRotate_thickHalf_zero (p : Fin (L + 1)) :
    finRotate (2 * L + 1 + 1) (thickHalf L (p, 0)) = thickHalf L (p, 1) := by
  ext
  rw [finRotate_apply, Fin.val_add_one, ite_eq_right (by
    rw [Fin.ext_iff, val_thickHalf, Fin.val_last]
    have := p.isLt
    omega), val_thickHalf, val_thickHalf]
  simp only [Fin.val_zero, Fin.val_one]
  ring

theorem finRotate_thickHalf_one {p : Fin (L + 1)} (hp : p ≠ Fin.last L) :
    finRotate (2 * L + 1 + 1) (thickHalf L (p, 1)) = thickHalf L (p + 1, 0) := by
  have hp' : (p : ℕ) < L := by
    rw [Ne, Fin.ext_iff, Fin.val_last] at hp
    have := p.isLt
    omega
  ext
  rw [finRotate_apply, Fin.val_add_one, ite_eq_right (by
    rw [Fin.ext_iff, val_thickHalf, Fin.val_last]
    omega), val_thickHalf, val_thickHalf, Fin.val_add_one, ite_eq_right hp]
  simp
  ring

theorem thickHalf_eq_last_iff (p : Fin (L + 1)) (h : Fin 2) :
    thickHalf L (p, h) = Fin.last (2 * L + 1) ↔ p = Fin.last L ∧ h = 1 := by
  rw [Fin.ext_iff, val_thickHalf, Fin.val_last, Fin.ext_iff, Fin.ext_iff, Fin.val_last]
  have := p.isLt
  have := h.isLt
  constructor
  · intro h'
    have hh : (h : ℕ) = 1 := by omega
    exact ⟨by omega, by simpa using hh⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp only [Fin.val_one]
    ring

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem thickBlock_reflectSlabData (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (D : SlabData e' r L)
    (b : Fin (2 * L + 1 + 1)) :
    (thickBlock τ e' s γ w ρ M bgs (reflectSlabData D) b.rev)ᴴ =
      thickBlock τ e' s γ w ρ M bgs D b := by
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  rw [thickHalf_rev]
  fin_cases h
  · simp [thickBlock, reflectSlabData, Fin.rev_castSucc]
  · simp [thickBlock, reflectSlabData, Fin.rev_succ]

omit [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem thickCross_reflectSlabData (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ)
    (D : SlabData e' r L) {b : Fin (2 * L + 1 + 1)} (hb : b ≠ Fin.last (2 * L + 1))
    (m : SlabIndex s n Y ×ₗ Fin 2) :
    star (thickCross e' s w ρ ev (reflectSlabData D) (finRotate (2 * L + 1 + 1) b).rev m) =
      thickCross e' s w ρ ev D b m := by
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  fin_cases h
  · rw [Fin.zero_eta, finRotate_thickHalf_zero, thickHalf_rev]
    simp only [thickCross, Equiv.symm_apply_apply, Fin.rev_rev, reflectSlabData,
      Matrix.cons_val_zero, Fin.isValue]
    rw [show (Fin.rev (1 : Fin 2)) = 0 from rfl]
    simp only [Matrix.cons_val_zero, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [conj_slabModePhase]
  · have hp : p ≠ Fin.last L := fun h' ↦ hb ((thickHalf_eq_last_iff p 1).2 ⟨h', rfl⟩)
    rw [Fin.mk_one, finRotate_thickHalf_one hp, thickHalf_rev]
    simp [thickCross, Complex.conj_ofReal]

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] in
theorem chainMatrix_congr_cross {κ : Type*} [Fintype κ] [LinearOrder κ] {N : ℕ}
    (A : Fin (N + 1) → Matrix κ κ ℂ) {c c' : Fin (N + 1) → κ ×ₗ Fin 2 → ℂ}
    (h : ∀ b, b ≠ Fin.last N → c b = c' b) : chainMatrix A c = chainMatrix A c' := by
  unfold chainMatrix
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ congrArg _ (funext fun m ↦ ?_)
  by_cases hb : b = Fin.last N
  · simp [hb]
  · simp [hb, h b hb]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The reflection rule of the symmetric thick slab integrand** ([LP] `eq:slab-operator-rules`,
`eq:slab-matrix-adjoint` for slabs of several steps): the reflected symmetric thick slab integrand
is the symmetric thick slab integrand with the reflected insertion `Θ X` of the reflected data
(`thickReflect`: the blocks in the reverse order). -/
theorem reflectIntegrand_thickSymIntegrand (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) :
    reflectIntegrand (thickSymIntegrand τ e' s γ w ρ M ev bgs X) =
      thickSymIntegrand τ e' s γ w ρ M ev bgs (fun D ↦ thickReflect (X (reflectSlabData D))) := by
  funext D
  set D' := reflectSlabData D
  have hchain : chainMatrix (fun b ↦ (thickBlock τ e' s γ w ρ M bgs D' b.rev)ᴴ)
      (fun b m ↦ star (thickCross e' s w ρ ev D' (finRotate (2 * L + 1 + 1) b).rev m)) =
        chainMatrix (thickBlock τ e' s γ w ρ M bgs D) (thickCross e' s w ρ ev D) := by
    rw [show (fun b ↦ (thickBlock τ e' s γ w ρ M bgs D' b.rev)ᴴ) =
      thickBlock τ e' s γ w ρ M bgs D from funext fun b ↦ thickBlock_reflectSlabData τ e' γ w ρ M
        bgs D b]
    exact chainMatrix_congr_cross _ fun b hb ↦ funext fun m ↦
      thickCross_reflectSlabData e' w ρ ev D hb m
  have hT := thickSlabMatrix_exp_gaussianForm_chainMatrix_reflect
    (thickBlock τ e' s γ w ρ M bgs D') (thickCross e' s w ρ ev D') (X D')
  rw [hchain] at hT
  have hS : (fockWeight (fun m : SlabIndex s n Y ×ₗ Fin 2 ↦ (√(siteWeight w ρ ev m) : ℂ)))ᴴ =
      fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) :=
    conjTranspose_fockWeight_ofReal _
  have hc : (Real.exp (-(∑ q, fieldStrength e' r 1 (D'.1 (Fin.last (L + 1))) q ^ 2) / 4) *
      Real.exp (-(∑ q, fieldStrength e' r 1 (D'.1 0) q ^ 2) / 4) *
      (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D'.1 m.succ.castSucc) q ^ 2) / 2)) *
      ∏ l : Fin (L + 1), Real.exp (-(∑ b, D'.2.2 l b ^ 2) / 2)) =
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
      (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
      ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) := by
    have h1 : D'.1 (Fin.last (L + 1)) = D.1 0 := by simp [D', reflectSlabData]
    have h2 : D'.1 0 = D.1 (Fin.last (L + 1)) := by simp [D', reflectSlabData]
    have h3 : ∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D'.1 m.succ.castSucc) q ^ 2) /
        2) = ∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) /
          2) := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun m ↦ ?_
      have hm : (m.succ.castSucc : Fin (L + 2)).rev = (Fin.revPerm m).succ.castSucc := by
        ext
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ, Fin.revPerm_apply]
        omega
      change Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (m.succ.castSucc).rev) q ^ 2) / 2) = _
      rw [hm]
    have h4 : ∏ l : Fin (L + 1), Real.exp (-(∑ b, D'.2.2 l b ^ 2) / 2) =
        ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun l ↦ ?_
      simp [D', reflectSlabData]
    rw [h1, h2, h3, h4]
    ring
  simp only [reflectIntegrand, thickSymIntegrand, conjTranspose_smul, conjTranspose_mul, hS,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  rw [hc, hT]

/-! ### Fixed insertions: measurability and the Hilbert–Schmidt bound -/

variable (s) in
/-- The blocks of a thick slab as a function of the link fields of its slices. -/
noncomputable def thickBlockAt (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (v : Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) (b : Fin (2 * L + 1 + 1)) :
    Matrix (SlabIndex s n Y) (SlabIndex s n Y) ℂ :=
  ![(spatialBlock τ e' γ w ρ M (v ((thickHalf L).symm b).1.rev.succ))ᴴ,
    spatialBlock τ e' γ w ρ M (v ((thickHalf L).symm b).1.rev.castSucc)] ((thickHalf L).symm b).2

variable (s) in
/-- The crossings of a thick slab as a function of the temporal phases of its steps. -/
noncomputable def thickCrossAt (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ)
    (θ : Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) (b : Fin (2 * L + 1 + 1)) :
    SlabIndex s n Y ×ₗ Fin 2 → ℂ :=
  ![fun m ↦ (linkWeight w ρ ev m : ℂ) * slabModePhase s (θ ((thickHalf L).symm b).1.rev) m,
    fun m ↦ (siteWeight w ρ ev m : ℂ)] ((thickHalf L).symm b).2

variable (s) in
/-- **The matrix part of the symmetric thick slab integrand with a fixed insertion**, as a
function of the link fields of the slices and the temporal phases of the steps. -/
noncomputable def thickSymMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r)) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) *
    thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
      (thickBlockAt τ e' s γ w ρ M z.1) (thickCrossAt (r := r) s w ρ ev z.2))) * X) *
    fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ))

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem thickSymIntegrand_const_apply (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r L) :
    thickSymIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ X) D =
      ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) *
        Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
        (∏ m : Fin L, Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2)) *
        ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) : ℝ) : ℂ) •
      thickSymMatrix τ e' s γ w ρ M ev X (fun m ↦ bgs * linkField (D.1 m), D.2.1) := by
  simp only [thickSymIntegrand, thickSymMatrix, Matrix.mul_assoc]
  rfl

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem continuous_thickSymMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) :
    Continuous (thickSymMatrix (r := r) τ e' s γ w ρ M ev X) := by
  have hB : Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦ spatialBlock τ e' γ w ρ M v :=
    ((continuous_chamberDirac (timeHom τ e') γ w ρ M).comp
      continuous_extendSpatial).matrix_submatrix _ _
  have hphase : ∀ m, Continuous fun θ : CubicalCell Y (Fin n) 0 → AddCircle r ↦
      slabModePhase s θ m := fun m ↦ by
    unfold slabModePhase
    exact continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp
      (AddCircle.continuous_toCircle.comp (continuous_apply _)))
  have hblk (b : Fin (2 * L + 1 + 1)) (a c : SlabIndex s n Y) :
      Continuous fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
        (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
        thickBlockAt τ e' s γ w ρ M z.1 b a c := by
    have hv (m : Fin (L + 2)) : Continuous fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 →
        Circle) × (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
        spatialBlock τ e' γ w ρ M (z.1 m) :=
      hB.comp ((continuous_apply m).comp continuous_fst)
    obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
    fin_cases h
    · simp only [thickBlockAt, Equiv.symm_apply_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      exact ((continuous_apply c).comp (continuous_apply a)).comp (hv _).matrix_conjTranspose
    · simp only [thickBlockAt, Equiv.symm_apply_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ((continuous_apply c).comp (continuous_apply a)).comp (hv _)
  have hcoef (b : Fin (2 * L + 1 + 1)) (m : SlabIndex s n Y ×ₗ Fin 2) :
      Continuous fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
        (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
        if b = Fin.last (2 * L + 1) then (0 : ℂ) else thickCrossAt (r := r) s w ρ ev z.2 b m := by
    split_ifs
    · exact continuous_const
    · obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
      fin_cases h
      · simp only [thickCrossAt, Equiv.symm_apply_apply, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero]
        exact continuous_const.mul ((hphase m).comp ((continuous_apply _).comp continuous_snd))
      · simp only [thickCrossAt, Equiv.symm_apply_apply, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact continuous_const
  have hA : Continuous fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      chainMatrix (thickBlockAt τ e' s γ w ρ M z.1) (thickCrossAt (r := r) s w ρ ev z.2) := by
    unfold chainMatrix blockMatrix crossMatrix
    fun_prop
  have hT : Continuous fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦ thickSlabMatrix
        (IsNilpotent.exp (gaussianForm (chainMatrix (thickBlockAt τ e' s γ w ρ M z.1)
          (thickCrossAt (r := r) s w ρ ev z.2))) * X) := by
    refine continuous_pi fun I ↦ continuous_pi fun I' ↦ ?_
    have h (A : Matrix (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y)
        (Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ℂ) :
        thickSlabMatrix (IsNilpotent.exp (gaussianForm A) * X) I I' =
          berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm A) *
            ((I.sort.map fun m ↦ ι ℂ (blockEmb (N := 2 * L + 1) (κ := SlabIndex s n Y) 0
              (upGenerator m))).prod * X * CliffordAlgebra.reverse ((I'.sort.map fun m ↦
                ι ℂ (blockEmb (N := 2 * L + 1) (κ := SlabIndex s n Y) (Fin.last (2 * L + 1))
                  (loGenerator m))).prod))) := by
      have hc := mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower A)
      rw [thickSlabMatrix_apply, ← mul_assoc, ← (IsNilpotent.commute_exp_left
        ((Subalgebra.mem_center_iff.1 hc _).symm)).eq, mul_assoc, mul_assoc, mul_assoc]
    simp only [h]
    exact (ExteriorAlgebra.continuous_berezin_exp_gaussianForm_mul _).comp hA
  unfold thickSymMatrix
  exact (continuous_const.matrix_mul hT).matrix_mul continuous_const

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The matrix part of the symmetric thick slab integrand with a fixed insertion is bounded: the
link fields and the temporal phases range over compact tori. -/
theorem exists_norm_thickSymMatrix_le (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) :
    ∃ K, ∀ z I I', ‖thickSymMatrix (r := r) τ e' s γ w ρ M ev X z I I'‖ ≤ K := by
  have : Fact (0 < r) := ⟨hr⟩
  set G := fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦ fun p :
        Finset (SlabIndex s n Y ×ₗ Fin 2) × Finset (SlabIndex s n Y ×ₗ Fin 2) ↦
      thickSymMatrix (r := r) τ e' s γ w ρ M ev X z p.1 p.2
  have hG : Continuous G := continuous_pi fun p ↦
    ((continuous_apply p.2).comp (continuous_apply p.1)).comp
      (continuous_thickSymMatrix τ e' γ w ρ M ev X)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨K, fun z I I' ↦ (norm_le_pi_norm (G z) (I, I')).trans (hK _ (Set.mem_univ _))⟩

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric thick slab integrand with a fixed insertion has measurable entries.** -/
theorem measurable_thickSymIntegrand_const (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun D : SlabData e' r L ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs
      (fun _ ↦ X) D I I' := by
  have hF (m : Fin (L + 2)) (c : ℝ) : Measurable fun D : SlabData e' r L ↦
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m) q ^ 2) / c) :=
    Real.measurable_exp.comp ((Finset.measurable_sum (s := Finset.univ)
      (f := fun q (D : SlabData e' r L) ↦ fieldStrength e' r 1 (D.1 m) q ^ 2)
      fun q _ ↦ ((measurable_pi_apply q).comp (measurable_fieldStrength.comp
        ((measurable_pi_apply m).comp measurable_fst))).pow_const 2).neg.div_const c)
  have hE (l : Fin (L + 1)) : Measurable fun D : SlabData e' r L ↦
      Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) :=
    Real.measurable_exp.comp ((Finset.measurable_sum (s := Finset.univ)
      (f := fun b (D : SlabData e' r L) ↦ D.2.2 l b ^ 2)
      fun b _ ↦ ((measurable_pi_apply b).comp ((measurable_pi_apply l).comp
        measurable_snd.snd)).pow_const 2).neg.div_const 2)
  have hlink : Measurable fun D : SlabData e' r L ↦ fun m ↦ bgs * linkField (D.1 m) :=
    Measurable.of_eval fun m ↦ (measurable_comp_linkField (e := e') (r := r)
      (G := fun v ↦ bgs * v) (continuous_const.mul continuous_id)).comp
        ((measurable_pi_apply m).comp (measurable_fst (β := (Fin (L + 1) →
          CubicalCell Y (Fin n) 0 → AddCircle r) × (Fin (L + 1) → CubicalCell Y (Fin n) 1 → ℝ))))
  have hz : Measurable fun D : SlabData e' r L ↦ ((fun m ↦ bgs * linkField (D.1 m)), D.2.1) :=
    hlink.prodMk measurable_snd.fst
  have : OpensMeasurableSpace ((Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r)) :=
    @Prod.opensMeasurableSpace _ _ _ _ _ _ inferInstance inferInstance inferInstance
  have hΦ : Measurable fun z : (Fin (L + 2) → CubicalCell Y (Fin n) 1 → Circle) ×
      (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      thickSymMatrix τ e' s γ w ρ M ev X z I I' :=
    (((continuous_apply I').comp (continuous_apply I)).comp
      (continuous_thickSymMatrix τ e' γ w ρ M ev X)).measurable
  simp only [thickSymIntegrand_const_apply, Matrix.smul_apply, smul_eq_mul]
  exact (Complex.measurable_ofReal.comp ((((hF _ 4).mul (hF 0 4)).mul
    (Finset.measurable_prod _ fun m _ ↦ hF _ 2)).mul
      (Finset.measurable_prod _ fun l _ ↦ hE l))).mul (hΦ.comp hz)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric thick slab integrand with a fixed insertion is Gaussian dominated**:
`‖G♯(D)_{I I'}‖ ≤ K e^{-‖F(x)‖²/4} ∏ₗ e^{-‖F(yₗ)‖²/2} ∏ₗ e^{-‖F^el_l‖²/2}`, `x` the lower mirror
and `yₗ` the interior slices. -/
theorem enorm_thickSymIntegrand_const_le (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)) {K : ℝ}
    (hK : ∀ z I I', ‖thickSymMatrix (r := r) τ e' s γ w ρ M ev X z I I'‖ ≤ K)
    (D : SlabData e' r L) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖thickSymIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ X) D I I'‖ₑ ≤
      ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        (∏ m : Fin L,
          ENNReal.ofReal (Real.exp
            (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
        ∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2)) := by
  have h1 : Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num))
  rw [thickSymIntegrand_const_apply, Matrix.smul_apply, smul_eq_mul, enorm_mul,
    enorm_complex_ofReal, abs_of_nonneg (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  calc ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 (Fin.last (L + 1))) q ^ 2) /
          4)) * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        (∏ m : Fin L, ENNReal.ofReal
          (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
        (∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))) *
        ‖thickSymMatrix τ e' s γ w ρ M ev X (fun m ↦ bgs * linkField (D.1 m), D.2.1) I I'‖ₑ
      ≤ 1 * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        (∏ m : Fin L, ENNReal.ofReal
          (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.succ.castSucc) q ^ 2) / 2))) *
        (∏ l : Fin (L + 1), ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2))) *
        ENNReal.ofReal K := by
        gcongr
        · exact ENNReal.ofReal_le_one.2 h1
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hK _ _ _)
    _ = _ := by ring

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric thick slab operator with a fixed insertion is Hilbert–Schmidt.** -/
theorem lintegral_slabAbsKernel_thickSymIntegrand_const_sq_ne_top (hr : 0 < r)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ∫⁻ p, slabAbsKernel (thickSymIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ X)) p ^ 2
      ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
        (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := by
  obtain ⟨K, hK⟩ := exists_norm_thickSymMatrix_le τ e' (r := r) hr γ w ρ M ev X
  have hmeas (c : ℝ) : Measurable fun x : Configuration e' r 1 ↦
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / c)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun q _ ↦ ((measurable_pi_apply q).comp measurable_fieldStrength).pow_const 2).neg.div_const
        c))
  have hint : ∫⁻ x : Configuration e' r 1,
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) ≠ ⊤ := by
    have := lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this.ne
  have hsq (x : Configuration e' r 1) :
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)) ^ 2 =
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  exact lintegral_slabAbsKernel_sq_ne_top_of_le_steps_maxwell hr ENNReal.ofReal_ne_top (hmeas 4)
    (by simp only [hsq]; exact hint) (hmeas 2) hint fun D I' I ↦
      enorm_thickSymIntegrand_const_le τ e' γ w ρ M ev bgs X hK D I' I

/-! ### The chamber functional with thick insertions and the fold inequality -/

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The mirrors of consecutive thick slabs match. -/
theorem restrictSlab_thickTimes_finRotate {k K : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    {e : Fin (k + 2) ≃ T} (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (x : Configuration (timeSteps τ e') r 1) (J : Fin (K + 2)) :
    (restrictSlab τ e' r (thickTimes hk e) (finRotate (K + 2) J) (sliceData τ e' r x)).1
        (Fin.last (L + 1)) =
      (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)).1 0 := by
  simp only [restrictSlab, sliceData, slabTime]
  rw [Fin.snoc_last, show (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc from rfl,
    Fin.snoc_castSucc,
    thickTimes_last_add τ hk he]

open MeasureTheory in
/-- **The chamber functional with insertions in thick slabs as the slab trace of the symmetric
thick slab integrands** ([LP] `eq:slab-trace` for slabs of several steps): with the antiperiodic
seam at the last slab of one step and even insertions of the thick slabs, the last of which does
not involve its lowest half-slab, every thick slab carries the symmetric integrand
`thickSymIntegrand` with its insertion. -/
theorem chamberFunctional_thick_eq_integral_trace_sym {k K : ℕ}
    (hk : k + 2 = (K + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (K + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X (Fin.last (K + 1)) D) =
        X (Fin.last (K + 1)) D) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
      (fun c ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (X J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r
            (configurationCongr r 1 (fun_timeHom_single τ e') c))))).prod) =
      ∫ x : Configuration (timeSteps τ e') r 1, trace (List.ofFn fun J ↦
        thickSymIntegrand τ e' s γ w ρ M ev bgs (X J)
          (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))).prod := by
  rw [chamberFunctional_eq_integral, ← integral_configurationCongr (fun_timeHom_single τ e')]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  refine Eq.trans ?_ ((exp_mul_berezin_exp_chamberDirac_mul_thick_eq_trace τ e' hk e he hγ hγγ
    hγ0 hev w ρ M bgs X hX hXs (configurationCongr r 1 (fun_timeHom_single τ e') c)).trans
      (trace_prod_thickChamberIntegrand_eq_sym τ e' hw0 hρ hev γ M bgs X _
        (restrictSlab_thickTimes_finRotate τ e' hk he
          (configurationCongr r 1 (fun_timeHom_single τ e') c))))
  rw [fieldStrength_configurationCongr, linkField_configurationCongr]

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The reflection of a thick slab preserves evenness. -/
theorem thickReflect_mem_even {κ : Type*} [LinearOrder κ] {H : ℕ}
    {x : ExteriorAlgebra ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ))) :
    thickReflect x ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ ((Fin (H + 1) ×ₗ κ) ×ₗ Fin 2 → ℂ)) := by
  have h := mapSemilinear_mem_even (relabel (R := ℂ) (blockRev κ H)).toLinearMap
    (reverse_mapSemilinear_pairConj_mem_even hx)
  rw [mapSemilinear_eq_map] at h
  exact h

open MeasureTheory in
/-- **The fold inequality of the chamber functional with insertions in thick slabs** ([LP]
`eq:slab-fold-holder`, the time direction, for fixed insertions of slabs of several steps): with
`k + 2 = (2N + 2)(L + 1)` slabs of one step grouped into `2N + 2` thick slabs of `L + 1` steps, and
even insertions `X J` of the thick slabs not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|`,

the fold of the thick slab `i` carrying `X i` on the odd thick slabs and its reflection
`Θ X i` (`thickReflect`) on the even ones. -/
theorem norm_chamberFunctional_thick_pow_le_prod_fold (hr : 0 < r) {k N : ℕ}
    (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (2 * N + 2) →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J, X J ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X J) = X J)
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
      (fun _ ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
        (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J) (X J)).prod)‖ ^ (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
        (fun _ ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (if (J : ℕ) % 2 = 0 then thickReflect (X i) else X i)).prod)‖ := by
  have hZ (Y' : Fin (2 * N + 2) →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
      (hY : ∀ J, Y' J ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
      (hYs : ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
        (lastSign ℂ (SlabIndex s n Y) (2 * L))) (Y' (Fin.last (2 * N + 1))) =
          Y' (Fin.last (2 * N + 1))) :
      chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs (e (Fin.last (k + 1)))) r
        (fun _ ↦ (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J) (Y' J)).prod) =
        ∫ x : Configuration (timeSteps τ e') r 1, trace (List.ofFn fun J ↦
          thickSymIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Y' J)
            (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))).prod :=
    chamberFunctional_thick_eq_integral_trace_sym τ e' (K := 2 * N) hk e he hγ hγγ hγ0 hev hw0 hρ
      M bgs (fun J _ ↦ Y' J) (fun J _ ↦ hY J) fun _ ↦ hYs
  have hodd : ((Fin.last (2 * N + 1) : Fin (2 * N + 2)) : ℕ) % 2 ≠ 0 := by
    rw [Fin.val_last]
    omega
  rw [hZ X hX (hXs _)]
  refine (norm_integral_trace_pow_le_prod_fold (τ := τ) hr (e := thickTimes hk e)
    (thickTimes_castSucc_add τ hk he) (thickTimes_last_add τ hk he)
    (G := fun J ↦ thickSymIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ X J))
    (fun J ↦ measurable_thickSymIntegrand_const τ e' γ w ρ M ev bgs (X J))
    (fun J ↦ lintegral_slabAbsKernel_thickSymIntegrand_const_sq_ne_top τ e' hr γ w ρ M ev bgs
      (X J))).trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [hZ _ (fun J ↦ by split_ifs; exacts [thickReflect_mem_even (hX i), hX i])
    (by rw [ite_eq_right hodd]; exact hXs i)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  refine congrArg trace (congrArg List.prod (List.ofFn_inj.2 (funext fun J ↦ ?_)))
  simp only [foldIntegrand]
  split_ifs
  · rw [reflectIntegrand_thickSymIntegrand]
  · rfl

end AbelianGauge
