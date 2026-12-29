/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateInsertionBound

/-!
# The coordinate bound under signed permutations of the coordinates

QED3.tex (31a47c5):3109–3116, prop:diag-coordinate-insertions: the coordinate bounds "survive …
transport by a signed permutation of the coordinates", and (:3213–3214) "for insertions in another
time direction use an orientation-preserving coordinate permutation". The proof (:3217–3219): "A
signed permutation transports the torus, the free columns and the placements; conjugation of a
character still has modulus one". The transport is the linear `W`-covariance of the regularized law
(QED3.tex 31a47c5:1100–1115): spin matrices `S` with `S γ_v S⁻¹ = γ_{R v}` (products of `γ_n γ₅`,
unitary), and the sites `x ↦ g x`.

* `coverGenIsometry g`, `coverIsometry g S S'`, `obsIsometry g S S'`: the lattice isometry
  `g ∈ W` on the generators of the cover (sites `x ↦ g x`, chambers `σ ↦ R σ`), the generator
  substitution with spin matrices `(S, S')` (`ψ_{(x, β)} ↦ ∑_α S'_{βα} ψ_{(g x, α)}`,
  `ψ̄_{(x, α)} ↦ ∑_β S_{βα} ψ̄_{(g x, β)}`, the cover form of `isometrySubst`), and the transport
  of observables `(g F)(Â) = ℓ(F(g* Â))`. Linear.
* **Conjugation of the coordinate group**: translations and Grassmann reflections commute with the
  transport up to conjugation of the geometric element (`obsTranslate_obsIsometry`,
  `obsReflect_obsIsometry`); for a unitary spin intertwiner the reflection matrix `γ_μ` goes to
  `± γ_ν`, invisible on even observables (`obsReflect_neg_of_mem_even`), so the images of `π F`
  under a word are `π` of the images of `F` under the conjugated word (`coordMoveConj`,
  `coordWordObs_obsIsometry`, `coordWordAff_map_coordMoveConj`).
* **Two tori**: for a lattice isometry `φ` of tori covering `g`, lifts pull back to lifts
  (`IsLiftOn.pullbackConfig_fieldPull`), the presentations intertwine the substitutions
  (`coverTwist_map_coverIsometry`), the reading of `g F` is the substituted reading of `F` at the
  pulled-back configuration (`coverTwist_liftRead_obsIsometry`), and a presentation `b` of `τ`
  gives the presentation `b ∘ g` of `φ* τ` (`pullbackLinkField_linkEquiv_of_presentation`). For
  `C(L)` and `π`: `C(L ∘ π)` (`cubicIsometry`, linear part `π`), its periods
  (`mem_ker_cubicProjHom_comp_iff`), the characters `-1` (`antiperiodic_comp_inr_smul`), the
  placements (`IsPlacement.conj_inr`: embedding, disjointness, coordinate group, free columns).
* **The transport clause** (`CoordinateBound.signedPerm`): an even local integrand of `B` with the
  coordinate bound `C` has, after transport by any signed permutation `π` with any unitary spin
  intertwiner, the coordinate bound `C` in `π B`. Witness of the intertwiner:
  `exists_spinIntertwiner_unitary_pauli`.
* **Other time directions** (`IsWeylInsertion.coordinateBound_obsIsometry`,
  `IsWeylInsertion.coordinateBound_primed_obsIsometry`): the transports `π G_X`, `π G'_X` of the
  Weyl insertions (time = first coordinate) satisfy the bounds `‖X‖`, `2^{|S|/2} ‖X‖` in `π B♯`.
  The carrier defines the insertion only at link planes of the first coordinate
  (`coverLatticeInsKernel`, `Fin.cons t₀`); the source writes eq:diag-kernel-insertion in `(j, y)`
  coordinates with time first (QED3.tex 31a47c5:2953–2984; its slab ingredients `Ins_c`, `𝒥(c)`,
  `ω_c` are mirror-generic, :1635–1636, :1698–1712, and :3120 treats the direction as a choice)
  and reaches insertions of another time direction as `W`-images (:3213–3214 permutation images,
  :3225–3231 diagonal copies); those images are `obsIsometry` / `obsReflect` of first-coordinate
  insertions, for which the bound is proved here. No separately defined direction-`ν` instance
  exists in the carrier to compare with.
* **prop:diag-coordinate-insertions as printed** (`coordinateBound_insertions`): one statement
  with one conjunct per printed sentence (QED3.tex 31a47c5:3110–3115) and the remark on the
  other time directions (:3213–3214).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L1100–1115,
  L3084–3116, L3212–3220.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped Pointwise

namespace AbelianGauge

/-! ### The transport of the cover observables by a lattice isometry -/

section Isometry

variable {n : ℕ} {s : Type*}

/-- **A lattice isometry `g ∈ W` on the generators of the cover**:
`(x, σ, α, i) ↦ (g x, R σ, α, i)`, `R` the linear part of `g` (sites and chamber labels as in
`coverReflGen`). -/
def coverGenIsometry (g : AffineSignedPerm (Fin (n + 1))) : CoverGen n s ≃ CoverGen n s where
  toFun q := toLex (((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2),
    (ofLex q).2)
  invFun q := toLex (((g⁻¹ • (ofLex q).1.1.1, g.right⁻¹ * (ofLex q).1.1.2), (ofLex q).1.2),
    (ofLex q).2)
  left_inv q := by simp
  right_inv q := by simp

@[simp]
theorem ofLex_coverGenIsometry (g : AffineSignedPerm (Fin (n + 1))) (q : CoverGen n s) :
    ofLex (coverGenIsometry g q) =
      (((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2), (ofLex q).2) :=
  rfl

variable [Fintype s]

/-- **The substitution of the generators of the cover by a lattice isometry** `g` with spin
matrices `(S, S')`: `ψ_{(x, β)} ↦ ∑_α S'_{βα} ψ_{(g x, α)}`,
`ψ̄_{(x, α)} ↦ ∑_β S_{βα} ψ̄_{(g x, β)}` (the cover form of `isometrySubst`). -/
def coverIsometry (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s →₀ ℂ) :=
  coverSpin S'ᵀ S ∘ₗ Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g)

/-- **The transport of an observable of the cover by a lattice isometry** `g` with spin matrices
`(S, S')` (the linear `W`-covariance of QED3.tex 31a47c5:1100–1115): `(g F)(Â) = ℓ(F(g* Â))`,
`g* Â` the oriented pullback (`fieldPull`), `ℓ` the substitution `coverIsometry g S S'`; it
reads `Â` on `g B` when `F` reads it on `B`. Linear. -/
def obsIsometry (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) →ₗ[ℂ]
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) where
  toFun F Â := ExteriorAlgebra.map (coverIsometry g S S') (F (fieldPull g 1 Â))
  map_add' _ _ := funext fun _ ↦ map_add (ExteriorAlgebra.map (coverIsometry g S S')) _ _
  map_smul' a _ := funext fun _ ↦ map_smul (ExteriorAlgebra.map (coverIsometry g S S')) a _

theorem obsIsometry_apply (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    obsIsometry g S S' F Â = ExteriorAlgebra.map (coverIsometry g S S') (F (fieldPull g 1 Â)) :=
  rfl

/-- **The transport preserves the even observables.** -/
theorem obsIsometry_mem_even (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ Â, F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    obsIsometry g S S' F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)) :=
  ExteriorAlgebra.map_mem_even _ (hF _)

/-- **A site map of the generators commutes with the spin substitutions.** -/
theorem lmapDomain_comp_coverSpin (e : CoverGen n s ≃ CoverGen n s)
    (f : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) →
      (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (he : ∀ q, ofLex (e q) = ((f (ofLex q).1.1, (ofLex q).1.2), (ofLex q).2))
    (A B : Matrix s s ℂ) :
    Finsupp.lmapDomain ℂ ℂ e ∘ₗ coverSpin A B = coverSpin A B ∘ₗ Finsupp.lmapDomain ℂ ℂ e := by
  have he' : ∀ (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (β : s) (i : Fin 2),
      e (toLex ((x, β), i)) = toLex ((f x, β), i) := fun x β i ↦ by
    rw [← toLex_ofLex (e _), he, ofLex_toLex]
  refine Finsupp.lhom_ext fun q a ↦ ?_
  obtain ⟨⟨⟨x, α⟩, i⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.comp_apply, coverSpin_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, ofLex_toLex, he', map_smul, map_sum]
  rfl

omit [Fintype s] in
/-- A translation by `R⁻¹ v` before `g` is the translation by `v` after it. -/
theorem smul_add_inv_smul {R : Type*} [Ring R] (g : AffineSignedPerm (Fin (n + 1)))
    (x v : Fin (n + 1) → R) : g • (x + g.right⁻¹ • v) = g • x + v := by
  rw [smul_def, smul_def, smul_add, smul_inv_smul, add_assoc]

omit [Fintype s] in
/-- **The isometry of the generators commutes with the translations** up to conjugation:
`T_v ∘ g = g ∘ T_{R⁻¹ v}`. -/
theorem coverGenShift_coverGenIsometry (g : AffineSignedPerm (Fin (n + 1)))
    (v : Fin (n + 1) → ℤ) (q : CoverGen n s) :
    coverGenShift v (coverGenIsometry g q) =
      coverGenIsometry g (coverGenShift (g.right⁻¹ • v) q) := by
  refine ofLex.injective ?_
  simp only [ofLex_coverGenShift, ofLex_coverGenIsometry, smul_add_inv_smul]

/-- **The translations commute with the transport** up to conjugation of the translation by the
linear part: `τ_v (g F) = g (τ_{R⁻¹ v} F)`. -/
theorem obsTranslate_obsIsometry (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ)
    (v : Fin (n + 1) → ℤ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsTranslate v (obsIsometry g S S' F) =
      obsIsometry g S S' (obsTranslate (g.right⁻¹ • v) F) := by
  have hg : AffineSignedPerm.translation v * g =
      g * AffineSignedPerm.translation (g.right⁻¹ • v) :=
    ext_smul (R := ℤ) fun x ↦ by
      rw [mul_smul, mul_smul, translation_smul_int, translation_smul_int, smul_add_inv_smul]
  have hlin : Finsupp.lmapDomain ℂ ℂ (coverGenShift (s := s) v) ∘ₗ coverIsometry g S S' =
      coverIsometry g S S' ∘ₗ Finsupp.lmapDomain ℂ ℂ (coverGenShift (g.right⁻¹ • v)) := by
    rw [coverIsometry, ← LinearMap.comp_assoc,
      lmapDomain_comp_coverSpin (coverGenShift v) (fun x ↦ (x.1 + v, x.2)) (fun _ ↦ rfl),
      LinearMap.comp_assoc, ← Finsupp.lmapDomain_comp, LinearMap.comp_assoc,
      ← Finsupp.lmapDomain_comp]
    exact congrArg (fun f ↦ coverSpin S'ᵀ S ∘ₗ Finsupp.lmapDomain ℂ ℂ f)
      (funext fun q ↦ coverGenShift_coverGenIsometry g v q)
  have key : (coverShift (s := s) v).comp (ExteriorAlgebra.map (coverIsometry g S S')) =
      (ExteriorAlgebra.map (coverIsometry g S S')).comp (coverShift (g.right⁻¹ • v)) := by
    unfold coverShift
    rw [map_comp_map, map_comp_map, hlin]
  funext Â
  rw [obsTranslate_apply, obsIsometry_apply, obsIsometry_apply, obsTranslate_apply,
    ← fieldPull_translation_one, ← fieldPull_translation_one, ← fieldPull_mul, ← fieldPull_mul,
    hg]
  exact AlgHom.congr_fun key _

omit [Fintype s] in
/-- **The isometry of the generators conjugates the reflected generators**:
`(m (g q), β) = g ((g⁻¹ m g) q, β)`. -/
theorem coverReflGen_coverGenIsometry (g m : AffineSignedPerm (Fin (n + 1))) (q : CoverGen n s)
    (β : s) :
    coverReflGen m (coverGenIsometry g q) β =
      coverGenIsometry g (coverReflGen (g⁻¹ * m * g) q β) := by
  refine ofLex.injective ?_
  simp only [coverReflGen, ofLex_toLex, ofLex_coverGenIsometry, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, mul_smul, smul_inv_smul, mul_assoc, mul_inv_cancel_left]

/-- **The isometry of the generators intertwines the reflections of the generators** up to
conjugation: `g ∘ Θ_{g⁻¹ m g, J} = Θ_{m, J} ∘ g`. -/
theorem lmapDomain_comp_coverReflection (g m : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) :
    (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry (s := s) g)).comp
        (coverReflection (g⁻¹ * m * g) J) =
      (coverReflection m J).comp (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g)) := by
  refine Finsupp.lhom_ext fun q a ↦ ?_
  have h1 : Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g) (Finsupp.single q a) =
      Finsupp.single (coverGenIsometry g q) a := by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, coverReflection_single,
    coverReflection_single, map_smul]
  congr 1
  simp only [coverReflImage, map_neg, map_sum, map_smul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, coverReflGen_coverGenIsometry, ofLex_coverGenIsometry]
  rfl

/-- **The isometry of the generators intertwines the reflections of the Grassmann algebra** up
to conjugation: `g (Θ_{g⁻¹ m g, J} x) = Θ_{m, J} (g x)`. -/
theorem map_coverGenIsometry_coverReflect (g m : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g))
        (coverReflect (g⁻¹ * m * g) J x) =
      coverReflect m J (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g)) x) := by
  have hgen := lmapDomain_comp_coverReflection (s := s) g m J
  have h : (ExteriorAlgebra.map
      (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry (s := s) g))).toRingHom.comp
        (mapSemilinear (coverReflection (g⁻¹ * m * g) J)) =
      (mapSemilinear (coverReflection m J)).comp
        (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g))).toRingHom := by
    apply ringHom_ext
    · intro r
      simp
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, mapSemilinear_ι, map_apply_ι]
      exact congrArg (ι ℂ) (LinearMap.congr_fun hgen v)
  rw [coverReflect_apply, coverReflect_apply, map_reverse]
  exact congrArg CliffordAlgebra.reverse (RingHom.congr_fun h x)

/-- **The reflections commute with the transport** up to conjugation (QED3.tex 31a47c5:1100–1115
with eq:reg-grassmann-reflection): for spin matrices with `S J' = J (S'ᵀ)⋆` and
`S'ᵀ J'ᵀ = Jᵀ S⋆`, `Θ_{m, J} (g F) = g (Θ_{g⁻¹ m g, J'} F)`. -/
theorem obsReflect_obsIsometry (g m : AffineSignedPerm (Fin (n + 1))) {S S' J J' : Matrix s s ℂ}
    (hBJ : S * J' = J * S'ᵀ.map star) (hAJ : S'ᵀ * J'ᵀ = Jᵀ * S.map star)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsReflect m J (obsIsometry g S S' F) = obsIsometry g S S' (obsReflect (g⁻¹ * m * g) J' F) := by
  have hgm : g * (g⁻¹ * m * g) = m * g := by rw [mul_assoc, mul_inv_cancel_left]
  have hsplit : ∀ y, ExteriorAlgebra.map (coverIsometry g S S') y =
      ExteriorAlgebra.map (coverSpin S'ᵀ S)
        (ExteriorAlgebra.map (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry g)) y) := fun y ↦ by
    rw [coverIsometry, ← map_comp_map]
    rfl
  funext _
  rw [obsReflect_apply, obsIsometry_apply, obsIsometry_apply, obsReflect_apply, ← fieldPull_mul,
    ← fieldPull_mul, hgm, hsplit, hsplit, map_coverGenIsometry_coverReflect,
    map_coverSpin_coverReflect S'ᵀ S m hBJ hAJ]

/-- **The sign of the reflection matrix is a sign on the generators**: `Θ_{m, -J} = -Θ_{m, J}`. -/
theorem coverReflection_neg (m : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ) :
    coverReflection (s := s) m (-J) = -coverReflection m J := by
  refine Finsupp.lhom_ext fun q a ↦ ?_
  have hJ : ∀ β, (if (ofLex q).2 = 0 then (-J) β (ofLex q).1.2 else (-J) (ofLex q).1.2 β) =
      -(if (ofLex q).2 = 0 then J β (ofLex q).1.2 else J (ofLex q).1.2 β) := fun β ↦ by
    split_ifs <;> rfl
  rw [LinearMap.neg_apply, coverReflection_single, coverReflection_single, coverReflImage,
    coverReflImage]
  simp only [hJ, neg_smul, Finset.sum_neg_distrib, neg_neg, smul_neg]

/-- **The two reflections `Θ_{m, ±J}` agree on even elements.** -/
theorem coverReflect_neg_of_mem_even (m : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) :
    coverReflect m (-J) x = coverReflect m J x := by
  rw [coverReflect_apply, coverReflect_apply, coverReflection_neg,
    mapSemilinear_neg_of_mem_even _ hx]

/-- **The two reflections `Θ_{m, ±J}` agree on even observables.** -/
theorem obsReflect_neg_of_mem_even (m : AffineSignedPerm (Fin (n + 1))) (J : Matrix s s ℂ)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ Â, F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) :
    obsReflect m (-J) F = obsReflect m J F :=
  funext fun _ ↦ coverReflect_neg_of_mem_even m J (hF _)

/-- **The reflections commute with the transport by a unitary spin matrix**: for `S Sᴴ = 1`,
`Θ_{m, J} (g F) = g (Θ_{g⁻¹ m g, Sᴴ J S} F)`. -/
theorem obsReflect_obsIsometry_unitary [DecidableEq s] (g m : AffineSignedPerm (Fin (n + 1)))
    {S : Matrix s s ℂ} (hSS : S * Sᴴ = 1) (J : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsReflect m J (obsIsometry g S Sᴴ F) =
      obsIsometry g S Sᴴ (obsReflect (g⁻¹ * m * g) (Sᴴ * J * S) F) := by
  have h1 : Sᴴᵀ.map star = S := by
    ext i j
    simp
  have h2 : Sᴴᵀ * Sᵀ = 1 := by rw [← transpose_mul, hSS, transpose_one]
  refine obsReflect_obsIsometry g m ?_ ?_ F
  · rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  · rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
      conjTranspose_transpose]

end Isometry

/-! ### The transported local observables -/

section LocalObs

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **The substitution commutes with the diagonal maps of matching weights**: if
`w (g x, R σ, β, i) = w' (x, σ, α, i)` for every spin index `β`, then `w ∘ ℓ_g = ℓ_g ∘ w'`. -/
theorem map_coverScale_map_coverIsometry (g : AffineSignedPerm (Fin (n + 1)))
    (S S' : Matrix s s ℂ) {w w' : CoverGen n s → ℂ}
    (hw : ∀ q β, w (coverGenIsometry g (toLex (((ofLex q).1.1, β), (ofLex q).2))) = w' q)
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (coverScale w) (ExteriorAlgebra.map (coverIsometry g S S') x) =
      ExteriorAlgebra.map (coverIsometry g S S') (ExteriorAlgebra.map (coverScale w') x) := by
  have hlin : coverScale w ∘ₗ coverIsometry g S S' = coverIsometry g S S' ∘ₗ coverScale w' := by
    refine Finsupp.lhom_ext fun q a ↦ ?_
    obtain ⟨⟨⟨x, α⟩, i⟩, rfl⟩ := toLex.surjective q
    have hw' : ∀ β, w (toLex (((g • x.1, g.right * x.2), β), i)) = w' (toLex ((x, α), i)) :=
      fun β ↦ hw (toLex ((x, α), i)) β
    simp only [LinearMap.comp_apply, coverIsometry, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, coverSpin_single, coverScale_single, ofLex_coverGenIsometry,
      ofLex_toLex, LinearMap.map_smul, map_sum]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hw' β, one_mul, ← Finsupp.smul_single_one _ (w' _), smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have key : (ExteriorAlgebra.map (coverScale w)).comp
      (ExteriorAlgebra.map (coverIsometry g S S')) =
      (ExteriorAlgebra.map (coverIsometry g S S')).comp (ExteriorAlgebra.map (coverScale w')) := by
    rw [map_comp_map, map_comp_map, hlin]
  exact AlgHom.congr_fun key x

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype s] in
/-- **The coefficients of a substituted element of finitely many generators**:
`a_Φ(ℓ x) = ∑_{Ψ ⊆ S} a_Ψ(x) · a_Φ(ℓ Ψ)`. -/
theorem coverCoeff_map_eq_sum (f : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s →₀ ℂ))
    {Sf : Finset (CoverGen n s)} {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : ∀ Ψ, ¬ Ψ ⊆ Sf → coverCoeff Ψ x = 0) (Φ : Finset (CoverGen n s)) :
    coverCoeff Φ (ExteriorAlgebra.map f x) = ∑ Ψ ∈ Sf.powerset, coverCoeff Ψ x *
      coverCoeff Φ (ExteriorAlgebra.map f
        ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) := by
  conv_lhs => rw [eq_sum_coverCoeff_smul hx]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun Ψ _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]

omit [Fintype s] in
/-- **A substitution of an element of finitely many generators has bounded coefficients**:
`|a_Φ(ℓ x)| ≤ K sup_Ψ |a_Ψ(x)|`, with `K` depending only on the generators `S`. -/
theorem exists_norm_coverCoeff_map_le (f : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s →₀ ℂ))
    (Sf : Finset (CoverGen n s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) (M : ℝ),
      (∀ Ψ, ¬ Ψ ⊆ Sf → coverCoeff Ψ x = 0) → (∀ Ψ, ‖coverCoeff Ψ x‖ ≤ M) →
        ∀ Φ, ‖coverCoeff Φ (ExteriorAlgebra.map f x)‖ ≤ K * M := by
  set b : Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ) := Finsupp.basisSingleOne with hb
  refine ⟨∑ Ψ ∈ Sf.powerset, ∑ Φ' ∈ (b.ExteriorAlgebra.repr
      (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ))).support,
      ‖b.ExteriorAlgebra.repr (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ)) Φ'‖,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun x M hx hM Φ ↦ ?_⟩
  rw [coverCoeff_map_eq_sum f hx Φ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Ψ _ ↦ ?_)
  have ht : ‖coverCoeff Φ (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ))‖ ≤
      ∑ Φ' ∈ (b.ExteriorAlgebra.repr (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ))).support,
        ‖b.ExteriorAlgebra.repr (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ)) Φ'‖ :=
    Finsupp.norm_apply_le_sum_norm
      (b.ExteriorAlgebra.repr (ExteriorAlgebra.map f (b.ExteriorAlgebra Ψ))) Φ
  rw [norm_mul, mul_comm _ M]
  exact mul_le_mul (hM Ψ) ht (norm_nonneg _) ((norm_nonneg _).trans (hM ∅))

/-- **The substitution moves the support**: if the coefficients of `x` vanish on the monomials
with a site off `𝒳(B)`, and `g` carries `𝒳(B)` into `𝒳(B')`, those of `ℓ_g x` vanish on the
monomials with a site off `𝒳(B')`. -/
theorem coverCoeff_map_coverIsometry_eq_zero (g : AffineSignedPerm (Fin (n + 1)))
    (S S' : Matrix s s ℂ) {B B' : Set (Fin (n + 1) → ℝ)}
    (hB : ∀ x ∈ boxSites (s := s) B, ((g • x.1.1, g.right * x.1.2), x.2) ∈ boxSites (s := s) B')
    {x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hx : ∀ Ψ, (∃ q ∈ Ψ, (ofLex q).1 ∉ boxSites B) → coverCoeff Ψ x = 0)
    {Φ : Finset (CoverGen n s)} (hΦ : ∃ q ∈ Φ, (ofLex q).1 ∉ boxSites B') :
    coverCoeff Φ (ExteriorAlgebra.map (coverIsometry g S S') x) = 0 := by
  classical
  obtain ⟨q₀, hq₀, hq₀'⟩ := hΦ
  have hfix : ExteriorAlgebra.map (coverScale fun q ↦ if ((g • (ofLex q).1.1.1,
      g.right * (ofLex q).1.1.2), (ofLex q).1.2) ∈ boxSites (s := s) B' then 1 else 0) x = x := by
    refine ext_coverCoeff fun Ψ ↦ ?_
    rw [coverCoeff_map_coverScale_ite]
    split_ifs with hΨ
    · rfl
    · simp only [not_forall] at hΨ
      obtain ⟨q, hq, hq'⟩ := hΨ
      exact (hx Ψ ⟨q, hq, fun hm ↦ hq' (hB _ hm)⟩).symm
  have hw : ∀ (q : CoverGen n s) (β : s),
      (if (ofLex (coverGenIsometry g (toLex (((ofLex q).1.1, β), (ofLex q).2)))).1 ∈
        boxSites (s := s) B' then (1 : ℂ) else 0) =
      if ((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2) ∈
        boxSites (s := s) B' then (1 : ℂ) else 0 := fun q β ↦ if_congr Iff.rfl rfl rfl
  rw [← hfix, ← map_coverScale_map_coverIsometry g S S'
    (w := fun q ↦ if (ofLex q).1 ∈ boxSites (s := s) B' then (1 : ℂ) else 0)
    (w' := fun q ↦ if ((g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2), (ofLex q).1.2) ∈
      boxSites (s := s) B' then (1 : ℂ) else 0) hw, coverCoeff_map_coverScale_ite,
    ite_eq_right fun h ↦ hq₀' (h q₀ hq₀)]

/-- **The substitution carries the gauge relation of the pulled-back gauge to that of the
gauge**: if `a_Ψ(x) e^{iq⟨g* λ, 𝔮(Ψ)⟩} = a_Ψ(x')` for all `Ψ`, then
`a_Φ(ℓ_g x) e^{iq⟨λ, 𝔮(Φ)⟩} = a_Φ(ℓ_g x')` for all `Φ`. -/
theorem coverCoeff_map_coverIsometry_mul_toCircle (g : AffineSignedPerm (Fin (n + 1)))
    (S S' : Matrix s s ℂ) {r : ℝ} (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    {x x' : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (h : ∀ Ψ, coverCoeff Ψ x *
      (AddCircle.toCircle (chargePairing (fieldPull g 0 l) Ψ : AddCircle r) : ℂ) =
        coverCoeff Ψ x') (Φ : Finset (CoverGen n s)) :
    coverCoeff Φ (ExteriorAlgebra.map (coverIsometry g S S') x) *
      (AddCircle.toCircle (chargePairing l Φ : AddCircle r) : ℂ) =
        coverCoeff Φ (ExteriorAlgebra.map (coverIsometry g S S') x') := by
  have hfix : ExteriorAlgebra.map (coverScale (chargeWeight r (fieldPull g 0 l))) x = x' := by
    refine ext_coverCoeff fun Ψ ↦ ?_
    rw [coverCoeff_map_coverScale, prod_chargeWeight, mul_comm]
    exact h Ψ
  have hw : ∀ (q : CoverGen n s) (β : s),
      chargeWeight r l (coverGenIsometry g (toLex (((ofLex q).1.1, β), (ofLex q).2))) =
        chargeWeight r (fieldPull g 0 l) q := fun q β ↦ by
    simp only [chargeWeight, ofLex_coverGenIsometry, ofLex_toLex, fieldPull_vertexEquiv]
  rw [← hfix, ← map_coverScale_map_coverIsometry g S S' hw, coverCoeff_map_coverScale,
    prod_chargeWeight, mul_comm]

/-- **The local observables are covariant under the transport** (the linear `W`-covariance of
QED3.tex 31a47c5:1100–1115 on `𝒢(B)`, [QED3, §subsec:slab-local]): `g 𝒢(B) ⊆ 𝒢(g B)` for every
affine signed permutation `g` and spin matrices `(S, S')`; locality, support, measurability,
gauge invariance ([QED3, eq:slab-box-gauge]) and growth ([QED3, eq:slab-box-growth], with the
same `ε`). -/
theorem obsIsometry_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    obsIsometry g S S' G ∈ boxObs s r (g • y) ρ := by
  obtain ⟨Sf, -, h0⟩ := exists_finset_coverCoeff_eq_zero hG
  obtain ⟨K, hK, hKb⟩ := exists_norm_coverCoeff_map_le (coverIsometry g S S') Sf
  obtain ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩ := hG
  have hsum (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
      ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1
        (fieldPull g 1 Â) σ ^ 2 = ∑ᶠ σ ∈ cellsIn (cube (g • y) ρ) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
    rw [coboundary_fieldPull, ← image_cellEquiv_cellsIn_cube g y ρ (1 + 1),
      finsum_mem_image (AffineSignedPerm.cellEquiv g (1 + 1)).injective.injOn]
    refine finsum_mem_congr rfl fun σ _ ↦ ?_
    rw [fieldPull_apply, mul_pow, sq (orientation (R := ℝ) _ _ _), orientation_mul_orientation,
      one_mul]
  refine ⟨fun Â Â' h ↦ ?_, fun Â Φ h ↦ ?_, fun Φ ↦ ?_, fun l Â Φ ↦ ?_, K * C, ε,
    mul_nonneg hK hC, hε, fun Â Φ ↦ ?_⟩
  · rw [obsIsometry_apply, obsIsometry_apply]
    refine congrArg (ExteriorAlgebra.map (coverIsometry g S S')) (hl _ _ fun b hb ↦ ?_)
    rw [fieldPull_apply, fieldPull_apply, h _ (by
      rw [← image_cellEquiv_cellsIn_cube]
      exact ⟨b, hb, rfl⟩)]
  · exact coverCoeff_map_coverIsometry_eq_zero g S S' (fun x hx ↦ smul_mem_boxSites g hx)
      (hs _) h
  · have h (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
        coverCoeff Φ (obsIsometry g S S' G Â) = ∑ Ψ ∈ Sf.powerset,
          coverCoeff Ψ (G (fieldPull g 1 Â)) * coverCoeff Φ (ExteriorAlgebra.map
            (coverIsometry g S S')
            ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) :=
      coverCoeff_map_eq_sum _ (h0 _) Φ
    simp only [h]
    exact Finset.measurable_sum _ fun Ψ _ ↦ ((hm Ψ).comp (measurable_fieldPull g)).mul_const _
  · have hpull : fieldPull g 1 (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) =
        fieldPull g 1 Â - coboundary (fun i ↦ Pi.single i 1) 0 (fieldPull g 0 l) := by
      rw [coboundary_fieldPull]
      exact map_sub (pullback _ _ _ _ 1) _ _
    rw [obsIsometry_apply, obsIsometry_apply]
    refine coverCoeff_map_coverIsometry_mul_toCircle g S S' l (fun Ψ ↦ ?_) Φ
    rw [hpull]
    exact hg _ _ Ψ
  · rw [obsIsometry_apply, ← hsum Â, mul_assoc]
    exact hKb _ _ (h0 _) (hb _) Φ

/-- **The even local observables are covariant under the transport**: `g 𝒢^{ev}(B) ⊆ 𝒢^{ev}(g B)`
(the transported integrand of the transport clause is again an even local integrand). -/
theorem obsIsometry_mem_boxObsEven {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ)
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    obsIsometry g S S' G ∈ boxObsEven s r (g • y) ρ :=
  ⟨obsIsometry_mem_boxObs hG.1 g S S', Submodule.mem_pi.2 fun Â _ ↦
    obsIsometry_mem_even g S S' (fun _ ↦ (Submodule.mem_pi.1 hG.2) _ (Set.mem_univ _)) Â⟩

end LocalObs

/-! ### Conjugation of the words of the coordinate group by a signed permutation -/

section Conj

variable {n : ℕ}

/-- **The conjugate of a generator of the coordinate group** by a signed permutation `π`: the
generator of `π⁻¹ m π` (`coordMoveAff_coordMoveConj`), the translation by `π⁻¹ v` for the
translation by `v`, and the mirror `x_ν ↦ ε c - x_ν` for the mirror `x_μ ↦ c - x_μ`, `ν = π⁻¹ μ`,
`ε` the sign of `π` at `μ`. -/
def coordMoveConj (π : SignedPerm (Fin (n + 1))) :
    (Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ) → (Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)
  | .inl v => .inl (π⁻¹ • v)
  | .inr m => .inr (π.right⁻¹ m.1, ((π.left m.1 : ℤˣ) : ℤ) * m.2)

/-- **The geometric element of a conjugated generator** is the conjugate: `π⁻¹ m π`. -/
theorem coordMoveAff_coordMoveConj (π : SignedPerm (Fin (n + 1)))
    (m : (Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)) :
    coordMoveAff (coordMoveConj π m) =
      (SemidirectProduct.inr π)⁻¹ * coordMoveAff m * SemidirectProduct.inr π := by
  refine ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, mul_smul, ← map_inv, inr_smul, inr_smul]
  rcases m with v | ⟨μ, c⟩
  · simp only [coordMoveConj, coordMoveAff, translation_smul_int, smul_add, inv_smul_smul]
  · funext i
    simp only [coordMoveConj, coordMoveAff]
    rw [mirrorReflection_single_smul_apply, SignedPerm.smul_apply,
      mirrorReflection_single_smul_apply, SignedPerm.smul_apply, SemidirectProduct.inv_right,
      inv_inv, SignedPerm.inv_left_apply,
      show π.right⁻¹ (π.right i) = i from Equiv.Perm.inv_eq_iff_eq.2 rfl]
    by_cases hi : π.right i = μ
    · rw [ite_eq_left (Equiv.Perm.eq_inv_iff_eq.2 hi), ite_eq_left hi, hi]
      rcases Int.units_eq_one_or (π.left μ) with h | h
      · simp [h]
      · simp [h]
        ring
    · rw [ite_eq_right (mt Equiv.Perm.eq_inv_iff_eq.1 hi), ite_eq_right hi]
      rcases Int.units_eq_one_or (π.left (π.right i)) with h | h <;> simp [h]

/-- **The geometric element of a conjugated word** is the conjugate. -/
theorem coordWordAff_map_coordMoveConj (π : SignedPerm (Fin (n + 1)))
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ))) :
    coordWordAff (W.map (coordMoveConj π)) =
      (SemidirectProduct.inr π)⁻¹ * coordWordAff W * SemidirectProduct.inr π := by
  induction W with
  | nil => simp
  | cons m W ih =>
    rw [List.map_cons, coordWordAff_cons, coordWordAff_cons, ih, coordMoveAff_coordMoveConj]
    group

/-- **The spin matrix of a coordinate vector**: `γ_{a e_ν} = a γ_ν`. -/
theorem spinMatrix_single {s : Type*} (γ : Fin (n + 1) → Matrix s s ℂ) (ν : Fin (n + 1))
    (a : ℝ) : spinMatrix γ (Pi.single ν a) = (a : ℂ) • γ ν := by
  rw [spinMatrix, Finset.sum_eq_single ν (fun μ _ hμ ↦ by simp [hμ])
    (by simp), Pi.single_eq_same]

/-- **A unitary spin intertwiner conjugates `γ_μ` back to `± γ_{π⁻¹ μ}`**: from
`S γ_v Sᴴ = γ_{π v}`, `Sᴴ γ_μ S = ε γ_ν`, `ν = π⁻¹ μ`, `ε` the sign of `π` at `μ`. -/
theorem conjTranspose_mul_mul_of_spinIntertwiner {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {π : SignedPerm (Fin (n + 1))} {S : Matrix s s ℂ}
    (hSS : S * Sᴴ = 1) (hS : ∀ v, S * spinMatrix γ v * Sᴴ = spinMatrix γ (π • v))
    (μ : Fin (n + 1)) :
    Sᴴ * γ μ * S = (((π.left μ : ℤˣ) : ℤ) : ℂ) • γ (π.right⁻¹ μ) := by
  have h1 : Sᴴ * S = 1 := mul_eq_one_comm.1 hSS
  have key := hS (π⁻¹ • Pi.single μ 1)
  rw [smul_inv_smul, spinMatrix_single, Complex.ofReal_one, one_smul] at key
  rw [← key, show Sᴴ * (S * spinMatrix γ (π⁻¹ • Pi.single μ 1) * Sᴴ) * S =
      (Sᴴ * S) * spinMatrix γ (π⁻¹ • Pi.single μ 1) * (Sᴴ * S) by simp only [Matrix.mul_assoc],
    h1, Matrix.one_mul, Matrix.mul_one, SignedPerm.smul_single, spinMatrix_single,
    SemidirectProduct.inv_right, SignedPerm.inv_left_apply,
    show π.right (π.right⁻¹ μ) = μ from Equiv.Perm.eq_inv_iff_eq.1 rfl]
  simp [Units.smul_def]

variable {s : Type*} [Fintype s]

/-- **The images under the words of the coordinate group of an even observable are even.** -/
theorem coordWordObs_mem_even (γ : Fin (n + 1) → Matrix s s ℂ)
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)))
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ Â, F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coordWordObs γ W F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)) := by
  induction W generalizing Â with
  | nil => exact hF Â
  | cons m W ih =>
    rw [coordWordObs_cons]
    rcases m with v | m
    · exact ExteriorAlgebra.map_mem_even _ (ih _)
    · exact coverReflect_mem_even _ _ (ih _)

/-- **The words of the coordinate group commute with the transport by a signed permutation** up
to conjugation (QED3.tex 31a47c5:3217–3219, "a signed permutation transports … the placements"):
for a unitary spin intertwiner `S` of `π` (`S Sᴴ = 1`, `S γ_v Sᴴ = γ_{π v}`) and an even
observable `F`, the image of `π F` under a word `W` is `π` of the image of `F` under the
conjugated word `π⁻¹ W π` (`coordWordAff_map_coordMoveConj`). -/
theorem coordWordObs_obsIsometry [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
    {π : SignedPerm (Fin (n + 1))} {S : Matrix s s ℂ} (hSS : S * Sᴴ = 1)
    (hS : ∀ v, S * spinMatrix γ v * Sᴴ = spinMatrix γ (π • v))
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)))
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ Â, F Â ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ))) :
    coordWordObs γ W (obsIsometry (SemidirectProduct.inr π) S Sᴴ F) =
      obsIsometry (SemidirectProduct.inr π) S Sᴴ (coordWordObs γ (W.map (coordMoveConj π)) F) := by
  induction W with
  | nil => rfl
  | cons m W ih =>
    rw [coordWordObs_cons, ih, List.map_cons, coordWordObs_cons]
    rcases m with v | ⟨μ, c⟩
    · exact obsTranslate_obsIsometry _ S Sᴴ v _
    · change obsReflect (coordMoveAff (.inr (μ, c))) (γ μ) _ =
        obsIsometry _ S Sᴴ (obsReflect (coordMoveAff (coordMoveConj π (.inr (μ, c))))
          (γ (π.right⁻¹ μ)) _)
      rw [obsReflect_obsIsometry_unitary _ _ hSS, coordMoveAff_coordMoveConj,
        conjTranspose_mul_mul_of_spinIntertwiner hSS hS]
      rcases Int.units_eq_one_or (π.left μ) with h | h
      · rw [h, Units.val_one, Int.cast_one, one_smul]
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          obsReflect_neg_of_mem_even _ _ (coordWordObs_mem_even γ _ hF)]

end Conj

/-! ### The transport between two tori -/

section Torus

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
  {g : AffineSignedPerm (Fin (n + 1))}

/-- **An isometry of tori covering `g` moves the cells read on the cover as `g` does**: if
`φ ∘ p = p' ∘ g` along the directions and signs of `g`, then `φ (p c) = p' (g c)`. -/
theorem cellMap_mk_eq_cellEquiv (hφ : ∀ v, φ.toFun (p v) = p' (g • v))
    (hdirs : φ.dirs = dirs g) (hsign : φ.sign = signs g) {k : ℕ}
    (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :
    φ.cellMap ⟨p c.site, c.dirs⟩ =
      ⟨p' (AffineSignedPerm.cellEquiv g k c).site, (AffineSignedPerm.cellEquiv g k c).dirs⟩ := by
  rw [AffineSignedPerm.cellEquiv_apply]
  refine CubicalCell.ext ?_ ?_
  · rw [LatticeIsometry.cellMap_site, hφ, map_sub, cornerShift, map_sum, hdirs, hsign]
  · rw [← hdirs]
    rfl

/-- **The pullback of a lift is a lift of the pulled-back configuration**: if `Â` lifts `c`
through `p'`, then `g* Â` lifts `φ* c` through `p` (`φ ∘ p = p' ∘ g`). -/
theorem IsLiftOn.pullbackConfig_fieldPull (hφ : ∀ v, φ.toFun (p v) = p' (g • v))
    (hdirs : φ.dirs = dirs g) (hsign : φ.sign = signs g) {r : ℝ}
    {c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p' c Set.univ Set.univ Â) :
    IsLiftOn p (pullbackConfig φ r 1 c) Set.univ Set.univ (fieldPull g 1 Â) := by
  refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
  · rw [phase_pullbackConfig, cellMap_mk_eq_cellEquiv φ hφ hdirs hsign,
      ← hÂ.1 _ (Set.mem_univ _), fieldPull_apply, ← hdirs, ← hsign, ← φ.intCast_orientation,
      ← zsmul_eq_mul]
    exact AddCircle.coe_zsmul (p := r)
  · rw [coboundary_fieldPull, fieldPull_apply, hÂ.2 _ (Set.mem_univ _),
      fieldStrength_pullbackConfig, φ.pullback_eq, cellMap_mk_eq_cellEquiv φ hφ hdirs hsign, hdirs,
      hsign]

/-- **The presentation of the pulled-back background**: if `b` presents `τ` through `p'`
(`τ(p' v → p' v + e_ν) = b(v)⁻¹ b(v + e_ν)`), then `b ∘ g` presents `φ* τ` through `p`
(`φ ∘ p = p' ∘ g` along the directions and signs of `g`). -/
theorem pullbackLinkField_linkEquiv_of_presentation (hφ : ∀ v, φ.toFun (p v) = p' (g • v))
    (hdirs : φ.dirs = dirs g) (hsign : φ.sign = signs g)
    {τ : CubicalCell Y (Fin (n + 1)) 1 → Circle} {b : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v ν, τ (linkEquiv (p' v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1))
    (v : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) :
    pullbackLinkField φ τ (linkEquiv (p v, ν)) = (b (g • v))⁻¹ * b (g • (v + Pi.single ν 1)) := by
  rw [pullbackLinkField_linkEquiv, hφ, smul_add_single, hdirs, hsign]
  change τ (linkEquiv (p' (g • v) - (if signs g ν = -1 then p' (Pi.single (dirs g ν) 1) else 0),
      dirs g ν)) ^ ((signs g ν : ℤˣ) : ℤ) =
    (b (g • v))⁻¹ * b (g • v + ((signs g ν : ℤˣ) : ℤ) • Pi.single (dirs g ν) 1)
  rcases Int.units_eq_one_or (signs g ν) with h | h
  · rw [h, ite_eq_right (by decide), sub_zero, hτ]
    simp
  · rw [h, ite_eq_left rfl, ← map_sub, hτ, sub_add_cancel]
    simp only [Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one, _root_.mul_inv_rev,
      inv_inv, neg_smul, one_smul, ← sub_eq_add_neg]

variable [Fintype X] [Fintype Y] [DecidableEq X] {s : Type*} [Fintype s]

/-- **The presentations of the two tori intertwine the substitutions**: for `φ ∘ p = p' ∘ g` with
the linear part of `g`, `ι_{p', b} ∘ ℓ_g = ℓ_φ ∘ ι_{p, b ∘ g}` (`coverIsometry`, `isometrySubst`,
`coverTwist`). -/
theorem coverTwist_map_coverIsometry (hφ : ∀ v, φ.toFun (p v) = p' (g • v))
    (hR : φ.signedPerm = g.right) (S S' : Matrix s s ℂ) (b : (Fin (n + 1) → ℤ) → Circle)
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverTwist p' b (ExteriorAlgebra.map (coverIsometry g S S') x) =
      ExteriorAlgebra.map (isometrySubst φ S S') (coverTwist p (fun v ↦ b (g • v)) x) := by
  classical
  have hps : ∀ (k : ((Y × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (c : ℂ),
      (Pi.single k c : ((Y × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) =
        c • Pi.single k 1 := fun k c ↦ by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have hps' : ∀ (k : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (c : ℂ),
      (Pi.single k c : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) =
        c • Pi.single k 1 := fun k c ↦ by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have hce : ∀ (x : Fin (n + 1) → ℤ) (σ : SignedPerm (Fin (n + 1))),
      chamberEquiv φ.toEquiv φ.signedPerm (p x, σ) = (p' (g • x), g.right * σ) := fun x σ ↦ by
    rw [chamberEquiv_apply, chamberMap, hR]
    exact congrArg (·, g.right * σ) (hφ x)
  have hlin : ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap ∘ₗ
      Finsupp.lmapDomain ℂ ℂ (coverGenImage p') ∘ₗ coverScale (coverTwistWeight b)) ∘ₗ
        coverIsometry g S S' = isometrySubst φ S S' ∘ₗ
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap ∘ₗ
        Finsupp.lmapDomain ℂ ℂ (coverGenImage p) ∘ₗ
          coverScale (coverTwistWeight fun v ↦ b (g • v))) := by
    refine Finsupp.lhom_ext fun q a ↦ ?_
    obtain ⟨⟨⟨⟨x, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective q
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    simp only [LinearMap.comp_apply, coverIsometry, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, coverSpin_single, ofLex_coverGenIsometry, ofLex_toLex,
      LinearMap.map_smul, map_sum, coverScale_single, LinearEquiv.coe_coe,
      Finsupp.linearEquivFunOnFinite_single, coverGenImage, coverTwistWeight]
    rcases hi with rfl | rfl
    · simp only [ite_true]
      rw [hps', LinearMap.map_smul, show (Pi.single (toLex (((p x, σ), α), (0 : Fin 2))) 1 :
          ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) = fieldPsi ((p x, σ), α) from rfl,
        isometrySubst_fieldPsi, hce]
      simp only [hps _ (1 * _), fieldPsi, Finset.smul_sum, smul_smul, transpose_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      ring
    · simp only [one_ne_zero, ite_false]
      rw [hps', LinearMap.map_smul, show (Pi.single (toLex (((p x, σ), α), (1 : Fin 2))) 1 :
          ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) = fieldPsiBar ((p x, σ), α) from rfl,
        isometrySubst_fieldPsiBar, hce]
      simp only [hps _ (1 * _), fieldPsiBar, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      congr 1
      ring
  have key : (coverTwist p' b).comp (ExteriorAlgebra.map (coverIsometry g S S')) =
      (ExteriorAlgebra.map (isometrySubst φ S S')).comp (coverTwist p fun v ↦ b (g • v)) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_apply_ι,
      coverTwist_ι]
    exact congrArg (ι ℂ) (LinearMap.congr_fun hlin v)
  exact AlgHom.congr_fun key x

/-- **The reading of a transported local observable on a torus** is the substitution of the
reading of the observable on the pulled-back torus at the pulled-back configuration: for `F` a
local observable, `ι_{p', b}(g F)(c) = ℓ_φ(ι_{p, b ∘ g} F (φ* c))` (`φ ∘ p = p' ∘ g`). -/
theorem coverTwist_liftRead_obsIsometry
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : r ≠ 0)
    (hφ : ∀ v, φ.toFun (p v) = p' (g • v)) (hdirs : φ.dirs = dirs g) (hsign : φ.sign = signs g)
    (hR : φ.signedPerm = g.right) {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ boxObs s r y ρ) (S S' : Matrix s s ℂ)
    (b : (Fin (n + 1) → ℤ) → Circle) (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    coverTwist p' b (liftRead p' (obsIsometry g S S' F) c) =
      ExteriorAlgebra.map (isometrySubst φ S S')
        (coverTwist p (fun v ↦ b (g • v)) (liftRead p F (pullbackConfig φ r 1 c))) := by
  have hε : IsLiftOn p' c Set.univ Set.univ (Classical.epsilon (IsLiftOn p' c Set.univ Set.univ)) :=
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add p' x (Pi.single i 1)) c)
  have h1 : liftRead p' (obsIsometry g S S' F) c = ExteriorAlgebra.map (coverIsometry g S S')
      (F (fieldPull g 1 (Classical.epsilon (IsLiftOn p' c Set.univ Set.univ)))) := rfl
  rw [h1, liftRead_eq hr (fun Â l ↦ add_mul_coboundary_of_mem_boxObs hF Â l)
    (hε.pullbackConfig_fieldPull φ hφ hdirs hsign), coverTwist_map_coverIsometry φ hφ hR]

end Torus

/-! ### The rectangular tori under a signed permutation of the coordinates -/

section Cubic

variable {n : ℕ} (L : Fin (n + 1) → ℕ) (π : SignedPerm (Fin (n + 1)))

/-- **The linear part of the coordinate isometry** `C(L ∘ π) → C(L)` is `π`. -/
theorem signedPerm_cubicIsometry_inr :
    (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π) fun _ ↦ rfl).signedPerm =
      π := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) rfl
  change π.left (π.right (π.right.symm j)) = π.left j
  rw [Equiv.apply_symm_apply]

/-- **The periods of `C(L ∘ π)`** are the preimages under `π` of the periods of `C(L)`. -/
theorem mem_ker_cubicProjHom_comp_iff [∀ i, NeZero (L i)] (γ : Fin (n + 1) → ℤ) :
    γ ∈ (cubicProjHom fun i ↦ L (π.right i)).ker ↔ π • γ ∈ (cubicProjHom L).ker := by
  have hφ := cubicIsometry_cubicProjHom (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
    (fun _ ↦ rfl)
  have h0 := hφ 0
  rw [map_zero, inr_smul, smul_zero, map_zero] at h0
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← inr_smul (R := ℤ), ← hφ, ← h0]
  exact ⟨fun h ↦ by rw [h], fun h ↦ (cubicIsometry _ L (SemidirectProduct.inr π) fun _ ↦ rfl
    ).toEquiv.injective h⟩

/-- **The antiperiodic presentations of `C(L)` pull back to antiperiodic presentations of
`C(L ∘ π)`**: `b(v + L_μ e_μ) = -b(v)` gives `b(π (v + L_{π μ} e_μ)) = -b(π v)`. -/
theorem antiperiodic_comp_inr_smul {b : (Fin (n + 1) → ℤ) → Circle}
    (hb : ∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v) (v : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) :
    b ((SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) •
        (v + (L (π.right μ) : ℤ) • Pi.single μ 1)) =
      -b ((SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) • v) := by
  rw [inr_smul, inr_smul, smul_add, smul_comm, SignedPerm.smul_single]
  rcases Int.units_eq_one_or (π.left (π.right μ)) with h | h
  · rw [h, one_smul]
    exact hb _ _
  · have key := hb (π • v - (L (π.right μ) : ℤ) • Pi.single (π.right μ) 1) (π.right μ)
    rw [sub_add_cancel] at key
    rw [h, Units.neg_smul, one_smul, Pi.single_neg, smul_neg, ← sub_eq_add_neg, key, neg_neg]

end Cubic

/-! ### Placements under a signed permutation -/

section Placement

variable {ι : Type*}

/-- **A signed permutation moves the period translates**: `π (T + γ) = π T + π γ`. -/
theorem inr_smul_image_add_intVec (ρ : SignedPerm ι) (γ : ι → ℤ) (T : Set (ι → ℝ)) :
    (SemidirectProduct.inr ρ : AffineSignedPerm ι) • ((· + intVec γ) '' T) =
      (· + intVec (ρ • γ)) '' ((SemidirectProduct.inr ρ : AffineSignedPerm ι) • T) := by
  have hγ : intVec (ρ • γ) = ρ • intVec γ := SignedPerm.comp_smul (Int.castAddHom ℝ) ρ γ
  ext x
  simp only [Set.mem_smul_set, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rw [inr_smul, inr_smul, smul_add, hγ]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by rw [inr_smul, inr_smul, smul_add, hγ]⟩

/-- **A signed permutation fixes the unit cube about `0`**: `π (S + [-1, 1]ⁱ) = π S + [-1, 1]ⁱ`. -/
theorem inr_smul_add_cube (ρ : SignedPerm ι) (S : Set (ι → ℝ)) :
    (SemidirectProduct.inr ρ : AffineSignedPerm ι) • (S + cube 0 1) =
      (SemidirectProduct.inr ρ : AffineSignedPerm ι) • S + cube 0 1 := by
  have hc : (SemidirectProduct.inr ρ : AffineSignedPerm ι) • cube (0 : ι → ℝ) 1 = cube 0 1 := by
    rw [smul_cube_eq, inr_smul, smul_zero]
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, c, hc', rfl⟩, rfl⟩
    refine ⟨_, Set.smul_mem_smul_set ha, _, hc ▸ Set.smul_mem_smul_set hc', ?_⟩
    simp only [inr_smul, smul_add]
  · rintro ⟨_, ⟨a, ha, rfl⟩, c, hc', rfl⟩
    rw [← hc] at hc'
    obtain ⟨c', hc'', rfl⟩ := hc'
    exact ⟨a + c', ⟨a, ha, c', hc'', rfl⟩, by simp only [inr_smul, smul_add]⟩

/-- **Embedding under a signed permutation**: if `T` embeds in `Γ` and `π⁻¹ Γ' ⊆ Γ`, then `π T`
embeds in `Γ'`. -/
theorem _root_.CubicalCochain.Embeds.inr_smul {Γ Γ' : AddSubgroup (ι → ℤ)} {T : Set (ι → ℝ)}
    (h : Embeds Γ T)
    (ρ : SignedPerm ι) (hΓ : ∀ γ ∈ Γ', ρ⁻¹ • γ ∈ Γ) :
    Embeds Γ' ((SemidirectProduct.inr ρ : AffineSignedPerm ι) • T) := by
  intro γ hγ h0
  have key := (Set.disjoint_smul_set (a := (SemidirectProduct.inr ρ : AffineSignedPerm ι))).2
    (h (ρ⁻¹ • γ) (hΓ γ hγ) ((smul_ne_zero_iff_ne _).2 h0))
  rwa [inr_smul_add_cube, inr_smul_image_add_intVec, inr_smul_add_cube, smul_inv_smul] at key

/-- **The cell of a translated cell**: `g (c + v) = g c + R v`. -/
theorem cellEquiv_add_site [LinearOrder ι] (g : AffineSignedPerm ι) {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι k) (v : ι → ℤ) :
    AffineSignedPerm.cellEquiv g k ⟨c.site + v, c.dirs⟩ =
      ⟨(AffineSignedPerm.cellEquiv g k c).site + g.right • v,
        (AffineSignedPerm.cellEquiv g k c).dirs⟩ := by
  rw [AffineSignedPerm.cellEquiv_apply, AffineSignedPerm.cellEquiv_apply]
  refine CubicalCell.ext ?_ rfl
  change g • (c.site + v) - cornerShift g c.dirs = g • c.site - cornerShift g c.dirs + g.right • v
  rw [smul_def, smul_def, smul_add]
  abel

/-- **A placement transported by a signed permutation** (QED3.tex 31a47c5:3217–3219, "a signed
permutation transports the torus, the free columns and the placements"): a placement of `π B` in
`Γ` by `g a` gives a placement of `B` in `Γ' = π⁻¹ Γ` by the conjugates `π⁻¹ g a π`. -/
theorem _root_.CubicalCochain.IsPlacement.conj_inr {n : ℕ}
    {Γ Γ' : AddSubgroup (Fin (n + 1) → ℤ)}
    (π : SignedPerm (Fin (n + 1))) (hΓ : ∀ γ, γ ∈ Γ' ↔ π • γ ∈ Γ) {B : Set (Fin (n + 1) → ℝ)}
    {κ : Type*} {g : κ → AffineSignedPerm (Fin (n + 1))}
    (h : IsPlacement Γ ((SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) • B) g) :
    IsPlacement Γ' B fun a ↦ (SemidirectProduct.inr π)⁻¹ * g a *
      (SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) := by
  have hinv : (SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1)))⁻¹ =
      SemidirectProduct.inr π⁻¹ := (map_inv _ π).symm
  have himg : ∀ a, ((SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1)))⁻¹ * g a *
      SemidirectProduct.inr π) • B = (SemidirectProduct.inr π⁻¹ : AffineSignedPerm (Fin (n + 1))) •
        (g a • (SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) • B) := fun a ↦ by
    rw [mul_smul, mul_smul, hinv]
  refine ⟨h.nonempty, h.finite, fun a ↦ ?_, fun a ↦ ?_, fun a a' γ hγ hne ↦ ?_, fun μ' ↦ ?_⟩
  · rw [mem_coordSubgroup, dirs_mul, dirs_mul, mem_coordSubgroup.1 (h.mem_coordSubgroup a),
      dirs_inv]
    ext i
    simp
  · rw [himg]
    exact Embeds.inr_smul (h.embeds a) π⁻¹ fun γ hγ ↦ by rwa [inv_inv, ← hΓ]
  · rw [himg, himg]
    have key := (Set.disjoint_smul_set
      (a := (SemidirectProduct.inr π⁻¹ : AffineSignedPerm (Fin (n + 1))))).2
      (h.disjoint a a' (π • γ) ((hΓ γ).1 hγ)
        (hne.imp id fun h0 ↦ (smul_ne_zero_iff_ne _).2 h0))
    rwa [inr_smul_image_add_intVec, inv_smul_smul] at key
  · obtain ⟨σ, hσ, hfree⟩ := h.freeColumn (π.right μ')
    refine ⟨AffineSignedPerm.cellEquiv (SemidirectProduct.inr π⁻¹) 2 σ, fun hm ↦ hσ ?_,
      fun a γ hγ t hsub ↦ ?_⟩
    · rw [AffineSignedPerm.cellEquiv_apply] at hm
      simp only [Set.powersetCard.val_map, Finset.mem_map, Equiv.coe_toEmbedding] at hm
      obtain ⟨i, hi, hiμ⟩ := hm
      have hi' : i = π.right μ' := by
        rw [← hiμ]
        exact (Equiv.Perm.eq_inv_iff_eq.1 rfl).symm
      exact hi' ▸ hi
    · refine hfree a (π • γ) ((hΓ γ).1 hγ) (((π.left (π.right μ') : ℤˣ) : ℤ) * t) ?_
      have hc : AffineSignedPerm.cellEquiv (SemidirectProduct.inr π) 2
          ⟨(AffineSignedPerm.cellEquiv (SemidirectProduct.inr π⁻¹) 2 σ).site +
            t • Pi.single μ' 1, (AffineSignedPerm.cellEquiv (SemidirectProduct.inr π⁻¹) 2 σ).dirs⟩ =
          ⟨σ.site + (((π.left (π.right μ') : ℤˣ) : ℤ) * t) • Pi.single (π.right μ') 1,
            σ.dirs⟩ := by
        rw [cellEquiv_add_site, ← AffineSignedPerm.cellEquiv_mul, ← map_mul, mul_inv_cancel,
          map_one, AffineSignedPerm.cellEquiv_one]
        refine CubicalCell.ext ?_ rfl
        change σ.site + π • (t • Pi.single μ' 1) = σ.site +
          (((π.left (π.right μ') : ℤˣ) : ℤ) * t) • Pi.single (π.right μ') 1
        rw [smul_comm, SignedPerm.smul_single]
        congr 1
        funext i
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Units.smul_def]
        split_ifs <;> ring
      rw [← hc]
      refine (cellSet_cellEquiv_subset_smul _ _).trans ((Set.smul_set_mono hsub).trans ?_)
      rw [inr_smul_image_add_intVec, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
        one_mul, mul_smul]

end Placement


/-! ### The transport clause of prop:diag-coordinate-insertions -/

section Transport

open scoped ComplexOrder

/-- **prop:diag-coordinate-insertions, transport by a signed permutation of the coordinates**
(QED3.tex 31a47c5:3114–3115, proof :3217–3219, "A signed permutation transports the torus, the free
columns and the placements; conjugation of a character still has modulus one"): if an even local
integrand `G` of the box `B = cube y R` satisfies the coordinate bound `C`, its transport `π G` by
a signed permutation `π` of the coordinates satisfies the coordinate bound `C` in
`π B = cube (π y) R`. The transport is the linear `W`-covariance (QED3.tex 31a47c5:1100–1115,
`obsIsometry`) with any unitary spin intertwiner `S` of `π` (`S Sᴴ = 1`, `S γ_v Sᴴ = γ_{π v}`;
the source's products of `γ_n γ₅` are such, and one exists for every `π`,
`exists_spinIntertwiner_unitary_of_mul_mul_eq_neg`). On `C(L)` the torus pulls back to
`C(L ∘ π)` (`cubicIsometry`), the presentation `(τ, b)` to `(φ* τ, b ∘ π)` with the characters
`-1` again, the words `W_a` of the placement to the conjugated words `π⁻¹ W_a π`
(`coordWordObs_obsIsometry`, `IsPlacement.conj_inr`), `β` to `φ* β`, and the functional is
covariant (`chamberFunctional_pullbackConfig`). -/
theorem CoordinateBound.signedPerm
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {y : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) (h : CoordinateBound r w ρ M G y R C)
    (π : SignedPerm (Fin 3)) {S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hSS : S * Sᴴ = 1)
    (hS : ∀ v, S * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Sᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) :
    CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) S Sᴴ G) (π • y) R C := by
  refine ⟨h.1, fun L _ _ hL τ b hτ hb k W hp β ↦ ?_⟩
  have : ∀ i, NeZero ((fun i ↦ L (π.right i)) i) := fun i ↦ inferInstance
  let _ : LinearOrder (((∀ i, ZMod ((fun i ↦ L (π.right i)) i)) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hφ := cubicIsometry_cubicProjHom (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
    (fun _ ↦ rfl)
  have hR := signedPerm_cubicIsometry_inr L π
  have hSφ : ∀ v, S * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Sᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ((cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
          fun _ ↦ rfl).signedPerm • v) := by
    rw [hR]
    exact hS
  have hev : ∀ Â, G Â ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) := fun Â ↦
    Submodule.mem_pi.1 hG.2 Â (Set.mem_univ _)
  have hp' : IsPlacement (cubicProjHom fun i ↦ L (π.right i)).ker (cube y R)
      fun a ↦ coordWordAff ((W a).map (coordMoveConj π)) := by
    simp only [coordWordAff_map_coordMoveConj]
    refine IsPlacement.conj_inr π (mem_ker_cubicProjHom_comp_iff L π) ?_
    rwa [smul_cube_eq, inr_smul]
  have key := h.2 (fun i ↦ L (π.right i)) (fun μ ↦ hL (π.right μ))
    (pullbackLinkField (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
      fun _ ↦ rfl) τ)
    (fun v ↦ b ((SemidirectProduct.inr π : AffineSignedPerm (Fin 3)) • v))
    (pullbackLinkField_linkEquiv_of_presentation _ hφ rfl rfl hτ)
    (antiperiodic_comp_inr_smul L π hb) k (fun a ↦ (W a).map (coordMoveConj π)) hp'
    (pullback (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
      fun _ ↦ rfl).toFun (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
      fun _ ↦ rfl).dirs (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
      fun _ ↦ rfl).sign (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 2 β)
  have hint : ∀ c, Complex.exp ((∑ σ, β σ *
      fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c σ : ℝ) * Complex.I) •
      (List.ofFn fun a ↦ coverTwist (cubicProjHom L) b (liftRead (cubicProjHom L)
        (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a)
          (obsIsometry (SemidirectProduct.inr π) S Sᴴ G)) c)).prod =
      ExteriorAlgebra.map (isometrySubst (cubicIsometry (fun i ↦ L (π.right i)) L
        (SemidirectProduct.inr π) fun _ ↦ rfl) S Sᴴ)
        (Complex.exp ((∑ σ, pullback (cubicIsometry (fun i ↦ L (π.right i)) L
          (SemidirectProduct.inr π) fun _ ↦ rfl).toFun (cubicIsometry (fun i ↦ L (π.right i)) L
          (SemidirectProduct.inr π) fun _ ↦ rfl).dirs (cubicIsometry (fun i ↦ L (π.right i)) L
          (SemidirectProduct.inr π) fun _ ↦ rfl).sign (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 2
            β σ * fieldStrength (fun μ ↦ cubicProjHom (fun i ↦ L (π.right i)) (Pi.single μ 1)) r 1
              (pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
                (SemidirectProduct.inr π) fun _ ↦ rfl) r 1 c) σ : ℝ) * Complex.I) •
          (List.ofFn fun a ↦ coverTwist (cubicProjHom fun i ↦ L (π.right i))
            (fun v ↦ b ((SemidirectProduct.inr π : AffineSignedPerm (Fin 3)) • v))
            (liftRead (cubicProjHom fun i ↦ L (π.right i))
              (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ((W a).map (coordMoveConj π)) G)
              (pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
                (SemidirectProduct.inr π) fun _ ↦ rfl) r 1 c))).prod) := fun c ↦ by
    have hβ := (fieldStrength_pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
      (SemidirectProduct.inr π) fun _ ↦ rfl) c).symm ▸
      (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
        fun _ ↦ rfl).sum_pullback_mul_pullback β
          (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c)
    have hfac : ∀ a, coverTwist (cubicProjHom L) b (liftRead (cubicProjHom L)
        (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a)
          (obsIsometry (SemidirectProduct.inr π) S Sᴴ G)) c) =
        ExteriorAlgebra.map (isometrySubst (cubicIsometry (fun i ↦ L (π.right i)) L
          (SemidirectProduct.inr π) fun _ ↦ rfl) S Sᴴ)
          (coverTwist (cubicProjHom fun i ↦ L (π.right i))
            (fun v ↦ b ((SemidirectProduct.inr π : AffineSignedPerm (Fin 3)) • v))
            (liftRead (cubicProjHom fun i ↦ L (π.right i))
              (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ((W a).map (coordMoveConj π)) G)
              (pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
                (SemidirectProduct.inr π) fun _ ↦ rfl) r 1 c))) := fun a ↦ by
      rw [coordWordObs_obsIsometry _ hSS hS (W a) hev]
      exact coverTwist_liftRead_obsIsometry _ hr.ne' hφ rfl rfl hR
        (coordWordObs_mem_boxObsEven _ hG _).1 S Sᴴ b c
    rw [map_smul (ExteriorAlgebra.map (isometrySubst (cubicIsometry (fun i ↦ L (π.right i)) L
      (SemidirectProduct.inr π) fun _ ↦ rfl) S Sᴴ)), map_list_prod, List.map_ofFn, hβ]
    exact congrArg (_ • ·) (congrArg List.prod (congrArg List.ofFn (funext hfac)))
  have e1 := chamberFunctional_pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
    (SemidirectProduct.inr π) fun _ ↦ rfl) w ρ M τ hr hSS hSφ (fun c ↦
      Complex.exp ((∑ σ, pullback (cubicIsometry (fun i ↦ L (π.right i)) L
        (SemidirectProduct.inr π) fun _ ↦ rfl).toFun (cubicIsometry (fun i ↦ L (π.right i)) L
        (SemidirectProduct.inr π) fun _ ↦ rfl).dirs (cubicIsometry (fun i ↦ L (π.right i)) L
        (SemidirectProduct.inr π) fun _ ↦ rfl).sign (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 2
          β σ * fieldStrength (fun μ ↦ cubicProjHom (fun i ↦ L (π.right i)) (Pi.single μ 1)) r 1
            c σ : ℝ) * Complex.I) •
        (List.ofFn fun a ↦ coverTwist (cubicProjHom fun i ↦ L (π.right i))
          (fun v ↦ b ((SemidirectProduct.inr π : AffineSignedPerm (Fin 3)) • v))
          (liftRead (cubicProjHom fun i ↦ L (π.right i))
            (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ((W a).map (coordMoveConj π)) G) c)).prod)
  have e2 : chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      w ρ M τ r 1 = chamberFunctional (cubicProjHom fun i ↦ L (π.right i))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (cubicIsometry (fun i ↦ L (π.right i)) L (SemidirectProduct.inr π)
          fun _ ↦ rfl) τ) r 1 := by
    rw [chamberFunctional_pullbackConfig (cubicIsometry (fun i ↦ L (π.right i)) L
      (SemidirectProduct.inr π) fun _ ↦ rfl) w ρ M τ hr hSS hSφ 1]
    refine congrArg (chamberFunctional _ _ w ρ M τ r) (funext fun _ ↦ ?_)
    exact (map_one _).symm
  rw [← funext hint] at e1
  rw [← e1, e2]
  exact key

/-- **Every signed permutation of the coordinates has a unitary spin intertwiner** for the Pauli
doubling `γ_μ = diag(σ_μ, -σ_μ)` (witness of the hypotheses `hSS`, `hS` of
`CoordinateBound.signedPerm`; `γ₅ = (0 1; 1 0)` absorbs the sign,
`exists_spinIntertwiner_unitary_of_mul_mul_eq_neg`). -/
theorem exists_spinIntertwiner_unitary_pauli (π : SignedPerm (Fin 3)) :
    ∃ S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, S * Sᴴ = 1 ∧ ∀ v,
      S * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Sᴴ =
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v) :=
  exists_spinIntertwiner_unitary_of_mul_mul_eq_neg isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)
    (IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero)
    fromBlocks_zero_one_one_zero_mul_self
    (fun ν ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (pauli ν)) π

/-- **Every coordinate direction is reached from the first one by an orientation-preserving
coordinate permutation** (QED3.tex 31a47c5:3213–3214): for every `ν` there is a cyclic permutation
`π` of the three coordinates, without signs and of sign `+1` (determinant `1`), with
`π e₀ = e_ν`; `IsWeylInsertion.coordinateBound_obsIsometry` applies to it. -/
theorem exists_orientationPreserving_smul_single_zero (ν : Fin 3) :
    ∃ π : SignedPerm (Fin 3), π.left = 1 ∧ Equiv.Perm.sign π.right = 1 ∧
      π • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = Pi.single ν 1 := by
  have hν : (finRotate 3 ^ (ν : ℕ)) 0 = ν := by
    fin_cases ν <;> decide
  refine ⟨SemidirectProduct.inr (finRotate 3 ^ (ν : ℕ)), rfl, ?_, ?_⟩
  · rw [SemidirectProduct.right_inr, map_pow, sign_finRotate]
    norm_num
  · rw [SignedPerm.inr_smul]
    funext i
    simp only [Pi.single_apply, Equiv.Perm.inv_eq_iff_eq, hν]

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]

/-- **A Weyl insertion is an even local integrand of its cube** `B♯ = cube z R`
(`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp` at a Gaussian presentation of `X`,
which exists, `exists_regularizedKernels_localWeylFamily`). -/
theorem IsWeylInsertion.mem_boxObsEven
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} {ρ t C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    (h : IsWeylInsertion J S q w ρ t C z R G) : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R := by
  obtain ⟨t₀, yJ, rJ, LS, X, hl, hr', hLS, -, hΛ, hx, -, hz, hR, hG⟩ := h
  obtain ⟨_kr, ⟨count, δ, Q, lam, cc, Mm, u, hQ, -, -, hu, hX, -⟩, -⟩ :=
    exists_regularizedKernels_localWeylFamily (J := fun _ : Fin 1 ↦ J) (S := fun _ ↦ S) (n := 2)
      (q := q) hq.ne' (fun _ ↦ yJ) (fun _ ↦ LS) (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ X)
      (fun _ ↦ hx)
  rw [hG (Fin (count 0)) (δ 0) (Q 0) (lam 0) (cc 0)
    (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Mm 0 z)) (u 0) (hQ 0) (hu 0) (hX 0), ← hz, ← hR]
  exact coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp hrq rJ hl hr' w ρ t₀ hLS yJ hΛ ht hx
    (hQ 0) (hu 0) (hX 0)

/-- **The insertions in another time direction** (QED3.tex 31a47c5:3213–3214, "For insertions in
another time direction use an orientation-preserving coordinate permutation"), clause of `G_X`:
the carrier's Weyl insertions have the first coordinate as time (`IsWeylInsertion`); an insertion
with time direction `π e₀` is formed here as the transport `π G_X` (`obsIsometry`, the linear
`W`-covariance of QED3.tex 31a47c5:1100–1115, any unitary spin intertwiner `U` of `π`; one exists,
`exists_spinIntertwiner_unitary_pauli`), and it satisfies eq:diag-coordinate-bound with
`C = ‖X‖` in `π B♯`, for every signed permutation `π` (orientation-preserving or not), under the
source's standing assumptions (QED3.tex 31a47c5:516, :560). The carrier defines the insertion
only at link planes of the first coordinate (`coverLatticeInsKernel`, `Fin.cons t₀`); the source
writes eq:diag-kernel-insertion with time first (:2953–2984; its slab ingredients are
mirror-generic, :1635–1636, :1698–1712, and :3120 treats the direction as a choice) and reaches
insertions of another time direction as `W`-images (:3213–3214, :3225–3231), which are
`obsIsometry` / `obsReflect` of first-coordinate insertions: the bound of those images is what is
proved here. -/
theorem IsWeylInsertion.coordinateBound_obsIsometry {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) {C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h : IsWeylInsertion J S q w ρ (1 / 4) C z R G) (π : SignedPerm (Fin 3))
    {U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hUU : U * Uᴴ = 1)
    (hU : ∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) :
    CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) (π • z) R C := by
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  exact (h.coordinateBound hq hr hrq hw0 hw3 hρ M).signedPerm hr
    (h.mem_boxObsEven hq hrq (by norm_num)) π hUU hU

/-- **The insertions in another time direction, clause of `G'_X`** (QED3.tex 31a47c5:3213–3214
with :3111–3112): the transport `π G'_X` of a Weyl insertion at heat parameter `1/8` satisfies
eq:diag-coordinate-bound with `C = 2^{|S|/2} ‖X‖` in `π B♯`, for every signed permutation `π`
and every unitary spin intertwiner of `π` (as `IsWeylInsertion.coordinateBound_obsIsometry`; the
source's insertions of another time direction are `W`-images, :3213–3214, :3225–3231). -/
theorem IsWeylInsertion.coordinateBound_primed_obsIsometry {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) {C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h : IsWeylInsertion J S q w ρ (1 / 8) C z R G) (π : SignedPerm (Fin 3))
    {U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hUU : U * Uᴴ = 1)
    (hU : ∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) :
    CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) (π • z) R
      ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * C) := by
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  exact (h.coordinateBound_primed hq hr hrq hw0 hw3 hρ M).signedPerm hr
    (h.mem_boxObsEven hq hrq (by norm_num)) π hUU hU

universe u in
open scoped BoundedContinuousFunction in
/-- **prop:diag-coordinate-insertions, as printed** (QED3.tex 31a47c5:3109–3115; proof
:3118–3220), one conjunct per printed sentence, at the carrier objects of eq:diag-coordinate-bound
(`CoordinateBound`, :3084–3101). Standing assumptions (:516 `q > 0`, `0 < ρ < 1`, `w_i > 0`,
`M ∈ ℝ`; :560 `r_q = 2π/q`) are used in the weaker form `|ρ| ≤ 1`, `w₀, w₃ ≥ 0`.

1. :3110–3112, "The insertion `G_X` satisfies eq:diag-coordinate-bound with `C = ‖X‖`. The
   insertion `G'_X` satisfies it with `C = 2^{|S|/2}‖X‖`": for every crossing placement at the
   link plane `t₀ + ½` (sites `yJ` with distinct chamber sites `(t₀, yJ j; rJ j)`, the links
   `L : S ↪` whose endpoints are crossing sites; :2953–2969), every `X ∈ 𝔚(S, Λ)` and every
   Gaussian presentation of `X` (:3018–3021), `G_X = G[k_X^{(1/4)}]` and `G'_X = G[k_X^{(1/8)}]`
   (eq:diag-operator-insertions :3011–3016, eq:diag-kernel-insertion :2956–2964, the covering
   insertion `coverLatticeInsKernel`; independent of the presentation,
   `coverLatticeInsKernel_regularizedKernel_congr`) satisfy the bound in
   `B^# = cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)` (:2977–2984) with
   `C = ‖X‖`, resp. `C = 2^{|S|/2} ‖X‖`, `|S| = Fintype.card S`.
2. :3112–3113, "A bounded bosonic integrand satisfies it with `C = ‖G‖_∞`": `Â ↦ g(Â) · 1` with
   `|g|` bounded satisfies it in every box with `C = sup |g|`.
3. :3113, "These bounds survive box enlargement": the bound in `B` gives it in every `B' ⊇ B`.
4. :3114, "multiplication by a curvature character": `Â ↦ e^{i⟨β', dÂ⟩} G(Â)`, `β'` real and
   finitely supported (on `P`), keeps the bound and the box.
5. :3114–3115, "and transport by a signed permutation of the coordinates": for an even local
   integrand `G ∈ 𝒢^{ev}(B)` (the class on which :3084 defines the bound) and every signed
   permutation `π`, a unitary spin intertwiner `U` of `π` exists (`U γ_v Uᴴ = γ_{π v}`, the linear
   `W`-covariance :1100–1115), and for every such `U` the transport `π G` has the bound `C` in
   `π B`.
6. proof :3213–3214, "For insertions in another time direction use an orientation-preserving
   coordinate permutation": for every direction `ν` there are an orientation-preserving `π`
   (no signs, `sign = 1`) with `π e₀ = e_ν` and a unitary intertwiner `U` such that the
   insertions `π G_X`, `π G'_X` of time direction `ν` satisfy the bounds `‖X‖`,
   `2^{|S|/2} ‖X‖` in `π B^#`. The carrier defines the insertion only at link planes of the
   first coordinate (`coverLatticeInsKernel`, `Fin.cons t₀`); the source writes
   eq:diag-kernel-insertion in `(j, y)` coordinates with time first (:2953–2984; its slab
   ingredients `Ins_c`, `𝒥(c)`, `ω_c` are mirror-generic, :1635–1636, :1698–1712, and :3120
   treats the direction as a choice) and reaches insertions of another time direction as
   `W`-images (:3213–3214 permutation images, :3225–3231 diagonal copies); those images are
   `obsIsometry` / `obsReflect` of first-coordinate insertions, for which the bound is proved
   here. No separately defined direction-`ν` instance exists in the carrier to compare with.
   The instance binder `LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))` is
   the Berezin generator order of the cover (the basis of `𝒢^{ev}(B)` in clause 5), not a printed
   hypothesis: always inhabited (`LinearOrder.lift' Encodable.encode`), it is needed to state
   `boxObsEven` and so cannot be discharged inside the proof. -/
theorem coordinateBound_insertions
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) :
    (∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
      (L : S → (Fin 2 → ℤ) × Fin 2)
      (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
        Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S))),
      (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
      Function.Injective (fun j ↦ (yJ j, rJ j)) →
      (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
      X ∈ localWeylAlgebra 0 q
        (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
        (fun σ ↦ linkEquiv (L σ)) →
      ∀ (κ₀ : Type u) [Fintype κ₀] (δ₀ : κ₀ → EuclideanSpace ℝ S) (Q₀ : κ₀ → Matrix S S ℝ)
        (lam₀ : κ₀ → S → ℂ) (cc₀ : κ₀ → ℂ)
        (Υ₀ : κ₀ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
          EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
        (u₀ : κ₀ → EuclideanSpace ℝ S →ᵇ
          (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
            EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))),
        (∀ j, (Q₀ j).PosSemidef) →
        (∀ j ξ, u₀ j ξ = (cc₀ j * EuclideanSpace.scaledGaussian (Q₀ j) (lam₀ j) ξ) • Υ₀ j) →
        X = ∑ j, Lp.weyl _ (δ₀ j) * Lp.fourierMultiplierStarAlgHom _ (u₀ j) →
        CoordinateBound r w ρ M
          (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
            hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            w ρ q t₀ L yJ
            (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
              (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
              (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
              (Lp.regularizedKernel (1 / 4) (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
                (WithLp.toLp 2 A) (WithLp.toLp 2 B))))
          (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) ‖X‖ ∧
        CoordinateBound r w ρ M
          (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
            hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            w ρ q t₀ L yJ
            (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
              (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
              (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
              (Lp.regularizedKernel (1 / 8) (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
                (WithLp.toLp 2 A) (WithLp.toLp 2 B))))
          (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)
          ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * ‖X‖)) ∧
    (∀ g : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ℂ, BddAbove (Set.range fun Â ↦ ‖g Â‖) →
      ∀ (y : Fin 3 → ℝ) (R : ℝ),
        CoordinateBound r w ρ M (fun Â ↦ algebraMap ℂ _ (g Â)) y R (⨆ Â, ‖g Â‖)) ∧
    (∀ (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (y y' : Fin 3 → ℝ) (R R' C : ℝ),
      CoordinateBound r w ρ M G y R C → cube y R ⊆ cube y' R' →
        CoordinateBound r w ρ M G y' R' C) ∧
    (∀ (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (y : Fin 3 → ℝ) (R C : ℝ),
      CoordinateBound r w ρ M G y R C →
      ∀ (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
        (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ),
        CoordinateBound r w ρ M (fun Â ↦ Complex.exp ((∑ σ ∈ P,
          β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • G Â) y R C) ∧
    (∀ (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (y : Fin 3 → ℝ) (R C : ℝ),
      G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R → CoordinateBound r w ρ M G y R C →
      ∀ π : SignedPerm (Fin 3),
        (∃ U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, U * Uᴴ = 1 ∧ ∀ v,
          U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
            spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) ∧
        ∀ U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, U * Uᴴ = 1 → (∀ v,
          U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
            spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
          CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) (π • y) R C) ∧
    (∀ ν : Fin 3, ∃ π : SignedPerm (Fin 3), π.left = 1 ∧ Equiv.Perm.sign π.right = 1 ∧
      π • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = Pi.single ν 1 ∧
      ∃ U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, U * Uᴴ = 1 ∧ (∀ v,
        U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) ∧
      ∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2)
        (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
          (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
          Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
            (volume : Measure (EuclideanSpace ℝ S))),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        X ∈ localWeylAlgebra 0 q
          (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
          (fun σ ↦ linkEquiv (L σ)) →
        ∀ (κ₀ : Type u) [Fintype κ₀] (δ₀ : κ₀ → EuclideanSpace ℝ S) (Q₀ : κ₀ → Matrix S S ℝ)
          (lam₀ : κ₀ → S → ℂ) (cc₀ : κ₀ → ℂ)
          (Υ₀ : κ₀ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
            EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
          (u₀ : κ₀ → EuclideanSpace ℝ S →ᵇ
            (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
              EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))),
          (∀ j, (Q₀ j).PosSemidef) →
          (∀ j ξ, u₀ j ξ = (cc₀ j * EuclideanSpace.scaledGaussian (Q₀ j) (lam₀ j) ξ) • Υ₀ j) →
          X = ∑ j, Lp.weyl _ (δ₀ j) * Lp.fourierMultiplierStarAlgHom _ (u₀ j) →
          CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) U Uᴴ
            (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
              hadamardUnitaryDouble
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
              w ρ q t₀ L yJ
              (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
                (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                  (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
                (Lp.regularizedKernel (1 / 4) (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
                  (WithLp.toLp 2 A) (WithLp.toLp 2 B)))))
            (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) ‖X‖ ∧
          CoordinateBound r w ρ M (obsIsometry (SemidirectProduct.inr π) U Uᴴ
            (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
              hadamardUnitaryDouble
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
              w ρ q t₀ L yJ
              (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
                (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                  (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
                (Lp.regularizedKernel (1 / 8) (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
                  (WithLp.toLp 2 A) (WithLp.toLp 2 B)))))
            (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)
            ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * ‖X‖)) := by
  have hr : 0 < r := by
    have := Real.pi_pos
    nlinarith
  refine ⟨fun t₀ yJ rJ L X hl hr' hL hJ hΛ hx κ₀ _ δ₀ Q₀ lam₀ cc₀ Υ₀ u₀ hQ₀ hu₀ hX₀ ↦
      ⟨(isWeylInsertion_coverLatticeInsKernel w ρ t₀ yJ rJ hl hr' hL hJ hΛ (t := 1 / 4)
          (by norm_num) hx hQ₀ hu₀ hX₀).coordinateBound hq hr hrq hw0 hw3 hρ M,
        (isWeylInsertion_coverLatticeInsKernel w ρ t₀ yJ rJ hl hr' hL hJ hΛ (t := 1 / 8)
          (by norm_num) hx hQ₀ hu₀ hX₀).coordinateBound_primed hq hr hrq hw0 hw3 hρ M⟩,
    fun g hg y R ↦ coordinateBound_algebraMap_iSup hr w ρ M g hg y R,
    fun G y y' R R' C h hB ↦ h.mono hB,
    fun G y R C h P β' ↦ h.character P β',
    fun G y R C hG h π ↦ ⟨exists_spinIntertwiner_unitary_pauli π,
      fun U hUU hU ↦ h.signedPerm hr hG π hUU hU⟩, fun ν ↦ ?_⟩
  obtain ⟨π, hπl, hπs, hπ⟩ := exists_orientationPreserving_smul_single_zero ν
  obtain ⟨U, hUU, hU⟩ := exists_spinIntertwiner_unitary_pauli π
  exact ⟨π, hπl, hπs, hπ, U, hUU, hU,
    fun t₀ yJ rJ L X hl hr' hL hJ hΛ hx κ₀ _ δ₀ Q₀ lam₀ cc₀ Υ₀ u₀ hQ₀ hu₀ hX₀ ↦
      ⟨(isWeylInsertion_coverLatticeInsKernel w ρ t₀ yJ rJ hl hr' hL hJ hΛ (t := 1 / 4)
          (by norm_num) hx hQ₀ hu₀ hX₀).coordinateBound_obsIsometry hq hr hrq hw0 hw3 hρ M π
          hUU hU,
        (isWeylInsertion_coverLatticeInsKernel w ρ t₀ yJ rJ hl hr' hL hJ hΛ (t := 1 / 8)
          (by norm_num) hx hQ₀ hu₀ hX₀).coordinateBound_primed_obsIsometry hq hr hrq hw0 hw3 hρ
          M π hUU hU⟩⟩

end Transport

end AbelianGauge
