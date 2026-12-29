/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedHessian
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseHessian

/-!
# The jet kernel of the flat-trace cubic Hessian

The jet-kernel factorization of research note rs103 (6.5) (the "measured jet realization" of
§§5.3, 6.2, 9 (4)): the Hessian row of the flat-trace cubic at a link `b` reads a direction `u`
through its values and covariant differences on the star of `b`, so the Hessian is the measured
action of an operator-valued kernel on the covariant jet `(u, ∇^η_W u)`, with the value inputs
normalized by `ℓ` and the gradient inputs by `ℓ²`.

## The star lift

For `b = (x, μ)` the plaquettes through `b` are `(x; μ, ν)` and `(x - e ν; μ, ν)` (up to order),
`ν ≠ μ`; their links are the **star links** (`starLink`, indices `starIndex`;
`exists_starLink_eq_of_mem_pathLinks`). The covariant differences read by the flat-cubic stencil
(`starReads`; `mem_starReads_of_mem_pathLinks`) form a forest on the star: the star of
`(x, μ)` in direction `μ` and, for each `ν`, a tree on the four `ν`-links. The **star lift**
`starJetLift e W η x μ` maps a jet `g` (values `g (inl l)`, gradients `g (inr (l, ν))`) to the field
on the star obtained by transporting the values at `(x, μ)`, `(x, ν)` along the forest
(`starJetCoeff`):

* `starJetLift_jet_apply`: on the jet of a field `u` at spacing `η ≠ 0` (`covariantGrad`), the
  lift is `u` on the star, when the star links are distinct (`injOn_starLink`: `e` injective,
  `e ν ≠ 0`, `e ν + e ν' ≠ 0`; on `(ℤ/n)^d`, `n ≥ 3`);
* `starJetLift_read`: along the forest the lattice differences of the lift are `η` times the
  gradients of the jet;
* `norm_ofFun_starJetLift_single_inl_le`, `norm_ofFun_starJetLift_single_inr_le`: in a covariant
  jet norm (`covariantGradScaling`) with value weights `≤ s` and difference weights `≤ s²`
  supported on the forest, the lift of a value jet `δ_{inl l} w` has norm at most `s ‖w‖` (its
  forest differences vanish: no loss of `ℓ / η`) and that of a gradient jet `δ_{inr k} w` at most
  `s² |η| ‖w‖`.

`Matrix.measuredApply_measuredKernelOfCLM_pi_comp` is the abstract factorization: a map of fields
whose rows are read through lifts of a jet is the measured action on the jet of the kernel of
`g ↦ (x ↦ Φ (R_x g)(x))`. `Matrix.IsKernelBounded.sumElim_zero` and
`Matrix.measuredApply_sumElim_zero` carry a value kernel (the quartic and curvature-cubic pieces)
to the jet space, extended by zero on the gradient inputs, with the same bound.

## The jet kernel of the flat cubic

* `measuredApply_traceForce_jet_of_local`, `measuredApply_traceForce_flatCubic_jet`: on a finite
  lattice with distinct star links, the complex Hessian force `u ↦ traceForce (η^{-d} D²S(Y)) u`
  of the holomorphic flat cubic `S` at mesh `η` over any plaquette set is the measured action
  (measure `η^d`) on the covariant jet `(u, ∇^η_W u)` of the operator-valued kernel
  `G(b, j) = η^{-d} (ev_b ∘ traceForce (η^{-d} D²S(Y)) ∘ R_b ∘ ins_j)`, `R_b` the star lift of `b`;
* `TruncatedResponseTower.srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le_of_
  weight` and its physical and force forms: the tower flat-cubic row bound
  `ℓ_b³ ‖(traceForce (η^{-d} D²S(Y)) f)(b)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖Y‖ ‖f‖` holds in every
  covariant jet norm dominating the stencil, in particular the star norm of `b`;
* `TruncatedResponseTower.isKernelBounded_of_norm_le_starJetSupport` (counting:
  `card_starJetSupport_le` `≤ 6 d + 1` entries per row, `exists_card_le_of_mem_starJetSupport`
  `≤ d + 3` rows per entry) and
  `TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_flatCubic_jet`: **the flat
  line of the jet kernel** (rs103 (6.5), flat-cubic piece): on the tower with `L ≥ 2`, `n ≥ 3`,
  over `P_in(Ω₀)` with the collar, `‖W_p - 1‖ L^{2 j} ≤ α` and `‖Y‖_η ≤ r`, `G` is two-sided
  bounded from the jet normalizers `ℓ_l` / `ℓ_l²` (paired `ℓ_l³` / `ℓ_l²`) to the force
  normalizers `ℓ_b³` (paired `ℓ_b`) by `(6 d + 4) · 16 (22 + 32 α)(d - 1) L³ r · L⁴ · e^{2ρ}`.

## The jet kernel of the raw Wilson Hessian

`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_traceForce_cubicRemainder_jet`: the
whole raw `N₀″` (rs103 (5.9), (6.5)). The Hessian of the holomorphic cubic remainder `N` splits as
`D²N = D²Q + D²C + D²F` (`fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq`); the kernel
`G = G_F + (G_Q + G_C) ⊕ 0` (flat jet kernel plus the quartic and curvature-cubic value kernels
extended by zero to the gradient inputs) acts on the jet of `u` as the force of `D²N(Y)` and is
two-sided bounded by `(d - 1) L³ ((6 d + 4) · 16 (22 + 32 α) L⁴ r + 32 α r + 64 r² e^{4r}) e^{2ρ}`
(`Matrix.IsKernelBounded.add`, `Matrix.IsKernelBounded.sumElim_zero`, `traceForce_add`,
`Matrix.add_measuredApply`).

## Divergences from rs103 and CMP 102b

The jet-kernel constant is ours (rs103 prints no constant for the jet realization; its (5.6), (5.9)
are row bounds). The paired line pays `(ℓ_l / ℓ_b)⁴ ≤ L⁴` beyond the `L³` of the row bound. The
torus side `n ≥ 3` is used only to make the star links distinct. The kernel acts on the jet of
a direction `u` of the chart variable; its composition with the jet of `Φ′` (rs103 (6.5),
`G₂ = N₀″(Φ) P`, needing a bound of `∇Φ′`), the exterior reads of the source chart (rs77 §6.1),
`C″`, `C‴` and the nonlocal factors `H`, `d` of (6.6) are not built here.

All results are auxiliary toward CMP 102b (189) (T. Bałaban, CMP 102 (1985), 277), NOT the source
statement (Divergences row CMP102b-P4-C4).
-/

@[expose] public section

namespace Matrix

variable {I K V E : Type*} [Fintype K] [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A map of fields read row by row through lifts of a jet factors through the jet**: if
`Φ (R_x (j u))(x) = Φ u (x)` for every row `x` and field `u`, then `Φ u` is the measured action on
the jet `j u` of the operator-valued kernel of `g ↦ (x ↦ Φ (R_x g)(x))`. -/
theorem measuredApply_measuredKernelOfCLM_pi_comp {μ : K → ℝ} (hμ : ∀ k, μ k ≠ 0)
    (Φ : E →L[ℝ] (I → V)) (R : I → (K → V) →L[ℝ] E) (j : E → K → V)
    (hR : ∀ x u, Φ (R x (j u)) x = Φ u x) (u : E) :
    measuredApply μ (measuredKernelOfCLM μ (ContinuousLinearMap.pi fun x ↦
      (ContinuousLinearMap.proj x).comp (Φ.comp (R x)))) (j u) = Φ u := by
  rw [measuredApply_measuredKernelOfCLM hμ]
  funext x
  exact hR x u

/-- **A kernel on values extended by zero to jets is two-sided bounded by the same constant**:
for a kernel `T` on the inputs `J`, the kernel on `J ⊕ K` equal to `T` on `inl` and to `0` on
`inr` (measures, positions and normalizers extended by `Sum.elim`) has the same two lines. The
value kernels of the raw Wilson Hessian thus live on the covariant jet space with their bounds. -/
theorem IsKernelBounded.sumElim_zero {I J K' P R : Type*} [Fintype I] [Fintype J] [Fintype K']
    [PseudoMetricSpace P] [NormedRing R] [NormedAlgebra ℝ R] {ρ : ℝ} {pI : I → P} {pJ : J → P}
    {pK : K' → P} {μI : I → ℝ} {μJ : J → ℝ} {μK : K' → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    {WK WKs : K' → ℝ} {T : Matrix I J R} {c : NNReal}
    (h : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs T c) :
    IsKernelBounded ρ pI (Sum.elim pJ pK) μI (Sum.elim μJ μK) WI WIs (Sum.elim WJ WK)
      (Sum.elim WJs WKs) (of fun x j ↦ Sum.elim (T x) 0 j) c := by
  constructor
  · refine weightedRowNorm_le_iff.2 fun x ↦ ?_
    rw [Fintype.sum_sum_type]
    have h0 : ∑ k : K', expWeight ρ (fun x z ↦ dist (pI x) (Sum.elim pJ pK z)) x (Sum.inr k) *
        ‖forwardKernel (Sum.elim μJ μK) WI (Sum.elim WJ WK)
          (of fun x j ↦ Sum.elim (T x) 0 j) x (Sum.inr k)‖₊ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [forwardKernel]
    rw [h0, add_zero]
    exact (weightedRowNorm_le_iff.1 h.1) x
  · refine weightedColNorm_le_iff.2 fun j ↦ ?_
    rcases j with z | k
    · exact (weightedColNorm_le_iff.1 h.2) z
    · exact (Finset.sum_eq_zero fun x _ ↦ by simp [pairedKernel]).trans_le c.2

/-- **The measured action of a value kernel extended by zero to jets** reads the values only. -/
theorem measuredApply_sumElim_zero {I J K' V : Type*} [Fintype J] [Fintype K']
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μJ : J → ℝ) (μK : K' → ℝ)
    (T : Matrix I J (V →L[ℝ] V)) (u : J → V) (g : K' → V) :
    measuredApply (Sum.elim μJ μK) (of fun x j ↦ Sum.elim (T x) 0 j) (Sum.elim u g) =
      measuredApply μJ T u := by
  funext x
  simp only [measuredApply_apply_eq_sum_apply, Fintype.sum_sum_type, of_apply, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, _root_.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]

end Matrix

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The links of the star of `(x, μ)`**: `(x, μ)` (index `none`) and, for each direction `ν`,
`(x ± e ν, μ)`, `(x, ν)`, `(x + e μ, ν)`, `(x - e ν, ν)`, `(x - e ν + e μ, ν)` (index
`some (ν, i)`): for `ν ≠ μ` the links of the two plaquettes through `(x, μ)` in the plane
`(μ, ν)`. -/
def starLink (x : X) (μ : ι) : Option (ι × Fin 6) → LatticeLink X ι
  | none => ⟨x, μ⟩
  | some (ν, i) => ![⟨x + e ν, μ⟩, ⟨x - e ν, μ⟩, ⟨x, ν⟩, ⟨x + e μ, ν⟩, ⟨x - e ν, ν⟩,
      ⟨x - e ν + e μ, ν⟩] i

/-- The indices of the star of a link in direction `μ`: `none` and `some (ν, i)`, `ν ≠ μ`. -/
def starIndex [Fintype ι] [DecidableEq ι] (μ : ι) : Finset (Option (ι × Fin 6)) :=
  Finset.univ.filter fun t ↦ t.map Prod.fst ≠ some μ

theorem mem_starIndex [Fintype ι] [DecidableEq ι] {μ : ι} {t : Option (ι × Fin 6)} :
    t ∈ starIndex μ ↔ ∀ q ∈ t, q.1 ≠ μ := by
  rcases t with _ | ⟨ν, i⟩ <;> simp [starIndex]

theorem some_mem_starIndex [Fintype ι] [DecidableEq ι] {μ ν : ι} {i : Fin 6} :
    some (ν, i) ∈ starIndex μ ↔ ν ≠ μ := by
  simp [starIndex]

theorem none_mem_starIndex [Fintype ι] [DecidableEq ι] (μ : ι) : none ∈ starIndex μ := by
  simp [starIndex]

/-- **The star links are distinct** when `e` is injective, `e ν ≠ 0` and `e ν + e ν' ≠ 0` (on
`(ℤ/n)^d` with the unit vectors: `n ≥ 3`). -/
theorem injOn_starLink [Fintype ι] [DecidableEq ι] (he : Function.Injective e)
    (he0 : ∀ ν, e ν ≠ 0) (he2 : ∀ ν ν', e ν + e ν' ≠ 0) (x : X) (μ : ι) :
    Set.InjOn (starLink e x μ) (starIndex μ) := by
  have H1 (a b : X) (h : x + a = x - b) : a + b = 0 :=
    add_left_cancel (a := x) (by rw [add_zero, ← add_assoc, h, sub_add_cancel])
  have H2 (a b : X) (h : x - a = x + b) : b + a = 0 := H1 b a h.symm
  have H3 (a : X) (h : x = x - a) : a = 0 := by simpa using H1 0 a (by rwa [add_zero])
  have H4 (a b : X) (h : x - a + b = x) : b = a :=
    calc b = x - a + b - x + a := by abel
      _ = a := by rw [h]; abel
  have H5 (a b : X) (h : x = x - a + b) : b = a := H4 a b h.symm
  have H6 (a b : X) (h : x - a = x - a + b) : b = 0 :=
    calc b = x - a + b - (x - a) := by abel
      _ = 0 := by rw [← h]; abel
  have H7 (a b : X) (h : x - a + b = x - a) : b = 0 := H6 a b h.symm
  rintro (_ | ⟨ν, i⟩) ht (_ | ⟨ν', i'⟩) ht' h
  · rfl
  all_goals (try simp only [Finset.mem_coe, some_mem_starIndex] at ht)
  all_goals (try simp only [Finset.mem_coe, some_mem_starIndex] at ht')
  all_goals (try fin_cases i) <;> (try fin_cases i')
  all_goals (try simp only [starLink, Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk,
    Fin.zero_eta, LatticeLink.mk.injEq, Matrix.cons_val, Matrix.cons_val_one,
    Matrix.cons_val_zero, Nat.reduceAdd, Nat.succ_eq_add_one, Option.some.injEq, Prod.mk.injEq,
    add_eq_left, add_left_inj, add_right_inj, and_false, and_true, left_eq_add, one_ne_zero,
    reduceCtorEq, sub_eq_self, sub_right_inj, true_and, zero_ne_one] at h ⊢)
  all_goals first
    | exact h | exact h.2 | exact he h
    | exact ht h | exact ht' h.symm | exact ht h.2 | exact ht' h.2.symm
    | exact he0 _ h | exact he0 _ h.1 | exact he0 _ (H3 _ h) | exact he0 _ (H3 _ h.1)
    | exact he2 _ _ (H1 _ _ h) | exact he2 _ _ (H1 _ _ h.1) | exact he2 _ _ (H2 _ _ h)
    | exact he2 _ _ (H2 _ _ h.1) | exact ht' (he (H5 _ _ h.1)).symm
    | exact ht (he (H4 _ _ h.1)).symm
    | (obtain ⟨h1, rfl⟩ := h; first | exact he0 _ (H6 _ _ h1) | exact he0 _ (H7 _ _ h1))

theorem unitaryConj_unitaryConj_inv (u : unitary A) (z : A) :
    unitaryConj u (unitaryConj u⁻¹ z) = z := by
  simpa using unitaryConj_inv_unitaryConj u⁻¹ z

/-- **The coefficients of the star lift of a covariant jet** at spacing `η`: on a jet `g` (values
`g (inl l)`, covariant gradients `g (inr (l, ν))`), the value read at each star link, transporting
the values at `(x, μ)` and `(x, ν)` along the tree of the covariant differences
`(x, μ) → (x ± e ν, μ)`, `(x, ν) → (x + e μ, ν)`, `(x, ν) → (x - e ν, ν) → (x - e ν + e μ, ν)`. -/
noncomputable def starJetCoeff (η : ℝ) (x : X) (μ : ι) :
    Option (ι × Fin 6) → ((LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) →L[ℝ] A
  | none => ContinuousLinearMap.proj (Sum.inl ⟨x, μ⟩)
  | some (ν, i) => ![
      (unitaryConj (W ⟨x, ν⟩)⁻¹).comp (ContinuousLinearMap.proj (Sum.inl ⟨x, μ⟩) +
        η • ContinuousLinearMap.proj (Sum.inr (⟨x, μ⟩, ν))),
      (unitaryConj (W ⟨x - e ν, ν⟩)).comp (ContinuousLinearMap.proj (Sum.inl ⟨x, μ⟩)) -
        η • ContinuousLinearMap.proj (Sum.inr (⟨x - e ν, μ⟩, ν)),
      ContinuousLinearMap.proj (Sum.inl ⟨x, ν⟩),
      (unitaryConj (W ⟨x, μ⟩)⁻¹).comp (ContinuousLinearMap.proj (Sum.inl ⟨x, ν⟩) +
        η • ContinuousLinearMap.proj (Sum.inr (⟨x, ν⟩, μ))),
      (unitaryConj (W ⟨x - e ν, ν⟩)).comp (ContinuousLinearMap.proj (Sum.inl ⟨x, ν⟩)) -
        η • ContinuousLinearMap.proj (Sum.inr (⟨x - e ν, ν⟩, ν)),
      (unitaryConj (W ⟨x - e ν, μ⟩)⁻¹).comp ((unitaryConj (W ⟨x - e ν, ν⟩)).comp
        (ContinuousLinearMap.proj (Sum.inl ⟨x, ν⟩)) -
          η • ContinuousLinearMap.proj (Sum.inr (⟨x - e ν, ν⟩, ν)) +
          η • ContinuousLinearMap.proj (Sum.inr (⟨x - e ν, ν⟩, μ)))] i

/-- **The star lift of a covariant jet**: the field `∑_t δ_{l_t} c_t(g)` over the star of
`(x, μ)` (`starLink`, `starJetCoeff`). On the jet of a field it is that field on the star
(`starJetLift_jet_apply`); its covariant differences along the tree are the gradients of the jet
(`starJetLift_read`). -/
noncomputable def starJetLift [Fintype ι] [DecidableEq ι] [DecidableEq X] (η : ℝ) (x : X) (μ : ι) :
    ((LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) →L[ℝ] (LatticeLink X ι → A) :=
  ∑ t ∈ starIndex μ, (ContinuousLinearMap.single ℝ (fun _ : LatticeLink X ι ↦ A)
    (starLink e x μ t)).comp (starJetCoeff e W η x μ t)

section Star

variable [Fintype ι] [DecidableEq ι] [DecidableEq X]

theorem starJetLift_apply (η : ℝ) (x : X) (μ : ι)
    (g : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) (l : LatticeLink X ι) :
    starJetLift e W η x μ g l = ∑ t ∈ starIndex μ,
      Pi.single (M := fun _ : LatticeLink X ι ↦ A) (starLink e x μ t)
        (starJetCoeff e W η x μ t g) l := by
  simp only [starJetLift, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- The star lift at a star link is its coefficient, when the star links are distinct. -/
theorem starJetLift_apply_starLink {η : ℝ} {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ)) {t : Option (ι × Fin 6)}
    (ht : t ∈ starIndex μ) (g : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) :
    starJetLift e W η x μ g (starLink e x μ t) = starJetCoeff e W η x μ t g := by
  rw [starJetLift_apply, Finset.sum_eq_single t]
  · exact Pi.single_eq_same _ _
  · intro t' ht' hne
    exact Pi.single_eq_of_ne (fun h ↦ hne (hinj ht ht' h).symm) _
  · exact fun h ↦ absurd ht h

/-- The star lift vanishes off the star. -/
theorem starJetLift_apply_eq_zero {η : ℝ} {x : X} {μ : ι} {l : LatticeLink X ι}
    (hl : ∀ t ∈ starIndex μ, starLink e x μ t ≠ l)
    (g : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) :
    starJetLift e W η x μ g l = 0 := by
  rw [starJetLift_apply]
  exact Finset.sum_eq_zero fun t ht ↦ Pi.single_eq_of_ne (Ne.symm (hl t ht)) _

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
/-- **The star coefficients read a field back from its covariant jet** at spacing `η ≠ 0`: on the
jet `(u, ∇^η_W u)` (`covariantGrad`) the coefficient of each star link is the value of `u` there
(`smul_covariantGrad`, `unitaryConj_inv_unitaryConj`). -/
theorem starJetCoeff_jet {η : ℝ} (hη : η ≠ 0) (u : LatticeLink X ι → A) (x : X) (μ : ι)
    (t : Option (ι × Fin 6)) :
    starJetCoeff e W η x μ t (Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1) =
      u (starLink e x μ t) := by
  have hg (l : LatticeLink X ι) (ν : ι) : η • covariantGrad e η W u ν l =
      unitaryConj (W ⟨l.site, ν⟩) (u ⟨l.site + e ν, l.dir⟩) - u l :=
    smul_covariantGrad e hη W u ν l
  rcases t with _ | ⟨ν, i⟩
  · rfl
  fin_cases i <;> simp only [starJetCoeff, starLink, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, Sum.elim_inl, Sum.elim_inr]
  · rw [hg, add_sub_cancel, unitaryConj_inv_unitaryConj]
  · rw [hg, sub_add_cancel, sub_sub_cancel]
  · rw [hg, add_sub_cancel, unitaryConj_inv_unitaryConj]
  · rw [hg, sub_add_cancel, sub_sub_cancel]
  · rw [hg, hg, sub_add_cancel, sub_sub_cancel, add_sub_cancel, unitaryConj_inv_unitaryConj]

/-- **The star lift of the jet of a field is the field on the star**. -/
theorem starJetLift_jet_apply {η : ℝ} (hη : η ≠ 0) {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ)) (u : LatticeLink X ι → A)
    {t : Option (ι × Fin 6)} (ht : t ∈ starIndex μ) :
    starJetLift e W η x μ (Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1) (starLink e x μ t) =
      u (starLink e x μ t) :=
  (starJetLift_apply_starLink e W hinj ht _).trans (starJetCoeff_jet e W hη u x μ t)

/-- **The covariant differences along the star tree**: `((x, μ), ν)`, `((x - e ν, μ), ν)`,
`((x, ν), μ)`, `((x - e ν, ν), ν)`, `((x - e ν, ν), μ)` for `ν ≠ μ`, the differences read by the
flat-cubic stencil (`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le`). -/
def starReads (x : X) (μ : ι) : Finset (LatticeLink X ι × ι) :=
  (Finset.univ.filter (· ≠ μ)).biUnion fun ν ↦
    {(⟨x, μ⟩, ν), (⟨x - e ν, μ⟩, ν), (⟨x, ν⟩, μ), (⟨x - e ν, ν⟩, ν), (⟨x - e ν, ν⟩, μ)}

/-- **The star lift has the gradients of the jet along the tree**: at a difference read by the
stencil, `W(y, ν) R(g)(y + e ν, κ) W(y, ν)⋆ - R(g)(y, κ) = η g ((y, κ), ν)`. -/
theorem starJetLift_read {η : ℝ} {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ)) {k : LatticeLink X ι × ι}
    (hk : k ∈ starReads e x μ) (g : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) :
    unitaryConj (W ⟨k.1.site, k.2⟩) (starJetLift e W η x μ g ⟨k.1.site + e k.2, k.1.dir⟩) -
      starJetLift e W η x μ g k.1 = η • g (Sum.inr k) := by
  simp only [starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hk
  obtain ⟨ν, hν, hk⟩ := hk
  have hs (i : Fin 6) := starJetLift_apply_starLink e W (η := η) hinj
    (t := some (ν, i)) (some_mem_starIndex.2 hν) g
  have h0 := starJetLift_apply_starLink e W (η := η) hinj (none_mem_starIndex μ) g
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  have h₃ := hs 3
  have h₄ := hs 4
  have h₅ := hs 5
  simp only [starLink, starJetCoeff, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply] at h0 h₀ h₁ h₂ h₃ h₄ h₅
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> dsimp only
  · rw [h₀, h0, unitaryConj_unitaryConj_inv, add_sub_cancel_left]
  · rw [sub_add_cancel, h₁, h0, sub_sub_cancel]
  · rw [h₃, h₂, unitaryConj_unitaryConj_inv, add_sub_cancel_left]
  · rw [sub_add_cancel, h₂, h₄, sub_sub_cancel]
  · rw [h₅, h₄, unitaryConj_unitaryConj_inv, add_sub_cancel_left]

/-- The star lift is bounded by its coefficients. -/
theorem norm_starJetLift_apply_le {η : ℝ} {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ))
    {g : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ starIndex μ, ‖starJetCoeff e W η x μ t g‖ ≤ C) (l : LatticeLink X ι) :
    ‖starJetLift e W η x μ g l‖ ≤ C := by
  by_cases h : ∃ t ∈ starIndex μ, starLink e x μ t = l
  · obtain ⟨t, ht, rfl⟩ := h
    rw [starJetLift_apply_starLink e W hinj ht]
    exact hC t ht
  · push Not at h
    rw [starJetLift_apply_eq_zero e W h, norm_zero]
    exact hC0

omit [Fintype ι] in
/-- A star coefficient of a value jet `δ_{inl l} w` has norm at most `‖w‖`. -/
theorem norm_starJetCoeff_single_inl_le (η : ℝ) (x : X) (μ : ι) (t : Option (ι × Fin 6))
    (l : LatticeLink X ι) (w : A) :
    ‖starJetCoeff e W η x μ t (Pi.single (Sum.inl l) w)‖ ≤ ‖w‖ := by
  have hb (l' : LatticeLink X ι) : ‖(Pi.single (Sum.inl l) w :
      (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) (Sum.inl l')‖ ≤ ‖w‖ := by
    rw [Pi.single_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg w
  have hz (k : LatticeLink X ι × ι) : (Pi.single (Sum.inl l) w :
      (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) (Sum.inr k) = 0 :=
    Pi.single_eq_of_ne Sum.inr_ne_inl _
  rcases t with _ | ⟨ν, i⟩
  · exact hb _
  fin_cases i <;> simp only [starJetCoeff, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, hz, smul_zero, add_zero, sub_zero, norm_unitaryConj_apply]
  all_goals exact hb _

omit [Fintype ι] in
/-- A star coefficient of a gradient jet `δ_{inr k} w` has norm at most `|η| ‖w‖`. -/
theorem norm_starJetCoeff_single_inr_le (η : ℝ) (x : X) {μ : ι} {t : Option (ι × Fin 6)}
    (ht : ∀ q ∈ t, q.1 ≠ μ) (k : LatticeLink X ι × ι) (w : A) :
    ‖starJetCoeff e W η x μ t (Pi.single (Sum.inr k) w)‖ ≤ |η| * ‖w‖ := by
  have hb (k' : LatticeLink X ι × ι) : ‖η • (Pi.single (Sum.inr k) w :
      (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) (Sum.inr k')‖ ≤ |η| * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, Pi.single_apply]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, mul_zero]; positivity
  have hz (l : LatticeLink X ι) : (Pi.single (Sum.inr k) w :
      (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) (Sum.inl l) = 0 :=
    Pi.single_eq_of_ne Sum.inl_ne_inr _
  rcases t with _ | ⟨ν, i⟩
  · simp only [starJetCoeff, ContinuousLinearMap.proj_apply, hz, norm_zero]
    positivity
  have hν : ν ≠ μ := ht (ν, i) rfl
  fin_cases i <;> simp only [starJetCoeff, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, hz, map_zero, zero_add, zero_sub, norm_neg,
    norm_unitaryConj_apply, norm_zero]
  all_goals try exact hb _
  all_goals try positivity
  · by_cases h₁ : (⟨x - e ν, ν⟩, ν) = k
    · have h₂ : (⟨x - e ν, ν⟩, μ) ≠ k := fun h ↦ hν (congrArg Prod.snd (h₁.trans h.symm))
      rw [Pi.single_eq_of_ne (Sum.inr_injective.ne h₂), smul_zero, add_zero, norm_neg]
      exact hb _
    · rw [Pi.single_eq_of_ne (Sum.inr_injective.ne h₁), smul_zero, neg_zero, zero_add]
      exact hb _

omit [DecidableEq X] in
/-- The five star differences in the plane `(μ, ν)`, `ν ≠ μ`. -/
theorem mem_starReads_of_ne [DecidableEq X] {ν μ : ι} (hν : ν ≠ μ) (x : X) :
    (⟨x, μ⟩, ν) ∈ starReads e x μ ∧ (⟨x - e ν, μ⟩, ν) ∈ starReads e x μ ∧
      (⟨x, ν⟩, μ) ∈ starReads e x μ ∧ (⟨x - e ν, ν⟩, ν) ∈ starReads e x μ ∧
      (⟨x - e ν, ν⟩, μ) ∈ starReads e x μ := by
  simp only [starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩,
    ⟨ν, hν, by simp⟩⟩

/-- **The jet entries read by the star lift of `(x, μ)`**: the values at `(x, μ)` and `(x, ν)`,
`ν ≠ μ`, and the gradients at the star differences (`starReads`). -/
def starJetSupport (x : X) (μ : ι) : Finset (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) :=
  insert (Sum.inl ⟨x, μ⟩) (((Finset.univ.filter (· ≠ μ)).image fun ν ↦ Sum.inl ⟨x, ν⟩) ∪
    (starReads e x μ).image Sum.inr)

/-- **The star lift does not read a jet entry off its support**. -/
theorem starJetLift_single_eq_zero {η : ℝ} {x : X} {μ : ι}
    {j : LatticeLink X ι ⊕ (LatticeLink X ι × ι)} (hj : j ∉ starJetSupport e x μ) (w : A) :
    starJetLift e W η x μ (Pi.single j w) = 0 := by
  have hz (j' : LatticeLink X ι ⊕ (LatticeLink X ι × ι)) (hj' : j' ∈ starJetSupport e x μ) :
      (Pi.single j w : (LatticeLink X ι ⊕ (LatticeLink X ι × ι)) → A) j' = 0 :=
    Pi.single_eq_of_ne (fun h : j' = j ↦ hj (h ▸ hj')) _
  have hr (k : LatticeLink X ι × ι) (hk : k ∈ starReads e x μ) :
      (Sum.inr k : LatticeLink X ι ⊕ (LatticeLink X ι × ι)) ∈ starJetSupport e x μ :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  funext l
  rw [starJetLift_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  suffices h : starJetCoeff e W η x μ t (Pi.single j w) = 0 by rw [h, Pi.single_zero, Pi.zero_apply]
  rcases t with _ | ⟨ν, i⟩
  · exact hz _ (Finset.mem_insert_self _ _)
  have hν := some_mem_starIndex.1 ht
  obtain ⟨r1, r2, r3, r4, r5⟩ := mem_starReads_of_ne e hν x
  have m2 : (Sum.inl ⟨x, ν⟩ : LatticeLink X ι ⊕ (LatticeLink X ι × ι)) ∈ starJetSupport e x μ :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨ν, Finset.mem_filter.2 ⟨Finset.mem_univ _, hν⟩, rfl⟩))
  fin_cases i <;> simp only [starJetCoeff, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, hz _ (Finset.mem_insert_self _ _), hz _ m2, hz _ (hr _ r1),
    hz _ (hr _ r2), hz _ (hr _ r3), hz _ (hr _ r4), hz _ (hr _ r5), smul_zero, add_zero,
    sub_zero, map_zero]

omit [DecidableEq X] in
/-- **The jet entries read by the star lift sit on star links**: the link of a value entry, and
the base link of a gradient entry, of `starJetSupport` is a star link. -/
theorem exists_starLink_eq_of_mem_starJetSupport [DecidableEq X] {x : X} {μ : ι}
    {j : LatticeLink X ι ⊕ (LatticeLink X ι × ι)} (hj : j ∈ starJetSupport e x μ) :
    ∃ t ∈ starIndex μ, starLink e x μ t = Sum.elim id Prod.fst j := by
  simp only [starJetSupport, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases hj with rfl | ⟨ν, hν, rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨none, none_mem_starIndex μ, rfl⟩
  · exact ⟨some (ν, 2), some_mem_starIndex.2 hν, rfl⟩
  · simp only [starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hk
    obtain ⟨ν, hν, hk⟩ := hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨none, none_mem_starIndex μ, rfl⟩
    · exact ⟨some (ν, 1), some_mem_starIndex.2 hν, rfl⟩
    · exact ⟨some (ν, 2), some_mem_starIndex.2 hν, rfl⟩
    · exact ⟨some (ν, 4), some_mem_starIndex.2 hν, rfl⟩
    · exact ⟨some (ν, 4), some_mem_starIndex.2 hν, rfl⟩

omit [DecidableEq X] in
/-- **The star of a link reads at most `6 d + 1` jet entries**. -/
theorem card_starJetSupport_le [DecidableEq X] (x : X) (μ : ι) :
    (starJetSupport e x μ).card ≤ 6 * Fintype.card ι + 1 := by
  have h5 (a b c d f : LatticeLink X ι × ι) : ({a, b, c, d, f} : Finset _).card ≤ 5 := by
    have := Finset.card_insert_le a {b, c, d, f}
    have := Finset.card_insert_le b {c, d, f}
    have := Finset.card_insert_le c {d, f}
    have := Finset.card_insert_le d {f}
    rw [Finset.card_singleton] at *
    omega
  have hR : (starReads e x μ).card ≤ 5 * Fintype.card ι :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun ν _ ↦ h5 _ _ _ _ _).trans (by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left 5 (Finset.card_filter_le _ _)))
  have hV : ((Finset.univ.filter (· ≠ μ)).image fun ν ↦
      (Sum.inl ⟨x, ν⟩ : LatticeLink X ι ⊕ (LatticeLink X ι × ι))).card ≤ Fintype.card ι :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_union_le ((Finset.univ.filter (· ≠ μ)).image fun ν ↦
      (Sum.inl ⟨x, ν⟩ : LatticeLink X ι ⊕ (LatticeLink X ι × ι))) ((starReads e x μ).image Sum.inr)
  have := (Finset.card_image_le (s := starReads e x μ) (f := Sum.inr (α := LatticeLink X ι)))
  omega

variable [Fintype X]

omit [Fintype X] in
/-- **A jet entry is read by the stars of at most `d + 3` links**: a value entry at `(y, κ)` by
the links at `y`; a gradient entry at `((y, κ), κ')` by `(y, κ)`, `(y + e κ', κ)`, `(y, κ')` and
the links at `y + e κ`. -/
theorem exists_card_le_of_mem_starJetSupport (j : LatticeLink X ι ⊕ (LatticeLink X ι × ι)) :
    ∃ E : Finset (LatticeLink X ι), E.card ≤ Fintype.card ι + 3 ∧
      ∀ b : LatticeLink X ι, j ∈ starJetSupport e b.site b.dir → b ∈ E := by
  rcases j with ⟨y, κ⟩ | ⟨⟨y, κ⟩, κ'⟩
  · refine ⟨(Finset.univ : Finset ι).image fun μ ↦ (⟨y, μ⟩ : LatticeLink X ι),
      Finset.card_image_le.trans (by simp), fun b hb ↦ ?_⟩
    obtain ⟨x, μ⟩ := b
    simp only [starJetSupport, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, reduceCtorEq, and_false,
      exists_false, or_false, LatticeLink.mk.injEq] at hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and, LatticeLink.mk.injEq]
    rcases hb with ⟨rfl, rfl⟩ | ⟨ν, -, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  · refine ⟨{⟨y, κ⟩, ⟨y + e κ', κ⟩, ⟨y, κ'⟩} ∪
      (Finset.univ : Finset ι).image fun μ ↦ (⟨y + e κ, μ⟩ : LatticeLink X ι), ?_,
      fun b hb ↦ ?_⟩
    · have h3 := Finset.card_le_three (a := (⟨y, κ⟩ : LatticeLink X ι)) (b := ⟨y + e κ', κ⟩)
        (c := ⟨y, κ'⟩)
      have hi := Finset.card_image_le (s := (Finset.univ : Finset ι))
        (f := fun μ ↦ (⟨y + e κ, μ⟩ : LatticeLink X ι))
      rw [Finset.card_univ] at hi
      have := Finset.card_union_le ({⟨y, κ⟩, ⟨y + e κ', κ⟩, ⟨y, κ'⟩} : Finset (LatticeLink X ι))
        ((Finset.univ : Finset ι).image fun μ ↦ (⟨y + e κ, μ⟩ : LatticeLink X ι))
      omega
    · obtain ⟨x, μ⟩ := b
      simp only [starJetSupport, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right,
        starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq, LatticeLink.mk.injEq] at hb
      obtain ⟨ν, -, hb⟩ := hb
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, LatticeLink.mk.injEq]
      rcases hb with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
        ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · simp
      · simp
      · simp
      · exact Or.inr ⟨μ, by simp⟩
      · exact Or.inr ⟨κ', by simp⟩

omit [DecidableEq ι] [DecidableEq X] in
/-- **The covariant jet norm is monotone in its weights**. -/
theorem norm_ofFun_covariantGradScaling_le_of_le {v v₁ : LatticeLink X ι → ℝ} (hv : ∀ l, 0 < v l)
    (hv₁ : ∀ l, 0 < v₁ l) {w' w'₁ : LatticeLink X ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hw'₁ : ∀ k, 0 ≤ w'₁ k) (hvv : ∀ l, v l ≤ v₁ l) (hww : ∀ k, w' k ≤ w'₁ k)
    (Y : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling e W v hv w' hw') Y‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling e W v₁ hv₁ w'₁ hw'₁) Y‖ := by
  rw [ScaledSup.norm_le_iff (norm_nonneg _)]
  exact ⟨fun l ↦ (mul_le_mul_of_nonneg_right (hvv l) (norm_nonneg _)).trans
      (weight_mul_norm_le_covariantGradScaling e W hv₁ hw'₁ Y l),
    fun k ↦ (mul_le_mul_of_nonneg_right (hww k) (norm_nonneg _)).trans
      (derWeight_mul_norm_le_covariantGradScaling e W hv₁ hw'₁ Y k.1 k.2)⟩

/-- **The star lift of a value jet in a star jet norm**: in the covariant jet norm
(`covariantGradScaling`) with value weights `v ≤ s` and difference weights `w'` vanishing off the
tree (`starReads`), the star lift of `δ_{inl l} w` has norm at most `s ‖w‖`: its values are
unitary transports of `w` or zero and its tree differences vanish (`starJetLift_read`). -/
theorem norm_ofFun_starJetLift_single_inl_le {η s : ℝ} (hs : 0 ≤ s) {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ)) {v : LatticeLink X ι → ℝ}
    (hv : ∀ l, 0 < v l) (hvs : ∀ l, v l ≤ s) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (hw'0 : ∀ k ∉ starReads e x μ, w' k = 0) (l : LatticeLink X ι)
    (w : A) :
    ‖ScaledSup.ofFun (covariantGradScaling (A := A) e W v hv w' hw')
      (starJetLift e W η x μ (Pi.single (Sum.inl l) w))‖ ≤ s * ‖w‖ := by
  rw [ScaledSup.norm_le_iff (by positivity)]
  refine ⟨fun l' ↦ ?_, fun k ↦ ?_⟩
  · exact mul_le_mul (hvs l') (norm_starJetLift_apply_le e W hinj (norm_nonneg w)
      (fun t _ ↦ norm_starJetCoeff_single_inl_le e W η x μ t l w) l') (norm_nonneg _) hs
  · change w' k * ‖unitaryConj (W ⟨k.1.site, k.2⟩) (starJetLift e W η x μ
      (Pi.single (Sum.inl l) w) ⟨k.1.site + e k.2, k.1.dir⟩) -
        starJetLift e W η x μ (Pi.single (Sum.inl l) w) k.1‖ ≤ _
    by_cases hk : k ∈ starReads e x μ
    · rw [starJetLift_read e W hinj hk, Pi.single_eq_of_ne Sum.inr_ne_inl, smul_zero, norm_zero,
        mul_zero]
      positivity
    · rw [hw'0 k hk, zero_mul]
      positivity

/-- **The star lift of a gradient jet in a star jet norm**: with value weights `v ≤ s`, difference
weights `w' ≤ s²` and `1 ≤ s`, the star lift of `δ_{inr k} w` has norm at most `s² |η| ‖w‖`: its
values are at most `|η| ‖w‖` (`norm_starJetCoeff_single_inr_le`) and its tree differences are
`η δ_{inr k} w` (`starJetLift_read`). -/
theorem norm_ofFun_starJetLift_single_inr_le {η s : ℝ} (hs : 1 ≤ s) {x : X} {μ : ι}
    (hinj : Set.InjOn (starLink e x μ) (starIndex μ)) {v : LatticeLink X ι → ℝ}
    (hv : ∀ l, 0 < v l) (hvs : ∀ l, v l ≤ s) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (hw's : ∀ k, w' k ≤ s ^ 2) (hw'0 : ∀ k ∉ starReads e x μ, w' k = 0)
    (k₀ : LatticeLink X ι × ι) (w : A) :
    ‖ScaledSup.ofFun (covariantGradScaling (A := A) e W v hv w' hw')
      (starJetLift e W η x μ (Pi.single (Sum.inr k₀) w))‖ ≤ s ^ 2 * (|η| * ‖w‖) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hηw : 0 ≤ |η| * ‖w‖ := by positivity
  rw [ScaledSup.norm_le_iff (by positivity)]
  refine ⟨fun l' ↦ ?_, fun k ↦ ?_⟩
  · refine (mul_le_mul (hvs l') (norm_starJetLift_apply_le e W hinj hηw
      (fun t ht ↦ norm_starJetCoeff_single_inr_le e W η x
        (fun q hq ↦ (mem_starIndex.1 ht) q hq) k₀ w) l') (norm_nonneg _) hs0).trans ?_
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hs two_ne_zero) hηw
  · change w' k * ‖unitaryConj (W ⟨k.1.site, k.2⟩) (starJetLift e W η x μ
      (Pi.single (Sum.inr k₀) w) ⟨k.1.site + e k.2, k.1.dir⟩) -
        starJetLift e W η x μ (Pi.single (Sum.inr k₀) w) k.1‖ ≤ _
    by_cases hk : k ∈ starReads e x μ
    · rw [starJetLift_read e W hinj hk, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hw's k) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg η))
        (by positivity) (by positivity)
      rw [Pi.single_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg w
    · rw [hw'0 k hk, zero_mul]
      positivity

end Star

section Plaquette

variable [Fintype ι] [LinearOrder ι]

/-- **The links of a plaquette through `(x, μ)` are star links of `(x, μ)`**: such a plaquette is
`(x; μ, ν)`, `(x - e ν; μ, ν)` (`μ < ν`) or `(x; ν, μ)`, `(x - e ν; ν, μ)` (`ν < μ`). -/
theorem exists_starLink_eq_of_mem_pathLinks (p : LatticePlaquette X ι) {x : X} {μ : ι}
    (hb : (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p)) {l : LatticeLink X ι}
    (hl : l ∈ pathLinks e p.site (squareWord p)) : ∃ t ∈ starIndex μ, starLink e x μ t = l := by
  obtain ⟨y, d₁, d₂, h₁₂⟩ := p
  rw [pathLinks_squareWord] at hb hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, LatticeLink.mk.injEq] at hb hl
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨none, none_mem_starIndex _, rfl⟩
    · exact ⟨some (d₂, 3), some_mem_starIndex.2 h₁₂.ne', rfl⟩
    · exact ⟨some (d₂, 0), some_mem_starIndex.2 h₁₂.ne', rfl⟩
    · exact ⟨some (d₂, 2), some_mem_starIndex.2 h₁₂.ne', rfl⟩
  · rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨some (d₁, 4), some_mem_starIndex.2 h₁₂.ne, by simp [starLink]⟩
    · exact ⟨none, none_mem_starIndex _, rfl⟩
    · exact ⟨some (d₁, 5), some_mem_starIndex.2 h₁₂.ne, by simp [starLink]⟩
    · exact ⟨some (d₁, 1), some_mem_starIndex.2 h₁₂.ne, by simp [starLink]⟩
  · rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨some (d₂, 1), some_mem_starIndex.2 h₁₂.ne', by simp [starLink]⟩
    · exact ⟨some (d₂, 5), some_mem_starIndex.2 h₁₂.ne', by simp [starLink]⟩
    · exact ⟨none, none_mem_starIndex _, rfl⟩
    · exact ⟨some (d₂, 4), some_mem_starIndex.2 h₁₂.ne', by simp [starLink]⟩
  · rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨some (d₁, 2), some_mem_starIndex.2 h₁₂.ne, rfl⟩
    · exact ⟨some (d₁, 0), some_mem_starIndex.2 h₁₂.ne, rfl⟩
    · exact ⟨some (d₁, 3), some_mem_starIndex.2 h₁₂.ne, rfl⟩
    · exact ⟨none, none_mem_starIndex _, rfl⟩

/-- **The differences read on a plaquette through `(x, μ)` are star differences**: the pairs
`((p, dir₂), dir₁)`, `((p, dir₁), dir₂)` of the stencil of
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le` lie in `starReads`. -/
theorem mem_starReads_of_mem_pathLinks [DecidableEq X] (p : LatticePlaquette X ι) {x : X}
    {μ : ι} (hb : (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p)) :
    (⟨p.site, p.dir2⟩, p.dir1) ∈ starReads e x μ ∧
      (⟨p.site, p.dir1⟩, p.dir2) ∈ starReads e x μ := by
  obtain ⟨y, d₁, d₂, h₁₂⟩ := p
  rw [pathLinks_squareWord] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, LatticeLink.mk.injEq] at hb
  simp only [starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨d₂, h₁₂.ne', by simp⟩, ⟨d₂, h₁₂.ne', by simp⟩⟩
  · exact ⟨⟨d₁, h₁₂.ne, by simp⟩, ⟨d₁, h₁₂.ne, by simp⟩⟩
  · exact ⟨⟨d₂, h₁₂.ne', by simp⟩, ⟨d₂, h₁₂.ne', by simp⟩⟩
  · exact ⟨⟨d₁, h₁₂.ne, by simp⟩, ⟨d₁, h₁₂.ne, by simp⟩⟩

omit [Fintype ι] in
/-- **Every star link off `(x, μ)` lies on a plaquette through `(x, μ)`** (the converse of
`exists_starLink_eq_of_mem_pathLinks`). -/
theorem exists_mem_pathLinks_starLink (x : X) {μ ν : ι} (hν : ν ≠ μ) (i : Fin 6) :
    ∃ p : LatticePlaquette X ι, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) ∧
      starLink e x μ (some (ν, i)) ∈ pathLinks e p.site (squareWord p) := by
  rcases lt_or_gt_of_ne hν with h | h
  · fin_cases i
    · exact ⟨⟨x, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, ν, μ, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
  · fin_cases i
    · exact ⟨⟨x, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩
    · exact ⟨⟨x - e ν, μ, ν, h⟩, by rw [pathLinks_squareWord]; simp, by
        rw [pathLinks_squareWord]; simp [starLink]⟩

end Plaquette

end LatticeGauge

namespace LatticeGauge

open Multiscale NormedSpace

section FlatJet

open scoped Matrix.Norms.L2Operator

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] (e : ι → X) (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- The trace-dual force is additive in the bilinear form. -/
theorem traceForce_add {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (B₁ B₂ : E →L[ℂ] (I → Matrix n n ℂ) →L[ℂ] ℂ) :
    traceForce (B₁ + B₂) = traceForce B₁ + traceForce B₂ :=
  ContinuousLinearMap.ext fun k ↦ funext fun x ↦ by
    simp only [traceForce_apply, _root_.add_apply, Pi.add_apply, ContinuousLinearMap.add_comp,
      map_add]

/-- **A star-local complex Hessian force factors through the covariant jet**: if the complex
bilinear form `B` has `B f (δ_b z) = 0` whenever `f` vanishes on the star of `b` (`hB`), then on
a finite lattice with distinct star links the force `u ↦ traceForce B u` is the measured action
(measure `η^d`, `η ≠ 0`) on the covariant jet `(u, ∇^η_W u)` of the operator-valued kernel of
`g ↦ (b ↦ (traceForce B (R_b g))(b))`, `R_b` the star lift (`starJetLift_jet_apply`). -/
theorem measuredApply_traceForce_jet_of_local (he : Function.Injective e)
    (he0 : ∀ ν, e ν ≠ 0) (he2 : ∀ ν ν', e ν + e ν' ≠ 0) {η : ℝ} (hη : η ≠ 0)
    (B : (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] (LatticeLink X ι → Matrix n n ℂ) →L[ℂ] ℂ)
    (hB : ∀ (b : LatticeLink X ι) (f : LatticeLink X ι → Matrix n n ℂ) (z : Matrix n n ℂ),
      (∀ t ∈ starIndex b.dir, f (starLink e b.site b.dir t) = 0) → B f (Pi.single b z) = 0)
    (u : LatticeLink X ι → Matrix n n ℂ) :
    Matrix.measuredApply (fun _ : LatticeLink X ι ⊕ (LatticeLink X ι × ι) ↦ η ^ Fintype.card ι)
      (Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι)
        (ContinuousLinearMap.pi fun b : LatticeLink X ι ↦ (ContinuousLinearMap.proj b).comp
          (((traceForce B).restrictScalars ℝ).comp (starJetLift e W η b.site b.dir))))
      (Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1) = traceForce B u := by
  have hR (b : LatticeLink X ι) (u : LatticeLink X ι → Matrix n n ℂ) :
      ((traceForce B).restrictScalars ℝ) (starJetLift e W η b.site b.dir
        (Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1)) b =
      ((traceForce B).restrictScalars ℝ) u b := by
    rw [ContinuousLinearMap.coe_restrictScalars', ← sub_eq_zero, ← Pi.sub_apply, ← map_sub,
      traceForce_apply]
    refine (congrArg _ (ContinuousLinearMap.ext fun z ↦ hB b _ z fun t ht ↦ ?_)).trans
      (map_zero _)
    rw [Pi.sub_apply, starJetLift_jet_apply e W hη (injOn_starLink e he he0 he2 _ _) u ht,
      sub_self]
  have key := Matrix.measuredApply_measuredKernelOfCLM_pi_comp
    (μ := fun _ : LatticeLink X ι ⊕ (LatticeLink X ι × ι) ↦ η ^ Fintype.card ι)
    (fun _ ↦ pow_ne_zero _ hη) ((traceForce B).restrictScalars ℝ)
    (fun b ↦ starJetLift e W η b.site b.dir)
    (fun u ↦ Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1) hR u
  rwa [ContinuousLinearMap.coe_restrictScalars'] at key

/-- **The jet factorization of the complex flat-cubic Hessian force** (research note rs103 (6.5),
the measured jet realization of the flat-cubic piece; auxiliary toward CMP 102b (189), NOT the
source statement): on a finite lattice with distinct star links (`he`, `he0`, `he2`), for the
holomorphic flat cubic at mesh `η > 0` over any plaquette set `P`,
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y)) + tr ((T₄ - T₃)(y′)))`, the complex Hessian force
`u ↦ traceForce (η^{-d} D²S(Y)) u` at every complex field `Y` is the measured action (measure
`η^d`) on the covariant jet `(u, ∇^η_W u)` of the operator-valued kernel of
`g ↦ (b ↦ (traceForce (η^{-d} D²S(Y)) (R_b g))(b))`, `R_b` the star lift: the row at `b` reads
`u` only on the plaquettes through `b` (`fderiv_fderiv_smul_sum_covPathGens_single_eq_zero`),
whose links are star links (`exists_starLink_eq_of_mem_pathLinks`;
`measuredApply_traceForce_jet_of_local`). -/
theorem measuredApply_traceForce_flatCubic_jet (he : Function.Injective e)
    (he0 : ∀ ν, e ν ≠ 0) (he2 : ∀ ν ν', e ν + e ν' ≠ 0) (P : Finset (LatticePlaquette X ι))
    {η : ℝ} (hη : 0 < η) (Y u : LatticeLink X ι → Matrix n n ℂ) :
    Matrix.measuredApply (fun _ : LatticeLink X ι ⊕ (LatticeLink X ι × ι) ↦ η ^ Fintype.card ι)
      (Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι)
        (ContinuousLinearMap.pi fun b : LatticeLink X ι ↦ (ContinuousLinearMap.proj b).comp
          (((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
            fun Z : LatticeLink X ι → Matrix n n ℂ ↦
              (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
                      (Complex.I • ·))) +
                traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                      ((-Complex.I) • ·))))) Y)).restrictScalars ℝ).comp
            (starJetLift e W η b.site b.dir))))
      (Sum.elim u fun k ↦ covariantGrad e η W u k.2 k.1) =
    traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink X ι → Matrix n n ℂ ↦
              (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
                      (Complex.I • ·))) +
                traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                      ((-Complex.I) • ·))))) Y) u := by
  refine measuredApply_traceForce_jet_of_local e W he he0 he2 hη.ne' _ (fun b f z hf ↦ ?_) u
  have hS : ContDiff ℂ 2 (fun Z : LatticeLink X ι → Matrix n n ℂ ↦
              (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).map
                      (Complex.I • ·))) +
                traceCLM n (List.expProdTaylor 4 ((covPathGens e W ((η : ℂ) • Z) p.site
                  (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                    ((covPathGens e W ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                      ((-Complex.I) • ·))))) :=
    ((contDiff_sum_halfSum_flatCubicTerm e W (traceCLM n) P).comp
      (contDiff_const_smul (η : ℂ))).const_smul _
  have h0 := fderiv_fderiv_smul_sum_covPathGens_single_eq_zero e W P
    (g := fun _ L ↦ (2 : ℂ)⁻¹ *
      (traceCLM n (List.expProdTaylor 4 (L.map (Complex.I • ·)) -
        List.expProdTaylor 3 (L.map (Complex.I • ·))) +
      traceCLM n (List.expProdTaylor 4 (L.reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 (L.reverse.map ((-Complex.I) • ·)))))
    (η : ℂ) ((η : ℂ) ^ ((Fintype.card ι : ℤ) - 4)) hS Y f b z fun p _ hb l hl ↦ by
      obtain ⟨t, ht, rfl⟩ := exists_starLink_eq_of_mem_pathLinks e p (x := b.site) (μ := b.dir)
        hb hl
      exact hf t ht
  beta_reduce at h0
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [h0, smul_zero]

end FlatJet

/-- **The star links of `(ℤ/N)^d` are distinct for `N ≥ 3`**: the unit vectors are injective,
nonzero, and no two of them sum to zero (the hypotheses of `injOn_starLink`). -/
theorem single_one_injective_and_ne_zero {ι : Type*} [DecidableEq ι] {N : ℕ} (hN : 3 ≤ N) :
    Function.Injective (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod N)) ∧
      (∀ ν : ι, (Pi.single ν 1 : ι → ZMod N) ≠ 0) ∧
      ∀ ν ν' : ι, (Pi.single ν 1 : ι → ZMod N) + Pi.single ν' 1 ≠ 0 := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 N).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos this
    omega
  have h2 : (2 : ZMod N) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 N).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos this
    omega
  refine ⟨fun μ ν h ↦ ?_, fun ν h ↦ h1 (by simpa using congrFun h ν), fun ν ν' h ↦ ?_⟩
  · by_contra hμν
    have := congrFun h μ
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hμν] at this
    exact h1 this
  · have := congrFun h ν
    by_cases hνν' : ν = ν'
    · subst hνν'
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
      exact h2 (by rw [← this]; norm_num)
    · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hνν', add_zero,
        Pi.zero_apply] at this
      exact h1 this

namespace TruncatedResponseTower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (T : TruncatedResponseTower ι)

section JetKernel

open scoped Matrix.Norms.L2Operator NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]
  (W : LatticeLink (ι → ZMod T.n) ι → unitary (Matrix n n ℂ))

/-- **The complexified flat-trace cubic Hessian on the tower in star jet norms** (research note
rs103 (5.5), (5.6) in lattice units with the collar loss `L³` of (5.7); auxiliary toward CMP 102b
(189), NOT the source statement): in the setting of
`srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le` (`P = P_in(Ω₀)` with the
collar `hcol`), the bound `L^{3 j(b)} ‖H^ℂ(z, w)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖z‖ ‖w‖` holds in
every covariant jet norm whose value weights are at least the stencil scale `s = L^{j(b) - 1}` on
the links of the plaquettes through `b` (`hvs`) and whose difference weights are at least `s²` on
the star differences (`starReads`, `hws`). The layer-weight form is
`srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le` (proved there directly);
the jet kernel uses the star weights `min s L^{j(l)}`, `s² 1_{starReads}`. -/
theorem srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le_of_weight
    (hL : 2 ≤ T.L) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (b : LatticeLink (ι → ZMod T.n) ι) {v : LatticeLink (ι → ZMod T.n) ι → ℝ}
    (hv : ∀ l, 0 < v l) {w' : LatticeLink (ι → ZMod T.n) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hvs : ∀ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
        ∀ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
          (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ v l)
    (hws : ∀ k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir,
      ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 ≤ w' k)
    (z w : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) :
    T.srcScale b.site ^ 3 * ‖MultilinearMap.complexify
      (LinearMap.compLeft realPart (LatticeLink (ι → ZMod T.n) ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink (ι → ZMod T.n) ι))
      LinearMap.compLeft_realPart_I_smul LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site (squareWord p)) -
                List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W Z p.site
                  (squareWord p)))) Y) b) 0).toMultilinearMap) ![z, w]‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          v hv w' hw') z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          v hv w' hw') w‖ := by
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hb0 := T.srcScale_pos (zero_lt_two.trans_le hL) b.site
  rcases T.forall_mem_or_layer_eq_zero hP hcol b with hint | h0
  · have hs1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) := one_le_pow₀ h1
    obtain ⟨hδ, -, -, -⟩ := T.flatCubicTerm_stencil W hL hW b
    have hstar (ν : ι) (hν : ν ≠ b.dir) (i : Fin 6) :
        (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤
          v (starLink (fun μ ↦ Pi.single μ 1) b.site b.dir (some (ν, i))) := by
      obtain ⟨p, hb, hl⟩ := exists_mem_pathLinks_starLink (fun μ ↦ Pi.single μ 1) b.site hν i
      exact hvs p hb _ hl
    have hread (ν : ι) (hν : ν ≠ b.dir) :
        (⟨b.site, ν⟩, b.dir) ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir ∧
        (⟨b.site, b.dir⟩, ν) ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir ∧
        (⟨b.site - Pi.single ν 1, ν⟩, b.dir) ∈
          starReads (fun μ ↦ Pi.single μ 1) b.site b.dir ∧
        (⟨b.site - Pi.single ν 1, b.dir⟩, ν) ∈
          starReads (fun μ ↦ Pi.single μ 1) b.site b.dir ∧
        (⟨b.site - Pi.single ν 1, ν⟩, ν) ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir := by
      simp only [starReads, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩, ⟨ν, hν, by simp⟩,
        ⟨ν, hν, by simp⟩⟩
    have key := norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le
      (fun μ ↦ Pi.single μ 1) W P b.site b.dir hs1 hα
      (fun p _ hb ↦ hδ p (Finset.mem_univ p) hb)
      (symmPlaquette_indicator_eq_of_forall_mem _ hint) hv hw'
      (fun p _ hb ↦ hvs p hb)
      (fun p _ hb ↦ ⟨hws _ (mem_starReads_of_mem_pathLinks _ p hb).1,
        hws _ (mem_starReads_of_mem_pathLinks _ p hb).2⟩)
      (fun ν hν ↦ by
        have hνμ : ν ≠ b.dir := by
          rintro rfl
          simp [symmPlaquette] at hν
        obtain ⟨r1, r2, r3, r4, r5⟩ := hread ν hνμ
        obtain ⟨p, hb, -⟩ := exists_mem_pathLinks_starLink (fun μ ↦ Pi.single μ 1) b.site hνμ 2
        exact ⟨hvs p hb _ hb, hstar ν hνμ 2, hstar ν hνμ 1, hstar ν hνμ 4, hws _ r1, hws _ r2,
          hws _ r3, hws _ r4, hws _ r5⟩) z w
    refine (mul_le_mul_of_nonneg_left key (pow_pos hb0 3).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0.le
      (T.srcScale_le_mul_pow_layer_sub_one b.site) 3) (by positivity)).trans_eq ?_
    field_simp
  · have hs : T.srcScale b.site = 1 := by rw [srcScale, layerScale, h0, pow_zero]
    have hs' : (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) = 1 := by rw [h0]; simp
    rw [hs, one_pow, one_mul]
    refine (norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le_of_one_le
      (fun μ ↦ Pi.single μ 1) W P b hv hw' (fun p _ hb l hl ↦ hs' ▸ hvs p hb l hl) z w).trans ?_
    have hL3 : (1 : ℝ) ≤ (T.L : ℝ) ^ 3 := one_le_pow₀ h1
    have hc : (128 : ℝ) ≤ 16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 := by
      nlinarith only [hL3, hα]
    have hn : 0 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ‖ScaledSup.ofFun (covariantGradScaling
        (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W v hv w' hw') z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          v hv w' hw') w‖ := by positivity
    calc _ = 128 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) := by ring
      _ ≤ 16 * (22 + 32 * α) * (T.L : ℝ) ^ 3 * (((Fintype.card ι - 1 : ℕ) : ℝ) * _ * _) :=
          mul_le_mul_of_nonneg_right hc hn
      _ = _ := by ring

/-- **The complexified flat-trace cubic Hessian at mesh `η` on the tower in star jet norms**
(research note rs103 (5.5), (5.6) in physical units; auxiliary toward CMP 102b (189), NOT the
source statement): the physical form of
`srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le_of_weight`,
`ℓ_b³ ‖H^ℂ_η(z, w)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖z‖ ‖w‖`, `ℓ_b = η L^{j(b)}`, in the covariant jet
norm with weights `η v`, `η w'` (`H^ℂ_η = η⁻¹ H^ℂ`,
`complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm`;
`norm_ofFun_covariantGradScaling_const_mul`). -/
theorem mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le_of_weight
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (b : LatticeLink (ι → ZMod T.n) ι) {v : LatticeLink (ι → ZMod T.n) ι → ℝ}
    (hv : ∀ l, 0 < v l) {w' : LatticeLink (ι → ZMod T.n) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hvs : ∀ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
        ∀ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
          (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ v l)
    (hws : ∀ k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir,
      ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 ≤ w' k)
    (z w : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖MultilinearMap.complexify
      (LinearMap.compLeft realPart (LatticeLink (ι → ZMod T.n) ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink (ι → ZMod T.n) ι))
      LinearMap.compLeft_realPart_I_smul LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink (ι → ZMod T.n) ι →
            selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ
            (fun Z : LatticeLink (ι → ZMod T.n) ι → selfAdjoint (Matrix n n ℂ) ↦
              η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n (List.expProdTaylor 4
                (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z) p.site (squareWord p)) -
                  List.expProdTaylor 3 (backgroundGenerators (fun μ ↦ Pi.single μ 1) W (η • Z)
                    p.site (squareWord p)))) Y) b) 0).toMultilinearMap) ![z, w]‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * v l) (fun l ↦ mul_pos hη (hv l)) (fun k ↦ η * w' k)
          (fun k ↦ mul_nonneg hη.le (hw' k))) z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * v l) (fun l ↦ mul_pos hη (hv l)) (fun k ↦ η * w' k)
          (fun k ↦ mul_nonneg hη.le (hw' k))) w‖ := by
  rw [complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm _ W
    P b hη, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hη).le]
  have hsc := fun Y ↦ norm_ofFun_covariantGradScaling_const_mul (A := Matrix n n ℂ)
    (fun μ ↦ Pi.single μ 1) W hη (w := v) hv (w' := w') hw' Y
  rw [hsc, hsc]
  have h := T.srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_flatCubicTerm_le_of_weight W
    hL hα hW hP hcol b hv hw' hvs hws z w
  have hη2 : (η * T.srcScale b.site) ^ 3 * η⁻¹ = η ^ 2 * T.srcScale b.site ^ 3 := by
    field_simp
  rw [← mul_assoc, hη2, mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg η)).trans_eq ?_
  ring

/-- **The complex flat-cubic Hessian force at mesh `η` on the tower in star jet norms** (the force
form of `mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le_of_
weight`; auxiliary toward CMP 102b (189), NOT the source statement): for the holomorphic flat cubic
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y)) + tr ((T₄ - T₃)(y′)))` over `P = P_in(Ω₀)`,
`ℓ_b³ ‖(traceForce (η^{-d} D²S(Y)) f)(b)‖ ≤ 16 (22 + 32 α)(d - 1) L³ ‖Y‖ ‖f‖` in every covariant
jet norm with weights `η v`, `η w'` dominating the stencil (`hvs`, `hws`): the row is
`tr (H^ℂ_η(Y, f) z)` (`smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq`),
`|tr (H z)| ≤ ‖H‖ ‖z‖₁`, `norm_traceForce_apply_le`. -/
theorem mul_srcScale_pow_three_mul_norm_traceForce_scaled_flatCubicTerm_halfSum_le_of_weight
    (hL : 2 ≤ T.L) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    (b : LatticeLink (ι → ZMod T.n) ι) {v : LatticeLink (ι → ZMod T.n) ι → ℝ}
    (hv : ∀ l, 0 < v l) {w' : LatticeLink (ι → ZMod T.n) ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hvs : ∀ p : LatticePlaquette (ι → ZMod T.n) ι,
      b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p) →
        ∀ l ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
          (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤ v l)
    (hws : ∀ k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir,
      ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 ≤ w' k)
    (Y f : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ) :
    (η * T.srcScale b.site) ^ 3 * ‖traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
      fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
        (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·))) +
        traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) Y) f b‖ ≤
      16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * v l) (fun l ↦ mul_pos hη (hv l)) (fun k ↦ η * w' k)
          (fun k ↦ mul_nonneg hη.le (hw' k))) Y‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
          (fun l ↦ η * v l) (fun l ↦ mul_pos hη (hv l)) (fun k ↦ η * w' k)
          (fun k ↦ mul_nonneg hη.le (hw' k))) f‖ := by
  have h :=
    T.mul_srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_scaled_flatCubicTerm_le_of_weight
      W hL hη hα hW hP hcol b hv hw' hvs hws Y f
  have hℓ : 0 < (η * T.srcScale b.site) ^ 3 :=
    pow_pos (mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) b.site)) 3
  rw [← le_div_iff₀' hℓ] at h
  rw [← le_div_iff₀' hℓ]
  refine norm_traceForce_apply_le ((norm_nonneg _).trans h) fun z ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply]
  rw [smul_fderiv_fderiv_scaled_halfSum_flatCubicTerm_single_eq _ W P b hη, traceCLM_apply]
  exact (Matrix.norm_trace_le_traceNorm _).trans ((Matrix.traceNorm_mul_le_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans (Matrix.norm_trace_le_traceNorm z))))

/-- **The geometry of a star link on the tower**: for `L ≥ 2`, a star link of `b` has base site at
hierarchy distance at most `2` from that of `b`, scale at most `L` times that of `b`, and scale at
least the stencil scale `L^{j(b) - 1}` (each lies on a plaquette through `b`,
`exists_mem_pathLinks_starLink`). -/
theorem dist_le_and_srcScale_starLink (hL : 2 ≤ T.L) (b : LatticeLink (ι → ZMod T.n) ι)
    {t : Option (ι × Fin 6)} (ht : t ∈ starIndex b.dir) :
    T.dist b.site (starLink (fun μ ↦ Pi.single μ 1) b.site b.dir t).site ≤ 2 ∧
      T.srcScale (starLink (fun μ ↦ Pi.single μ 1) b.site b.dir t).site ≤
        T.L * T.srcScale b.site ∧
      (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) ≤
        T.srcScale (starLink (fun μ ↦ Pi.single μ 1) b.site b.dir t).site := by
  rcases t with _ | ⟨ν, i⟩
  · have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
    refine ⟨?_, le_mul_of_one_le_left (T.srcScale_pos (zero_lt_two.trans_le hL) _).le h1,
      T.pow_layer_sub_one_le_srcScale hL (by rw [starLink, torusDist_self]; exact zero_le_two)⟩
    rw [starLink, T.dist_self]
    exact zero_le_two
  · obtain ⟨p, hb, hl⟩ := exists_mem_pathLinks_starLink (fun μ ↦ Pi.single μ 1) b.site
      (some_mem_starIndex.1 ht) i
    exact ⟨T.dist_site_le_two_of_mem_pathLinks_squareWord p hb hl,
      T.srcScale_le_mul_of_mem_pathLinks_squareWord hL p hb hl,
      T.pow_layer_sub_one_le_srcScale hL
        (T.torusDist_site_le_two_of_mem_pathLinks_squareWord p hb hl)⟩

/-- **A jet kernel read on the star jet entries is two-sided bounded** (the counting step of the
jet kernel of research note rs103 (6.5) on the tower): if a kernel `G` from the covariant jets
(value inputs at `l` normalized by `ℓ_l = η L^{j(l)}`, paired `ℓ_l³`; gradient inputs at `(l, ν)`
by `ℓ_l²`, paired `ℓ_l²`; positions the base sites, measure `η^d`) to the forces (normalizers
`ℓ_b³`, paired `ℓ_b`) vanishes off the star jet entries (`starJetSupport`) and has
`‖G(b, j)‖ ≤ η^{-d} c W_j / ℓ_b³` on them, then `G` is two-sided bounded by
`(6 d + 4) c L⁴ e^{2ρ}` at every rate `ρ ≥ 0` (`card_starJetSupport_le`,
`card_filter_mem_starJetSupport_le`, `dist_le_and_srcScale_starLink`; the paired line pays
`(ℓ_l / ℓ_b)⁴ ≤ L⁴`). -/
theorem isKernelBounded_of_norm_le_starJetSupport (hL : 2 ≤ T.L) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ}
    (hη : 0 < η) {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {G : Matrix (LatticeLink (ι → ZMod T.n) ι)
      (LatticeLink (ι → ZMod T.n) ι ⊕ (LatticeLink (ι → ZMod T.n) ι × ι)) R}
    {c : ℝ} (hc : 0 ≤ c)
    (hG0 : ∀ b j, j ∉ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir → G b j = 0)
    (hG : ∀ b j, j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir →
      ‖G b j‖ ≤ (η ^ Fintype.card ι)⁻¹ * c * Sum.elim (fun l ↦ η * T.srcScale l.site)
        (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j / (η * T.srcScale b.site) ^ 3) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site)
      (Sum.elim (fun l ↦ l.site) fun k ↦ k.1.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (Sum.elim (fun l ↦ η * T.srcScale l.site) fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (Sum.elim (fun l ↦ (η * T.srcScale l.site) ^ 3) fun k ↦ (η * T.srcScale k.1.site) ^ 2) G
      ((6 * Fintype.card ι + 4) * c * (T.L : ℝ) ^ 4 * Real.exp (ρ * 2)).toNNReal := by
  let _ : PseudoMetricSpace (ι → ZMod T.n) := T.pseudoMetricSpace
  have h1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.geom.one_le
  have hsc (x : ι → ZMod T.n) : 0 < η * T.srcScale x :=
    mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) x)
  have hμ : 0 < η ^ Fintype.card ι := pow_pos hη _
  -- the geometry of a jet entry of the star
  have geo (b : LatticeLink (ι → ZMod T.n) ι) (j : LatticeLink (ι → ZMod T.n) ι ⊕
      (LatticeLink (ι → ZMod T.n) ι × ι))
      (hj : j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir) :
      T.dist b.site (Sum.elim (fun l ↦ l.site) (fun k ↦ k.1.site) j) ≤ 2 ∧
        Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
          Sum.elim (fun l ↦ (η * T.srcScale l.site) ^ 3) (fun k ↦ (η * T.srcScale k.1.site) ^ 2)
            j ≤ (T.L : ℝ) ^ 4 * (η * T.srcScale b.site) ^ 4 ∧
        0 < Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j ∧
        0 < Sum.elim (fun l ↦ (η * T.srcScale l.site) ^ 3)
          (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j := by
    obtain ⟨t, ht, hjt⟩ := exists_starLink_eq_of_mem_starJetSupport _ hj
    obtain ⟨hd, hs, -⟩ := T.dist_le_and_srcScale_starLink hL b ht
    have h4 (l : LatticeLink (ι → ZMod T.n) ι)
        (hl : starLink (fun μ ↦ Pi.single μ 1) b.site b.dir t = l) :
        (η * T.srcScale l.site) ^ 4 ≤ (T.L : ℝ) ^ 4 * (η * T.srcScale b.site) ^ 4 := by
      rw [← hl, ← mul_pow]
      refine pow_le_pow_left₀ (hsc _).le ?_ 4
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs hη.le
    rcases j with l | k
    · simp only [Sum.elim_inl, id] at hjt ⊢
      rw [hjt] at hd
      refine ⟨hd, ?_, hsc _, pow_pos (hsc _) 3⟩
      calc η * T.srcScale l.site * (η * T.srcScale l.site) ^ 3
          = (η * T.srcScale l.site) ^ 4 := by ring
        _ ≤ _ := h4 l hjt
    · simp only [Sum.elim_inr] at hjt ⊢
      rw [hjt] at hd
      refine ⟨hd, ?_, pow_pos (hsc _) 2, pow_pos (hsc _) 2⟩
      calc (η * T.srcScale k.1.site) ^ 2 * (η * T.srcScale k.1.site) ^ 2
          = (η * T.srcScale k.1.site) ^ 4 := by ring
        _ ≤ _ := h4 k.1 hjt
  refine (Matrix.IsKernelBounded.of_nnnorm_le_mul_weight hρ (r := 2)
    (N := fun b j ↦ if j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir then 1 else 0)
    (m := 6 * Fintype.card ι + 4) (c := (c * (T.L : ℝ) ^ 4).toNNReal) (fun b j hN ↦ ?_)
    (fun b ↦ ?_) (fun j ↦ ?_) (fun b j ↦ ?_) (fun b j ↦ ?_)).mono ?_
  · by_cases hj : j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir
    · exact (geo b j hj).1
    · exact absurd (ite_eq_right hj) hN
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
    have := card_starJetSupport_le (fun μ ↦ Pi.single μ 1) b.site b.dir
    exact_mod_cast (by omega : (starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir).card ≤
      6 * Fintype.card ι + 4)
  · obtain ⟨E, hE, hmem⟩ := exists_card_le_of_mem_starJetSupport (fun μ ↦ Pi.single μ 1) j
    calc (∑ b : LatticeLink (ι → ZMod T.n) ι,
          if j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir then (1 : ℝ≥0) else 0)
        ≤ ∑ b : LatticeLink (ι → ZMod T.n) ι, if b ∈ E then (1 : ℝ≥0) else 0 :=
          Finset.sum_le_sum fun b _ ↦ by
            by_cases h : j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir
            · rw [ite_eq_left h, ite_eq_left (hmem b h)]
            · rw [ite_eq_right h]
              exact zero_le
      _ = E.card := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
      _ ≤ 6 * Fintype.card ι + 4 := by exact_mod_cast (by omega : E.card ≤ 6 * Fintype.card ι + 4)
  · by_cases hj : j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir
    · rw [ite_eq_left hj, mul_one, ← NNReal.coe_le_coe, coe_nnnorm,
        Real.coe_toNNReal _ (mul_nonneg hc (by positivity))]
      obtain ⟨-, -, hW0, -⟩ := geo b j hj
      refine (Matrix.norm_forwardKernel_apply_le_abs_mul _ _ _ G b j).trans ?_
      rw [abs_of_pos (div_pos (mul_pos (pow_pos (hsc _) 3) hμ) hW0)]
      calc (η * T.srcScale b.site) ^ 3 * η ^ Fintype.card ι /
            Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
              ‖G b j‖
          ≤ (η * T.srcScale b.site) ^ 3 * η ^ Fintype.card ι /
            Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
              ((η ^ Fintype.card ι)⁻¹ * c * Sum.elim (fun l ↦ η * T.srcScale l.site)
                (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j / (η * T.srcScale b.site) ^ 3) :=
            mul_le_mul_of_nonneg_left (hG b j hj)
              (div_pos (mul_pos (pow_pos (hsc _) 3) hμ) hW0).le
        _ = c * (((η * T.srcScale b.site) ^ 3 / (η * T.srcScale b.site) ^ 3) *
              (η ^ Fintype.card ι * (η ^ Fintype.card ι)⁻¹) *
              (Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j /
                Sum.elim (fun l ↦ η * T.srcScale l.site)
                  (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j)) := by ring
        _ = c := by
            rw [div_self (pow_ne_zero 3 (hsc b.site).ne'), mul_inv_cancel₀ hμ.ne',
              div_self hW0.ne', one_mul, one_mul, mul_one]
        _ ≤ c * (T.L : ℝ) ^ 4 := le_mul_of_one_le_right hc (one_le_pow₀ h1)
    · rw [ite_eq_right hj, mul_zero]
      simp [Matrix.forwardKernel, hG0 b j hj]
  · by_cases hj : j ∈ starJetSupport (fun μ ↦ Pi.single μ 1) b.site b.dir
    · rw [ite_eq_left hj, mul_one, ← NNReal.coe_le_coe, coe_nnnorm,
        Real.coe_toNNReal _ (mul_nonneg hc (by positivity))]
      obtain ⟨-, hWW, hW0, hWs0⟩ := geo b j hj
      refine (Matrix.norm_pairedKernel_apply_le_abs_mul _ _ _ G b j).trans ?_
      have hb := hsc b.site
      rw [abs_of_pos (mul_pos (div_pos hμ hb) hWs0)]
      calc η ^ Fintype.card ι / (η * T.srcScale b.site) * Sum.elim
            (fun l ↦ (η * T.srcScale l.site) ^ 3) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
              ‖G b j‖
          ≤ η ^ Fintype.card ι / (η * T.srcScale b.site) * Sum.elim
            (fun l ↦ (η * T.srcScale l.site) ^ 3) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
              ((η ^ Fintype.card ι)⁻¹ * c * Sum.elim (fun l ↦ η * T.srcScale l.site)
                (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j / (η * T.srcScale b.site) ^ 3) :=
            mul_le_mul_of_nonneg_left (hG b j hj) (mul_pos (div_pos hμ hb) hWs0).le
        _ = c * (Sum.elim (fun l ↦ η * T.srcScale l.site)
              (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j * Sum.elim
                (fun l ↦ (η * T.srcScale l.site) ^ 3) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j) /
              (η * T.srcScale b.site) ^ 4 * (η ^ Fintype.card ι * (η ^ Fintype.card ι)⁻¹) := by
            ring
        _ = c * (Sum.elim (fun l ↦ η * T.srcScale l.site)
              (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j * Sum.elim
                (fun l ↦ (η * T.srcScale l.site) ^ 3) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j) /
              (η * T.srcScale b.site) ^ 4 := by rw [mul_inv_cancel₀ hμ.ne', mul_one]
        _ ≤ c * ((T.L : ℝ) ^ 4 * (η * T.srcScale b.site) ^ 4) / (η * T.srcScale b.site) ^ 4 := by
            gcongr
        _ = c * (T.L : ℝ) ^ 4 := by
            rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero 4 hb.ne'), mul_one]
    · rw [ite_eq_right hj, mul_zero]
      simp [Matrix.pairedKernel, hG0 b j hj]
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul,
      Real.coe_toNNReal _ (mul_nonneg hc (by positivity)),
      Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hc)
        (by positivity)) (Real.exp_pos _).le)]
    push_cast
    exact le_of_eq (by ring)

/-- **The jet kernel of the complex flat-cubic Hessian force on the tower** (research note rs103
(6.5), the flat line of the measured jet realization; auxiliary toward CMP 102b (189), NOT the
source statement): on a truncated response tower with `L ≥ 2` and torus side `n ≥ 3` (distinct
star links), over the source selection `P = P_in(Ω₀)` with the collar `hcol` and a background with
`‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p`, for the holomorphic flat cubic
`S(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((T₄ - T₃)(y)) + tr ((T₄ - T₃)(y′)))` at mesh `η > 0` and a
complex field of physical jet norm `‖Y‖_η ≤ r`, the operator-valued kernel on the covariant jets
`(u, ∇^η_W u)` of the complex Hessian force `traceForce (η^{-d} D²S(Y))`
(`measuredApply_traceForce_flatCubic_jet`: its measured action on the jet of `u` is the force of
`u`) is two-sided bounded, from the jet normalizers `ℓ_l` (values, paired `ℓ_l³`) and `ℓ_l²`
(gradients, paired `ℓ_l²`) to the force normalizers `ℓ_b³` (paired `ℓ_b`), `ℓ = η L^{j}`,
positions the base sites at the hierarchy distance, by
`(6 d + 4) · 16 (22 + 32 α)(d - 1) L³ r · L⁴ · e^{2ρ}` at every rate `ρ ≥ 0`, uniformly in the
depth, the volume, the domains, `n` and `η`. Each entry is the force of the star lift of one jet
entry, bounded by `mul_srcScale_pow_three_mul_norm_traceForce_scaled_flatCubicTerm_halfSum_le_of_
weight` in the star jet norm (weights `η min (L^{j(b) - 1}, L^{j(l)})`,
`η L^{2 (j(b) - 1)} 1_{starReads}`), where the lift of a value entry has norm `≤ ℓ_l ‖w‖` (no
loss of `ℓ / η`: its forest differences vanish) and that of a gradient entry `≤ ℓ_l² ‖w‖`
(`norm_ofFun_starJetLift_single_inl_le`, `norm_ofFun_starJetLift_single_inr_le`); the counting is
`isKernelBounded_of_norm_le_starJetSupport`. -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_flatCubic_jet (hL : 2 ≤ T.L)
    (hn : 3 ≤ T.n) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (fun l ↦ η * T.srcScale l.site)
      (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
      (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r) :
    letI := T.pseudoMetricSpace
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site)
      (Sum.elim (fun l ↦ l.site) fun k ↦ k.1.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (Sum.elim (fun l ↦ η * T.srcScale l.site) fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (Sum.elim (fun l ↦ (η * T.srcScale l.site) ^ 3) fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι)
        (ContinuousLinearMap.pi fun b : LatticeLink (ι → ZMod T.n) ι ↦
          (ContinuousLinearMap.proj b).comp
          (((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
            fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
              (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·))) +
              traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                    ((-Complex.I) • ·))))) Y)).restrictScalars ℝ).comp
            (starJetLift (fun μ ↦ Pi.single μ 1) W η b.site b.dir))))
      ((6 * Fintype.card ι + 4) * (16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
        (T.L : ℝ) ^ 3 * r) * (T.L : ℝ) ^ 4 * Real.exp (ρ * 2)).toNNReal := by
  obtain ⟨he, he0, he2⟩ := single_one_injective_and_ne_zero (ι := ι) hn
  have hL0 : (0 : ℝ) < T.L := Nat.cast_pos.2 (zero_lt_two.trans_le hL)
  have hr : 0 ≤ r := (norm_nonneg _).trans hY
  refine T.isKernelBounded_of_norm_le_starJetSupport hL hρ hη (by positivity)
    (fun b j hj ↦ ContinuousLinearMap.ext fun w ↦ ?_) (fun b j hj ↦ ?_)
  · rw [Matrix.measuredKernelOfCLM_apply]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rw [starJetLift_single_eq_zero _ W hj, map_zero, Pi.zero_apply, smul_zero]
    rfl
  -- the star weights of the row `b`
  have hsb : 0 < (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) := pow_pos hL0 _
  have hsb1 : (1 : ℝ) ≤ (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) :=
    one_le_pow₀ (by exact_mod_cast T.geom.one_le)
  have hvb (l : LatticeLink (ι → ZMod T.n) ι) :
      0 < min ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) (T.srcScale l.site) :=
    lt_min hsb (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
  have hw'b (k : LatticeLink (ι → ZMod T.n) ι × ι) :
      0 ≤ if k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir then
        ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 else 0 := by
    split_ifs <;> positivity
  have hinj := injOn_starLink (fun μ ↦ Pi.single μ 1) he he0 he2 b.site b.dir
  obtain ⟨t, ht, hjt⟩ := exists_starLink_eq_of_mem_starJetSupport _ hj
  have hst := (T.dist_le_and_srcScale_starLink hL b ht).2.2
  have hb0 := T.srcScale_pos (zero_lt_two.trans_le hL) b.site
  have hℓ : 0 < (η * T.srcScale b.site) ^ 3 := pow_pos (mul_pos hη hb0) 3
  -- the star norm of the lift of one jet entry is at most its normalizer
  have hlift (w : Matrix n n ℂ) : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ)
      (fun μ ↦ Pi.single μ 1) W
      (fun l ↦ η * min ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) (T.srcScale l.site))
      (fun l ↦ mul_pos hη (hvb l))
      (fun k ↦ η * if k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir then
        ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 else 0)
      (fun k ↦ mul_nonneg hη.le (hw'b k)))
      (starJetLift (fun μ ↦ Pi.single μ 1) W η b.site b.dir (Pi.single j w))‖ ≤
      Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j *
        ‖w‖ := by
    have hsc := norm_ofFun_covariantGradScaling_const_mul (A := Matrix n n ℂ)
      (fun μ ↦ Pi.single μ 1) W hη
      (w := fun l ↦ min ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) (T.srcScale l.site)) hvb
      (w' := fun k ↦ if k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir then
        ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 else 0) hw'b
      (starJetLift (fun μ ↦ Pi.single μ 1) W η b.site b.dir (Pi.single j w))
    rw [hsc]
    rcases j with l | k
    · have h := norm_ofFun_starJetLift_single_inl_le (fun μ ↦ Pi.single μ 1) W (η := η)
        hsb.le hinj hvb (fun l ↦ min_le_left _ _) hw'b (fun k hk ↦ ite_eq_right hk) l w
      simp only [Sum.elim_inl, id] at hjt ⊢
      rw [hjt] at hst
      calc η * _ ≤ η * ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1) * ‖w‖) :=
            mul_le_mul_of_nonneg_left h hη.le
        _ ≤ η * T.srcScale l.site * ‖w‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst hη.le)
              (norm_nonneg w)
    · have h := norm_ofFun_starJetLift_single_inr_le (fun μ ↦ Pi.single μ 1) W (η := η)
        hsb1 hinj hvb (fun l ↦ min_le_left _ _) hw'b (fun k ↦ by split_ifs <;> simp)
        (fun k hk ↦ ite_eq_right hk) k w
      simp only [Sum.elim_inr] at hjt ⊢
      rw [hjt] at hst
      calc η * _ ≤ η * (((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 * (|η| * ‖w‖)) :=
            mul_le_mul_of_nonneg_left h hη.le
        _ = (η * (T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 * ‖w‖ := by
            rw [abs_of_pos hη]; ring
        _ ≤ (η * T.srcScale k.1.site) ^ 2 * ‖w‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hη hsb).le
              (mul_le_mul_of_nonneg_left hst hη.le) 2) (norm_nonneg w)
  -- the star norm of the background field is at most its physical jet norm
  have hYb : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ)
      (fun μ ↦ Pi.single μ 1) W
      (fun l ↦ η * min ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) (T.srcScale l.site))
      (fun l ↦ mul_pos hη (hvb l))
      (fun k ↦ η * if k ∈ starReads (fun μ ↦ Pi.single μ 1) b.site b.dir then
        ((T.L : ℝ) ^ (layer T.depth T.Ω b.site - 1)) ^ 2 else 0)
      (fun k ↦ mul_nonneg hη.le (hw'b k))) Y‖ ≤ r := by
    refine (norm_ofFun_covariantGradScaling_le_of_le (fun μ ↦ Pi.single μ 1) W _
      (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)) _
      (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))
      (fun l ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) hη.le)
      (fun k ↦ mul_le_mul_of_nonneg_left ?_ hη.le) Y).trans hY
    split_ifs with hk
    · obtain ⟨t', ht', hkt⟩ := exists_starLink_eq_of_mem_starJetSupport (fun μ ↦ Pi.single μ 1)
        (j := Sum.inr k) (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hk)))
      have h2 := (T.dist_le_and_srcScale_starLink hL b ht').2.2
      simp only [Sum.elim_inr] at hkt
      rw [hkt] at h2
      exact pow_le_pow_left₀ hsb.le h2 2
    · exact sq_nonneg _
  refine (Matrix.norm_measuredKernelOfCLM_apply_le _
    (C := 16 * (22 + 32 * α) * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r *
      Sum.elim (fun l ↦ η * T.srcScale l.site) (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j /
        (η * T.srcScale b.site) ^ 3) ?_ fun w ↦ ?_).trans (le_of_eq ?_)
  · have hWj : 0 ≤ Sum.elim (fun l ↦ η * T.srcScale l.site)
        (fun k ↦ (η * T.srcScale k.1.site) ^ 2) j := by
      rcases j with l | k
      exacts [(mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) _)).le, sq_nonneg _]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) hWj) hℓ.le
  · simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_restrictScalars']
    have hrow :=
      T.mul_srcScale_pow_three_mul_norm_traceForce_scaled_flatCubicTerm_halfSum_le_of_weight W
        hL hη hα hW hP hcol b hvb hw'b
        (fun p hb l hl ↦ le_min le_rfl (T.pow_layer_sub_one_le_srcScale hL
          (T.torusDist_site_le_two_of_mem_pathLinks_squareWord p hb hl)))
        (fun k hk ↦ le_of_eq (ite_eq_left hk).symm) Y
        (starJetLift (fun μ ↦ Pi.single μ 1) W η b.site b.dir (Pi.single j w))
    rw [← le_div_iff₀' hℓ] at hrow
    refine hrow.trans (le_of_le_of_eq ((div_le_div_iff_of_pos_right hℓ).2
      (mul_le_mul (mul_le_mul_of_nonneg_left hYb (by positivity)) (hlift w) (norm_nonneg _)
        (mul_nonneg (by positivity) hr))) (by ring))
  · rw [abs_of_pos (pow_pos hη _)]
    ring

/-- **The jet kernel of the complex raw Wilson Hessian force on the tower** (research note rs103
(6.5) for the raw Hessian `N₀″` of (5.9), all three pieces; auxiliary toward CMP 102b (189), NOT
the source statement): on a truncated response tower with `L ≥ 2` and torus side `n ≥ 3`, over
the source selection `P = P_in(Ω₀)` with the collar `hcol` and a background with
`‖W_p - 1‖ L^{2 j(b')} ≤ α` at some `b' ∈ ∂p`, for the holomorphic cubic remainder of the `U(n)`
Wilson action at mesh `η > 0`,
`N(Z) = η^{d-4} ∑_{p ∈ P} ½ (tr ((∏ exp y - T₃(y)) W_p) + tr (W_p⁻¹ (∏ exp y′ - T₃(y′))))`, and a
complex field of physical jet norm `‖Y‖_η ≤ r`, the operator-valued kernel
`G = G_F + (G_Q + G_C) ⊕ 0` on the covariant jets `(u, ∇^η_W u)` — the flat jet kernel `G_F`
(`isKernelBounded_measuredKernelOfCLM_traceForce_flatCubic_jet`) plus the value kernels of the
quartic remainder and of the curvature cubic
(`isKernelBounded_measuredKernelOfCLM_traceForce_quarticRemainder_halfSum`,
`isKernelBounded_measuredKernelOfCLM_traceForce_cubicTerm_mul_sub_one_halfSum`) extended by zero
to the gradient inputs (`Matrix.IsKernelBounded.sumElim_zero`) — is two-sided bounded, from the
jet normalizers `ℓ_l` / `ℓ_l²` (paired `ℓ_l³` / `ℓ_l²`) to the force normalizers `ℓ_b³` (paired
`ℓ_b`), `ℓ = η L^{j}`, by
`(d - 1) L³ ((6 d + 4) · 16 (22 + 32 α) L⁴ r + 32 α r + 64 r² e^{4r}) e^{2ρ}` at every rate
`ρ ≥ 0`, uniformly in the depth, the volume, the domains, `n` and `η`; and its measured action
(measure `η^d`) on the jet of every complex direction `u` is the complex Hessian force
`traceForce (η^{-d} D²N(Y)) u` (`fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq`,
`measuredApply_traceForce_flatCubic_jet`, `Matrix.measuredApply_sumElim_zero`). The constant is
ours (rs103 prints none for the jet realization). -/
theorem isKernelBounded_measuredKernelOfCLM_traceForce_cubicRemainder_jet (hL : 2 ≤ T.L)
    (hn : 3 ≤ T.n) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p, ∃ b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p),
      ‖((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ * T.srcScale b.site ^ 2 ≤ α)
    {Ω₀ : Set (ι → ZMod T.n)} {P : Finset (LatticePlaquette (ι → ZMod T.n) ι)}
    (hP : ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ Ω₀)
    (hcol : ∀ x ∉ Ω₀, ∀ y, layer T.depth T.Ω y ≠ 0 → 2 < torusDist x y)
    {Y : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ} {r : ℝ}
    (hY : ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) (fun μ ↦ Pi.single μ 1) W
      (fun l ↦ η * T.srcScale l.site)
      (fun l ↦ mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site))
      (fun k ↦ η * T.srcScale k.1.site ^ 2) fun _ ↦ mul_nonneg hη.le (sq_nonneg _)) Y‖ ≤ r) :
    letI := T.pseudoMetricSpace
    let G := Matrix.measuredKernelOfCLM (fun _ ↦ η ^ Fintype.card ι)
        (ContinuousLinearMap.pi fun b : LatticeLink (ι → ZMod T.n) ι ↦
          (ContinuousLinearMap.proj b).comp
          (((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
            fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
              (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
              (traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·))) +
              traceCLM n (List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                  ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                    ((-Complex.I) • ·))))) Y)).restrictScalars ℝ).comp
            (starJetLift (fun μ ↦ Pi.single μ 1) W η b.site b.dir))) +
      Matrix.of fun b j ↦ Sum.elim ((Matrix.measuredKernelOfCLM (V := Matrix n n ℂ)
        (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n (((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                  (squareWord p)).map (Complex.I • ·))) *
                    ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) +
              traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
                  ((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                    (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
                      List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
                        ((η : ℂ) • Z) p.site (squareWord p)).reverse.map
                          ((-Complex.I) • ·)))))) Y)).restrictScalars ℝ) +
        Matrix.measuredKernelOfCLM (V := Matrix n n ℂ) (fun _ ↦ η ^ Fintype.card ι)
        ((traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
          fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
            (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
            (traceCLM n ((List.expProdTaylor 4 ((covPathGens (fun μ ↦ Pi.single μ 1) W
              ((η : ℂ) • Z) p.site (squareWord p)).map (Complex.I • ·)) -
                List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z)
                  p.site (squareWord p)).map (Complex.I • ·))) *
                    (((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p :
                      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) +
              traceCLM n (((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1) * (List.expProdTaylor 4
                  ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                    (squareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                      ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                        (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y)).restrictScalars
                          ℝ)) b) 0 j
    Matrix.IsKernelBounded ρ (fun b : LatticeLink (ι → ZMod T.n) ι ↦ b.site)
      (Sum.elim (fun l ↦ l.site) fun k ↦ k.1.site)
      (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ (η * T.srcScale b.site) ^ 3) (fun b ↦ η * T.srcScale b.site)
      (Sum.elim (fun l ↦ η * T.srcScale l.site) fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (Sum.elim (fun l ↦ (η * T.srcScale l.site) ^ 3) fun k ↦ (η * T.srcScale k.1.site) ^ 2) G
      (((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * ((6 * Fintype.card ι + 4) *
        (16 * (22 + 32 * α)) * (T.L : ℝ) ^ 4 * r + 32 * α * r + 64 * r ^ 2 * Real.exp (4 * r)) *
          Real.exp (ρ * 2)).toNNReal ∧
    ∀ u : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ,
      Matrix.measuredApply (fun _ ↦ η ^ Fintype.card ι) G
        (Sum.elim u fun k ↦ covariantGrad (fun μ ↦ Pi.single μ 1) η W u k.2 k.1) =
      traceForce (((η : ℂ) ^ Fintype.card ι)⁻¹ • fderiv ℂ (fderiv ℂ
        fun Z : LatticeLink (ι → ZMod T.n) ι → Matrix n n ℂ ↦
          (η : ℂ) ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (traceCLM n ((((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·))).map exp).prod -
            List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) +
          traceCLM n ((((plaquetteHolonomy (fun μ ↦ Pi.single μ 1) W p)⁻¹ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
            (((((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·))).map exp).prod -
              List.expProdTaylor 3 ((covPathGens (fun μ ↦ Pi.single μ 1) W ((η : ℂ) • Z) p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·)))))) Y) u := by
  obtain ⟨he, he0, he2⟩ := single_one_injective_and_ne_zero (ι := ι) hn
  have hℓ (l : LatticeLink (ι → ZMod T.n) ι) : 0 < η * T.srcScale l.site :=
    mul_pos hη (T.srcScale_pos (zero_lt_two.trans_le hL) l.site)
  have hr : 0 ≤ r := (norm_nonneg _).trans hY
  have hYa (l : LatticeLink (ι → ZMod T.n) ι) : ‖Y l‖ ≤ r / (η * T.srcScale l.site) :=
    (le_div_iff₀' (hℓ l)).2 ((weight_mul_norm_le_covariantGradScaling (A := Matrix n n ℂ)
      (fun μ ↦ Pi.single μ 1) W (w := fun l ↦ η * T.srcScale l.site) hℓ
      (w' := fun k ↦ η * T.srcScale k.1.site ^ 2) (fun _ ↦ mul_nonneg hη.le (sq_nonneg _))
      Y l).trans hY)
  have hμ : (Sum.elim (fun _ : LatticeLink (ι → ZMod T.n) ι ↦ η ^ Fintype.card ι)
      fun _ : LatticeLink (ι → ZMod T.n) ι × ι ↦ η ^ Fintype.card ι) =
        fun _ ↦ η ^ Fintype.card ι :=
    funext fun j ↦ by cases j <;> rfl
  refine ⟨?_, fun u ↦ ?_⟩
  · let _ : PseudoMetricSpace (ι → ZMod T.n) := T.pseudoMetricSpace
    have hQC := ((T.isKernelBounded_measuredKernelOfCLM_traceForce_quarticRemainder_halfSum W hL
      P hρ hη hYa).add
        (T.isKernelBounded_measuredKernelOfCLM_traceForce_cubicTerm_mul_sub_one_halfSum W hL P hρ
          hη hW hYa)).sumElim_zero
      (pK := fun k : LatticeLink (ι → ZMod T.n) ι × ι ↦ k.1.site)
      (μK := fun _ ↦ η ^ Fintype.card ι) (WK := fun k ↦ (η * T.srcScale k.1.site) ^ 2)
      (WKs := fun k ↦ (η * T.srcScale k.1.site) ^ 2)
    rw [hμ] at hQC
    refine ((T.isKernelBounded_measuredKernelOfCLM_traceForce_flatCubic_jet W hL hn hρ hη hα hW
      hP hcol hY).add hQC).mono ?_
    have hd : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ T.L := Nat.cast_nonneg _
    have h1 : 0 ≤ (6 * Fintype.card ι + 4) * (16 * (22 + 32 * α) *
        ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r) * (T.L : ℝ) ^ 4 *
          Real.exp (ρ * 2) := by positivity
    have h2 : 0 ≤ 64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * r ^ 2 *
        Real.exp (4 * r) * Real.exp (ρ * 2) := by positivity
    have h3 : 0 ≤ 32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (T.L : ℝ) ^ 3 * α * r *
        Real.exp (ρ * 2) := by positivity
    rw [← Real.toNNReal_add h2 h3, ← Real.toNNReal_add h1 (add_nonneg h2 h3)]
    exact Real.toNNReal_le_toNNReal (le_of_eq (by ring))
  · rw [Matrix.add_measuredApply, measuredApply_traceForce_flatCubic_jet (fun μ ↦ Pi.single μ 1)
      W he he0 he2 P hη Y u, ← hμ, Matrix.measuredApply_sumElim_zero, Matrix.add_measuredApply,
      Matrix.measuredApply_measuredKernelOfCLM (fun _ ↦ (pow_pos hη _).ne'),
      Matrix.measuredApply_measuredKernelOfCLM (fun _ ↦ (pow_pos hη _).ne'),
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_restrictScalars',
      fderiv_fderiv_smul_sum_halfSum_cubicRemainder_eq (fun μ ↦ Pi.single μ 1) W P (η : ℂ) _ Y,
      smul_add, smul_add, traceForce_add, traceForce_add, _root_.add_apply, _root_.add_apply]
    abel

end JetKernel

end TruncatedResponseTower

end LatticeGauge
