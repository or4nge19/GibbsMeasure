/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Hypercubic
public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry

/-!
# Covariance of the straight-line Landau minimiser

A cubical bijection `φ` of the sites (`φ (x + e i) = φ x + s i e (σ i)`, `IsCubical`) moves the
real link fields by `fieldAct` (MBM1.tex:1322–1331: "the exact kernels commute with these
transformations: the averaging, axial and Landau constraints are preserved, and uniqueness
identifies the transformed minimizers").

* `gradient_comp_symm`, `divergence_fieldAct`, `sum_curl_fieldAct_mul`: `∇`, `δ` and the form
  `∑ curl A curl A'` are covariant (the last through the plaquette holonomies,
  `sum_apply_plaquetteHolonomy_cubicalFieldMap`, and polarisation).
* `torusLineAverage_fieldAct`, `torusSiteAverage_comp_symm`: one block step is covariant for a
  fine and a coarse cubical bijection with the same directions and signs that map block centres
  to block centres and keep the block offsets (the hypotheses of
  `eventually_coarseLogC_cubicalFieldCLM`).
* `lineLandauMinimizer_fieldAct`: `H_k (φ' B) = φ (H_k B)` whenever `φ`, `φ'` intertwine the
  `k`-step averages, by the uniqueness of the Landau minimiser
  (`eq_lineLandauMinimizer_iff_forall`).
* `lineLandauMinimizer_fieldAct_blockSymm`: for odd `L` the block symmetries
  `blockSymm (L ^ k) r a` of the fine torus and `x ↦ r x + a` of the coarse torus intertwine them
  (`iterLineAverage_fieldAct_blockSymm`, `iterSiteAverage_comp_blockSymm`), for every signed
  permutation `r` of the axes.

## References

* MBM1 (*Maxwell block analysis*), §5 (photon-weakened-definitions, the closing paragraph).
-/

@[expose] public section

open Finset Function AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*}

section Cubical

variable {X : Type*} [AddCommGroup X] {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}

theorem fieldAct_linkMap (A : LatticeLink X ι → ℝ) (l : LatticeLink X ι) :
    fieldAct e φ σ s A (linkMap e φ σ s l) = ((s l.dir : ℤ) : ℝ) * A l := by
  simp only [fieldAct, dir_linkMap, Equiv.symm_apply_apply]

theorem fieldAct_add (A B : LatticeLink X ι → ℝ) :
    fieldAct e φ σ s (A + B) = fieldAct e φ σ s A + fieldAct e φ σ s B := by
  funext l
  simp only [fieldAct, Pi.add_apply, mul_add]

theorem fieldAct_zero : fieldAct e φ σ s (0 : LatticeLink X ι → ℝ) = 0 := by
  funext l
  simp [fieldAct]

/-- **`fieldAct` is onto**: the field pulled back along the moved links is moved back. -/
theorem fieldAct_pullback (A : LatticeLink X ι → ℝ) :
    fieldAct e φ σ s (fun l ↦ ((s l.dir : ℤ) : ℝ) * A (linkMap e φ σ s l)) = A := by
  funext l
  obtain ⟨l, rfl⟩ := (linkMap e φ σ s).surjective l
  rw [fieldAct_linkMap, ← mul_assoc]
  rcases Int.units_eq_one_or (s l.dir) with h | h <;> simp [h]

theorem fieldAct_injective : Injective (fieldAct e φ σ s) := by
  intro A B h
  funext l
  have := congrFun h (linkMap e φ σ s l)
  rw [fieldAct_linkMap, fieldAct_linkMap] at this
  rcases Int.units_eq_one_or (s l.dir) with h' | h' <;> simpa [h'] using this

/-- **A field on one link moves to the image link**, with the orientation sign. -/
theorem fieldAct_single [DecidableEq X] [DecidableEq ι] (c : LatticeLink X ι) (a : ℝ) :
    fieldAct e φ σ s (Pi.single c a) =
      Pi.single (linkMap e φ σ s c) (((s c.dir : ℤ) : ℝ) * a) := by
  funext l
  obtain ⟨l, rfl⟩ := (linkMap e φ σ s).surjective l
  rw [fieldAct_linkMap]
  rcases eq_or_ne l c with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((linkMap e φ σ s).injective.ne h), mul_zero]

/-- **The moved field is the additive form of the moved gauge field** `cubicalFieldMap`. -/
theorem ofAdd_fieldAct (A : LatticeLink X ι → ℝ) :
    (fun l ↦ Multiplicative.ofAdd (fieldAct e φ σ s A l)) =
      cubicalFieldMap e φ σ s fun l ↦ Multiplicative.ofAdd (A l) := by
  funext l
  simp only [fieldAct, cubicalFieldMap]
  rcases Int.units_eq_one_or (s (σ.symm l.dir)) with h | h <;> simp [h]

/-- **A cubical bijection moves integer multiples of a step**:
`φ (x + k e i) = φ x + s i k e (σ i)`. -/
theorem cubical_add_zsmul_int (hφ : IsCubical e φ σ s) (x : X) (i : ι) (k : ℤ) :
    φ (x + k • e i) = φ x + ((s i : ℤ) * k) • e (σ i) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_smul, one_smul, ← add_assoc, hφ, ih, mul_add, mul_one, add_smul, add_assoc]
  | pred k ih =>
    have h1 : x + (-(k : ℤ) - 1) • e i + e i = x + (-(k : ℤ)) • e i := by
      rw [sub_smul, one_smul]
      abel
    have h2 := hφ (x + (-(k : ℤ) - 1) • e i) i
    rw [h1, ih] at h2
    rw [eq_sub_of_add_eq h2.symm, mul_sub, mul_one, sub_smul]
    abel

/-- **A cubical bijection moves offsets**: `φ (x + ∑ n_i e_i) = φ x + ∑ n'_i e_i`,
`n' = cubicalOffset σ s n`. -/
theorem cubical_add_sum_zsmul [Fintype ι] (hφ : IsCubical e φ σ s) (x : X) (n : ι → ℤ) :
    φ (x + ∑ i, n i • e i) = φ x + ∑ i, cubicalOffset σ s n i • e i := by
  classical
  have key : ∀ S : Finset ι, φ (x + ∑ i ∈ S, n i • e i) =
      φ x + ∑ i ∈ S, ((s i : ℤ) * n i) • e (σ i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, sum_insert ha,
        show x + (n a • e a + ∑ i ∈ S, n i • e i) = (x + ∑ i ∈ S, n i • e i) + n a • e a by abel,
        cubical_add_zsmul_int hφ, ih]
      abel
  rw [key]
  conv_rhs => rw [← Equiv.sum_comp σ]
  simp only [cubicalOffset_apply]

/-- **The gradient is covariant**: `∇ (χ ∘ φ⁻¹) = φ (∇ χ)`. -/
theorem gradient_comp_symm (hφ : IsCubical e φ σ s) (χ : X → ℝ) :
    gradient e (fun x ↦ χ (φ.symm x)) = fieldAct e φ σ s (gradient e χ) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  funext l
  obtain ⟨⟨x, μ⟩, rfl⟩ := (linkMap e φ σ s).surjective l
  rw [fieldAct_linkMap, linkMap_apply]
  rcases Int.units_eq_one_or (s μ) with h | h
  · have h1 : φ.symm (φ x + e (σ μ)) = x + e μ := by
      rw [Equiv.symm_apply_eq, hφ, h]
      simp
    simp [edgeLink, h, gradient_apply, LatticeLink.target, h1]
  · have h1 : φ.symm (φ x - e (σ μ)) = x + e μ := by
      rw [Equiv.symm_apply_eq, hφ, h]
      simp [sub_eq_add_neg]
    simp [edgeLink, h, hne, gradient_apply, LatticeLink.target, h1]

/-- **The divergence is covariant**: `δ (φ A) = (δ A) ∘ φ⁻¹`, by the adjunction
`⟨∇ χ, A⟩ = ⟨χ, δ A⟩` (`sum_gradient_mul`) and `gradient_comp_symm`. -/
theorem divergence_fieldAct [Finite X] [Fintype ι] (hφ : IsCubical e φ σ s)
    (A : LatticeLink X ι → ℝ) :
    divergence e (fieldAct e φ σ s A) = fun x ↦ divergence e A (φ.symm x) := by
  have := Fintype.ofFinite X
  have hg : ∀ (χ : X → ℝ) l, gradient e χ (linkMap e φ σ s l) =
      ((s l.dir : ℤ) : ℝ) * gradient e (fun x ↦ χ (φ x)) l := fun χ l ↦ by
    have := congrFun (gradient_comp_symm hφ fun x ↦ χ (φ x)) (linkMap e φ σ s l)
    simpa [fieldAct_linkMap] using this
  have key : ∀ χ : X → ℝ, ∑ x, χ x * divergence e (fieldAct e φ σ s A) x =
      ∑ x, χ x * divergence e A (φ.symm x) := fun χ ↦ by
    rw [← sum_gradient_mul, ← (linkMap e φ σ s).sum_comp]
    calc ∑ l, gradient e χ (linkMap e φ σ s l) * fieldAct e φ σ s A (linkMap e φ σ s l)
        = ∑ l, gradient e (fun x ↦ χ (φ x)) l * A l := sum_congr rfl fun l _ ↦ by
          rw [hg, fieldAct_linkMap]
          rcases Int.units_eq_one_or (s l.dir) with h | h <;> simp [h]
      _ = ∑ x, χ (φ x) * divergence e A x := sum_gradient_mul e _ _
      _ = ∑ x, χ x * divergence e A (φ.symm x) := by
          rw [← φ.sum_comp fun x ↦ χ x * divergence e A (φ.symm x)]
          simp
  classical
  funext y
  simpa [Pi.single_apply] using key (Pi.single y 1)

variable [LinearOrder ι]

/-- **The curl form is invariant**: `∑ₚ (curl (φ A))_p² = ∑ₚ (curl A)_p²`, the abelian case of
`sum_apply_plaquetteHolonomy_cubicalFieldMap`. -/
theorem sum_curl_fieldAct_sq [Fintype (LatticePlaquette X ι)] (hφ : IsCubical e φ σ s)
    (A : LatticeLink X ι → ℝ) :
    ∑ p, curl e (fieldAct e φ σ s A) p ^ 2 = ∑ p, curl e A p ^ 2 := by
  have h := sum_apply_plaquetteHolonomy_cubicalFieldMap hφ (M := ℝ)
    (f := fun g : Multiplicative ℝ ↦ Multiplicative.toAdd g ^ 2)
    (fun c g ↦ by simp only [mul_inv_cancel_comm]) (fun g ↦ by simp only [toAdd_inv, neg_sq])
    fun l ↦ Multiplicative.ofAdd (A l)
  rw [← ofAdd_fieldAct] at h
  simpa only [curl_eq_toAdd_plaquetteHolonomy] using h

/-- **The curl form is invariant**: `∑ₚ curl (φ A)_p curl (φ A')_p = ∑ₚ curl A_p curl A'_p`, by
polarisation of `sum_curl_fieldAct_sq`. -/
theorem sum_curl_fieldAct_mul [Fintype (LatticePlaquette X ι)] (hφ : IsCubical e φ σ s)
    (A A' : LatticeLink X ι → ℝ) :
    ∑ p, curl e (fieldAct e φ σ s A) p * curl e (fieldAct e φ σ s A') p =
      ∑ p, curl e A p * curl e A' p := by
  have hpol : ∀ B B' : LatticeLink X ι → ℝ, ∑ p, curl e B p * curl e B' p =
      (∑ p, curl e (B + B') p ^ 2 - ∑ p, curl e B p ^ 2 - ∑ p, curl e B' p ^ 2) / 2 :=
    fun B B' ↦ by
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [map_add, Pi.add_apply]
      ring
  rw [hpol, hpol, ← fieldAct_add, sum_curl_fieldAct_sq hφ, sum_curl_fieldAct_sq hφ,
    sum_curl_fieldAct_sq hφ]

end Cubical

section Torus

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]
  {φf : (ι → ZMod (L * N)) ≃ (ι → ZMod (L * N))} {φc : (ι → ZMod N) ≃ (ι → ZMod N)}
  {σ : Equiv.Perm ι} {s : ι → ℤˣ}

/-- **One straight-line average step is covariant** under a cubical bijection `φf` of the fine
torus and a cubical bijection `φc` of the coarse torus with the same directions and signs, mapping
block centres to block centres and keeping the block offsets: `Q (φf A) = φc (Q A)`. -/
theorem torusLineAverage_fieldAct (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusLineAverage L N (fieldAct (Pi.single · 1) φf σ s A) =
      fieldAct (Pi.single · 1) φc σ s (torusLineAverage L N A) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hstart : ∀ z (n : ι → ℤ), φf (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1) =
      torusBlockCenter L N (φc z) + ∑ ν, cubicalOffset σ s n ν • Pi.single ν 1 := fun z n ↦ by
    rw [cubical_add_sum_zsmul hφf, hcen]
  have hreidx : ∀ f : (ι → ℤ) → ℝ, ∑ n ∈ blockOffsets L, f n =
      ∑ n ∈ blockOffsets L, f (cubicalOffset σ s n) := fun f ↦ by
    conv_lhs => rw [← map_cubicalOffset_blockOffsets hoff]
    rw [sum_map]
    rfl
  funext c
  obtain ⟨⟨z, μ⟩, rfl⟩ := (linkMap (Pi.single · 1) φc σ s).surjective c
  rw [fieldAct_linkMap, torusLineAverage_apply, torusLineAverage_apply, hreidx, mul_sum,
    linkMap_apply]
  rcases Int.units_eq_one_or (s μ) with h | h
  · simp only [edgeLink, h, ↓reduceIte]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← pathSum_fieldAct_map hφf A, List.map_replicate, hstart]
    simp [stepMap, h]
  · simp only [edgeLink, h, hne, ↓reduceIte]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← pathSum_fieldAct_map hφf A, List.map_replicate, hstart]
    simp only [stepMap, h, hne, ↓reduceIte, Bool.not_true]
    set Y := torusBlockCenter L N (φc z) + ∑ ν, cubicalOffset σ s n ν • Pi.single ν 1
    have hrev : pathSum (Pi.single · 1) (fieldAct (Pi.single · 1) φf σ s A) Y
        (List.replicate L (σ μ, false)) = -pathSum (Pi.single · 1)
          (fieldAct (Pi.single · 1) φf σ s A) (Y - L • Pi.single (σ μ) 1)
            (List.replicate L (σ μ, true)) := by
      have := pathSum_invRev (e := (Pi.single · 1)) (fieldAct (Pi.single · 1) φf σ s A)
        (Y - L • Pi.single (σ μ) 1) (List.replicate L (σ μ, true))
      rwa [pathEnd_replicate, sub_add_cancel, invRev_replicate] at this
    have hc : torusBlockCenter L N (φc z - Pi.single (σ μ) 1) =
        torusBlockCenter L N (φc z) - L • (Pi.single (σ μ) 1 : ι → ZMod (L * N)) := by
      rw [eq_sub_iff_add_eq, ← torusBlockCenter_add_single, sub_add_cancel]
    rw [hrev, hc, sub_add_eq_add_sub]
    push_cast
    ring

omit [NeZero L] [NeZero N] in
/-- **One site average step is covariant**: `Q (χ ∘ φf⁻¹) = (Q χ) ∘ φc⁻¹`. -/
theorem torusSiteAverage_comp_symm (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (χ : (ι → ZMod (L * N)) → ℝ) :
    torusSiteAverage L N (fun x ↦ χ (φf.symm x)) = fun z ↦ torusSiteAverage L N χ (φc.symm z) := by
  funext z
  obtain ⟨z, rfl⟩ := φc.surjective z
  rw [torusSiteAverage_apply, torusSiteAverage_apply, Equiv.symm_apply_apply]
  conv_lhs => rw [← map_cubicalOffset_blockOffsets hoff, sum_map]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Embedding.coeFn_mk, ← hcen, ← cubical_add_sum_zsmul hφf, Equiv.symm_apply_apply]

end Torus

section Minimizer

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {σ : Equiv.Perm ι}
  {s : ι → ℤˣ}

/-- **The Landau minimiser is covariant** (MBM1.tex:1322–1331, "the averaging, axial and Landau
constraints are preserved, and uniqueness identifies the transformed minimizers"): if a cubical
bijection `φf` of the fine torus and a bijection `φc` of the coarse torus intertwine the `k`-step
line and site averages, then `H_k (φc B) = φf (H_k B)`. -/
theorem lineLandauMinimizer_fieldAct {k : ℕ}
    {φf : (ι → ZMod (towerSize L N k)) ≃ (ι → ZMod (towerSize L N k))}
    {φc : (ι → ZMod N) ≃ (ι → ZMod N)} (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hQ : ∀ A, iterLineAverage L N k (fieldAct (Pi.single · 1) φf σ s A) =
      fieldAct (Pi.single · 1) φc σ s (iterLineAverage L N k A))
    (hQs : ∀ χ, iterSiteAverage L N k (fun x ↦ χ (φf.symm x)) =
      fun z ↦ iterSiteAverage L N k χ (φc.symm z))
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L N k (fieldAct (Pi.single · 1) φc σ s B) =
      fieldAct (Pi.single · 1) φf σ s (lineLandauMinimizer L N k B) := by
  have hH := (eq_lineLandauMinimizer_iff_forall k B (lineLandauMinimizer L N k B)).1 rfl
  refine ((eq_lineLandauMinimizer_iff_forall k _ _).2 ⟨?_, fun A' hA' ↦ ?_, fun χ hχ ↦ ?_⟩).symm
  · rw [hQ, hH.1]
  · have hA₀ := fieldAct_pullback (e := (Pi.single · 1)) (φ := φf) (σ := σ) (s := s) A'
    set A₀ := fun l ↦ ((s l.dir : ℤ) : ℝ) * A' (linkMap (Pi.single · 1) φf σ s l)
    have hQ₀ : iterLineAverage L N k A₀ = 0 := by
      refine fieldAct_injective (e := (Pi.single · 1)) (φ := φc) (σ := σ) (s := s) ?_
      rw [← hQ, hA₀, hA', fieldAct_zero]
    rw [← hA₀, sum_curl_fieldAct_mul hφf]
    exact hH.2.1 A₀ hQ₀
  · set χ₀ : (ι → ZMod (towerSize L N k)) → ℝ := fun y ↦ χ (φf y) with hχ₀def
    have hχ₀ : (fun x ↦ χ₀ (φf.symm x)) = χ := by
      funext x
      simp [χ₀]
    have hQ₀ : iterSiteAverage L N k χ₀ = 0 := by
      have h := hQs χ₀
      rw [hχ₀, hχ] at h
      funext z
      simpa using (congrFun h (φc z)).symm
    have hgrad : gradient (Pi.single · 1) χ =
        fieldAct (Pi.single · 1) φf σ s (gradient (Pi.single · 1) χ₀) := by
      rw [← gradient_comp_symm hφf, hχ₀]
    rw [hgrad, divergence_fieldAct hφf, divergence_fieldAct hφf,
      φf.symm.sum_comp fun x ↦ divergence (Pi.single · 1) (lineLandauMinimizer L N k B) x *
        divergence (Pi.single · 1) (gradient (Pi.single · 1) χ₀) x]
    exact hH.2.2 _ hQ₀

omit [Fintype ι] in
/-- **The block symmetries are cubical**: `x ↦ g • x` with `σ = r.right`,
`s i = r.left (r.right i)`. -/
theorem isCubical_toPerm_blockSymm {M : ℕ} (t : ℕ) (r : SignedPerm ι) (a : ι → ℤ) :
    IsCubical (fun i ↦ (Pi.single i 1 : ι → ZMod M))
      (MulAction.toPerm (blockSymm t r a) : Equiv.Perm (ι → ZMod M)) r.right
      fun i ↦ r.left (r.right i) :=
  fun x i ↦ by simpa using AffineSignedPerm.smul_add_single (blockSymm t r a) x i

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- The block symmetry of the level `k + 1` is that of the blocks of side `L` with the translation
of the coarse block symmetry of the level `k` (`blockSymm_mul_eq`). -/
theorem exists_blockSymm_pow_succ_eq (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ) (k : ℕ) :
    ∃ b, blockSymm (L ^ (k + 1)) r a = blockSymm L r b ∧
      blockSymm 1 r b = blockSymm (L ^ k) r a :=
  ⟨_, by rw [pow_succ, blockSymm_mul_eq hL hL.pow],
    by rw [← blockSymm_mul_eq odd_one hL.pow, mul_one]⟩

/-- **The `k`-step line average is covariant** under the block symmetries, `L` odd:
`Q_k (g_k A) = g (Q_k A)`, `g_k = blockSymm (L ^ k) r a` on the fine torus, `g = x ↦ r x + a`. -/
theorem iterLineAverage_fieldAct_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ) (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    iterLineAverage L N k (fieldAct (Pi.single · 1)
        (MulAction.toPerm (blockSymm (L ^ k) r a) : Equiv.Perm (ι → ZMod (towerSize L N k))) r.right
        (fun i ↦ r.left (r.right i)) A) =
      fieldAct (Pi.single · 1) (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N))
        r.right (fun i ↦ r.left (r.right i)) (iterLineAverage L N k A) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    obtain ⟨b, hb, hb'⟩ := exists_blockSymm_pow_succ_eq hL r a k
    have hstep := torusLineAverage_fieldAct (N := towerSize L N k)
      (φc := (MulAction.toPerm (blockSymm 1 r b) : Equiv.Perm (ι → ZMod (towerSize L N k))))
      (isCubical_toPerm_blockSymm L r b) (fun z ↦ blockSymm_smul_torusBlockCenter r b z)
      fun n hn ↦ cubicalOffset_mem_blockOffsets r (.inl hL) hn
    rw [hb]
    exact (congrArg (iterLineAverage L N k) (hstep A)).trans (by rw [hb', ih]; rfl)

/-- **The `k`-step site average is covariant** under the block symmetries, `L` odd. -/
theorem iterSiteAverage_comp_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ) (k : ℕ)
    (χ : (ι → ZMod (towerSize L N k)) → ℝ) :
    iterSiteAverage L N k
        (fun x ↦ χ ((MulAction.toPerm (blockSymm (L ^ k) r a) :
          Equiv.Perm (ι → ZMod (towerSize L N k))).symm x)) =
      fun z ↦ iterSiteAverage L N k χ
        ((MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)).symm z) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    obtain ⟨b, hb, hb'⟩ := exists_blockSymm_pow_succ_eq hL r a k
    have hstep := torusSiteAverage_comp_symm (N := towerSize L N k)
      (φc := (MulAction.toPerm (blockSymm 1 r b) : Equiv.Perm (ι → ZMod (towerSize L N k))))
      (isCubical_toPerm_blockSymm L r b) (fun z ↦ blockSymm_smul_torusBlockCenter r b z)
      fun n hn ↦ cubicalOffset_mem_blockOffsets r (.inl hL) hn
    rw [hb]
    exact (congrArg (iterSiteAverage L N k) (hstep χ)).trans
      (by rw [hb', ih (torusSiteAverage L (towerSize L N k) χ)]; rfl)

/-- **The Landau minimiser is covariant under the block symmetries** (MBM1.tex:1322–1331, "the
exact kernels commute with these transformations"), `L` odd, for every signed permutation `r`
of the axes and translation `a`: `H_k (g B) = g_k (H_k B)`, `g = x ↦ r x + a` on the coarse torus,
`g_k = blockSymm (L ^ k) r a` on the fine torus, reversed links carrying `-B`. -/
theorem lineLandauMinimizer_fieldAct_blockSymm (hL : Odd L) (r : SignedPerm ι) (a : ι → ℤ)
    (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L N k (fieldAct (Pi.single · 1)
        (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) B) =
      fieldAct (Pi.single · 1)
        (MulAction.toPerm (blockSymm (L ^ k) r a) : Equiv.Perm (ι → ZMod (towerSize L N k)))
        r.right (fun i ↦ r.left (r.right i)) (lineLandauMinimizer L N k B) :=
  lineLandauMinimizer_fieldAct (isCubical_toPerm_blockSymm _ r a)
    (iterLineAverage_fieldAct_blockSymm hL r a k) (iterSiteAverage_comp_blockSymm hL r a k) B

/-- **The kernel of the Landau minimiser is covariant** under the block symmetries, `L` odd:
`H_k(g_k b, g b') = ε(b) ε(b') H_k(b, b')`, `ε(b) = r.left (r.right b.dir)` the orientation sign. -/
theorem lineLandauMinimizer_single_linkMap_blockSymm (hL : Odd L) (r : SignedPerm ι)
    (a : ι → ℤ) (k : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N k)) ι)
    (b' : LatticeLink (ι → ZMod N) ι) :
    lineLandauMinimizer L N k (Pi.single (linkMap (Pi.single · 1)
        (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) r.right
          (fun i ↦ r.left (r.right i)) b') 1)
        (linkMap (Pi.single · 1)
          (MulAction.toPerm (blockSymm (L ^ k) r a) : Equiv.Perm (ι → ZMod (towerSize L N k)))
          r.right (fun i ↦ r.left (r.right i)) b) =
      ((r.left (r.right b.dir) : ℤ) : ℝ) * ((r.left (r.right b'.dir) : ℤ) : ℝ) *
        lineLandauMinimizer L N k (Pi.single b' 1) b := by
  have hss : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have h1 : (Pi.single (linkMap (Pi.single · 1)
      (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) b') 1 : LatticeLink (ι → ZMod N) ι → ℝ) =
      fieldAct (Pi.single · 1)
        (MulAction.toPerm (blockSymm 1 r a) : Equiv.Perm (ι → ZMod N)) r.right
        (fun i ↦ r.left (r.right i)) (((r.left (r.right b'.dir) : ℤ) : ℝ) • Pi.single b' 1) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one, fieldAct_single, hss]
  rw [h1, lineLandauMinimizer_fieldAct_blockSymm hL r a k, fieldAct_linkMap, map_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

end Minimizer

end LatticeGauge.Abelian
