/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticExpFamily

/-!
# Folding magnetic kernels onto a coarse lattice
-/

@[expose] public section

open Complex Finset
open scoped Matrix

namespace MagneticKernel

/-! ### The decomposition of a site into a coarse site and a cell offset -/

section Decomposition

variable {ι : Type*} {L : ℕ}

/-- The offset `r ∈ {0, …, L - 1}^ι` of a site in its cell, as a vector of `ℤ^ι`. -/
def cellOffset (r : ι → Fin L) : ι → ℤ :=
  fun a ↦ (r a : ℤ)

@[simp]
theorem cellOffset_apply (r : ι → Fin L) (a : ι) : cellOffset r a = (r a : ℤ) :=
  rfl

variable (L) [NeZero L]

theorem cellOffset_zero : cellOffset (0 : ι → Fin L) = 0 := by
  funext a
  simp

theorem divModEquiv_symm_apply' (p : ℤ × Fin L) :
    (Int.divModEquiv L).symm p = L • p.1 + (p.2 : ℤ) := by
  rw [Int.divModEquiv_symm_apply, nsmul_eq_mul, mul_comm]

/-- **The decomposition of a site into a coarse site and a cell offset**,
`x = L ⌊x / L⌋ + (x mod L)` coordinatewise: `ℤ^ι ≃ ℤ^ι × {0, …, L - 1}^ι`. -/
def foldEquiv : (ι → ℤ) ≃ (ι → ℤ) × (ι → Fin L) where
  toFun x := (fun a ↦ (Int.divModEquiv L (x a)).1, fun a ↦ (Int.divModEquiv L (x a)).2)
  invFun p := L • p.1 + cellOffset p.2
  left_inv x := by
    funext a
    have h := (Int.divModEquiv L).symm_apply_apply (x a)
    rw [divModEquiv_symm_apply'] at h
    simpa using h
  right_inv p := by
    have h (a : ι) : (L • p.1 + cellOffset p.2) a = (Int.divModEquiv L).symm (p.1 a, p.2 a) := by
      rw [divModEquiv_symm_apply']
      rfl
    refine Prod.ext (funext fun a ↦ ?_) (funext fun a ↦ ?_) <;>
      simp only [h, Equiv.apply_symm_apply]

@[simp]
theorem foldEquiv_symm_apply (p : (ι → ℤ) × (ι → Fin L)) :
    (foldEquiv L).symm p = L • p.1 + cellOffset p.2 :=
  rfl

theorem foldEquiv_smul_add (y : ι → ℤ) (r : ι → Fin L) :
    foldEquiv L (L • y + cellOffset r) = (y, r) :=
  (foldEquiv L).apply_symm_apply (y, r)

theorem foldEquiv_smul (y : ι → ℤ) : foldEquiv L (L • y) = (y, 0) := by
  rw [← foldEquiv_smul_add L y 0, cellOffset_zero, add_zero]

/-- **The decomposition is unique**: `L y + r = L y' + r'` iff `y = y'` and `r = r'`. -/
theorem smul_add_cellOffset_inj {y y' : ι → ℤ} {r r' : ι → Fin L} :
    L • y + cellOffset r = L • y' + cellOffset r' ↔ y = y' ∧ r = r' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have := congrArg (foldEquiv L) h
  rw [foldEquiv_smul_add, foldEquiv_smul_add] at this
  exact Prod.mk.inj this

/-- Every site is `L y + r` for a coarse site `y` and a cell offset `r`. -/
theorem exists_eq_smul_add_cellOffset (x : ι → ℤ) :
    ∃ (y : ι → ℤ) (r : ι → Fin L), x = L • y + cellOffset r :=
  ⟨(foldEquiv L x).1, (foldEquiv L x).2, ((foldEquiv L).symm_apply_apply x).symm⟩

end Decomposition

/-! ### Alternating phases -/

section Alternating

variable {G : Type*} [AddCommGroup G] {θ : G →+ G →+ ℝ}

/-- An alternating bi-additive form is antisymmetric. -/
theorem apply_swap_of_alt (hθ : ∀ x, θ x x = 0) (x y : G) : θ y x = -θ x y := by
  have := hθ (x + y)
  simp only [map_add, AddMonoidHom.add_apply, hθ] at this
  linarith

/-- **The cocycle identity of the folded phase**: for `x = a₁ + r - r''`, `x' = a₂ + r'' - r'`,
`θ(x, x') + φ(a₁ + a₂; r, r') = θ(a₁, a₂) + φ(a₁; r, r'') + φ(a₂; r'', r')` with
`φ(a; r, r') = θ(a, r + r') + θ(r, r')`. -/
theorem fold_cocycle (hθ : ∀ x, θ x x = 0) (a₁ a₂ r r'' r' : G) :
    θ (a₁ + r - r'') (a₂ + r'' - r') + (θ (a₁ + a₂) (r + r') + θ r r') =
      θ a₁ a₂ + (θ a₁ (r + r'') + θ r r'') + (θ a₂ (r'' + r') + θ r'' r') := by
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  linear_combination apply_swap_of_alt hθ a₂ r - apply_swap_of_alt hθ a₂ r'' - hθ r''

/-- **The gauge identity of the fold**: `θ(a, r) + θ(a + r, b + r') = θ(a, b) + φ(a - b; r, r') +
θ(b, r')`, with `φ(a; r, r') = θ(a, r + r') + θ(r, r')`. -/
theorem fold_gauge (hθ : ∀ x, θ x x = 0) (a b r r' : G) :
    θ a r + θ (a + r) (b + r') = θ a b + (θ (a - b) (r + r') + θ r r') + θ b r' := by
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  linear_combination apply_swap_of_alt hθ b r

end Alternating

/-! ### Sums over the support of a reduced kernel -/

section Sums

variable {G : Type*} [AddCommGroup G] {n : Type*} [Fintype n]

/-- `op θ k` is the sum of the monomials of `k` over any finite set containing its support. -/
theorem op_eq_sum_of_support_subset (θ : G →+ G →+ ℝ) (k : G →₀ Matrix n n ℂ) {S : Finset G}
    (hS : k.support ⊆ S) (c : G → n → ℂ) : op θ k c = ∑ v ∈ S, mono θ v (k v) c :=
  Finsupp.sum_of_support_subset k hS _ fun v _ ↦ mono_zero_left θ v c

/-- The weighted convolution as a sum over any finite set containing the support of `k`:
`(k ⋆_g l)(u) = ∑_v g(v, u - v) k(v) l(u - v)`. -/
theorem wconv_apply_eq_sum (g : G → G → ℂ) (k l : G →₀ Matrix n n ℂ) {S : Finset G}
    (hS : k.support ⊆ S) (u : G) :
    wconv g k l u = ∑ v ∈ S, g v (u - v) • (k v * l (u - v)) := by
  classical
  have hin (v : G) : ∑ w ∈ l.support, (if v + w = u then g v w • (k v * l w) else 0) =
      g v (u - v) • (k v * l (u - v)) := by
    rw [Finset.sum_eq_single (u - v)]
    · simp
    · intro w _ hw
      refine ite_eq_right fun h ↦ hw ?_
      rw [← h]
      abel
    · intro hu
      simp [Finsupp.notMem_support_iff.1 hu]
  rw [wconv_apply]
  simp_rw [hin]
  exact Finset.sum_subset hS fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.1 hv]

end Sums

/-! ### Folding reduced kernels -/

section Fold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} (L : ℕ) [NeZero L]

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
/-- The adjoint kernel at `v` is `k(-v)ᴴ`. -/
theorem adjK_apply (k : (ι → ℤ) →₀ Matrix n n ℂ) (v : ι → ℤ) : adjK k v = (k (-v))ᴴ := by
  classical
  induction k using Finsupp.induction_linear with
  | zero => simp [adjK]
  | add k l hk hl =>
    rw [adjK_add, Finsupp.add_apply, hk, hl, Finsupp.add_apply, Matrix.conjTranspose_add]
  | single u A =>
    rw [adjK_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : u = -v
    · subst h
      simp
    · rw [ite_eq_right (fun h' ↦ h (by rw [← h', neg_neg])), ite_eq_right h,
        Matrix.conjTranspose_zero]

/-- The coarse sites `w` such that `L w + r - r'` lies in the support of `k` for some cell
offsets `r, r'`. -/
noncomputable def foldSupport {M : Type*} [Zero M] (k : (ι → ℤ) →₀ M) : Finset (ι → ℤ) :=
  (k.support ×ˢ (univ : Finset (ι → Fin L))).image fun p ↦ (foldEquiv L (p.1 + cellOffset p.2)).1

omit [Fintype ι] [DecidableEq ι] in
theorem smul_add_cellOffset_sub_eq_iff {w w' : ι → ℤ} {r r' r'' : ι → Fin L} :
    L • w + cellOffset r - cellOffset r' = L • w' + cellOffset r - cellOffset r'' ↔
      w = w' ∧ r' = r'' := by
  rw [← sub_eq_zero, show L • w + cellOffset r - cellOffset r' -
    (L • w' + cellOffset r - cellOffset r'') = (L • w + cellOffset r'') -
      (L • w' + cellOffset r') by abel, sub_eq_zero, smul_add_cellOffset_inj, eq_comm (a := r'')]

omit [Fintype ι] [DecidableEq ι] in
theorem smul_add_cellOffset_sub_eq_zero_iff {w : ι → ℤ} {r r' : ι → Fin L} :
    L • w + cellOffset r - cellOffset r' = 0 ↔ w = 0 ∧ r = r' := by
  rw [sub_eq_zero, show cellOffset r' = L • (0 : ι → ℤ) + cellOffset r' by simp,
    smul_add_cellOffset_inj]

theorem mem_foldSupport {M : Type*} [Zero M] {k : (ι → ℤ) →₀ M} {w : ι → ℤ}
    {r r' : ι → Fin L} (h : k (L • w + cellOffset r - cellOffset r') ≠ 0) :
    w ∈ foldSupport L k :=
  mem_image.2 ⟨(L • w + cellOffset r - cellOffset r', r'),
    mem_product.2 ⟨Finsupp.mem_support_iff.2 h, mem_univ _⟩,
    by simp only [sub_add_cancel, foldEquiv_smul_add]⟩

/-- **Reindexing a sum over the support of `k`** by the coarse site `w` and the cell offset `r'`
of `v = L w + r - r'`, for a fixed cell offset `r`. -/
theorem sum_support_eq_sum_foldSupport {M E : Type*} [Zero M] [AddCommMonoid E]
    (k : (ι → ℤ) →₀ M) {T : Finset (ι → ℤ)} (hT : foldSupport L k ⊆ T) (r : ι → Fin L)
    (f : (ι → ℤ) → E) (hf : ∀ v, k v = 0 → f v = 0) :
    ∑ v ∈ k.support, f v =
      ∑ w ∈ T, ∑ r' : ι → Fin L, f (L • w + cellOffset r - cellOffset r') := by
  rw [← Finset.sum_product' (f := fun w r' ↦ f (L • w + cellOffset r - cellOffset r'))]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ L • p.1 + cellOffset r - cellOffset p.2)
    (fun p _ hp ↦ Finsupp.mem_support_iff.2 fun h ↦ hp (hf _ h)) ?_ ?_ fun _ _ _ ↦ rfl
  · intro p _ _ q _ _ h
    obtain ⟨h₁, h₂⟩ := (smul_add_cellOffset_sub_eq_iff L).1 h
    exact Prod.ext h₁ h₂
  · intro v hv hfv
    set u := foldEquiv L (cellOffset r - v)
    have hu : L • u.1 + cellOffset u.2 = cellOffset r - v := by
      rw [← foldEquiv_symm_apply]
      exact (foldEquiv L).symm_apply_apply _
    have hv' : L • -u.1 + cellOffset r - cellOffset u.2 = v := by
      rw [smul_neg, show v = cellOffset r - (L • u.1 + cellOffset u.2) by rw [hu]; abel]
      abel
    refine ⟨(-u.1, u.2),
      mem_product.2 ⟨hT (mem_foldSupport L (r := r) (r' := u.2) ?_), mem_univ _⟩, ?_, hv'⟩
    · rw [hv']
      exact Finsupp.mem_support_iff.1 hv
    · simpa only [hv'] using hfv

/-- **The fold of a reduced kernel with the weight `g`**: the reduced kernel of the coarse lattice,
with fibre `{0, …, L - 1}^ι × n`, `w ↦ ((r, i), (r', j)) ↦ g(w, r, r') k(L w + r - r')_{ij}`. -/
noncomputable def foldKer (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    (ι → ℤ) →₀ Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  Finsupp.ofSupportFinite
    (fun w ↦ Matrix.of fun ri rj ↦
      g w ri.1 rj.1 * k (L • w + cellOffset ri.1 - cellOffset rj.1) ri.2 rj.2)
    ((foldSupport L k).finite_toSet.subset fun w hw ↦ by
      by_contra h
      apply hw
      ext ri rj
      have : k (L • w + cellOffset ri.1 - cellOffset rj.1) = 0 := by
        by_contra h'
        exact h (mem_foldSupport L h')
      simp only [Matrix.of_apply, this, Matrix.zero_apply, mul_zero])

variable {L} in
theorem foldKer_apply (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) (w : ι → ℤ) (r r' : ι → Fin L) (i j : n) :
    foldKer L g k w (r, i) (r', j) = g w r r' * k (L • w + cellOffset r - cellOffset r') i j :=
  rfl

theorem support_foldKer_subset (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) : (foldKer L g k).support ⊆ foldSupport L k := by
  intro w hw
  by_contra h
  apply Finsupp.mem_support_iff.1 hw
  ext ⟨r, i⟩ ⟨r', j⟩
  have : k (L • w + cellOffset r - cellOffset r') = 0 := by
    by_contra h'
    exact h (mem_foldSupport L h')
  simp only [foldKer_apply, this, Matrix.zero_apply, mul_zero]

theorem foldKer_add (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ)
    (k l : (ι → ℤ) →₀ Matrix n n ℂ) : foldKer L g (k + l) = foldKer L g k + foldKer L g l := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  simp only [foldKer_apply, Finsupp.add_apply, Matrix.add_apply, mul_add]

theorem foldKer_smul (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ) (z : ℂ)
    (k : (ι → ℤ) →₀ Matrix n n ℂ) : foldKer L g (z • k) = z • foldKer L g k := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  simp only [foldKer_apply, Finsupp.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem foldKer_zero (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ) :
    foldKer L g (0 : (ι → ℤ) →₀ Matrix n n ℂ) = 0 := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  simp [foldKer_apply]

/-- The fold of the unit kernel `δ_0 1` is diagonal, with the weight on the diagonal. -/
theorem foldKer_single_zero_one [DecidableEq n]
    (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ) :
    foldKer L g (Finsupp.single 0 (1 : Matrix n n ℂ)) =
      Finsupp.single 0 (Matrix.diagonal fun ri ↦ g 0 ri.1 ri.1) := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  rw [foldKer_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : w = 0 ∧ r = r'
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ((smul_add_cellOffset_sub_eq_zero_iff L).2 ⟨rfl, rfl⟩).symm,
      ite_eq_left rfl, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · have h₁ : ¬ (0 : ι → ℤ) = L • w + cellOffset r - cellOffset r' := fun h' ↦
      h ((smul_add_cellOffset_sub_eq_zero_iff L).1 h'.symm)
    rw [ite_eq_right h₁, Matrix.zero_apply, mul_zero]
    by_cases hw : w = 0
    · subst hw
      rw [ite_eq_left rfl, Matrix.diagonal_apply_ne]
      intro h'
      exact h ⟨rfl, congrArg Prod.fst h'⟩
    · rw [ite_eq_right (Ne.symm hw), Matrix.zero_apply]

/-! #### The fold of the weighted convolution -/

variable [Fintype n]

/-- **The entries of the fold of a weighted convolution**, as a sum over the coarse site `w₁` and
the cell offset `r''` of the intermediate site `L w₁ + r - r''`. -/
theorem foldKer_wconv_apply (h : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ)
    (g : (ι → ℤ) → (ι → ℤ) → ℂ) (k l : (ι → ℤ) →₀ Matrix n n ℂ) {T : Finset (ι → ℤ)}
    (hT : foldSupport L k ⊆ T) (w : ι → ℤ) (r r' : ι → Fin L) (i j : n) :
    foldKer L h (wconv g k l) w (r, i) (r', j) =
      ∑ w₁ ∈ T, ∑ r'' : ι → Fin L, ∑ m, h w r r' * g (L • w₁ + cellOffset r - cellOffset r'')
        (L • (w - w₁) + cellOffset r'' - cellOffset r') *
          (k (L • w₁ + cellOffset r - cellOffset r'') i m *
            l (L • (w - w₁) + cellOffset r'' - cellOffset r') m j) := by
  rw [foldKer_apply, wconv_apply_eq_sum g k l subset_rfl, Matrix.sum_apply, Finset.mul_sum,
    sum_support_eq_sum_foldSupport L k hT r]
  · refine sum_congr rfl fun w₁ _ ↦ sum_congr rfl fun r'' _ ↦ ?_
    rw [show L • w + cellOffset r - cellOffset r' - (L • w₁ + cellOffset r - cellOffset r'') =
      L • (w - w₁) + cellOffset r'' - cellOffset r' by rw [smul_sub]; abel]
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  · intro v hv
    simp [hv]

omit [NeZero L] in
/-- **The entries of a weighted convolution of reduced kernels of the coarse lattice**, as a sum
over the coarse site `w₁` and the intermediate fibre index `(r'', m)`. -/
theorem wconv_apply_prod (g : (ι → ℤ) → (ι → ℤ) → ℂ)
    (K M : (ι → ℤ) →₀ Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ) {T : Finset (ι → ℤ)}
    (hT : K.support ⊆ T) (w : ι → ℤ) (r r' : ι → Fin L) (i j : n) :
    wconv g K M w (r, i) (r', j) = ∑ w₁ ∈ T, ∑ r'' : ι → Fin L, ∑ m,
      g w₁ (w - w₁) * (K w₁ (r, i) (r'', m) * M (w - w₁) (r'', m) (r', j)) := by
  rw [wconv_apply_eq_sum g K M hT, Matrix.sum_apply]
  refine sum_congr rfl fun w₁ _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, smul_eq_mul,
    Finset.mul_sum]

/-! #### The folded phase -/

/-- **The folded phase** `φ(w; r, r') = θ(L w, r + r') + θ(r, r')`, `θ = intPhase Θ`. -/
def foldPhase (Θ : ι → ι → ℝ) (w : ι → ℤ) (r r' : ι → Fin L) : ℝ :=
  intPhase Θ (L • w) (cellOffset r + cellOffset r') + intPhase Θ (cellOffset r) (cellOffset r')

omit [DecidableEq ι] [NeZero L] [Fintype n] in
/-- The phase of the coarse lattice: `(L² Θ)(y, y') = Θ(L y, L y')`. -/
theorem intPhase_sq_smul (Θ : ι → ι → ℝ) (y y' : ι → ℤ) :
    intPhase ((L : ℝ) ^ 2 • Θ) y y' = intPhase Θ (L • y) (L • y') := by
  simp only [intPhase_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

variable {Θ : ι → ι → ℝ}

omit [DecidableEq ι] [NeZero L] [Fintype n] in
theorem foldPhase_zero_self (hΘ : ∀ a b, Θ b a = -Θ a b) (r : ι → Fin L) :
    foldPhase L Θ 0 r r = 0 := by
  simp [foldPhase, intPhase_self Θ hΘ]

omit [DecidableEq ι] [NeZero L] [Fintype n] in
theorem foldPhase_neg (hΘ : ∀ a b, Θ b a = -Θ a b) (w : ι → ℤ) (r r' : ι → Fin L) :
    foldPhase L Θ (-w) r' r = -foldPhase L Θ w r r' := by
  have hθ := intPhase_self Θ hΘ
  simp only [foldPhase, smul_neg, map_neg, AddMonoidHom.neg_apply, add_comm (cellOffset r')]
  rw [apply_swap_of_alt hθ (cellOffset r) (cellOffset r')]
  ring

omit [DecidableEq ι] [NeZero L] [Fintype n] in
/-- **The cocycle identity of the folded phase** on `ℤ^ι`: for `v₁ = L w₁ + r - r''` and
`v₂ = L (w - w₁) + r'' - r'`, `Θ(v₁, v₂) + φ(w; r, r') =
(L²Θ)(w₁, w - w₁) + φ(w₁; r, r'') + φ(w - w₁; r'', r')`. -/
theorem foldPhase_cocycle (hΘ : ∀ a b, Θ b a = -Θ a b) (w₁ w : ι → ℤ) (r r'' r' : ι → Fin L) :
    intPhase Θ (L • w₁ + cellOffset r - cellOffset r'')
        (L • (w - w₁) + cellOffset r'' - cellOffset r') + foldPhase L Θ w r r' =
      intPhase ((L : ℝ) ^ 2 • Θ) w₁ (w - w₁) + foldPhase L Θ w₁ r r'' +
        foldPhase L Θ (w - w₁) r'' r' := by
  have h := fold_cocycle (intPhase_self Θ hΘ) (L • w₁) (L • (w - w₁)) (cellOffset r)
    (cellOffset r'') (cellOffset r')
  rw [← smul_add, show w₁ + (w - w₁) = w by abel] at h
  rw [intPhase_sq_smul, foldPhase, foldPhase, foldPhase]
  linarith

omit [DecidableEq ι] [NeZero L] [Fintype n] in
/-- **The gauge identity of the fold** on `ℤ^ι`: `Θ(L y, r) + Θ(L y + r, L (y - w) + r') =
(L²Θ)(y, y - w) + φ(w; r, r') + Θ(L (y - w), r')`. -/
theorem foldPhase_gauge (hΘ : ∀ a b, Θ b a = -Θ a b) (y w : ι → ℤ) (r r' : ι → Fin L) :
    intPhase Θ (L • y) (cellOffset r) +
        intPhase Θ (L • y + cellOffset r) (L • (y - w) + cellOffset r') =
      intPhase ((L : ℝ) ^ 2 • Θ) y (y - w) + foldPhase L Θ w r r' +
        intPhase Θ (L • (y - w)) (cellOffset r') := by
  have h := fold_gauge (intPhase_self Θ hΘ) (L • y) (L • (y - w)) (cellOffset r) (cellOffset r')
  rw [← smul_sub, sub_sub_cancel] at h
  rw [intPhase_sq_smul, foldPhase]
  linarith

/-! #### The fold of fields and of covariant operators -/

variable (Θ)

/-- **The folded kernel** `w ↦ e^{iφ(w; r, r')} k(L w + r - r')_{ij}`, the reduced kernel of the
coarse lattice of an operator covariant for the phase `Θ` of the fine lattice
(`op_foldK`). -/
noncomputable def foldK (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    (ι → ℤ) →₀ Matrix ((ι → Fin L) × n) ((ι → Fin L) × n) ℂ :=
  foldKer L (fun w r r' ↦ exp ((foldPhase L Θ w r r' : ℂ) * I)) k

/-- **The folded field** `(y, (r, i)) ↦ e^{iΘ(L y, r)} c(L y + r)_i`: the field of the coarse
lattice with fibre `{0, …, L - 1}^ι × n`, in the gauge of `op_foldK`. -/
noncomputable def foldField (c : (ι → ℤ) → n → ℂ) (y : ι → ℤ) : (ι → Fin L) × n → ℂ :=
  fun ri ↦ phase (intPhase Θ) (L • y) (cellOffset ri.1) * c (L • y + cellOffset ri.1) ri.2

variable {Θ}

omit [Fintype n] in
theorem foldK_apply (k : (ι → ℤ) →₀ Matrix n n ℂ) (w : ι → ℤ) (r r' : ι → Fin L) (i j : n) :
    foldK L Θ k w (r, i) (r', j) =
      exp ((foldPhase L Θ w r r' : ℂ) * I) * k (L • w + cellOffset r - cellOffset r') i j :=
  rfl

omit [Fintype n] in
theorem support_foldK_subset (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    (foldK L Θ k).support ⊆ foldSupport L k :=
  support_foldKer_subset L _ k

/-- **Folding a covariant operator**: the fold of `op Θ k c` is the operator of the folded kernel,
for the phase `L²Θ` of the coarse lattice, on the folded field. -/
theorem op_foldK (hΘ : ∀ a b, Θ b a = -Θ a b) (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (c : (ι → ℤ) → n → ℂ) :
    foldField L Θ (op (intPhase Θ) k c) =
      op (intPhase ((L : ℝ) ^ 2 • Θ)) (foldK L Θ k) (foldField L Θ c) := by
  funext y ⟨r, i⟩
  rw [op_eq_sum_of_support_subset _ _ (support_foldK_subset L k),
    op_eq_sum_of_support_subset _ k subset_rfl, foldField]
  simp only [Finset.sum_apply, mono, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  rw [Finset.mul_sum, sum_support_eq_sum_foldSupport L k subset_rfl r]
  · refine sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun r' _ ↦ ?_
    rw [show L • y + cellOffset r - (L • w + cellOffset r - cellOffset r') =
      L • (y - w) + cellOffset r' by rw [smul_sub]; abel]
    simp only [foldK_apply, foldField, Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have key : phase (intPhase Θ) (L • y) (cellOffset r) *
        phase (intPhase Θ) (L • y + cellOffset r) (L • (y - w) + cellOffset r') =
        phase (intPhase ((L : ℝ) ^ 2 • Θ)) y (y - w) *
          (exp ((foldPhase L Θ w r r' : ℂ) * I) *
            phase (intPhase Θ) (L • (y - w)) (cellOffset r')) := by
      have h := congrArg (fun x : ℝ ↦ (x : ℂ) * I) (foldPhase_gauge L hΘ y w r r')
      simp only [phase, ← Complex.exp_add]
      congr 1
      push_cast at h ⊢
      linear_combination h
    linear_combination (k (L • w + cellOffset r - cellOffset r') i j *
      c (L • (y - w) + cellOffset r') j) * key
  · intro v hv
    simp [hv]

/-- **Folding the twisted convolution**: the fold of `k ⋆_Θ l` is the twisted convolution, for the
phase `L²Θ`, of the folds. -/
theorem foldK_wconv (hΘ : ∀ a b, Θ b a = -Θ a b) (k l : (ι → ℤ) →₀ Matrix n n ℂ) :
    foldK L Θ (wconv (phase (intPhase Θ)) k l) =
      wconv (phase (intPhase ((L : ℝ) ^ 2 • Θ))) (foldK L Θ k) (foldK L Θ l) := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  rw [foldK, foldKer_wconv_apply L _ _ k l subset_rfl,
    wconv_apply_prod L _ _ _ (support_foldK_subset L k)]
  refine sum_congr rfl fun w₁ _ ↦ sum_congr rfl fun r'' _ ↦ sum_congr rfl fun m _ ↦ ?_
  simp only [foldK_apply]
  have key : exp ((foldPhase L Θ w r r' : ℂ) * I) *
      phase (intPhase Θ) (L • w₁ + cellOffset r - cellOffset r'')
        (L • (w - w₁) + cellOffset r'' - cellOffset r') =
      phase (intPhase ((L : ℝ) ^ 2 • Θ)) w₁ (w - w₁) *
        (exp ((foldPhase L Θ w₁ r r'' : ℂ) * I) *
          exp ((foldPhase L Θ (w - w₁) r'' r' : ℂ) * I)) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ) * I) (foldPhase_cocycle L hΘ w₁ w r r'' r')
    simp only [phase, ← Complex.exp_add]
    congr 1
    push_cast at h ⊢
    linear_combination h
  linear_combination (k (L • w₁ + cellOffset r - cellOffset r'') i m *
    l (L • (w - w₁) + cellOffset r'' - cellOffset r') m j) * key

omit [Fintype n] in
theorem foldK_add (k l : (ι → ℤ) →₀ Matrix n n ℂ) :
    foldK L Θ (k + l) = foldK L Θ k + foldK L Θ l :=
  foldKer_add L _ k l

omit [Fintype n] in
theorem foldK_smul (z : ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    foldK L Θ (z • k) = z • foldK L Θ k :=
  foldKer_smul L _ z k

omit [Fintype n] in
/-- **The fold of the unit** `δ_0 1` is the unit. -/
theorem foldK_single_zero_one [DecidableEq n] (hΘ : ∀ a b, Θ b a = -Θ a b) :
    foldK L Θ (Finsupp.single 0 (1 : Matrix n n ℂ)) = Finsupp.single 0 1 := by
  rw [foldK, foldKer_single_zero_one]
  simp only [foldPhase_zero_self L hΘ, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Matrix.diagonal_one]

/-- **The trace per cell of the fold** is `L^d` times the trace per cell. -/
theorem cellTrace_foldK (hΘ : ∀ a b, Θ b a = -Θ a b) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    cellTrace (foldK L Θ k) = (L : ℂ) ^ Fintype.card ι * cellTrace k := by
  simp only [cellTrace, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, foldK_apply,
    smul_zero, zero_add, sub_self, foldPhase_zero_self L hΘ, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [Fintype n] in
/-- **The fold commutes with the adjoint** `k*(v) = k(-v)ᴴ`. -/
theorem foldK_adjK (hΘ : ∀ a b, Θ b a = -Θ a b) (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    foldK L Θ (adjK k) = adjK (foldK L Θ k) := by
  ext w ⟨r, i⟩ ⟨r', j⟩
  rw [foldK_apply, adjK_apply, adjK_apply, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply, foldK_apply, foldPhase_neg L hΘ,
    show -(L • w + cellOffset r - cellOffset r') = L • -w + cellOffset r' - cellOffset r by
      rw [smul_neg]; abel, star_mul']
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

end Fold

/-! ### Folding kernel jets -/

section Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
variable (L : ℕ) [NeZero L]

namespace KJet

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
@[ext]
theorem ext {J J' : KJet ι n} (h₀ : J.k₀ = J'.k₀) (h₁ : J.k₁ = J'.k₁) (h₂ : J.k₂ = J'.k₂) :
    J = J' := by
  cases J
  cases J'
  congr

variable (Θ : ι → ι → ℝ)

/-- **The fold of a kernel jet along `Θ ↦ sΘ`**: the Taylor coefficients at `s = 0`, up to `s²`,
of `e^{isφ(w; r, r')} (k₀ + s k₁ + s² k₂)(L w + r - r')` (`foldPhase`), i.e. of the fold
`foldK L (s Θ)` of the kernel `k₀ + s k₁ + s² k₂`. -/
noncomputable def fold (J : KJet ι n) : KJet ι ((ι → Fin L) × n) where
  k₀ := foldKer L (fun _ _ _ ↦ 1) J.k₀
  k₁ := foldKer L (fun _ _ _ ↦ 1) J.k₁ + foldKer L (fun w r r' ↦ I * foldPhase L Θ w r r') J.k₀
  k₂ := foldKer L (fun _ _ _ ↦ 1) J.k₂ + foldKer L (fun w r r' ↦ I * foldPhase L Θ w r r') J.k₁ +
    foldKer L (fun w r r' ↦ (I * foldPhase L Θ w r r') ^ 2 / 2) J.k₀

variable {Θ}

omit [DecidableEq n] in
/-- **The fold of the product of kernel jets is the product of the folds**, for the phase `L²Θ`
of the coarse lattice. -/
theorem fold_mul (hΘ : ∀ a b, Θ b a = -Θ a b) (J₁ J₂ : KJet ι n) :
    fold L Θ (mul (intPhase Θ) J₁ J₂) =
      mul (intPhase ((L : ℝ) ^ 2 • Θ)) (fold L Θ J₁) (fold L Θ J₂) := by
  set T := foldSupport L J₁.k₀ ∪ foldSupport L J₁.k₁ ∪ foldSupport L J₁.k₂
  have hT₀ : foldSupport L J₁.k₀ ⊆ T := subset_union_left.trans subset_union_left
  have hT₁ : foldSupport L J₁.k₁ ⊆ T := subset_union_right.trans subset_union_left
  have hT₂ : foldSupport L J₁.k₂ ⊆ T := subset_union_right
  have hs (g : (ι → ℤ) → (ι → Fin L) → (ι → Fin L) → ℂ) (k : (ι → ℤ) →₀ Matrix n n ℂ)
      (hk : foldSupport L k ⊆ T) : (foldKer L g k).support ⊆ T :=
    (support_foldKer_subset L g k).trans hk
  have hK₀ : (fold L Θ J₁).k₀.support ⊆ T := hs _ _ hT₀
  have hK₁ : (fold L Θ J₁).k₁.support ⊆ T :=
    Finsupp.support_add.trans (union_subset (hs _ _ hT₁) (hs _ _ hT₀))
  have hK₂ : (fold L Θ J₁).k₂.support ⊆ T :=
    Finsupp.support_add.trans (union_subset (Finsupp.support_add.trans
      (union_subset (hs _ _ hT₂) (hs _ _ hT₁))) (hs _ _ hT₀))
  have hc (w₁ w : ι → ℤ) (r r'' r' : ι → Fin L) :=
    congrArg (fun x : ℝ ↦ (x : ℂ)) (foldPhase_cocycle L hΘ w₁ w r r'' r')
  refine KJet.ext ?_ ?_ ?_ <;> ext w ⟨r, i⟩ ⟨r', j⟩ <;>
    simp only [mul, Finsupp.add_apply, Matrix.add_apply, wconv_apply_prod L _ _ _ hK₀,
      wconv_apply_prod L _ _ _ hK₁, wconv_apply_prod L _ _ _ hK₂] <;>
    simp only [fold, foldKer_add, Finsupp.add_apply, Matrix.add_apply] <;>
    simp only [foldKer_wconv_apply L _ _ _ _ hT₀, foldKer_wconv_apply L _ _ _ _ hT₁,
      foldKer_wconv_apply L _ _ _ _ hT₂] <;>
    simp only [foldKer_apply, Pi.one_apply, ← Finset.sum_add_distrib] <;>
    refine sum_congr rfl fun w₁ _ ↦ sum_congr rfl fun r'' _ ↦ sum_congr rfl fun m _ ↦ ?_ <;>
    have h := hc w₁ w r r'' r' <;>
    push_cast at h
  · ring
  · linear_combination (I * (J₁.k₀ (L • w₁ + cellOffset r - cellOffset r'') i m *
      J₂.k₀ (L • (w - w₁) + cellOffset r'' - cellOffset r') m j)) * h
  · linear_combination (norm := skip) (I * (J₁.k₀ (L • w₁ + cellOffset r - cellOffset r'') i m *
      J₂.k₁ (L • (w - w₁) + cellOffset r'' - cellOffset r') m j +
      J₁.k₁ (L • w₁ + cellOffset r - cellOffset r'') i m *
      J₂.k₀ (L • (w - w₁) + cellOffset r'' - cellOffset r') m j) -
      ((intPhase Θ (L • w₁ + cellOffset r - cellOffset r'')
        (L • (w - w₁) + cellOffset r'' - cellOffset r') : ℂ) + foldPhase L Θ w r r' +
        intPhase ((L : ℝ) ^ 2 • Θ) w₁ (w - w₁) + foldPhase L Θ w₁ r r'' +
        foldPhase L Θ (w - w₁) r'' r') / 2 *
      (J₁.k₀ (L • w₁ + cellOffset r - cellOffset r'') i m *
        J₂.k₀ (L • (w - w₁) + cellOffset r'' - cellOffset r') m j)) * h
    ring_nf
    simp only [I_sq]
    ring

omit [Fintype n] in
/-- **The fold of the unit kernel jet is the unit.** -/
theorem fold_one (hΘ : ∀ a b, Θ b a = -Θ a b) : fold L Θ (one : KJet ι n) = one := by
  refine KJet.ext ?_ ?_ ?_ <;>
    simp [fold, one, foldKer_zero, foldKer_single_zero_one, foldPhase_zero_self L hΘ]

end KJet

end Jet

end MagneticKernel
