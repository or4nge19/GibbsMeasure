/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFamiliesCoverChart
public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality

/-!
# The weakened coarse covariances of two tori over a covering polymer, at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261 ("the supported-row lemma
identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair endpoints") for
the carrier's complex family `weakenedCovariance` (`Model/ChamberDirac/CoarseCovarianceComplex`),
`Γ(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑`, on two tori of sides `sc K_i` with aligned unit blocks of
side `ℓ₁` and coarse blocks of side `L ℓ₁ ∣ sc`. The print's reason for the coarse penalty inverse
is l.13209–13212 ("the defining spin-matrix combination of `I` and `P_L` for `𝓑_{k,y}` involves
only one `L`-block. All these are identical finite formulas on the lift, with identical column
measures, hence identical kernels"); the symmetrized polymer propagators are compared termwise on
the walks (`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data`,
`Renormalization/WeakenedFamiliesCoverChart`). NO statement here has a summability, a smallness
or a majorant hypothesis.

* `submatrix_add_mul_mul_mul_mul_of_support`, `submatrix_add_mul_mul_mul_mul_eq_of_submatrix_eq`:
  the kernel `𝓑 + 𝓑 Q W Q' 𝓑` along a lift `e` of the outer indices on which the rows and the
  columns of `𝓑` stay in `e(T)`, and a lift `f` of the inner indices carrying the rows of `Q` and
  the columns of `Q'` at `e(T)`; on two index sets the restrictions agree when those of the
  factors do.
* `submatrix_coarsePenaltyInverse_eq_of_submatrix_eq`: the coarse penalty inverses of two index
  sets along block-closed lifts agree when the restrictions of `S` and `P` do.
* `IsTorusBlocks.card_filter_comp`: a coarse block of side `L ℓ` has `L^(n+1)` unit blocks of
  side `ℓ`.
* `IsTorusBlocks.apply_torusCast_eq_iff_of_cover`, `exists_torusCast_eq_of_isTorusBlocks_eq`,
  `exists_apply_torusCast_eq_of_comp_eq`: the aligned blocks of the reductions of the lattice
  sites whose cube lies in `X` (the block relation does not depend on the torus; a block of side
  `a ∣ sc` of such a reduction consists of such reductions).
* `exists_coverUnitBlock_map`: the unit blocks of the first torus over `X` are sent injectively
  to those of the second torus, the unit block of the reduction of a lattice site to the unit
  block of its reduction.
* **`weakenedCovariance_apply_eq_of_cover`**: the entries of `Γ(t₁)` and `Γ(t₂)` at the unit
  blocks of the reductions of any two lattice sites over `X` agree, at parameters vanishing off
  the reductions of `X` and equal along the lift.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

/-! ### The kernel `𝓑 + 𝓑 Q W Q' 𝓑` along a lift -/

section Lift

variable {R I J T U : Type*} [Semiring R] [Fintype I] [Fintype J]

/-- **The kernel `𝓑 + 𝓑 Q W Q' 𝓑` along a lift**: if the rows and the columns of `𝓑` at `e(T)`
lie in `e(T)`, and the rows of `Q` and the columns of `Q'` at `e(T)` lie over `f(U)`, the
restriction of `𝓑 + 𝓑 Q W Q' 𝓑` along `e` is computed from the restrictions of the factors
(`submatrix_mul_of_row_support`, `submatrix_mul_of_col_support`). -/
theorem submatrix_add_mul_mul_mul_mul_of_support [Fintype T] [Fintype U] {e : T → I}
    {f : U → J} (he : Injective e) (hf : Injective f) {𝓑 : Matrix I I R} {Q : Matrix I J R}
    (W : Matrix J J R) {Q' : Matrix J I R} (h𝓑r : ∀ t j, 𝓑 (e t) j ≠ 0 → j ∈ Set.range e)
    (h𝓑c : ∀ j t, 𝓑 j (e t) ≠ 0 → j ∈ Set.range e)
    (hQ : ∀ t v, Q (e t) v ≠ 0 → v ∈ Set.range f)
    (hQ' : ∀ v t, Q' v (e t) ≠ 0 → v ∈ Set.range f) :
    (𝓑 + 𝓑 * Q * W * Q' * 𝓑).submatrix e e =
      𝓑.submatrix e e + 𝓑.submatrix e e * Q.submatrix e f * W.submatrix f f *
        Q'.submatrix f e * 𝓑.submatrix e e := by
  have hBQ : ∀ t v, (𝓑 * Q) (e t) v ≠ 0 → v ∈ Set.range f := fun t v h ↦ by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rwa [Matrix.mul_apply] at h)
    obtain ⟨t', rfl⟩ := h𝓑r t j (left_ne_zero_of_mul hj)
    exact hQ t' v (right_ne_zero_of_mul hj)
  change 𝓑.submatrix e e + (𝓑 * Q * W * Q' * 𝓑).submatrix e e = _
  rw [submatrix_mul_of_col_support _ _ e he h𝓑c, submatrix_mul_of_col_support _ _ e hf hQ',
    submatrix_mul_of_row_support _ _ f hf hBQ, submatrix_mul_of_row_support _ _ f he h𝓑r]

/-- **The kernels `𝓑_i + 𝓑_i Q_i W_i Q'_i 𝓑_i` of two index sets along lifts of one index set**:
under the support hypotheses of `submatrix_add_mul_mul_mul_mul_of_support` on both sides, the
restrictions along `e₁`, `e₂` agree when the restrictions of the four factors do. -/
theorem submatrix_add_mul_mul_mul_mul_eq_of_submatrix_eq {I₂ J₂ : Type*} [Fintype I₂]
    [Fintype J₂] {e₁ : T → I} {e₂ : T → I₂} {f₁ : U → J} {f₂ : U → J₂} (he₁ : Injective e₁)
    (he₂ : Injective e₂) (hf₁ : Injective f₁) (hf₂ : Injective f₂) {𝓑₁ : Matrix I I R}
    {Q₁ : Matrix I J R} {W₁ : Matrix J J R} {Q₁' : Matrix J I R} {𝓑₂ : Matrix I₂ I₂ R}
    {Q₂ : Matrix I₂ J₂ R} {W₂ : Matrix J₂ J₂ R} {Q₂' : Matrix J₂ I₂ R}
    (h𝓑r₁ : ∀ t j, 𝓑₁ (e₁ t) j ≠ 0 → j ∈ Set.range e₁)
    (h𝓑c₁ : ∀ j t, 𝓑₁ j (e₁ t) ≠ 0 → j ∈ Set.range e₁)
    (h𝓑r₂ : ∀ t j, 𝓑₂ (e₂ t) j ≠ 0 → j ∈ Set.range e₂)
    (h𝓑c₂ : ∀ j t, 𝓑₂ j (e₂ t) ≠ 0 → j ∈ Set.range e₂)
    (hQr₁ : ∀ t v, Q₁ (e₁ t) v ≠ 0 → v ∈ Set.range f₁)
    (hQr₂ : ∀ t v, Q₂ (e₂ t) v ≠ 0 → v ∈ Set.range f₂)
    (hQc₁ : ∀ v t, Q₁' v (e₁ t) ≠ 0 → v ∈ Set.range f₁)
    (hQc₂ : ∀ v t, Q₂' v (e₂ t) ≠ 0 → v ∈ Set.range f₂)
    (h𝓑 : 𝓑₁.submatrix e₁ e₁ = 𝓑₂.submatrix e₂ e₂)
    (hQ : Q₁.submatrix e₁ f₁ = Q₂.submatrix e₂ f₂)
    (hW : W₁.submatrix f₁ f₁ = W₂.submatrix f₂ f₂)
    (hQ' : Q₁'.submatrix f₁ e₁ = Q₂'.submatrix f₂ e₂) :
    (𝓑₁ + 𝓑₁ * Q₁ * W₁ * Q₁' * 𝓑₁).submatrix e₁ e₁ =
      (𝓑₂ + 𝓑₂ * Q₂ * W₂ * Q₂' * 𝓑₂).submatrix e₂ e₂ := by
  have : Finite T := Finite.of_injective e₁ he₁
  have := Fintype.ofFinite T
  have : Finite U := Finite.of_injective f₁ hf₁
  have := Fintype.ofFinite U
  rw [submatrix_add_mul_mul_mul_mul_of_support he₁ hf₁ W₁ h𝓑r₁ h𝓑c₁ hQr₁ hQc₁,
    submatrix_add_mul_mul_mul_mul_of_support he₂ hf₂ W₂ h𝓑r₂ h𝓑c₂ hQr₂ hQc₂, h𝓑, hQ, hW, hQ']

end Lift

/-- **The coarse penalty inverses of two index sets along block-closed lifts** (QED3.tex 31a47c5
l.13209–13211: "the defining spin-matrix combination of `I` and `P_L` for `𝓑_{k,y}` involves only
one `L`-block"): if the rows of `S_i` at `e_i(T)` lie in `e_i(T)` and the restrictions of `S_i`
and `P_i` along `e_i` agree, so do those of `𝓑_y(S_i, P_i)`
(`submatrix_coarsePenaltyInverse`). -/
theorem submatrix_coarsePenaltyInverse_eq_of_submatrix_eq {ι₁ ι₂ T : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {e₁ : T → ι₁} {e₂ : T → ι₂}
    (he₁ : Injective e₁) (he₂ : Injective e₂) {S₁ P₁ : Matrix ι₁ ι₁ ℂ}
    {S₂ P₂ : Matrix ι₂ ι₂ ℂ} (hS₁ : ∀ t j, S₁ (e₁ t) j ≠ 0 → j ∈ Set.range e₁)
    (hS₂ : ∀ t j, S₂ (e₂ t) j ≠ 0 → j ∈ Set.range e₂)
    (hS : S₁.submatrix e₁ e₁ = S₂.submatrix e₂ e₂)
    (hP : P₁.submatrix e₁ e₁ = P₂.submatrix e₂ e₂) (b c y : ℝ) :
    (coarsePenaltyInverse S₁ P₁ b c y).submatrix e₁ e₁ =
      (coarsePenaltyInverse S₂ P₂ b c y).submatrix e₂ e₂ := by
  classical
  have : Finite T := Finite.of_injective e₁ he₁
  have := Fintype.ofFinite T
  rw [submatrix_coarsePenaltyInverse he₁ hS₁, submatrix_coarsePenaltyInverse he₂ hS₂, hS, hP]

/-! ### The unit blocks over a covering polymer -/

section UnitBlocks

variable {n : ℕ}

/-- **A coarse block of nested aligned blocks has `L^(n+1)` unit blocks**: for aligned unit blocks
`β` of side `ℓ` (onto) and aligned coarse blocks `π ∘ β` of side `L ℓ` of `(ℤ/N)^(n+1)`, every
fibre of `π` at a unit block has `L^(n+1)` elements (`IsTorusBlocks.card_filter` for both sides,
counted along the fibres of `β`). -/
theorem IsTorusBlocks.card_filter_comp {N L ℓ : ℕ} [NeZero N] {B Bc : Type*} [Fintype B]
    [DecidableEq Bc] {β : (Fin (n + 1) → ZMod N) → B} {π : B → Bc}
    (hβ : IsTorusBlocks ℓ β) (hπ : IsTorusBlocks (L * ℓ) (π ∘ β)) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hs : Surjective β) (b : B) : #{b' | π b' = π b} = L ^ (n + 1) := by
  classical
  obtain ⟨x, rfl⟩ := hs b
  have h1 : #{x' | π (β x') = π (β x)} = (L * ℓ) ^ (n + 1) :=
    hπ.card_filter (Nat.mul_pos hL hℓ) (ZMod.torusCast_single N) x
  have h2 : #{x' | π (β x') = π (β x)} = #{b' | π b' = π (β x)} * ℓ ^ (n + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := ({b' | π b' = π (β x)} : Finset B))
      (fun v hv ↦ by simpa using hv)]
    rw [Finset.sum_congr rfl (g := fun _ ↦ ℓ ^ (n + 1)) fun b' hb' ↦ ?_, sum_const,
      smul_eq_mul]
    simp only [mem_filter, mem_univ, true_and] at hb'
    obtain ⟨y, rfl⟩ := hs b'
    rw [← hβ.card_filter hℓ (ZMod.torusCast_single N) y]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨by rw [hv, hb'], hv⟩⟩
  rw [h2, mul_pow] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hℓ _) h1

variable {sc : ℕ} [NeZero sc] {X : Finset (Fin (n + 1) → ℤ)}

/-- **The block relation of the reductions of the lattice sites over `X` does not depend on the
torus**: `IsTorusBlocks.apply_coverSpinor_eq_iff` read at the lattice sites whose cube lies in
`X` (`exists_coverSpinorSite_eq`). -/
theorem IsTorusBlocks.apply_torusCast_eq_iff_of_cover {K₁ K₂ a : ℕ} [NeZero K₁] [NeZero K₂]
    {B₁ B₂ : Type*} {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks a β₁)
    (hβ₂ : IsTorusBlocks a β₂) (ha : 0 < a) (has : a ≤ sc)
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {x x' : Fin (n + 1) → ℤ}
    (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) :
    β₁ (ZMod.torusCast (sc * K₁) x) = β₁ (ZMod.torusCast (sc * K₁) x') ↔
      β₂ (ZMod.torusCast (sc * K₂) x) = β₂ (ZMod.torusCast (sc * K₂) x') := by
  have hs : 0 < sc := NeZero.pos sc
  obtain ⟨u, rfl, -, -⟩ := exists_coverSpinorSite_eq (X := X) (s := Unit) hs hx 1 ()
  obtain ⟨u', rfl, -, -⟩ := exists_coverSpinorSite_eq (X := X) (s := Unit) hs hx' 1 ()
  exact IsTorusBlocks.apply_coverSpinor_eq_iff (s := Unit) hβ₁ hβ₂ ha has hX₁ hX₂ u u'

/-- **The aligned block of the reduction of a lattice site over `X` consists of such
reductions**: `mem_range_coverSpinor_of_isTorusBlocks_eq` read at the lattice sites whose cube
lies in `X`, for blocks of side `a ∣ sc`. -/
theorem exists_torusCast_eq_of_isTorusBlocks_eq {K a : ℕ} [NeZero K] {B : Type*}
    {β : (Fin (n + 1) → ZMod (sc * K)) → B} (hβ : IsTorusBlocks a β) (ha : 0 < a)
    (has : a ∣ sc) {x : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    {y : Fin (n + 1) → ZMod (sc * K)} (h : β y = β (ZMod.torusCast (sc * K) x)) :
    ∃ x' : Fin (n + 1) → ℤ, (fun ν ↦ x' ν / (sc : ℤ)) ∈ X ∧
      ZMod.torusCast (sc * K) x' = y := by
  have hs : 0 < sc := NeZero.pos sc
  obtain ⟨u, rfl, -, -⟩ := exists_coverSpinorSite_eq (X := X) (s := Unit) hs hx 1 ()
  obtain ⟨u', hu'⟩ := mem_range_coverSpinor_of_isTorusBlocks_eq (v := ((y, 1), ())) hβ ha has u h
  exact ⟨coverSpinorSite sc u', coverSpinorSite_ediv_mem hs u', congrArg (fun v ↦ v.1.1) hu'⟩

/-- **The unit blocks in the coarse block of a unit block over `X` lie over `X`**: for unit blocks
`β` (onto) with coarse blocks `π ∘ β` of side `a ∣ sc`, a unit block in the coarse block of the
unit block of the reduction of a lattice site over `X` is the unit block of such a reduction. -/
theorem exists_apply_torusCast_eq_of_comp_eq {K a : ℕ} [NeZero K] {B Bc : Type*}
    {β : (Fin (n + 1) → ZMod (sc * K)) → B} {π : B → Bc} (hπ : IsTorusBlocks a (π ∘ β))
    (ha : 0 < a) (has : a ∣ sc) (hs : Surjective β) {x : Fin (n + 1) → ℤ}
    (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) {b : B}
    (h : π b = π (β (ZMod.torusCast (sc * K) x))) :
    ∃ x' : Fin (n + 1) → ℤ, (fun ν ↦ x' ν / (sc : ℤ)) ∈ X ∧
      β (ZMod.torusCast (sc * K) x') = b := by
  obtain ⟨y, rfl⟩ := hs b
  obtain ⟨x', hx', rfl⟩ := exists_torusCast_eq_of_isTorusBlocks_eq hπ ha has hx (y := y) h
  exact ⟨x', hx', rfl⟩

/-- **The unit blocks over a covering polymer on two tori** (QED3.tex 31a47c5 l.13208: "the rows
of `𝒬_k, 𝒬_k^♯` involve only one `Δ_y`"; the common lifts of the unit indices): for aligned unit
blocks of side `ℓ₁ ≤ sc` on two tori of sides `sc K_i` and a covering polymer `X` of spread at
most `K_i - 2`, the unit spinors of the first torus over the lattice sites whose cube lies in `X`
are sent injectively to the unit spinors of the second torus, the unit block of the reduction of
a lattice site `x` over `X` to the unit block of the reduction of `x`
(`IsTorusBlocks.apply_torusCast_eq_iff_of_cover`). -/
theorem exists_coverUnitBlock_map {s : Type*} {ℓ₁ K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    {B₁ B₂ : Type*} {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁}
    {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂} (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hℓ : 0 < ℓ₁) (hℓsc : ℓ₁ ≤ sc)
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) :
    ∃ e₂ : {a : B₁ × s // ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
        β₁ (ZMod.torusCast (sc * K₁) x) = a.1} → B₂ × s,
      Injective e₂ ∧ ∀ t (x : Fin (n + 1) → ℤ), (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
        β₁ (ZMod.torusCast (sc * K₁) x) = t.1.1 →
          e₂ t = (β₂ (ZMod.torusCast (sc * K₂) x), t.1.2) := by
  refine ⟨fun t ↦ (β₂ (ZMod.torusCast (sc * K₂) t.2.choose), t.1.2), fun t t' h ↦ ?_,
    fun t x hx hxt ↦ Prod.ext ?_ rfl⟩
  · have h1 : β₂ (ZMod.torusCast (sc * K₂) t.2.choose) =
        β₂ (ZMod.torusCast (sc * K₂) t'.2.choose) := (Prod.mk.inj h).1
    have h2 : t.1.2 = t'.1.2 := (Prod.mk.inj h).2
    have h3 := (IsTorusBlocks.apply_torusCast_eq_iff_of_cover hβ₁ hβ₂ hℓ hℓsc hX₁ hX₂
      t.2.choose_spec.1 t'.2.choose_spec.1).2 h1
    rw [t.2.choose_spec.2, t'.2.choose_spec.2] at h3
    exact Subtype.ext (Prod.ext h3 h2)
  · exact (IsTorusBlocks.apply_torusCast_eq_iff_of_cover hβ₁ hβ₂ hℓ hℓsc hX₁ hX₂
      t.2.choose_spec.1 hx).1 (t.2.choose_spec.2.trans hxt.symm)

end UnitBlocks

/-! ### The weakened coarse covariance over a covering polymer -/

section Covariance

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq B₂]
  [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂} {X : Finset (Fin (n + 1) → ℤ)} {ψL₁ : B₁ → ℂˣ}
  {ψL₂ : B₂ → ℂˣ} {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
  {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
  {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
  {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The weakened coarse covariances of two tori agree over a covering polymer** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13259–13261: "the supported-row lemma identifies
`H_k, H̄_k, Γ_k` at all rows used"; l.13209–13211 for the coarse penalty inverse;
prop:rgcov-supported-rows l.13115–13116 for the parameters): under the hypotheses of
`weakenedMeanField_apply_eq_of_cover` (aligned unit blocks of side `ℓ₁`, onto, coarse blocks of
side `L ℓ₁ ∣ sc`, a covering polymer `X` of spread at most `K_i - 2`, data `(z_i, ψ_i, ψ_{L,i})`
agreeing over `X`, parameters `t_i` vanishing off the reductions of `X` and agreeing along the
lift), the entries of `Γ(t_i) = 𝓑_i + a b² 𝓑_i 𝒬_i S_0^{sy}(t_i) 𝒬♯_i 𝓑_i` at the unit blocks of
the reductions of any two lattice sites `x`, `x'` over `X` agree. The outer indices are the unit
spinors over `X` (`exists_coverUnitBlock_map`), closed under the coarse blocks, on which the rows
and the columns of `𝓑_i` stay (`coarsePenaltyInverse_apply_eq_zero`) and the restrictions of
`1 ⊗ Γ` and `P_L` agree (`submatrix_coarsePenaltyInverse_eq_of_submatrix_eq`, with
`IsTorusBlocks.card_filter_comp` for the block sizes); the inner indices are the covering spinors,
where `𝒬_i`, `𝒬♯_i` agree (`blockAverageUnits_apply_coverSpinor_eq`,
`blockLiftUnits_apply_coverSpinor_eq`) and so do the weakened sums of the symmetrized polymer
propagators of `F_0` (`weakenedSum_apply_eq_of_cover`,
`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data` at the coefficients
`blockPenaltyCoeffs a b c 0`); then `submatrix_add_mul_mul_mul_mul_eq_of_submatrix_eq`.
NO summability, smallness or majorant hypothesis. -/
theorem weakenedCovariance_apply_eq_of_cover
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc)
    (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ) (Γ : Matrix s s ℂ) (a b c : ℝ)
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂)
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        z₂ (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast (sc * K₁) x, σ) = ψ₂ (ZMod.torusCast (sc * K₂) x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast (sc * K₁) x)) = ψL₂ (β₂ (ZMod.torusCast (sc * K₂) x)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (α α' : s) :
    weakenedCovariance γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
        c z₁ ψ₁ t₁ (β₁ (ZMod.torusCast (sc * K₁) x), α) (β₁ (ZMod.torusCast (sc * K₁) x'), α') =
      weakenedCovariance γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a
        b c z₂ ψ₂ t₂ (β₂ (ZMod.torusCast (sc * K₂) x), α)
        (β₂ (ZMod.torusCast (sc * K₂) x'), α') := by
  have hs : 0 < sc := NeZero.pos sc
  have hℓ : 0 < ℓ₁ := NeZero.pos ℓ₁
  have hL : 0 < L := NeZero.pos L
  have hLℓ : 0 < L * ℓ₁ := Nat.mul_pos hL hℓ
  have hℓdvd : ℓ₁ ∣ sc := (dvd_mul_left ℓ₁ L).trans hdvd
  have hℓsc : ℓ₁ ≤ sc := Nat.le_of_dvd hs hℓdvd
  have hLℓsc : L * ℓ₁ ≤ sc := Nat.le_of_dvd hs hdvd
  have hcard₁ := hβ₁.card_filter_comp hπ₁ hL hℓ hs₁
  have hcard₂ := hβ₂.card_filter_comp hπ₂ hL hℓ hs₂
  obtain ⟨e₂, he₂, he₂x⟩ := exists_coverUnitBlock_map (s := s) hβ₁ hβ₂ hℓ hℓsc hX₁ hX₂
  have hfst : ∀ t t', (e₂ t).1 = (e₂ t').1 ↔ t.1.1 = t'.1.1 := fun t t' ↦ by
    obtain ⟨x₀, hx₀, hxt⟩ := t.2
    obtain ⟨x₀', hx₀', hxt'⟩ := t'.2
    rw [he₂x t x₀ hx₀ hxt, he₂x t' x₀' hx₀' hxt', ← hxt, ← hxt']
    exact (IsTorusBlocks.apply_torusCast_eq_iff_of_cover hβ₁ hβ₂ hℓ hℓsc hX₁ hX₂ hx₀
      hx₀').symm
  have hsnd : ∀ t, (e₂ t).2 = t.1.2 := fun t ↦ by
    obtain ⟨x₀, hx₀, hxt⟩ := t.2
    exact congrArg Prod.snd (he₂x t x₀ hx₀ hxt)
  have hπiff : ∀ t t', π₂ (e₂ t).1 = π₂ (e₂ t').1 ↔ π₁ t.1.1 = π₁ t'.1.1 := fun t t' ↦ by
    obtain ⟨x₀, hx₀, hxt⟩ := t.2
    obtain ⟨x₀', hx₀', hxt'⟩ := t'.2
    rw [he₂x t x₀ hx₀ hxt, he₂x t' x₀' hx₀' hxt', ← hxt, ← hxt']
    exact (IsTorusBlocks.apply_torusCast_eq_iff_of_cover hπ₁ hπ₂ hLℓ hLℓsc hX₁ hX₂ hx₀
      hx₀').symm
  have hψLt : ∀ t, ψL₂ (e₂ t).1 = ψL₁ t.1.1 := fun t ↦ by
    obtain ⟨x₀, hx₀, hxt⟩ := t.2
    rw [he₂x t x₀ hx₀ hxt, ← hxt]
    exact (hψL x₀ hx₀).symm
  have hcl₂ : ∀ t (j : B₂ × s), π₂ j.1 = π₂ (e₂ t).1 → j ∈ Set.range e₂ := fun t j hj ↦ by
    obtain ⟨x₀, hx₀, hxt⟩ := t.2
    rw [he₂x t x₀ hx₀ hxt] at hj
    obtain ⟨x'', hx'', hxj⟩ := exists_apply_torusCast_eq_of_comp_eq hπ₂ hLℓ hdvd hs₂ hx₀ hj
    refine ⟨⟨(β₁ (ZMod.torusCast (sc * K₁) x''), j.2), x'', hx'', rfl⟩, ?_⟩
    exact (he₂x ⟨(β₁ (ZMod.torusCast (sc * K₁) x''), j.2), x'', hx'', rfl⟩ x'' hx'' rfl).trans
      (Prod.ext hxj rfl)
  have key : (weakenedCovariance γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ cubeNeighbours
        π₂ ψL₂ a b c z₂ ψ₂ t₂).submatrix e₂ e₂ =
      (weakenedCovariance γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁
        a b c z₁ ψ₁ t₁).submatrix Subtype.val Subtype.val := by
    unfold weakenedCovariance
    refine submatrix_add_mul_mul_mul_mul_eq_of_submatrix_eq he₂ Subtype.val_injective
      (coverSpinor_injective (X := X) (s := s) hs hX₂)
      (coverSpinor_injective (X := X) (s := s) hs hX₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t j h
      refine hcl₂ t j ?_
      by_contra hne
      exact h (coarsePenaltyInverse_apply_eq_zero Γ π₂ ψL₂ b c 0 fun h' ↦ hne h'.symm)
    · intro j t h
      refine hcl₂ t j ?_
      by_contra hne
      exact h (coarsePenaltyInverse_apply_eq_zero Γ π₂ ψL₂ b c 0 hne)
    · intro t j h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      refine ⟨⟨j, exists_apply_torusCast_eq_of_comp_eq hπ₁ hLℓ hdvd hs₁ hx₀ ?_⟩, rfl⟩
      rw [hxt]
      by_contra hne
      exact h (coarsePenaltyInverse_apply_eq_zero Γ π₁ ψL₁ b c 0 fun h' ↦ hne h'.symm)
    · intro j t h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      refine ⟨⟨j, exists_apply_torusCast_eq_of_comp_eq hπ₁ hLℓ hdvd hs₁ hx₀ ?_⟩, rfl⟩
      rw [hxt]
      by_contra hne
      exact h (coarsePenaltyInverse_apply_eq_zero Γ π₁ ψL₁ b c 0 hne)
    · intro t v h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [he₂x t x₀ hx₀ hxt] at h
      exact (blockAverageUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hs₁ hs₂ hℓ hℓdvd hX₁ hX₂
        hψ hx₀ t.1.2).2.1 v h
    · intro t v h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [show t.1 = (β₁ (ZMod.torusCast (sc * K₁) x₀), t.1.2) from Prod.ext hxt.symm rfl] at h
      exact (blockAverageUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hs₁ hs₂ hℓ hℓdvd hX₁ hX₂
        hψ hx₀ t.1.2).1 v h
    · intro v t h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [Matrix.smul_apply, he₂x t x₀ hx₀ hxt] at h
      exact (blockLiftUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hℓ hℓdvd hX₁ hX₂ hψ hx₀
        t.1.2).2.1 v fun h0 ↦ h (by rw [h0, smul_zero])
    · intro v t h
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [Matrix.smul_apply,
        show t.1 = (β₁ (ZMod.torusCast (sc * K₁) x₀), t.1.2) from Prod.ext hxt.symm rfl] at h
      exact (blockLiftUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hℓ hℓdvd hX₁ hX₂ hψ hx₀
        t.1.2).1 v fun h0 ↦ h (by rw [h0, smul_zero])
    · refine submatrix_coarsePenaltyInverse_eq_of_submatrix_eq he₂ Subtype.val_injective ?_ ?_
        ?_ ?_ b c 0
      · intro t j h
        refine hcl₂ t j ?_
        have hj : (e₂ t).1 = j.1 := by
          by_contra hj
          exact h (by rw [kroneckerMap_apply, one_apply_ne hj, zero_mul])
        rw [hj]
      · intro t j h
        obtain ⟨x₀, hx₀, hxt⟩ := t.2
        refine ⟨⟨j, exists_apply_torusCast_eq_of_comp_eq hπ₁ hLℓ hdvd hs₁ hx₀ ?_⟩, rfl⟩
        have hj : t.1.1 = j.1 := by
          by_contra hj
          exact h (by rw [kroneckerMap_apply, one_apply_ne hj, zero_mul])
        rw [hxt, hj]
      · ext t t'
        simp only [submatrix_apply, kroneckerMap_apply, hsnd, Matrix.one_apply]
        by_cases hc : t.1.1 = t'.1.1
        · rw [ite_eq_left hc, ite_eq_left ((hfst t t').2 hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt (hfst t t').1 hc)]
      · ext t t'
        simp only [submatrix_apply, blockMeanUnits_apply, hsnd, hψLt, hcard₁, hcard₂]
        by_cases hc : π₁ t.1.1 = π₁ t'.1.1 ∧ t.1.2 = t'.1.2
        · rw [ite_eq_left hc, ite_eq_left (And.intro ((hπiff t t').2 hc.1) hc.2)]
        · have hc₂ : ¬(π₂ (e₂ t).1 = π₂ (e₂ t').1 ∧ t.1.2 = t'.1.2) := fun h' ↦
            hc ⟨(hπiff t t').1 h'.1, h'.2⟩
          rw [ite_eq_right hc, ite_eq_right hc₂]
    · ext t u
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [submatrix_apply, submatrix_apply, he₂x t x₀ hx₀ hxt]
      conv_rhs =>
        rw [show t.1 = (β₁ (ZMod.torusCast (sc * K₁) x₀), t.1.2) from Prod.ext hxt.symm rfl]
      exact ((blockAverageUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hs₁ hs₂ hℓ hℓdvd hX₁ hX₂
        hψ hx₀ t.1.2).2.2 u).symm
    · ext u u'
      rw [submatrix_apply, submatrix_apply]
      symm
      refine weakenedSum_apply_eq_of_cover hX₁ hX₂ ht₁ ht₂ ht fun Z hZX ↦ ?_
      exact congrFun (congrFun (submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_data γ
        w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ (blockPenaltyCoeffs a b c 0)
        hX₁ hX₂ hz hψ hψL hZX).2.2 u) u'
    · ext u t
      obtain ⟨x₀, hx₀, hxt⟩ := t.2
      rw [submatrix_apply, submatrix_apply, Matrix.smul_apply, Matrix.smul_apply,
        he₂x t x₀ hx₀ hxt]
      conv_rhs =>
        rw [show t.1 = (β₁ (ZMod.torusCast (sc * K₁) x₀), t.1.2) from Prod.ext hxt.symm rfl]
      rw [(blockLiftUnits_apply_coverSpinor_eq (s := s) hβ₁ hβ₂ hℓ hℓdvd hX₁ hX₂ hψ hx₀
        t.1.2).2.2 u]
  have h₁ := he₂x ⟨(β₁ (ZMod.torusCast (sc * K₁) x), α), x, hx, rfl⟩ x hx rfl
  have h₂ := he₂x ⟨(β₁ (ZMod.torusCast (sc * K₁) x'), α'), x', hx', rfl⟩ x' hx' rfl
  have h := congrFun (congrFun key ⟨(β₁ (ZMod.torusCast (sc * K₁) x), α), x, hx, rfl⟩)
    ⟨(β₁ (ZMod.torusCast (sc * K₁) x'), α'), x', hx', rfl⟩
  rw [submatrix_apply, submatrix_apply, h₁, h₂] at h
  exact h.symm

end Covariance

end AffineSignedPerm
