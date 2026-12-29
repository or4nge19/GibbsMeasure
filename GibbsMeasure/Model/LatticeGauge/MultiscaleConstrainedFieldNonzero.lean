/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormSpecColour

/-!
# Nonzero constrained fields

The constraints of T. Bałaban, CMP 102 (1985), 277, (100): zero averages `Q y = 0` and the Landau
gauge `R Dᴴ y = 0`. They have a solution `y ≠ 0` as soon as one block of side at least `4` is read
by at most two rows for each direction, at every background and for every colour.

* `exists_mulVec_eq_zero_and_forall_torusDiffMatrix_mulVec_ne`: a field with zero averages which is
  not a covariant gradient, by counting the links, the sites and the rows of one block;
* `exists_ne_zero_constrained_of_forall_ne`: its part in the Landau gauge is a constrained field.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]

/-- The links with both ends in the cube of side `m` at the origin, by their direction. -/
local notation "ℰ[" m "]" => Σ μ : ι, {a : ι → Fin m // (a μ : ℕ) + 1 < m}

/-- A cube of side `m` has `d (m - 1) m^{d-1}` links with both ends in it. -/
theorem card_sigma_val_add_one_lt (m : ℕ) : Fintype.card ℰ[m] =
    Fintype.card ι * ((m - 1) * m ^ (Fintype.card ι - 1)) := by
  rw [Fintype.card_sigma, Finset.sum_const_nat (m := (m - 1) * m ^ (Fintype.card ι - 1)),
    Finset.card_univ]
  intro μ _
  have h1 : (univ.filter fun a : ι → Fin m ↦ (a μ : ℕ) + 1 < m) =
      Fintype.piFinset fun ν ↦ univ.filter fun x : Fin m ↦ ν = μ → (x : ℕ) + 1 < m := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h ν hν ↦ hν ▸ h, fun h ↦ h μ rfl⟩
  have h2 : #(univ.filter fun x : Fin m ↦ μ = μ → (x : ℕ) + 1 < m) = m - 1 := by
    rw [← Fintype.card_subtype, ← Fintype.card_fin_lt_of_le (Nat.sub_le m 1)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦
      ⟨fun h ↦ by have := h rfl; omega, fun h _ ↦ by omega⟩)
  have h3 : ∀ ν ∈ univ.erase μ, #(univ.filter fun x : Fin m ↦ ν = μ → (x : ℕ) + 1 < m) = m :=
    fun ν hν ↦ (congrArg Finset.card (Finset.filter_true_of_mem fun x _ h ↦
      absurd h (Finset.ne_of_mem_erase hν))).trans (Finset.card_univ.trans (Fintype.card_fin m))
  rw [Fintype.card_subtype, h1, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ μ),
    h2, Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (mem_univ μ),
    Finset.card_univ]

/-- **A field with zero averages which is not a covariant gradient**: on the torus `(ℤ/n)^d`,
`d ≥ 2`, let `B` be the cube of side `4 ≤ m ≤ n` at the origin and let `Q` have at most `2 d` rows,
for each colour, which read a link based in `B`. Then `Q v = 0` for a field `v` which is not `D s`,
at every colour field `U`. The fields on the links in `B` with zero averages have dimension at least
`(d (m - 1) m^{d-1} - 2 d) |κ|`; those of the form `D s` are given by `s` on `B`, dimension at most
`m^d |κ|`. -/
theorem exists_mulVec_eq_zero_and_forall_torusDiffMatrix_mulVec_ne [Nonempty κ] {m : ℕ}
    (hm : 4 ≤ m) (hmn : m ≤ n) (hd : 2 ≤ Fintype.card ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {ρ : Type*} [Finite ρ] (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ) (f : ρ → (Bool × ι) × κ)
    (hf : ∀ r r', (∃ (a : ι → Fin m) (μ : ι) (j : κ),
        Q r ((fun ν ↦ ((a ν : ℕ) : ZMod n), μ), j) ≠ 0) →
      (∃ (a : ι → Fin m) (μ : ι) (j : κ), Q r' ((fun ν ↦ ((a ν : ℕ) : ZMod n), μ), j) ≠ 0) →
        f r = f r' → r = r') :
    ∃ v, Q *ᵥ v = 0 ∧ ∀ s, torusDiffMatrix U *ᵥ s ≠ v := by
  classical
  let := Fintype.ofFinite ρ
  by_contra h
  push Not at h
  obtain ⟨e, he⟩ : ∃ e : (ι → Fin m) → ι → ZMod n, ∀ a ν, e a ν = ((a ν : ℕ) : ZMod n) :=
    ⟨fun a ν ↦ ((a ν : ℕ) : ZMod n), fun _ _ ↦ rfl⟩
  have he' : ∀ a, e a = fun ν ↦ ((a ν : ℕ) : ZMod n) := fun a ↦ funext (he a)
  have hf' : ∀ r r', (∃ (a : ι → Fin m) (μ : ι) (j : κ), Q r ((e a, μ), j) ≠ 0) →
      (∃ (a : ι → Fin m) (μ : ι) (j : κ), Q r' ((e a, μ), j) ≠ 0) → f r = f r' → r = r' := by
    rintro r r' ⟨a, μ, j, h1⟩ ⟨a', μ', j', h2⟩
    rw [he'] at h1 h2
    exact hf r r' ⟨a, μ, j, h1⟩ ⟨a', μ', j', h2⟩
  have hei : Function.Injective e := fun a a' h ↦ funext fun ν ↦ Fin.ext <| by
    have h1 := congrArg ZMod.val (congrFun h ν)
    rwa [he, he, ZMod.val_natCast_of_lt ((a ν).2.trans_le hmn),
      ZMod.val_natCast_of_lt ((a' ν).2.trans_le hmn)] at h1
  -- the links in the cube, the sites of the cube and the rows which read it
  let l : ℰ[m] × κ → ((ι → ZMod n) × ι) × κ := fun q ↦ ((e q.1.2.1, q.1.1), q.2)
  have hl : Function.Injective l := by
    rintro ⟨⟨μ, a, ha⟩, i⟩ ⟨⟨μ', a', ha'⟩, i'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h1
    obtain rfl : μ = μ' := h2
    obtain rfl : a = a' := hei h1
    rfl
  let g : (ι → Fin m) × κ → (ι → ZMod n) × κ := fun s ↦ (e s.1, s.2)
  have hg : Function.Injective g := hei.prodMap Function.injective_id
  obtain ⟨T, hT⟩ : ∃ T : Finset ρ, ∀ r, r ∈ T ↔
      ∃ (a : ι → Fin m) (μ : ι) (j : κ), Q r ((e a, μ), j) ≠ 0 :=
    ⟨univ.filter fun r ↦ ∃ (a : ι → Fin m) (μ : ι) (j : κ), Q r ((e a, μ), j) ≠ 0, fun r ↦ by
      rw [mem_filter, and_iff_right (mem_univ r)]⟩
  let Λ : (ℰ[m] × κ → ℂ) →ₗ[ℂ] (T → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ
    Q.mulVecLin ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ l
  let Ψ : ((ι → Fin m) × κ → ℂ) →ₗ[ℂ] (ℰ[m] × κ → ℂ) := LinearMap.funLeft ℂ ℂ l ∘ₗ
    (torusDiffMatrix U).mulVecLin ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ g
  have hker : LinearMap.ker Λ ≤ LinearMap.range Ψ := by
    intro v hv
    have hQv : Q *ᵥ Function.extend l v 0 = 0 := by
      funext r
      by_cases hr : r ∈ T
      · exact congrFun (LinearMap.mem_ker.1 hv) ⟨r, hr⟩
      · rw [hT] at hr
        push Not at hr
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hp : ∃ q, l q = p
        · obtain ⟨q, rfl⟩ := hp
          exact (congrArg (· * _) (hr _ _ _)).trans (zero_mul _)
        · rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply, mul_zero]
    obtain ⟨s, hs⟩ := h _ hQv
    refine ⟨fun t ↦ s (g t), funext fun ⟨⟨μ, a, ha⟩, i⟩ ↦ ?_⟩
    refine Eq.trans ?_ ((congrFun hs (l ⟨⟨μ, a, ha⟩, i⟩)).trans (hl.extend_apply v 0 _))
    change ∑ y, torusDiffMatrix U ((e a, μ), i) y * Function.extend g (fun t ↦ s (g t)) 0 y =
      ∑ y, torusDiffMatrix U ((e a, μ), i) y * s y
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : ∃ t, g t = y
    · obtain ⟨t, rfl⟩ := hy
      rw [hg.extend_apply]
    · have hy' : ∀ a', e a' ≠ y.1 := fun a' h ↦ hy ⟨(a', y.2), Prod.ext h rfl⟩
      have h1 : torusDiffMatrix U ((e a, μ), i) y = 0 :=
        torusDiffMatrix_apply_eq_zero U (fun h ↦ hy' a h.symm) fun h ↦
          hy' (Function.update a μ ⟨a μ + 1, ha⟩) <| Eq.trans (funext fun ν ↦ by
            change e (Function.update a μ ⟨a μ + 1, ha⟩) ν = e a ν + (Pi.single μ 1 : ι → ZMod n) ν
            rw [he, he]
            by_cases hν : ν = μ
            · subst hν
              rw [Function.update_self, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
            · rw [Function.update_of_ne hν, Pi.single_eq_of_ne hν, add_zero]) h.symm
      rw [h1, zero_mul, zero_mul]
  -- the dimensions
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  have h2 := Submodule.finrank_mono hker
  have h3 := LinearMap.finrank_range_le Ψ
  have h4 : Module.finrank ℂ (LinearMap.range Λ) ≤ Module.finrank ℂ (T → ℂ) :=
    Submodule.finrank_le _
  have h5 : #T ≤ 2 * Fintype.card ι * Fintype.card κ :=
    (Finset.card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) fun r hr r' hr' h ↦
      hf' r r' ((hT r).1 hr) ((hT r').1 hr') h).trans_eq (by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool])
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, card_sigma_val_add_one_lt] at h1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    at h3
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h4
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card ι = c + 2 := ⟨Fintype.card ι - 2, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 4 := ⟨m - 4, by omega⟩
  rw [hc] at h1 h3 h5
  have h6 : (c + 2) * ((m' + 4 - 1) * (m' + 4) ^ (c + 2 - 1)) * Fintype.card κ ≤
      (2 * (c + 2) + (m' + 4) ^ (c + 2)) * Fintype.card κ := by
    rw [← h1, add_mul]
    exact add_le_add (h4.trans h5) (h2.trans h3)
  have h7 := Nat.le_of_mul_le_mul_right h6 Fintype.card_pos
  have h8 : 4 ≤ (m' + 4) ^ (c + 1) :=
    (Nat.le_add_left 4 m').trans (Nat.le_self_pow (Nat.succ_ne_zero c) _)
  have h9 : (m' + 4) ^ (c + 2) = (m' + 4) ^ (c + 1) * (m' + 4) := pow_succ _ _
  rw [show m' + 4 - 1 = m' + 3 by omega, show c + 2 - 1 = c + 1 by omega, h9] at h7
  generalize (m' + 4) ^ (c + 1) = X at h7 h8
  nlinarith [Nat.zero_le (c * m' * X), Nat.zero_le (m' * X), Nat.mul_le_mul_left c h8]

attribute [local instance] instDecidableEqLevelBondRows

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
  {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}

/-- The covariant differences on the fields of the torus. -/
local notation "𝔇" => Matrix.submatrix (torusDiffMatrix U) id
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} → _)

/-- **A nonzero constrained field**: if `Q v = 0` and `v` is not a covariant gradient, then
`y = v - D G' R Dᴴ v` satisfies `Q y = 0`, `R Dᴴ y = 0` and `y ≠ 0`. -/
theorem exists_ne_zero_constrained_of_forall_ne (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    {v : ((ι → ZMod n) × ι) × κ → ℂ} (hv : Q *ᵥ v = 0) (hne : ∀ s, torusDiffMatrix U *ᵥ s ≠ v) :
    ∃ y, y ≠ 0 ∧ Q *ᵥ y = 0 ∧ (multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ) *ᵥ y = 0 := by
  obtain ⟨R, hR⟩ : ∃ R, R = multiscaleLandauProjection univ L k Ω U Q' a := ⟨_, rfl⟩
  have hRR : R * R = R := by
    rw [hR]
    exact (isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q'
      a).isIdempotentElem.eq
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR :=
    averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK
  have hQP := Matrix.mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hDP := Matrix.conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR
  rw [← hR] at hQP hDP ⊢
  obtain ⟨g, hg'⟩ : ∃ g, g = (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ := ⟨_, rfl⟩
  rw [← hg'] at hQP hDP
  refine ⟨v - (𝔇 * g * R) *ᵥ (𝔇ᴴ *ᵥ v), fun h ↦ ?_, ?_, ?_⟩
  · refine hne ((g *ᵥ (R *ᵥ (𝔇ᴴ *ᵥ v))) ∘
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm) ?_
    have h1 := Matrix.submatrix_mulVec_equiv (torusDiffMatrix U) (g *ᵥ (R *ᵥ (𝔇ᴴ *ᵥ v))) id
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
    rw [Function.comp_id] at h1
    refine h1.symm.trans (Eq.trans ?_ (sub_eq_zero.1 h).symm)
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  · rw [mulVec_sub, hv, mulVec_mulVec, hQP, zero_mulVec, sub_zero]
  · have h1 : R * 𝔇ᴴ * (𝔇 * g * R) = R := by
      have h2 : R * 𝔇ᴴ * (𝔇 * g * R) = R * (𝔇ᴴ * 𝔇 * g * R) := by simp only [Matrix.mul_assoc]
      rw [h2, hDP, hRR]
    rw [mulVec_sub, mulVec_mulVec _ (R * 𝔇ᴴ), h1, mulVec_mulVec, sub_self]

end LatticeGauge.Multiscale
