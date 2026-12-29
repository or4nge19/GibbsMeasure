/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ChargeBalance

/-!
# The normalization of the adjusted remainder

[RN1, eq:rg-adjusted-kernel-normalization]: on a small polymer, the adjusted remainder
`E = (R𝓔)^{nat}` has at the zero connection no vacuum term and no ordinary quadratic term. This is
the premise `h00`, `h0p` of the contraction of a small polymer
(`weightedCoeffNorm_map_le_of_smallPolymer`).

* `ordinaryProj`, `coeffRestrict_map_ordinaryProj`: the projection `π` onto the ordinary
  generators (a diagonal monomial substitution) keeps every purely ordinary part.
* `coeffRestrict_adjust`: the ordinary quadratic part of `x^{nat} = x - x|ₚ + Θ(x|ₚ)` is that of
  `π Θ (x|ₚ)`.
* `coeffRestrict_eq_pairPart`: for a local, charge-balanced element, the ordinary quadratic part
  is the `ψ̄ψ` part `pairPart`.
* `constCoeff_and_coeffRestrict_adjustFamily_remainderFamily`: the normalization. The chain
  images at the zero connection, with the pair legs projected away, are the transported averages
  `σ_v ψ_av(β)` (`TransportChain.map_sum_smul_image_of_transport_eq_one`). With
  `map_chainHom_pairPart_remainder` (the kernel integral of the remainder vanishes) and
  `constCoeff_remainder`, this gives `E₀₀(X; 0) = 0`, `E₂₀(X; 0) = 0`.

The chain images are still parameters (`img`). The shortest face chains of [RN1, §3.2] on the
concrete chamber generators, with the averaging property at the zero connection, are not built
here.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3 (eq:rg-normalized-remainder, eq:rg-remainder-properties, eq:rg-chain-homomorphism,
  eq:rg-adjustment-definition, eq:rg-adjusted-kernel-normalization).
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {G : Type*} [Fintype G] [LinearOrder G]

/-! ### The ordinary part -/

section Ordinary

/-- **The projection onto the ordinary generators**: `e_g ↦ e_g` for an ordinary generator
(`τ g = false`) and `e_g ↦ 0` for a pair generator. -/
def ordinaryProj (τ : G → Bool) : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  monomialSubst (Equiv.refl G) fun g ↦ if τ g then 0 else 1

omit [Fintype G] in
/-- **Purely ordinary parts survive the ordinary projection**: on a set `p` of monomials with
only ordinary legs, `x` and its projection have the same part. -/
theorem coeffRestrict_map_ordinaryProj [Finite G] (τ : G → Bool) (p : Finset G → Prop)
    [DecidablePred p]
    (hp : ∀ S, p S → ∀ g ∈ S, τ g = false) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    coeffRestrict (Pi.basisFun ℂ G) p (map (ordinaryProj τ) x) =
      coeffRestrict (Pi.basisFun ℂ G) p x := by
  apply (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective
  ext S
  rw [repr_coeffRestrict, repr_coeffRestrict, ordinaryProj, repr_map_monomialSubst_refl]
  split_ifs with hS
  · rw [prod_eq_one fun g hg ↦ by simp [hp S hS g hg], one_mul]
  · rfl

/-- **The selected part of the adjusted element** is the projected image of the selected part:
`(x^{nat})|ₚ = (π Θ (x|ₚ))|ₚ` for a set `p` of purely ordinary monomials. -/
theorem coeffRestrict_adjust (τ : G → Bool) (img : G → G → ℂ) (p : Finset G → Prop)
    [DecidablePred p] (hp : ∀ S, p S → ∀ g ∈ S, τ g = false) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    coeffRestrict (Pi.basisFun ℂ G) p (adjust img p x) =
      coeffRestrict (Pi.basisFun ℂ G) p
        (map (ordinaryProj τ) (chainHom img (coeffRestrict (Pi.basisFun ℂ G) p x))) := by
  rw [coeffRestrict_map_ordinaryProj τ p hp, adjust, map_add, map_sub]
  have h0 : coeffRestrict (Pi.basisFun ℂ G) p x -
      coeffRestrict (Pi.basisFun ℂ G) p (coeffRestrict (Pi.basisFun ℂ G) p x) = 0 := by
    apply (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective
    ext S
    rw [map_sub, map_zero, Finsupp.sub_apply, repr_coeffRestrict, repr_coeffRestrict,
      repr_coeffRestrict]
    split_ifs <;> simp
  rw [h0, zero_add]

end Ordinary

/-! ### The ordinary quadratic part of a balanced local element -/

section Pair

variable {C V s : Type*} [DecidableEq C] [Fintype V] [Fintype s] (cube : V → C)
  (ψ ψb : V × s → G)

omit [Fintype V] [Fintype s] [Fintype G] in
/-- Mixed pairs determine their legs. -/
theorem pair_eq_pair_iff (hψi : Function.Injective ψ) (hψbi : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {a a' b b' : V × s} :
    ({ψb a, ψ a'} : Finset G) = {ψb b, ψ b'} ↔ a = b ∧ a' = b' := by
  constructor
  · intro h
    have h1 : ψb a ∈ ({ψb b, ψ b'} : Finset G) := h ▸ mem_insert_self _ _
    have h2 : ψ a' ∈ ({ψb b, ψ b'} : Finset G) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact hψbi h1
      · exact absurd h1 (hdisj a b')
    · rcases h2 with h2 | h2
      · exact absurd h2.symm (hdisj b a')
      · exact hψi h2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The ordinary quadratic part is the `ψ̄ψ` part**: let the ordinary generators be the
`ψ(v, β)` and `ψ̄(v, β)` (injective, disjoint), let every ordinary leg of `x` lie over `X`, and
let `x` have no `ψψ` or `ψ̄ψ̄` monomial (charge balance). Then the part of `x` on the monomials of
two ordinary legs is `pairPart X x`. -/
theorem coeffRestrict_eq_pairPart (hψi : Function.Injective ψ) (hψbi : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G → Bool) (hτψ : ∀ a, τ (ψ a) = false)
    (hτψb : ∀ a, τ (ψb a) = false)
    (hτ : ∀ g, τ g = false → (∃ a, ψ a = g) ∨ ∃ a, ψb a = g) (X : Finset C)
    (x : ExteriorAlgebra ℂ (G → ℂ))
    (hloc : ∀ S, (Pi.basisFun ℂ G).ExteriorAlgebra.repr x S ≠ 0 → ∀ a, ψ a ∈ S ∨ ψb a ∈ S →
      a.1 ∈ sitesOver cube X)
    (hbal : ∀ a a', (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {ψ a, ψ a'} = 0 ∧
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {ψb a, ψb a'} = 0) :
    coeffRestrict (Pi.basisFun ℂ G) (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) x =
      pairPart cube ψ ψb X x := by
  classical
  set A : Finset (V × s) := (sitesOver cube X) ×ˢ univ with hA
  -- `pairPart` as a double sum over the legs over `X`
  have hpp : pairPart cube ψ ψb X x = ∑ a ∈ A, ∑ a' ∈ A,
      pairCoeff (ψb a) (ψ a') x • (gen (ψb a) * gen (ψ a')) := by
    simp only [pairPart, hA, Finset.sum_product]
    calc ∑ β, ∑ β', ∑ v ∈ sitesOver cube X, ∑ v' ∈ sitesOver cube X,
          pairCoeff (ψb (v, β)) (ψ (v', β')) x • (gen (ψb (v, β)) * gen (ψ (v', β')))
        = ∑ β, ∑ v ∈ sitesOver cube X, ∑ β', ∑ v' ∈ sitesOver cube X,
          pairCoeff (ψb (v, β)) (ψ (v', β')) x • (gen (ψb (v, β)) * gen (ψ (v', β'))) :=
          sum_congr rfl fun β _ ↦ Finset.sum_comm
      _ = ∑ v ∈ sitesOver cube X, ∑ β, ∑ β', ∑ v' ∈ sitesOver cube X,
          pairCoeff (ψb (v, β)) (ψ (v', β')) x • (gen (ψb (v, β)) * gen (ψ (v', β'))) :=
          Finset.sum_comm
      _ = ∑ v ∈ sitesOver cube X, ∑ β, ∑ v' ∈ sitesOver cube X, ∑ β',
          pairCoeff (ψb (v, β)) (ψ (v', β')) x • (gen (ψb (v, β)) * gen (ψ (v', β'))) :=
          sum_congr rfl fun v _ ↦ sum_congr rfl fun β _ ↦ Finset.sum_comm
  apply (Pi.basisFun ℂ G).ExteriorAlgebra.repr.injective
  ext S
  rw [repr_coeffRestrict, hpp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, repr_gen_mul_gen (hdisj _ _), pairCoeff_apply]
  -- each term is `repr x S` on the matching pair and `0` otherwise
  have hterm (a a' : V × s) :
      (if ψb a < ψ a' then (1 : ℂ) else -1) *
          (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {ψb a, ψ a'} *
        (if S = {ψb a, ψ a'} then (if ψb a < ψ a' then (1 : ℂ) else -1) else 0) =
      if S = {ψb a, ψ a'} then (Pi.basisFun ℂ G).ExteriorAlgebra.repr x S else 0 := by
    split_ifs with h1 h2 <;> subst_vars <;> ring
  simp only [hterm]
  by_cases hmix : ∃ a a', S = {ψb a, ψ a'}
  · obtain ⟨a₀, a₀', rfl⟩ := hmix
    have hcard : ({ψb a₀, ψ a₀'} : Finset G).card = 2 := card_pair (hdisj a₀ a₀')
    have hτS : ∀ g ∈ ({ψb a₀, ψ a₀'} : Finset G), τ g = false := by
      intro g hg
      simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hτψb _
      · exact hτψ _
    rw [ite_eq_left ⟨hcard, hτS⟩]
    by_cases hin : a₀ ∈ A ∧ a₀' ∈ A
    · rw [Finset.sum_eq_single_of_mem a₀ hin.1 fun b _ hb ↦ sum_eq_zero fun b' _ ↦ by
        rw [ite_eq_right fun h ↦ hb ((pair_eq_pair_iff ψ ψb hψi hψbi hdisj).1 h).1.symm],
        Finset.sum_eq_single_of_mem a₀' hin.2 fun b' _ hb' ↦ by
        rw [ite_eq_right fun h ↦ hb' ((pair_eq_pair_iff ψ ψb hψi hψbi hdisj).1 h).2.symm],
        ite_eq_left rfl]
    · have hx0 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {ψb a₀, ψ a₀'} = 0 := by
        by_contra hne
        apply hin
        refine ⟨mem_product.2 ⟨hloc _ hne a₀ (Or.inr (mem_insert_self _ _)), mem_univ _⟩,
          mem_product.2 ⟨hloc _ hne a₀' (Or.inl (mem_insert_of_mem (mem_singleton_self _))),
            mem_univ _⟩⟩
      rw [hx0]
      exact (sum_eq_zero fun b _ ↦ sum_eq_zero fun b' _ ↦ by split_ifs <;> rfl).symm
  · have hRHS : ∑ a ∈ A, ∑ a' ∈ A,
        (if S = {ψb a, ψ a'} then (Pi.basisFun ℂ G).ExteriorAlgebra.repr x S else 0) = 0 :=
      sum_eq_zero fun a _ ↦ sum_eq_zero fun a' _ ↦ ite_eq_right fun h ↦ hmix ⟨a, a', h⟩
    rw [hRHS]
    split_ifs with hp
    · obtain ⟨g, h, hgh, rfl⟩ := card_eq_two.1 hp.1
      have hg := hτ g (hp.2 g (mem_insert_self _ _))
      have hh := hτ h (hp.2 h (mem_insert_of_mem (mem_singleton_self _)))
      rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hh with ⟨a', rfl⟩ | ⟨a', rfl⟩
      · exact (hbal a a').1
      · exact absurd ⟨a', a, pair_comm _ _⟩ hmix
      · exact absurd ⟨a, a', rfl⟩ hmix
      · exact (hbal a a').2
    · rfl

end Pair

/-! ### The adjusted remainder at the zero connection -/

section Normalization

variable {C V s D : Type*} [DecidableEq C] [Fintype V] [Fintype s] {cube : V → C}
  {ψ ψb : V × s → G}

/-- **The adjusted kernel normalization** ([RN1, eq:rg-adjusted-kernel-normalization]): on a small
polymer `X`, the adjusted remainder `E = (R𝓔)^{nat}` has, at the zero connection `ζ₀`, no vacuum
term and no ordinary quadratic term, `E₀₀(X; 0) = 0` and `E₂₀(X; 0) = 0`. The hypotheses are:
* the ordinary generators are the `ψ(v, β)`, `ψ̄(v, β)` (injective, disjoint; `τ = false`
  exactly on them);
* at `ζ₀` the ordinary legs of `𝓔(X; ζ₀)` lie over `X` and it has no `ψψ`, `ψ̄ψ̄` monomial
  (locality, charge balance);
* the chain images at `ζ₀`, with the pair legs projected away, are the transported averages
  `σ_v ψ_av(β)`, `σ_v ψ̄_av(β)` (`TransportChain.map_sum_smul_image_of_transport_eq_one`). -/
theorem constCoeff_and_coeffRestrict_adjustFamily_remainderFamily
    (hψi : Function.Injective ψ) (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b)
    (τ : G → Bool) (hτψ : ∀ a, τ (ψ a) = false) (hτψb : ∀ a, τ (ψb a) = false)
    (hτ : ∀ g, τ g = false → (∃ a, ψ a = g) ∨ ∃ a, ψb a = g)
    {𝒮 𝒮' : Finset (Finset C)} {ν : ℝ} (hν : ν ≠ 0) (σ : Finset C → V → ℂ)
    {img : Finset C → D → G → G → ℂ} {ζ₀ : D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    {X : Finset C} (hX : X ∈ 𝒮) (hX' : X ∈ 𝒮') (hne : (sitesOver cube X).Nonempty)
    (hσ : ∀ v, σ X v ^ 2 = 1)
    (hloc : ∀ S, (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ₀) S ≠ 0 → ∀ a,
      ψ a ∈ S ∨ ψb a ∈ S → a.1 ∈ sitesOver cube X)
    (hbal : ∀ a a', (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ₀) {ψ a, ψ a'} = 0 ∧
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ₀) {ψb a, ψb a'} = 0)
    (av avb : s → G → ℂ)
    (himg : ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X ζ₀ (ψ (v, β))) = σ X v • av β)
    (himgb : ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X ζ₀ (ψb (v, β))) = σ X v • avb β) :
    constCoeff (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) 𝒮' img
        (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ₀) = 0 ∧
      coeffRestrict (Pi.basisFun ℂ G) (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false)
        (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) 𝒮' img
          (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ₀) = 0 := by
  set p : Finset G → Prop := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false with hpdef
  have hpE : ¬ p ∅ := by simp [hpdef]
  have hpτ : ∀ S, p S → ∀ g ∈ S, τ g = false := fun S hS ↦ hS.2
  set y := remainder cube ψ ψb 𝒮 ν σ (fun Y ↦ E Y ζ₀) X (E X ζ₀) with hy
  have hadj : adjustFamily p 𝒮' img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ₀ =
      adjust (img X ζ₀) p y := by
    simp only [adjustFamily, hX', ↓reduceIte, remainderFamily, hy]
  -- the remainder agrees with `𝓔(X; ζ₀)` off the vacuum and the `ψ̄ψ` monomials over `X`
  have hy_eq (S : Finset G) (hS0 : S ≠ ∅)
      (hSm : ∀ x ∈ sitesOver cube X, ∀ β β', S ≠ {ψb (x, β), ψ (x, β')}) :
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S =
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ₀) S := by
    have hdiag (A : Matrix s s ℂ) :
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr (diagBilin cube ψ ψb ν A X) S = 0 := by
      simp only [diagBilin, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, repr_gen_mul_gen (hdisj _ _)]
      exact sum_eq_zero fun x hx ↦ sum_eq_zero fun β _ ↦ sum_eq_zero fun β' _ ↦ by
        rw [ite_eq_right (hSm x hx β β'), mul_zero]
    simp only [hy, remainder, hX, ↓reduceIte, map_sub, map_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, hdiag, repr_one, ite_eq_right hS0, smul_eq_mul, mul_zero, sub_zero]
  have hloc' : ∀ S, (Pi.basisFun ℂ G).ExteriorAlgebra.repr y S ≠ 0 → ∀ a,
      ψ a ∈ S ∨ ψb a ∈ S → a.1 ∈ sitesOver cube X := by
    intro S hS a ha
    by_contra hna
    have hS0 : S ≠ ∅ := by
      rintro rfl
      rcases ha with ha | ha <;> exact absurd ha (notMem_empty _)
    have hSm : ∀ x ∈ sitesOver cube X, ∀ β β', S ≠ {ψb (x, β), ψ (x, β')} := by
      rintro x hx β β' rfl
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with (h | h) | (h | h)
      · exact hdisj _ _ h.symm
      · exact hna ((hψi h) ▸ hx)
      · exact hna ((hψbi h) ▸ hx)
      · exact hdisj _ _ h
    exact hna (hloc S (by rwa [← hy_eq S hS0 hSm]) a ha)
  have hbal' : ∀ a a', (Pi.basisFun ℂ G).ExteriorAlgebra.repr y {ψ a, ψ a'} = 0 ∧
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr y {ψb a, ψb a'} = 0 := by
    intro a a'
    refine ⟨?_, ?_⟩
    · rw [hy_eq _ (insert_ne_empty _ _) fun x _ β β' h ↦ ?_]
      · exact (hbal a a').1
      · have : ψb (x, β) ∈ ({ψ a, ψ a'} : Finset G) := h ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> exact hdisj _ _ h'
    · rw [hy_eq _ (insert_ne_empty _ _) fun x _ β β' h ↦ ?_]
      · exact (hbal a a').2
      · have : ψ (x, β') ∈ ({ψb a, ψb a'} : Finset G) :=
          h ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> exact hdisj _ _ h'.symm
  refine ⟨?_, ?_⟩
  · rw [hadj, constCoeff_adjust _ _ hpE]
    exact constCoeff_remainder hdisj hν σ (fun Y ↦ E Y ζ₀) hX hne
  · rw [hadj, coeffRestrict_adjust τ (img X ζ₀) p hpτ]
    have hpp : coeffRestrict (Pi.basisFun ℂ G) p y = pairPart cube ψ ψb X y := by
      exact coeffRestrict_eq_pairPart cube ψ ψb hψi hψbi hdisj τ hτψ hτψb hτ X y hloc' hbal'
    rw [hpp, map_chainHom_pairPart_remainder cube ψ ψb hψi hψbi hdisj hν σ (fun Y ↦ E Y ζ₀) hX
      hne hσ (ordinaryProj τ) (img X ζ₀) av avb himg himgb, map_zero]

end Normalization

end AbelianGauge.Extraction
