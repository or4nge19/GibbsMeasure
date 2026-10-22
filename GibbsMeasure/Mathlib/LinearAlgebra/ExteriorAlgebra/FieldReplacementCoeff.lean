/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# Layer elimination with coefficients in a subring

The elimination of the fields of a layer
(`ExteriorAlgebra.exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq`) replaces every field over a layer site `x` through the equation of motion at its matching
neighbour `m x`: the new coefficients are entries of the inverse blocks `D(x, m x)⁻¹`,
`D(m x, x)⁻¹` and of the blocks `D(i, m x)`, `D(m x, i)` to the fields over `T'`. This file tracks
them: if all these entries lie in a subring `R₀ ⊆ R`, the eliminated element is the image of an
element with coefficients in `R₀` (`exists_mapRingHom_berezin_exp_gaussianForm_mul_eq`,
`exists_mapRingHom_berezin_exp_gaussianForm_mul_eq_of_mem_adjoin`). For the chamber layers of
[LP1, §8.3] `R₀` is the ring of link polynomials in the links read by the matched bonds, which
is the locality the termination of the polynomial reduction needs.

* `contractLeft_listProd_mem_closure`: the derivative of a product of generators is a combination
  of the products over sublists with coefficients the values of the derivation.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2–§8.3 (eq:diag-thin-layer-identity, thm:diag-polynomial-reduction).
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Derivatives of products of generators with tracked coefficients**: the derivative of a
product of generators is a sum of products over sublists times values of the derivation (up to
sign), so it lies in the additive closure of `c • ∏ l''`, `c` in any subring containing the
values `d (g i)`. -/
theorem contractLeft_listProd_mem_closure (R₀ : Subring R) (d : Module.Dual R M) {ι' : Type*}
    (g : ι' → M) (hd : ∀ i, d (g i) ∈ R₀) (l : List ι') :
    CliffordAlgebra.contractLeft d ((l.map fun i ↦ ι R (g i)).prod) ∈
      AddSubgroup.closure {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist l ∧
        y = c • (l'.map fun i ↦ ι R (g i)).prod} := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, CliffordAlgebra.contractLeft_one]
    exact zero_mem _
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, CliffordAlgebra.contractLeft_ι_mul]
    refine sub_mem (AddSubgroup.subset_closure ⟨d (g q), hd q, l, List.sublist_cons_self q l,
      rfl⟩) ?_
    set S := {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist (q :: l) ∧
      y = c • (l'.map fun i ↦ ι R (g i)).prod}
    have hmul : ∀ z ∈ AddSubgroup.closure {y | ∃ c ∈ R₀, ∃ l' : List ι', l'.Sublist l ∧
        y = c • (l'.map fun i ↦ ι R (g i)).prod}, ι R (g q) * z ∈ AddSubgroup.closure S := by
      intro z hz
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨c, hc, l', hl', rfl⟩ := hz
        refine AddSubgroup.subset_closure ⟨c, hc, q :: l', hl'.cons_cons q, ?_⟩
        rw [mul_smul_comm, List.map_cons, List.prod_cons]
      | zero => rw [mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | neg a _ ha => rw [mul_neg]; exact neg_mem ha
    exact hmul _ ih

end General

end ExteriorAlgebra

namespace ExteriorAlgebra

section Layer

variable {R : Type*} [CommRing R] [Algebra ℚ R] {κ : Type*} [Fintype κ] [LinearOrder κ]
  {Z s : Type*} [DecidableEq Z] [Fintype s] [DecidableEq s]

/-- **Elimination of the fields of a layer with tracked coefficients**: as
`exists_mem_adjoin_berezin_exp_gaussianForm_mul_eq`, and if the inverse blocks at the matched
sites and the blocks from and to the fields over `T'` have entries in a subring `R₀`, the
eliminated element is the image of an element over `T'` with coefficients in `R₀`. -/
theorem exists_mapRingHom_berezin_exp_gaussianForm_mul_eq (R₀ : Subring R) (site : κ → Z)
    (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    (l : List (κ ×ₗ Fin 2)) (hl : ∀ q ∈ l, site (ofLex q).1 ∈ L ∪ T') :
    ∃ y ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) *
          (l.map fun q ↦ ι R (Pi.basisFun R (κ ×ₗ Fin 2) q)).prod) =
        berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y) := by
  set b := Pi.basisFun R (κ ×ₗ Fin 2)
  set A₀ := Algebra.adjoin R₀
    ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'})
  set φ : ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀) →+* ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
    mapRingHom R₀.subtype
  set ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →ₗ[R] R :=
    (berezin b).comp (LinearMap.mulLeft R (IsNilpotent.exp (gaussianForm D)))
  have hω (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
      ω y = berezin b (IsNilpotent.exp (gaussianForm D) * y) := rfl
  obtain ⟨Gd, hGd⟩ : ∃ Gd : AddSubgroup (ExteriorAlgebra R (κ ×ₗ Fin 2 → R)),
      ∀ y, y ∈ Gd ↔ ∃ y₀ ∈ A₀, ω y = ω (φ y₀) :=
    ⟨{ carrier := {y | ∃ y₀ ∈ A₀, ω y = ω (φ y₀)}
       add_mem' := fun ⟨a, ha, h⟩ ⟨c, hc, h'⟩ ↦ ⟨a + c, add_mem ha hc, by
         rw [map_add, map_add, map_add, h, h']⟩
       zero_mem' := ⟨0, zero_mem _, by simp⟩
       neg_mem' := fun ⟨a, ha, h⟩ ↦ ⟨-a, neg_mem ha, by rw [map_neg, map_neg, map_neg, h]⟩ },
      fun _ ↦ Iff.rfl⟩
  have hGd_of_eq {y y' : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (h : ω y = ω y') (hy' : y' ∈ Gd) :
      y ∈ Gd := by
    obtain ⟨y₀, hy₀, h'⟩ := (hGd y').1 hy'
    exact (hGd y).2 ⟨y₀, hy₀, h.trans h'⟩
  have hsmul {r : R} (hr : r ∈ R₀) {y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hy : y ∈ Gd) :
      r • y ∈ Gd := by
    obtain ⟨y₀, hy₀, h⟩ := (hGd y).1 hy
    refine (hGd _).2 ⟨(⟨r, hr⟩ : R₀) • y₀, Subalgebra.smul_mem _ hy₀ _, ?_⟩
    rw [map_smul, h, show φ ((⟨r, hr⟩ : R₀) • y₀) = r • φ y₀ from mapRingHom_smul _ _ _,
      map_smul]
  set P : List (κ ×ₗ Fin 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R) :=
    fun l ↦ (l.map fun q ↦ ι R (b q)).prod
  have key : ∀ n : ℕ, ∀ l : List (κ ×ₗ Fin 2), (∀ q ∈ l, site (ofLex q).1 ∈ L ∪ T') →
      l.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n → P l ∈ Gd := by
    intro n
    induction n with
    | zero =>
      intro l hl hc
      refine (hGd _).2 ⟨(l.map fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)).prod,
        Subalgebra.list_prod_mem _ fun y hy ↦ ?_, ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        refine Algebra.subset_adjoin ⟨q, ?_, rfl⟩
        have hq' : ¬ site (ofLex q).1 ∈ L := by
          have := List.countP_eq_zero.1 (Nat.le_zero.1 hc) q hq
          simpa using this
        exact (Finset.mem_union.1 (hl q hq)).resolve_left hq'
      · congr 1
        rw [map_list_prod, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun q _ ↦
          (mapRingHom_ι_basisFun R₀.subtype q).symm)
    | succ n ih =>
      intro l hl hc
      by_cases hcn : l.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n
      · exact ih l hl hcn
      obtain ⟨q, hq, hqL⟩ : ∃ q ∈ l, site (ofLex q).1 ∈ L := by
        have hpos : 0 < l.countP (fun q ↦ site (ofLex q).1 ∈ L) := by omega
        obtain ⟨q, hq, hqL⟩ := List.countP_pos_iff.1 hpos
        exact ⟨q, hq, by simpa using hqL⟩
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
      set l' := l₁ ++ l₂
      have hl' : ∀ q' ∈ l', site (ofLex q').1 ∈ L ∪ T' := fun q' hq' ↦
        hl q' (by
          rcases List.mem_append.1 hq' with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hc' : l'.countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n := by
        change (l₁ ++ l₂).countP (fun q ↦ site (ofLex q).1 ∈ L) ≤ n
        have h1 := List.countP_append (l₁ := l₁) (l₂ := q :: l₂)
          (p := fun q : κ ×ₗ Fin 2 ↦ decide (site (ofLex q).1 ∈ L))
        have h2 := List.countP_append (l₁ := l₁) (l₂ := l₂)
          (p := fun q : κ ×ₗ Fin 2 ↦ decide (site (ofLex q).1 ∈ L))
        rw [List.countP_cons_of_pos (by simpa using hqL)] at h1
        omega
      have hIH : ∀ l'' : List (κ ×ₗ Fin 2), l''.Sublist l' → P l'' ∈ Gd := fun l'' hs ↦
        ih l'' (fun q' hq' ↦ hl' q' (hs.subset hq')) (hs.countP_le.trans hc')
      have hder (q' : κ ×ₗ Fin 2) :
          CliffordAlgebra.contractLeft (LinearMap.proj q') (P l') ∈ Gd := by
        have hval (q : κ ×ₗ Fin 2) : (LinearMap.proj q' : (κ ×ₗ Fin 2 → R) →ₗ[R] R) (b q) ∈ R₀ := by
          simp only [LinearMap.proj_apply, b, Pi.basisFun_apply, Pi.single_apply]
          split_ifs
          · exact R₀.one_mem
          · exact R₀.zero_mem
        have hmem := contractLeft_listProd_mem_closure (M := κ ×ₗ Fin 2 → R) R₀
          (LinearMap.proj q') (fun q : κ ×ₗ Fin 2 ↦ b q) hval l'
        refine (AddSubgroup.closure_le Gd).2 ?_ hmem
        rintro _ ⟨c, hc, l'', hs, rfl⟩
        exact hsmul hc (hIH l'' hs)
      have hcons (i : κ) (c : Fin 2) (hi : site i ∈ T') : ι R (b (toLex (i, c))) * P l' ∈ Gd := by
        have hiL : site i ∉ L := Finset.disjoint_right.1 hLT hi
        have h := ih (toLex (i, c) :: l') (fun q' hq' ↦ by
            rcases List.mem_cons.1 hq' with rfl | h
            · simpa using Finset.mem_union_right L hi
            · exact hl' q' h)
          (by rw [List.countP_cons_of_neg (by simp [hiL])]; exact hc')
        simpa [P] using h
      have hmove : P (l₁ ++ q :: l₂) = (-1 : R) ^ l₁.length • (ι R (b q) * P l') :=
        listProd_append_cons (fun q ↦ b q) l₁ l₂ q
      rw [hmove]
      refine hsmul (R₀.pow_mem (R₀.neg_mem R₀.one_mem) _) ?_
      obtain ⟨⟨i, c⟩, rfl⟩ := toLex.surjective q
      simp only [ofLex_toLex] at hqL
      set x := site i
      obtain ⟨γ, hγ⟩ := he' i
      have hrest (r : κ → R) (hr : ∀ i' ∈ univ \ univ.map (e x), site i' ∉ T' → r i' = 0)
          (hr₀ : ∀ i' ∈ univ \ univ.map (e x), site i' ∈ T' → r i' ∈ R₀) (c' : Fin 2) :
          (∑ i' ∈ univ \ univ.map (e x), r i' • ι R (b (toLex (i', c')))) * P l' ∈ Gd := by
        rw [Finset.sum_mul]
        refine sum_mem fun i' hi' ↦ ?_
        rw [smul_mul_assoc]
        by_cases hT : site i' ∈ T'
        · exact hsmul (hr₀ i' hi' hT) (hcons i' c' hT)
        · rw [hr i' hi' hT, zero_smul]
          exact zero_mem Gd
      have hne : ∀ i' ∈ univ \ univ.map (e x), site i' ≠ x := fun i' hi' h ↦ by
        obtain ⟨α, hα⟩ := he' i'
        rw [h] at hα
        exact (Finset.mem_sdiff.1 hi').2 (Finset.mem_map.2 ⟨α, mem_univ _, hα⟩)
      fin_cases c
      · -- a field `ψ`
        refine hGd_of_eq (y' := ∑ β, ((D.submatrix (e (m x)) (e x))⁻¹ γ β) •
          (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e (m x) β, 1))) (P l') -
            (∑ i' ∈ univ \ univ.map (e x), D (e (m x) β) i' •
              ι R (b (toLex (i', 0)))) * P l')) ?_ ?_
        · rw [hω, hω, ← hγ]
          exact berezin_exp_gaussianForm_psi_mul D (e x) (e (m x))
            (Matrix.nonsing_inv_mul _ (hW' x hqL)) γ (P l')
        · refine sum_mem fun β _ ↦ hsmul (hWR x hqL γ β).2 (sub_mem (hder _) (hrest _ ?_ ?_ 0))
          · exact fun i' hi' hT ↦ (hD x hqL i' (hne i' hi') hT β).2
          · exact fun i' _ hT ↦ (hDR x hqL i' hT β).2
      · -- a field `ψ̄`
        refine hGd_of_eq (y' := ∑ β, ((D.submatrix (e x) (e (m x)))⁻¹ β γ) •
          (-CliffordAlgebra.contractLeft (LinearMap.proj (toLex (e (m x) β, 0))) (P l') -
            (∑ i' ∈ univ \ univ.map (e x), D i' (e (m x) β) •
              ι R (b (toLex (i', 1)))) * P l')) ?_ ?_
        · rw [hω, hω, ← hγ]
          exact berezin_exp_gaussianForm_psiBar_mul D (e x) (e (m x))
            (Matrix.mul_nonsing_inv _ (hW x hqL)) γ (P l')
        · refine sum_mem fun β _ ↦ hsmul (hWR x hqL β γ).1 (sub_mem (neg_mem (hder _))
            (hrest _ ?_ ?_ 1))
          · exact fun i' hi' hT ↦ (hD x hqL i' (hne i' hi') hT β).1
          · exact fun i' _ hT ↦ (hDR x hqL i' hT β).1
  obtain ⟨y₀, hy₀, h⟩ := (hGd _).1 (key _ l hl le_rfl)
  exact ⟨y₀, hy₀, h⟩

/-- **Elimination of the fields of a layer with tracked coefficients, on the generated
subalgebra**: every element with coefficients in `R₀` generated by the fields over `L ∪ T'` has
the Gaussian integral of an element with coefficients in `R₀` generated by the fields over
`T'`. -/
theorem exists_mapRingHom_berezin_exp_gaussianForm_mul_eq_of_mem_adjoin (R₀ : Subring R)
    (site : κ → Z) (e : Z → s ↪ κ) (he' : ∀ i, ∃ α, e (site i) α = i) (D : Matrix κ κ R)
    (L T' : Finset Z) (m : Z → Z) (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i, site i ≠ x → site i ∉ T' → ∀ β,
      D i (e (m x) β) = 0 ∧ D (e (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit (D.submatrix (e x) (e (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit (D.submatrix (e (m x)) (e x)).det)
    (hDR : ∀ x ∈ L, ∀ i, site i ∈ T' → ∀ β, D i (e (m x) β) ∈ R₀ ∧ D (e (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β, (D.submatrix (e x) (e (m x)))⁻¹ α β ∈ R₀ ∧
      (D.submatrix (e (m x)) (e x))⁻¹ α β ∈ R₀)
    {y : ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀)}
    (hy : y ∈ Algebra.adjoin R₀
      ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin R₀
        ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'}),
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y) =
        berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (IsNilpotent.exp (gaussianForm D) * mapRingHom R₀.subtype y') := by
  set A₀ := Algebra.adjoin R₀
    ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ T'})
  set ω : ExteriorAlgebra R (κ ×ₗ Fin 2 → R) →ₗ[R] R :=
    (berezin (Pi.basisFun R (κ ×ₗ Fin 2))).comp
      (LinearMap.mulLeft R (IsNilpotent.exp (gaussianForm D)))
  obtain ⟨Nd, hNd⟩ : ∃ Nd : Submodule R₀ (ExteriorAlgebra R₀ (κ ×ₗ Fin 2 → R₀)),
      ∀ z, z ∈ Nd ↔ ∃ z' ∈ A₀, ω (mapRingHom R₀.subtype z) = ω (mapRingHom R₀.subtype z') :=
    ⟨{ carrier := {z | ∃ z' ∈ A₀, ω (mapRingHom R₀.subtype z) = ω (mapRingHom R₀.subtype z')}
       add_mem' := fun ⟨a, ha, h⟩ ⟨c, hc, h'⟩ ↦ ⟨a + c, add_mem ha hc, by
         rw [map_add, map_add, map_add, map_add, h, h']⟩
       zero_mem' := ⟨0, zero_mem _, rfl⟩
       smul_mem' := fun r z ⟨a, ha, h⟩ ↦ ⟨r • a, Subalgebra.smul_mem _ ha _, by
         rw [mapRingHom_smul, mapRingHom_smul, map_smul, map_smul, h]⟩ },
      fun _ ↦ Iff.rfl⟩
  have hspan : Subalgebra.toSubmodule (Algebra.adjoin R₀
      ((fun q ↦ ι R₀ (Pi.basisFun R₀ (κ ×ₗ Fin 2) q)) '' {q | site (ofLex q).1 ∈ L ∪ T'})) ≤
      Nd := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_ι_basisFun hz
    obtain ⟨y', hy', h⟩ := exists_mapRingHom_berezin_exp_gaussianForm_mul_eq R₀ site e he' D L T'
      m hLT hD hW hW' hDR hWR l hl
    refine (hNd _).2 ⟨y', hy', ?_⟩
    change berezin _ (_ * _) = berezin _ (_ * _)
    rw [← h, map_list_prod, List.map_map]
    exact congrArg (fun z ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm D) * z)) (congrArg List.prod
        (List.map_congr_left fun q _ ↦ mapRingHom_ι_basisFun R₀.subtype q))
  exact (hNd y).1 (hspan hy)

end Layer

end ExteriorAlgebra
