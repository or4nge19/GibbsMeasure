/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd

/-!
# Berezin integrals on a cycle of blocks with general matrices at the cuts

On a cycle of blocks of Grassmann generators (`berezin_exp_mul_cycle`), replace the crossing
exponential at each cut `j` by a general **cut element** `∑_{s,t} Tⱼ s t ᵗα_t β_s`: `ᵗα_t` the
reversed product of the cut modes `ι(α_{j m})`, `m ∈ t`, of the block `j` and `β_s` the product of
the cut modes `ι(β_{j m})`, `m ∈ s`, of the block `j + 1`. This is the inserted matrix
`Ins[Tⱼ] = ∑_{s,t} Tⱼ s t Θ(ζ_t) ζ_s` of a crossing plane (`ins`), and the diagonal matrices
`diag (∏_{m ∈ s} c_{j m})` give back the crossing exponentials (`ins_fockWeight`). For matrices with
entries only between subsets of equal parity (even kernels) the cut elements are central, and the
Berezin integral with even insertions `Xⱼ` in the blocks is

`∫ (∏ⱼ ∑_{s,t} Tⱼ s t ᵗα_t β_s) X₀ ⋯ X_N =
  ∑_{s,t} (∏ⱼ Tⱼ sⱼ tⱼ) ((-1)^{|s_N|})^{|t_N|} ∏ⱼ ∫ β_{s_{j-1}} Xⱼ ᵗα_{tⱼ}`

(`berezin_cutMatrix_mul_cycle`), a trace over the Fock spaces of the crossing modes
(`berezin_cutMatrix_mul_cycle_eq_trace`): the transfer-matrix form of [LP1,
eq:slab-slice-determinant] with the kernel insertions of [LP1, eq:diag-kernel-insertion] at the
link planes, the Grassmann part of [LP1, eq:diag-mixed-trace].

## Main results

* `list_prod_map_ι_mem_evenOdd`: a product of `k` generators has parity `k`;
  `reverse_list_prod_mul_list_prod_mem_center`: cut monomials of even degree are central.
* `berezin_list_prod_cut_mul_cycle`: one cut monomial per cut.
* `berezin_cutMatrix_mul_cycle`, `berezin_cutMatrix_mul_cycle_eq_trace`: matrices at the cuts.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 eq:slab-slice-determinant, §7.2 eq:diag-kernel-insertion, eq:diag-mixed-trace.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **A product of `k` generators has parity `k`.** -/
theorem list_prod_map_ι_mem_evenOdd (l : List M) :
    (l.map (ι R)).prod ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (l.length : ZMod 2) := by
  induction l with
  | nil => exact Submodule.one_le.1 (CliffordAlgebra.one_le_evenOdd_zero _)
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact CliffordAlgebra.evenOdd_mul_le _ _ _
      (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ m) ih)

/-- **A cut monomial of even total degree is central**: `ᵗ(ι(a₁) ⋯ ι(a_k)) ι(b₁) ⋯ ι(b_l)` with
`k + l` even. -/
theorem reverse_list_prod_mul_list_prod_mem_center (l₁ l₂ : List M)
    (h : Even (l₁.length + l₂.length)) :
    CliffordAlgebra.reverse (l₁.map (ι R)).prod * (l₂.map (ι R)).prod ∈
      Subalgebra.center R (ExteriorAlgebra R M) := by
  refine even_le_center ?_
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
  have h₀ : ((l₁.length + l₂.length : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff_even).2 h
  rw [← h₀, Nat.cast_add]
  refine CliffordAlgebra.evenOdd_mul_le _ _ _ (Submodule.mul_mem_mul ?_
    (list_prod_map_ι_mem_evenOdd l₂))
  rw [CliffordAlgebra.reverse_prod_map_ι, ← List.map_reverse, ← List.length_reverse]
  exact list_prod_map_ι_mem_evenOdd _

end General

variable {R : Type*} [CommRing R] {N : ℕ} {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The Berezin integral of one cut monomial per cut, with even insertions in the blocks**: with
`ᵗα_{tⱼ}` the reversed product of the `ι(α_{j m})`, `m ∈ tⱼ` (block `j`), and `β_{sⱼ}` the
product of the `ι(β_{j m})`, `m ∈ sⱼ` (block `j + 1`), of even total degree at every cut,
`∫ (∏ⱼ ᵗα_{tⱼ} β_{sⱼ}) X₀ ⋯ X_N = ((-1)^{|s_N|})^{|t_N|} ∏ⱼ ∫ β_{s_{j-1}} Xⱼ ᵗα_{tⱼ}`. -/
theorem berezin_list_prod_cut_mul_cycle {K : Type*} [LinearOrder K]
    (X : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (α β : Fin (N + 1) → K → (κ ×ₗ Fin 2 → R)) (s t : Fin (N + 1) → Finset K)
    (hst : ∀ j, Even ((t j).card + (s j).card)) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        ((List.ofFn fun j ↦ CliffordAlgebra.reverse
            (((t j).sort.map fun m ↦ ι R (blockEmb j (α j m))).prod) *
          ((s j).sort.map fun m ↦ ι R (blockEmb (finRotate (N + 1) j) (β j m))).prod).prod *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      ((-1 : R) ^ (s (Fin.last N)).card) ^ (t (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          (((s ((finRotate (N + 1)).symm j)).sort.map fun m ↦
              ι R (β ((finRotate (N + 1)).symm j) m)).prod *
            X j * CliffordAlgebra.reverse (((t j).sort.map fun m ↦ ι R (α j m)).prod)) := by
  let P (j : Fin (N + 1)) := map (blockEmb j) (X j)
  let A (j : Fin (N + 1)) := CliffordAlgebra.reverse
    (((t j).sort.map fun m ↦ ι R (blockEmb j (α j m))).prod)
  let B (j : Fin (N + 1)) :=
    ((s j).sort.map fun m ↦ ι R (blockEmb (finRotate (N + 1) j) (β j m))).prod
  change berezin _ ((List.ofFn fun j ↦ A j * B j).prod * (List.ofFn P).prod) = _
  have hPc (j : Fin (N + 1)) (y) : Commute (P j) y :=
    ((Subalgebra.mem_center_iff.1 (even_le_center (map_mem_even _ (hX j)))) y).symm
  have hAB (j : Fin (N + 1)) (y) : Commute (A j * B j) y := by
    have h := reverse_list_prod_mul_list_prod_mem_center (R := R)
      ((t j).sort.map fun m ↦ blockEmb j (α j m))
      ((s j).sort.map fun m ↦ blockEmb (finRotate (N + 1) j) (β j m))
      (by simpa only [List.length_map, Finset.length_sort] using hst j)
    simp only [List.map_map, Function.comp_def] at h
    exact ((Subalgebra.mem_center_iff.1 h) y).symm
  have hs : A (Fin.last N) * B (Fin.last N) =
      (((-1 : R) ^ (s (Fin.last N)).card) ^ (t (Fin.last N)).card) •
        (B (Fin.last N) * A (Fin.last N)) := by
    have ha : A (Fin.last N) = ((((t (Fin.last N)).sort.map fun m ↦
        blockEmb (Fin.last N) (α (Fin.last N) m)).reverse).map (ι R)).prod := by
      simp only [A]
      rw [List.map_reverse, ← CliffordAlgebra.reverse_prod_map_ι, List.map_map]
      rfl
    have hb : B (Fin.last N) = (((s (Fin.last N)).sort.map fun m ↦
        blockEmb (finRotate (N + 1) (Fin.last N)) (β (Fin.last N) m)).map (ι R)).prod := by
      simp only [B, List.map_map]
      rfl
    rw [ha, hb, list_prod_map_ι_mul_list_prod_map_ι]
    simp only [List.length_reverse, List.length_map, Finset.length_sort]
  have hx : (List.ofFn fun j ↦ B ((finRotate (N + 1)).symm j) * (P j * A j)) =
      List.ofFn fun j ↦ map (blockEmb j)
        (((s ((finRotate (N + 1)).symm j)).sort.map fun m ↦
            ι R (β ((finRotate (N + 1)).symm j) m)).prod *
          X j * CliffordAlgebra.reverse (((t j).sort.map fun m ↦ ι R (α j m)).prod)) := by
    refine congrArg List.ofFn (funext fun j ↦ ?_)
    simp only [P, A, B, map_mul, map_list_prod, List.map_map, Function.comp_def, map_apply_ι,
      map_reverse, Equiv.apply_symm_apply, mul_assoc]
  have hPAB : (List.ofFn fun j ↦ A j * B j * P j) = List.ofFn fun j ↦ P j * (A j * B j) :=
    congrArg List.ofFn (funext fun j ↦ (hAB j (P j)).eq)
  rw [List.prod_ofFn_mul_prod_ofFn_of_commute (fun j ↦ A j * B j) P hAB, hPAB,
    List.prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate P A B hPc hAB _ hs, hx, map_smul,
    berezin_list_prod_ofFn_map_blockEmb, smul_eq_mul]

/-- **The transfer-matrix form of a Berezin integral on a cycle of blocks with a matrix at each
cut**: for matrices `Tⱼ` on the subsets of the crossing modes of the cut `j` (rows: the modes
`β_{j m}` of the block `j + 1`; columns: the modes `α_{j m}` of the block `j`) with entries only
between subsets of equal parity, the cut elements `∑_{s,t} Tⱼ s t ᵗα_t β_s` (the inserted matrices
`ins` of a crossing plane) and even elements `Xⱼ` of the blocks,
`∫ (∏ⱼ ∑_{s,t} Tⱼ s t ᵗα_t β_s) X₀ ⋯ X_N =
  ∑_{s,t} (∏ⱼ Tⱼ sⱼ tⱼ) ((-1)^{|s_N|})^{|t_N|} ∏ⱼ ∫ β_{s_{j-1}} Xⱼ ᵗα_{tⱼ}`.
The diagonal matrices `Tⱼ = diag (∏_{m ∈ s} c_{j m})` give the crossing exponentials of
`berezin_exp_mul_cycle` (`ins_fockWeight`). -/
theorem berezin_cutMatrix_mul_cycle {K : Type*} [Fintype K] [LinearOrder K]
    (X : Fin (N + 1) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (T : Fin (N + 1) → Matrix (Finset K) (Finset K) R)
    (hT : ∀ j s t, T j s t ≠ 0 → Even (t.card + s.card))
    (α β : Fin (N + 1) → K → (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2))
        ((List.ofFn fun j ↦ ∑ s, ∑ t, T j s t • (CliffordAlgebra.reverse
            ((t.sort.map fun m ↦ ι R (blockEmb j (α j m))).prod) *
          (s.sort.map fun m ↦ ι R (blockEmb (finRotate (N + 1) j) (β j m))).prod)).prod *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      ∑ s : Fin (N + 1) → Finset K, ∑ t : Fin (N + 1) → Finset K,
        (∏ j, T j (s j) (t j)) * ((-1 : R) ^ (s (Fin.last N)).card) ^ (t (Fin.last N)).card *
          ∏ j, berezin (Pi.basisFun R (κ ×ₗ Fin 2))
            (((s ((finRotate (N + 1)).symm j)).sort.map fun m ↦
                ι R (β ((finRotate (N + 1)).symm j) m)).prod *
              X j * CliffordAlgebra.reverse (((t j).sort.map fun m ↦ ι R (α j m)).prod)) := by
  let Z := Subalgebra.center R (ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R))
  let AB (j : Fin (N + 1)) (p : Finset K × Finset K) :
      ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R) :=
    CliffordAlgebra.reverse ((p.2.sort.map fun m ↦ ι R (blockEmb j (α j m))).prod) *
      (p.1.sort.map fun m ↦ ι R (blockEmb (finRotate (N + 1) j) (β j m))).prod
  have hABc (j : Fin (N + 1)) (p : Finset K × Finset K) (h : Even (p.2.card + p.1.card)) :
      AB j p ∈ Z := by
    have h' := reverse_list_prod_mul_list_prod_mem_center (R := R)
      (p.2.sort.map fun m ↦ blockEmb j (α j m))
      (p.1.sort.map fun m ↦ blockEmb (finRotate (N + 1) j) (β j m))
      (by simpa only [List.length_map, Finset.length_sort] using h)
    simp only [List.map_map, Function.comp_def] at h'
    exact h'
  classical
  let zc (j : Fin (N + 1)) (p : Finset K × Finset K) : Z :=
    if h : Even (p.2.card + p.1.card) then T j p.1 p.2 • ⟨AB j p, hABc j p h⟩ else 0
  have hzc (j : Fin (N + 1)) (p : Finset K × Finset K) :
      ((zc j p : Z) : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) =
        T j p.1 p.2 • AB j p := by
    by_cases h : Even (p.2.card + p.1.card)
    · simp only [zc, h, dite_true, Subalgebra.coe_smul]
    · simp only [zc, h, dite_false, ZeroMemClass.coe_zero]
      rw [not_ne_iff.1 fun hne ↦ h (hT j p.1 p.2 hne), zero_smul]
  have hcut (j : Fin (N + 1)) : (∑ s, ∑ t, T j s t • AB j (s, t)) =
      ((∑ p, zc j p : Z) : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) := by
    rw [AddSubmonoidClass.coe_finsetSum, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [hzc]
  have hcoe (F : Fin (N + 1) → Z) :
      ((∏ j, F j : Z) : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R)) =
      (List.ofFn fun j ↦ (F j : ExteriorAlgebra R ((Fin (N + 1) ×ₗ κ) ×ₗ Fin 2 → R))).prod := by
    rw [← Fin.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    rfl
  change berezin _ ((List.ofFn fun j ↦ ∑ s, ∑ t, T j s t • AB j (s, t)).prod * _) = _
  simp only [hcut]
  rw [← hcoe, Finset.prod_univ_sum, Fintype.piFinset_univ, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_mul, map_sum, ← (Equiv.arrowProdEquivProdArrow (Fin (N + 1)) (fun _ ↦ Finset K)
      (fun _ ↦ Finset K)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hcoe]
  simp only [hzc]
  change berezin _ ((List.ofFn fun j ↦ T j (s j) (t j) • AB j (s j, t j)).prod * _) = _
  rw [List.prod_ofFn_smul, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  by_cases hst : ∀ j, Even ((t j).card + (s j).card)
  · congr 1
    exact berezin_list_prod_cut_mul_cycle X hX α β s t hst
  · obtain ⟨j, hj⟩ := not_forall.1 hst
    have h0 : ∏ j, T j (s j) (t j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (not_ne_iff.1 fun hne ↦ hj (hT j _ _ hne))
    rw [h0, zero_mul, zero_mul]

/-- **The Berezin integral on a cycle with matrices at the cuts is a trace** over the Fock spaces
of the crossing modes: with the block matrices `Mⱼ a t = ∫ β_a Xⱼ ᵗα_t` (the modes `β` of the cut
before the block `j`, the modes `α` of the cut after it) and the cut matrices `Tⱼ`, the last one
twisted by the closing parity `((-1)^{|s|})^{|t|}`,
`∫ (∏ⱼ ∑_{s,t} Tⱼ s t ᵗα_t β_s) X₀ ⋯ X_{N+1} = tr ∏ⱼ Mⱼ T'ⱼᵀ`
([LP1, eq:slab-slice-determinant] with the insertions of eq:diag-mixed-trace at the cuts). -/
theorem berezin_cutMatrix_mul_cycle_eq_trace {K : Type*} [Fintype K] [LinearOrder K]
    (X : Fin (N + 2) → ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (κ ×ₗ Fin 2 → R)))
    (T : Fin (N + 2) → Matrix (Finset K) (Finset K) R)
    (hT : ∀ j s t, T j s t ≠ 0 → Even (t.card + s.card))
    (α β : Fin (N + 2) → K → (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R ((Fin (N + 2) ×ₗ κ) ×ₗ Fin 2))
        ((List.ofFn fun j ↦ ∑ s, ∑ t, T j s t • (CliffordAlgebra.reverse
            ((t.sort.map fun m ↦ ι R (blockEmb j (α j m))).prod) *
          (s.sort.map fun m ↦ ι R (blockEmb (finRotate (N + 2) j) (β j m))).prod)).prod *
          (List.ofFn fun j ↦ map (blockEmb j) (X j)).prod) =
      Matrix.trace (List.ofFn fun j ↦
        Matrix.of (fun a t : Finset K ↦ berezin (Pi.basisFun R (κ ×ₗ Fin 2))
          ((a.sort.map fun m ↦ ι R (β ((finRotate (N + 2)).symm j) m)).prod * X j *
            CliffordAlgebra.reverse ((t.sort.map fun m ↦ ι R (α j m)).prod))) *
        (Matrix.of fun s t : Finset K ↦ (if j = Fin.last (N + 1) then
          ((-1 : R) ^ s.card) ^ t.card else 1) * T j s t).transpose).prod := by
  classical
  rw [berezin_cutMatrix_mul_cycle X hX T hT α β, Matrix.trace_list_ofFn_prod,
    ← ((finRotate (N + 2)).symm.arrowCongr (Equiv.refl (Finset K))).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id,
    Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_assoc, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

end ExteriorAlgebra
