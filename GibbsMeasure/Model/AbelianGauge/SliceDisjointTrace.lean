/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDisjoint

/-!
# Disjoint kernel insertions in the chamber Berezin integral

Products of actual chamber kernel insertions on one link plane combine through the
existing twist and relabelling into one cut insertion on the union of their modes.
The crossing corrections, temporal phases and inverse electric densities are explicit.
The complete quotient product and printed mixed trace remain in Divergences row C10-MT.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra Matrix CubicalCell

namespace AffineSignedPerm

variable {n k : ℕ} {T Y spin α : Type*} [AddCommGroup T] [AddCommGroup Y]
  [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] [DecidableEq spin] [Fintype spin]
  [DecidableEq α] (τ : T) (e : Fin (k + 2) ≃ T) (e' : Fin n → Y)
  (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle)
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × spin)]

omit [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × spin)] in
/-- The actual disjoint chamber insertions on one slab form one cut insertion after the
fermion twist and relabelling. The temporal phase is read from the link field, including
its seam; each inverse electric density occurs once for its own local kernel. -/
theorem map_list_prod_chamberInsKernel_lowerChamber_last
    {J S P : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)] [∀ a, AddCommGroup (P a)]
    {ev : spin → ℝ} {ε : spin → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    (i : Fin (k + 2)) (l : List α) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hd : l.Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t : ∀ a, P a →+ (J a → ℝ))
    (d : ∀ a, P a →+ (S a → ℝ))
    (kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
      Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
    (hkr : ∀ a ∈ l, ∀ A' A s t, kr a A' A s t ≠ 0 → Even (t.card + s.card))
    (A' A : ∀ a, S a → ℝ) (z : ∀ a, P a)
    (hu : ∀ a j, ((bondPhase (timeHom τ e') u (lowerChamber (e i) (cl a j))
      (Fin.last (n + 1)) : Circle) : ℂ) =
        Complex.exp (Complex.I * ((q * t a (z a) j : ℝ) : ℂ))) :
    let emb := fun a ↦ revLinkModeEmb (s := spin) (cl a)
    let Λ := fun a ↦ Finset.univ.map (emb a)
    let Φ := fun a ↦
      fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
        fockMap (emb a) (kr a (A' a) (A a + d a (z a)) *
          fockWeight (modePhase q (t a) (z a))) *
        fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))
    let D := fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ))
    let g := fun a ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
      (A' a σ - A a σ - d a (z a) σ))⁻¹ : ℝ) : ℂ)
    map (relabel ((pairEquiv k (SlabIndex spin n Y)).trans (slabEquiv τ e)).symm).toLinearMap
        (map (pairMap (slabTwist ev) (slabTwist ev))
          ((l.map fun a ↦ chamberInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last (n + 1))
              1 ε w ρ q (t a) (d a) (kr a) (A' a) (A a) (z a)).prod)) =
      (l.map g).prod •
        ((∑ s, ∑ t, (D * l.foldr (fun a M ↦ fockTensor (Λ a) (Φ a) M)
            (Matrix.single ∅ ∅ 1) * D)ᵀ s t •
          (CliffordAlgebra.reverse ((t.sort.map fun m ↦
            ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 0)) (loGenerator m))).prod) *
              (s.sort.map fun m ↦
                ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 1)) (upGenerator m))).prod)) *
          IsNilpotent.exp (-∑ m ∈ l.toFinset.biUnion Λ,
            ((linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m) •
              (ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 0)) (loGenerator m)) *
                ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 1)) (upGenerator m))))) := by
  intro emb Λ Φ D g
  let C := fun M : Matrix (Finset (SlabIndex spin n Y ×ₗ Fin 2))
      (Finset (SlabIndex spin n Y ×ₗ Fin 2)) ℂ ↦
    ∑ s, ∑ t, M s t •
      (CliffordAlgebra.reverse ((t.sort.map fun m ↦
        ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 0)) (loGenerator m))).prod) *
          (s.sort.map fun m ↦
            ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 1)) (upGenerator m))).prod)
  let F := fun Λ : Finset (SlabIndex spin n Y ×ₗ Fin 2) ↦
    ∑ m ∈ Λ, ((linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m) •
      (ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 0)) (loGenerator m)) *
        ι ℂ (blockEmb (R := ℂ) (pairIndex k (i, 1)) (upGenerator m)))
  have hmap (a : α) (ha : a ∈ l) :
      map (relabel ((pairEquiv k (SlabIndex spin n Y)).trans
          (slabEquiv τ e)).symm).toLinearMap
        (map (pairMap (slabTwist ev) (slabTwist ev))
          (chamberInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (cl a j))
            (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (t a) (d a) (kr a)
              (A' a) (A a) (z a))) =
        g a • (C (D * Φ a * D)ᵀ * IsNilpotent.exp (-F (Λ a))) := by
    simpa only [C, F, Φ, D, emb, Λ, g, Matrix.transpose_mul, fockWeight,
      Matrix.diagonal_transpose, Matrix.mul_assoc] using
      map_chamberInsKernel_lowerChamber_last τ e e' u hε i (cl a) (hc a) w ρ q
        (t a) (d a) (kr a) (hkr a ha) (A' a) (A a) (z a) (hu a)
  have hcoeff (a : α) (ha : a ∈ l) (I I') (hne : (D * Φ a * D)ᵀ I I' ≠ 0) :
      I ⊆ Λ a ∧ I' ⊆ Λ a ∧ Even (I'.card + I.card) := by
    have hf : fockMap (emb a) (kr a (A' a) (A a + d a (z a)) *
        fockWeight (modePhase q (t a) (z a))) I' I ≠ 0 := by
      intro hz
      apply hne
      dsimp only [fockWeight] at hz
      simp only [Φ, D, Matrix.transpose_apply, fockWeight, Matrix.mul_diagonal,
        Matrix.diagonal_mul, hz, mul_zero, zero_mul]
    obtain ⟨v, v', rfl, rfl, hv⟩ := exists_of_fockMap_ne_zero hf
    refine ⟨Finset.map_subset_map.2 (Finset.subset_univ _),
      Finset.map_subset_map.2 (Finset.subset_univ _), ?_⟩
    have hk := hkr a ha _ _ v v' (left_ne_zero_of_mul
      (by simpa only [fockWeight, Matrix.mul_diagonal] using hv))
    simpa only [Finset.card_map, Nat.add_comm] using hk
  have hsingle : (D * Matrix.single ∅ ∅ 1 * D)ᵀ = Matrix.single ∅ ∅ 1 := by
    ext s t
    by_cases hs : s = ∅ <;> by_cases ht : t = ∅ <;>
      simp [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        D, fockWeight, Matrix.single, hs, ht, eq_comm]
  have hfold := fockTensor_foldr_diagonal_transpose l Λ Φ (Matrix.single ∅ ∅ 1)
    (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) (fun m ↦ (√(linkWeight w ρ ev m) : ℂ))
  change l.foldr (fun a M ↦ fockTensor (Λ a) (D * Φ a * D)ᵀ M)
    (D * Matrix.single ∅ ∅ 1 * D)ᵀ = _ at hfold
  rw [hsingle] at hfold
  have hprod := list_prod_cutElement_mul_exp_neg l Λ (fun a ↦ (D * Φ a * D)ᵀ)
    (hd.imp fun h ↦ disjoint_revLinkModeEmb _ _ h) hcoeff
    (fun m ↦ (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m)
    (fun m ↦ blockEmb (R := ℂ) (pairIndex k (i, 0)) (loGenerator m))
    (fun m ↦ blockEmb (R := ℂ) (pairIndex k (i, 1)) (upGenerator m))
  change (l.map fun a ↦ C (D * Φ a * D)ᵀ * IsNilpotent.exp (-F (Λ a))).prod =
    C (l.foldr (fun a M ↦ fockTensor (Λ a) (D * Φ a * D)ᵀ M)
      (Matrix.single ∅ ∅ 1)) * IsNilpotent.exp (-F (l.toFinset.biUnion Λ)) at hprod
  rw [hfold] at hprod
  have hscalar (l : List α) (f : α → ExteriorAlgebra ℂ
      ((Fin (2 * k + 2 + 2) ×ₗ SlabIndex spin n Y) ×ₗ Fin 2 → ℂ)) :
      (l.map fun a ↦ g a • f a).prod = (l.map g).prod • (l.map f).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  rw [map_list_prod, List.map_map, map_list_prod, List.map_map]
  simp only [Function.comp_def]
  rw [List.map_congr_left hmap, hscalar, hprod]
  rfl

omit [DecidableEq α] in
/-- The chamber Berezin integral with any finite disjoint family at each link plane.
The antiperiodic seam cancels, leaving one full temporal phase per slab and the ordered
product of localised matrices. All inverse electric Gaussian densities are explicit.
The Maxwell integral and quotient operators remain in C10-MT. -/
theorem berezin_exp_gaussianForm_chamberDirac_mul_list_prod_chamberInsKernel_eq_trace
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {ev : spin → ℝ} (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ))
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1)
    (φ : Fin (k + 2) → SlabIndex spin n Y ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2))
    (hφ : ∀ i m, linkPhase u (e i) m = (if i = i₀ then -1 else 1) * φ i m)
    {ε : spin → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {J S P : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)] [∀ a, AddCommGroup (P a)]
    (l : Fin (k + 2) → List α) (cl : ∀ a, J a ↪ SlabLabel n Y)
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hd : ∀ i, (l i).Pairwise fun a b ↦ ∀ x y, cl a x ≠ cl b y)
    (q : ℝ) (t : ∀ a, P a →+ (J a → ℝ)) (d : ∀ a, P a →+ (S a → ℝ))
    (kr : ∀ a, (S a → ℝ) → (S a → ℝ) →
      Matrix (Finset (J a × Fin 2 × spin)) (Finset (J a × Fin 2 × spin)) ℂ)
    (hkr : ∀ a A' A s t, kr a A' A s t ≠ 0 → Even (t.card + s.card))
    (A' A : Fin (k + 2) → ∀ a, S a → ℝ) (z : Fin (k + 2) → ∀ a, P a)
    (hu : ∀ i a j, ((bondPhase (timeHom τ e') u (lowerChamber (e i) (cl a j))
      (Fin.last (n + 1)) : Circle) : ℂ) =
        Complex.exp (Complex.I * ((q * t a (z i a) j : ℝ) : ℂ))) :
    let emb := fun a ↦ revLinkModeEmb (s := spin) (cl a)
    let Λ := fun a ↦ Finset.univ.map (emb a)
    let K := fun i a ↦
      fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
        fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a))) *
        fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))
    let g := fun i ↦ ((l i).map fun a ↦
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (A' i a σ - A i a σ - d a (z i a) σ))⁻¹ : ℝ) : ℂ)).prod
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ mass u)) *
          (List.ofFn fun i ↦ ((l i).map fun a ↦ chamberInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q
              (t a) (d a) (kr a) (A' i a) (A i a) (z i a)).prod).prod) =
      (∏ i, g i) * trace (List.ofFn fun i ↦
        (weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
          (lowerBlock τ e' γ w ρ mass u (e ((finRotate (k + 2)).symm i))))ᴴ *
        ((l i).map fun a ↦ fockTensor (Λ a) (K i a) 1).prod *
          fockWeight (φ i) * weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
            (lowerBlock τ e' γ w ρ mass u (e i))).prod := by
  intro emb Λ K g
  let : DecidableEq α := Classical.decEq α
  let Φ := fun i a ↦
    fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
      fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a)) *
        fockWeight (modePhase q (t a) (z i a))) *
      fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))
  let Ψ := fun i ↦ (if i = i₀ then fockParity else 1) *
    (l i).foldr (fun a M ↦ fockTensor (Λ a) (Φ i a) M) (Matrix.single ∅ ∅ 1)
  have hlocal (i : Fin (k + 2)) (a : α) (I I') (hne : Φ i a I I' ≠ 0) :
      I ⊆ Λ a ∧ I' ⊆ Λ a ∧ Even (I'.card + I.card) := by
    have hf : fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a)) *
        fockWeight (modePhase q (t a) (z i a))) I I' ≠ 0 := by
      intro hz
      apply hne
      dsimp only [fockWeight] at hz
      simp only [Φ, fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hz, mul_zero, zero_mul]
    obtain ⟨v, v', rfl, rfl, hv⟩ := exists_of_fockMap_ne_zero hf
    refine ⟨Finset.map_subset_map.2 (Finset.subset_univ _),
      Finset.map_subset_map.2 (Finset.subset_univ _), ?_⟩
    have hk := hkr a _ _ v v' (left_ne_zero_of_mul
      (by simpa only [fockWeight, Matrix.mul_diagonal] using hv))
    simpa only [Finset.card_map] using hk
  have hΨ (i : Fin (k + 2)) (I I') (hne : Ψ i I I' ≠ 0) :
      I ⊆ (l i).toFinset.biUnion Λ ∧ I' ⊆ (l i).toFinset.biUnion Λ ∧
        Even (I'.card + I.card) := by
    apply fockTensor_foldr_single_support (l i) Λ (Φ i)
      (fun a _ ↦ hlocal i a)
    intro hz
    apply hne
    simp only [Ψ, ite_fockParity_eq_diagonal, Matrix.diagonal_mul, hz, mul_zero]
  have hpar (i : Fin (k + 2)) :
      (if i = i₀ then fockParity else 1) * Ψ i =
        (l i).foldr (fun a M ↦ fockTensor (Λ a) (Φ i a) M) (Matrix.single ∅ ∅ 1) := by
    dsimp only [Ψ]
    split_ifs <;> simp [← Matrix.mul_assoc, fockParity_mul_self]
  have hK (i : Fin (k + 2)) (a : α) (I I') (hne : K i a I I' ≠ 0) :
      Even (I'.card + I.card) := by
    have hf : fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a))) I I' ≠ 0 := by
      intro hz
      apply hne
      simp only [K, fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul,
        hz, mul_zero, zero_mul]
    exact even_of_fockMap_ne_zero (emb a) (hkr a (A' i a) (A i a + d a (z i a))) hf
  have hphase (i : Fin (k + 2)) (a : α) :
      modePhase q (t a) (z i a) = fun m ↦
        (if i = i₀ then -1 else 1) * φ i (emb a m) := by
    funext m
    exact (modePhase_eq_linkPhase_lowerChamber τ e e' u i (cl a) (hc a) q
      (t a) (z i a) (hu i a) m).trans (hφ i (emb a m))
  have hΦ (i : Fin (k + 2)) (a : α) :
      Φ i a = K i a *
        fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * φ i m) := by
    have hm := fockMap_diagonal_mul_mul_diagonal (emb a)
      (kr a (A' i a) (A i a + d a (z i a)))
      (fun _ ↦ (1 : ℂ)) (fun m ↦ (if i = i₀ then -1 else 1) * φ i m)
    simp only [Finset.prod_const_one, Matrix.diagonal_one, Matrix.one_mul] at hm
    change fockMap (emb a)
      (kr a (A' i a) (A i a + d a (z i a)) *
        fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * φ i (emb a m))) =
      fockMap (emb a) (kr a (A' i a) (A i a + d a (z i a))) *
        fockWeight (fun m ↦ (if i = i₀ then -1 else 1) * φ i m) at hm
    dsimp only [Φ, K]
    rw [hphase, hm]
    ext s t
    simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hslab (i : Fin (k + 2)) :
      fockTensor ((l i).toFinset.biUnion Λ) (Ψ i)
          (fockWeight fun m ↦ if m ∈ (l i).toFinset.biUnion Λ then 0 else φ i m) =
        ((l i).map fun a ↦ fockTensor (Λ a) (K i a) 1).prod * fockWeight (φ i) := by
    dsimp only [Ψ]
    simp_rw [hΦ i]
    exact fockTensor_foldr_fockWeight_seam (l i) Λ (K i)
      ((hd i).imp fun h ↦ disjoint_revLinkModeEmb _ _ h)
      (fun a _ ↦ hK i a) (i = i₀) (φ i)
  calc
    _ = (∏ i, g i) * trace (List.ofFn fun i ↦
        (weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
          (lowerBlock τ e' γ w ρ mass u (e ((finRotate (k + 2)).symm i))))ᴴ *
        fockTensor ((l i).toFinset.biUnion Λ) (Ψ i)
          (fockWeight fun m ↦ if m ∈ (l i).toFinset.biUnion Λ then 0 else φ i m) *
          weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
            (lowerBlock τ e' γ w ρ mass u (e i))).prod := by
      refine berezin_exp_gaussianForm_chamberDirac_mul_list_prod_eq_trace τ e e' u γ w ρ mass
        he hγ hγγ hγ0 hev hw0 hwl hρ φ i₀ hφ
        (fun i ↦ (l i).toFinset.biUnion Λ) Ψ hΨ g _ (fun i ↦ ?_)
      rw [hpar]
      exact map_list_prod_chamberInsKernel_lowerChamber_last τ e e' u hε i (l i) cl hc
        (hd i) w ρ q t d kr (fun a _ ↦ hkr a) (A' i) (A i) (z i) (hu i)
    _ = _ := by
      apply congrArg (fun z : ℂ ↦ (∏ i, g i) * z)
      apply congrArg trace
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      rw [hslab i, Matrix.mul_assoc _ _ (fockWeight (φ i))]

end AffineSignedPerm
