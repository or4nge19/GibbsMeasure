/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.SlabDiracBerezin
public import GibbsMeasure.Model.AbelianGauge.LatticeInsertion

/-!
# Kernel insertions at a link plane on the half-slab cycle

The transport `Ψ` of `berezin_exp_gaussianForm_chamberDirac_mul_eq` (the twist `γ₀ = diag(ev)` of
the upper half-slabs, then the relabelling along the half-slab enumeration) sends the chamber
generators of a half-slab site to the block generators of its half-slab
(`relabel_pairMap_single_slabEquiv`). In the orientation of [LP1, eq:reg-crossing-modes] a bond
crossing the link plane of the slab `e i` has its lower endpoint `x = lowerChamber (e i) cⱼ` at the
time `j` (time the largest coordinate) and its upper endpoint `x'` on the upper half-slab at
`j + 1`. The spectral data of `γ_d = γ₀` are `V = 1`, `ε = ev`
(`spinMatrix_bondDirection_lowerChamber_last`), and the crossing modes become crossing generators
of the link cut `(i, 0)` with the two sides exchanged: `Ψ(Θζ_{j,g,σ}) = -ev · β_{(aⱼσ, 1-g)}`,
`Ψ(ζ_{j,g,σ}) = ev · α_{(aⱼσ, 1-g)}` (`revLinkModeEmb`, `relabel_pairMap_loMode_lowerChamber`,
`relabel_pairMap_upMode_upperChamber`). Exchanging the sides of the cut (`cutElement_swap`, the
sign `(-1)^{C(|s|+|t|, 2)}`, `cutSwap_eq_fockWeight_mul_transpose_mul_fockWeight` for an even
kernel) and absorbing the scalars (`cutElement_smul`), a kernel insertion `G[k]` is transported
to `g₁⁻¹` times the cut element of `ω^{1/2} (U⁻¹ fockMap (k u(a))ᵀ U) ω^{1/2}`, `U = diag(∏ i·ev)`,
times the factor `e^{S^×(Λ)}` with the true crossing weights on its modes
(`map_chamberInsKernel_lowerChamber_last`): the insertion form of
`berezin_exp_pairBlocks_mul_cutInsertions`. The relabelled kernel keeps its rows on the time
`j + 1`, as `k(Â_{j+1}, Â_j + d â_j)` in [LP1].

The insertion reads the true link phases. `modePhase q t a` reads arbitrary real temporal
potentials, and the antiperiodic background `-1` of a seam plane is the shift `a ↦ a + c` with
`t c = r/2` (`modePhase_add_eq_neg`, `r q = 2π`): the background enters as a potential, not
as a second reader.

## Main results

* `berezin_exp_gaussianForm_chamberDirac_mul_list_prod_eq_trace`: the chamber Berezin integral
  with insertions of the cut form at the link planes is a transfer trace.
* `modePhase_eq_linkPhase_lowerChamber`: the true-phase condition on the crossing modes.
* `map_chamberInsKernel_lowerChamber_last`: a kernel insertion at a link plane on the half-slab
  cycle.
* `linkInsMatrix`: the localized kernel matrix `(U K U⁻¹) ⊗_Λ diag φ` at a link plane, its entries
  bounded by those of the kernel (`norm_linkInsMatrix_apply_le`) and measurable
  (`measurable_linkInsMatrix_apply`).
* `berezin_exp_gaussianForm_chamberDirac_mul_chamberInsKernel_lowerChamber_eq_trace`: the
  Grassmann part of [LP1, eq:diag-mixed-trace]: with a kernel insertion `G[kᵢ]` at the link plane
  of every slab, `∫ e^{G(𝒟)} ∏ᵢ G[kᵢ] = (∏ᵢ g₁ᵢ⁻¹) tr ∏ᵢ (𝔑̂⋆ ((U Kᵢ U⁻¹) ⊗_{Λᵢ} diag φᵢ) 𝔑̂)`,
  `Kᵢ` the relabelled kernel with the true phases `φᵢ` (the seam included).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.2 eq:reg-crossing-modes, §7.3 (proof of prop:diag-coordinate-insertions).
-/

@[expose] public section

open Matrix ExteriorAlgebra

namespace ExteriorAlgebra

variable {s P J : Type*} [AddCommGroup P]

/-- The upper crossing modes for `V = 1`. -/
theorem upMode_one {N : Type*} [AddCommGroup N] [Module ℂ N] [Fintype s] [DecidableEq s]
    (ψu ψbu : J → s → N) (i : J × Fin 2 × s) :
    upMode (1 : Matrix s s ℂ) ψu ψbu i = if i.2.1 = 0 then ψu i.1 i.2.2 else ψbu i.1 i.2.2 := by
  simp only [upMode, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The reflected crossing modes for `V = 1`. -/
theorem loMode_one {N : Type*} [AddCommGroup N] [Module ℂ N] [Fintype s] [DecidableEq s]
    (ε : s → ℤˣ) (ψl ψbl : J → s → N) (i : J × Fin 2 × s) :
    loMode (1 : Matrix s s ℂ) ε ψl ψbl i =
      (-((ε i.2.2 : ℤ) : ℂ)) • if i.2.1 = 0 then ψbl i.1 i.2.2 else ψl i.1 i.2.2 := by
  simp only [loMode, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The swapped cut matrix of a parity-preserving matrix** over `ℂ`:
`cutSwap T = D_i Tᵀ D_i`, `D_i = diag(i^{|s|})`. -/
theorem cutSwap_eq_fockWeight_mul_transpose_mul_fockWeight {K : Type*} [LinearOrder K]
    [Fintype K] {T : Matrix (Finset K) (Finset K) ℂ}
    (hT : ∀ s t, T s t ≠ 0 → Even (t.card + s.card)) :
    cutSwap T = fockWeight (fun _ ↦ Complex.I) * Tᵀ * fockWeight fun _ ↦ Complex.I := by
  have key (p : ℕ) : (-1 : ℂ) ^ ((p + p).choose 2) = Complex.I ^ (p + p) := by
    induction p with
    | zero => simp
    | succ p ih =>
      have h2 : (p + 1 + (p + 1)).choose 2 = (p + p).choose 2 + 2 * (p + p) + 1 := by
        rw [show p + 1 + (p + 1) = p + p + 1 + 1 by omega, Nat.choose_succ_succ' (p + p + 1) 1,
          Nat.choose_succ_succ' (p + p) 1, Nat.choose_one_right, Nat.choose_one_right]
        ring
      rw [h2, show p + 1 + (p + 1) = p + p + 2 by omega]
      simp only [pow_add, pow_mul, ih, Complex.I_sq, neg_one_sq, one_pow, pow_one, mul_one]
  ext s t
  simp only [cutSwap, of_apply, fockWeight, mul_diagonal, diagonal_mul, transpose_apply,
    Finset.prod_const]
  by_cases h : T t s = 0
  · simp [h]
  · obtain ⟨p, hp⟩ := hT t s h
    rw [mul_comm (Complex.I ^ s.card), mul_assoc, ← pow_add, hp, key, mul_comm]

end ExteriorAlgebra

namespace AffineSignedPerm

theorem pairEquiv_symm_apply {n k : ℕ} {Y s : Type*} [Fintype Y] [Fintype s]
    (ib : Fin (k + 2) × Fin 2) (a : SlabIndex s n Y) :
    (pairEquiv k (SlabIndex s n Y)).symm (ib, a) = toLex (pairIndex k ib, a) :=
  rfl

variable {n : ℕ} {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] (τ : T) {s : Type*} [DecidableEq s] [Fintype s] {k : ℕ}
  (e : Fin (k + 2) ≃ T)

omit [AddCommGroup Y] in
variable [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The transport of a chamber generator to its half-slab**: the generator `e (z, g)` of the
chamber site and spin `z = slabEquiv (ib, a)` goes to the block generator `e ((ib, a), g)`, times
`ev` on the upper half-slabs (the twist `γ₀`). -/
theorem relabel_pairMap_single_slabEquiv (ev : s → ℝ) (ib : Fin (k + 2) × Fin 2)
    (a : SlabIndex s n Y) (g : Fin 2) :
    relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm
        (pairMap (slabTwist ev) (slabTwist ev) (Pi.single (toLex (slabEquiv τ e (ib, a), g)) 1)) =
      (if ib.2 = 0 then (ev (slabLabel a).2 : ℂ) else 1) •
        Pi.single (toLex (toLex (pairIndex k ib, a), g)) 1 := by
  have hl : ((slabEquiv τ e (ib, a)).1.2.left 0 = 1) ↔ ib.2 ≠ 0 := by
    obtain ⟨i, b⟩ := ib
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · simp [slabEquiv_apply, slabChamber_zero, left_upperChamber]
    · simp [slabEquiv_apply, slabChamber_one, left_lowerChamber]
  have hS (l) : slabTwist (T := T) (Y := Y) (n := n) ev l (slabEquiv τ e (ib, a)) =
      if l = slabEquiv τ e (ib, a) then (if ib.2 = 0 then (ev (slabLabel a).2 : ℂ) else 1)
      else 0 := by
    rw [slabTwist, diagonal_apply]
    by_cases h1 : l = slabEquiv τ e (ib, a)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ib.2 = 0
      · have h3 : ¬ (slabEquiv τ e (ib, a)).1.2.left 0 = 1 := fun h ↦ (hl.1 h) h2
        simp only [h3, h2, ↓reduceIte]
        rfl
      · simp only [hl.2 h2, h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
  have hE : ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm
      (slabEquiv τ e (ib, a)) = toLex (pairIndex k ib, a) := by
    rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rfl
  obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
  · rw [pairMap_single_zero]
    simp only [hS, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp only [map_smul, relabel_single, ofLex_toLex, hE]
  · rw [pairMap_single_one]
    simp only [hS, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> simp only [map_smul, relabel_single, ofLex_toLex, hE]

variable (e' : Fin n → Y) (u : CubicalCell (T × Y) (Fin (n + 1)) 1 → Circle)

/-- **The chamber Berezin integral with insertions at the link planes** ([LP1, proof of
prop:diag-coordinate-insertions], the Grassmann part of eq:diag-mixed-trace): if the time links
carry the phases `φ` up to the antiperiodic seam at `i₀` and each `xᵢ` is transported by the twist
and the relabelling to `gᵢ` times an insertion at the link cut of the slab `i` read with the true
crossing weights (the form of `map_chamberInsKernel_lowerChamber_last`), with `Φᵢ` supported on
the subsets of `Λᵢ` and parity preserving, then

`∫ e^{G(𝒟)} ∏ᵢ xᵢ = (∏ᵢ gᵢ) tr ∏ᵢ (𝔑̂(t_{i-1})⋆ (Φᵢ ⊗_{Λᵢ} diag(∏_{m ∉ Λᵢ} φᵢₘ)) 𝔑̂(tᵢ))`. -/
theorem berezin_exp_gaussianForm_chamberDirac_mul_list_prod_eq_trace
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1)
    (φ : Fin (k + 2) → SlabIndex s n Y ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2))
    (hφ : ∀ i m, linkPhase u (e i) m = (if i = i₀ then -1 else 1) * φ i m)
    (Λ : Fin (k + 2) → Finset (SlabIndex s n Y ×ₗ Fin 2))
    (Φ : Fin (k + 2) →
      Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)
    (hΦ : ∀ i I I', Φ i I I' ≠ 0 → I ⊆ Λ i ∧ I' ⊆ Λ i ∧ Even (I'.card + I.card))
    (g : Fin (k + 2) → ℂ)
    (x : Fin (k + 2) →
      ExteriorAlgebra ℂ ((((T × Y) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (hx : ∀ i,
      map (relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm).toLinearMap
          (map (pairMap (slabTwist ev) (slabTwist ev)) (x i)) =
        g i • ((∑ I, ∑ I', (fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
            ((if i = i₀ then fockParity else 1) * Φ i) *
              fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)))ᵀ I I' •
            (CliffordAlgebra.reverse ((I'.sort.map fun m ↦
              ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m))).prod) *
              (I.sort.map fun m ↦ ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator m))).prod)) *
          IsNilpotent.exp (-∑ m ∈ Λ i, ((linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m) •
            (ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m)) *
              ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator m)))))) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M u)) *
          (List.ofFn x).prod) =
      (∏ i, g i) * trace (List.ofFn fun i ↦
        (weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
          (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i))))ᴴ *
        fockTensor (Λ i) (Φ i) (fockWeight fun m ↦ if m ∈ Λ i then 0 else φ i m) *
          weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
            (lowerBlock τ e' γ w ρ M u (e i))).prod := by
  -- `berezin_exp_pairBlocks_mul_cutInsertions` states the diagonal off the modes inline
  simp only [show ∀ i, (fockWeight fun m ↦ if m ∈ Λ i then 0 else φ i m) =
    diagonal fun I ↦ ∏ m ∈ I, if m ∈ Λ i then 0 else φ i m from fun _ ↦ rfl]
  have key := berezin_exp_pairBlocks_mul_cutInsertions
    (fun i ↦ lowerBlock τ e' γ w ρ M u (e i)) (linkWeight_nonneg hwl hρ hev)
    (siteWeight_nonneg hw0 hρ hev) φ i₀ Λ Φ hΦ
  have hσ (i : Fin (k + 2)) (m : SlabIndex s n Y ×ₗ Fin 2) :
      (if i = i₀ then -1 else 1) * (linkWeight w ρ ev m : ℂ) * φ i m =
        (linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m := by
    rw [hφ]
    ring
  simp only [hσ, finRotate_pairIndex_zero] at key
  rw [berezin_exp_gaussianForm_chamberDirac_mul_eq τ e' γ w ρ M u e he hγ hγγ hγ0 hev,
    map_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hx]
  rw [List.prod_ofFn_smul, mul_smul_comm, map_smul, smul_eq_mul, key]


/-! ### Kernel insertions in the orientation of [LP1]: the reflected modes on the lower half-slab -/

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T]
  [DecidableEq s] in
/-- **The half-slab modes of the link-plane crossings in the orientation of [LP1]**: for the
crossings from the lower half-slab sites `cⱼ` (`x` at the time `j`, `x'` at `j + 1`), the mode
`(j, g, σ)` is the crossing mode `(aⱼσ, 1 - g)` of the cut. -/
noncomputable def revLinkModeEmb {J : Type*} (c : J ↪ SlabLabel n Y) :
    J × Fin 2 × s ↪ SlabIndex s n Y ×ₗ Fin 2 where
  toFun m := toLex (slabLabel.symm (c m.1, m.2.2), Fin.rev m.2.1)
  inj' := by
    rintro ⟨j, g, σ⟩ ⟨j', g', σ'⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.rev_inj] at h
    obtain ⟨⟨hj, rfl⟩, rfl⟩ := h
    rw [hj]

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [Fintype T] in
/-- **The localized kernel matrix at a link plane** ([LP1, proof of
prop:diag-coordinate-insertions]): `(U K U⁻¹) ⊗_Λ diag φ`, the relabelled kernel `K u(φ)` on the
crossings from the lower half-slab sites `c` (`fockMap` along `revLinkModeEmb`, `U = diag(∏ i·ev)`)
on their modes `Λ`, and the diagonal phases `φ` off them. -/
noncomputable def linkInsMatrix (ev : s → ℝ) {J : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)]
    (c : J ↪ SlabLabel n Y) (K : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (φ : SlabIndex s n Y ×ₗ Fin 2 → ℂ) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  fockTensor (Finset.univ.map (revLinkModeEmb c))
    (fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
      fockMap (revLinkModeEmb c) (K * fockWeight fun m ↦ φ (revLinkModeEmb c m)) *
      fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)))
    (fockWeight fun m ↦ if m ∈ Finset.univ.map (revLinkModeEmb c) then 0 else φ m)

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T]
  [DecidableEq s] in
/-- **The entries of the localized kernel matrix are bounded by the kernel** for spins
`|ev| ≤ 1` and phases `‖φ‖ ≤ 1`: `‖(U K U⁻¹ ⊗_Λ diag φ)_{I I'}‖ ≤ ∑_{a, b} ‖K_{a b}‖`. -/
theorem norm_linkInsMatrix_apply_le {ev : s → ℝ} (hev : ∀ σ, |ev σ| ≤ 1) {J : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] (c : J ↪ SlabLabel n Y)
    (K : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    {φ : SlabIndex s n Y ×ₗ Fin 2 → ℂ} (hφ : ∀ m, ‖φ m‖ ≤ 1)
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖linkInsMatrix ev c K φ I I'‖ ≤ ∑ a, ∑ b, ‖K a b‖ := by
  have hF (a b : Finset (SlabIndex s n Y ×ₗ Fin 2)) : ‖fockMap (revLinkModeEmb c)
      (K * fockWeight fun m ↦ φ (revLinkModeEmb c m)) a b‖ ≤ ∑ a, ∑ b, ‖K a b‖ := by
    simp only [fockMap, of_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b' _ ↦ ?_))
    split_ifs
    · simp only [norm_mul, invSign, norm_prod, norm_pow, norm_neg, norm_one, one_pow,
        Finset.prod_const_one, one_mul, fockWeight, mul_diagonal]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ hφ _)
    · simp
    · simp
  have hM (a b : Finset (SlabIndex s n Y ×ₗ Fin 2)) : ‖(fockWeight fun m ↦
      if m ∈ Finset.univ.map (revLinkModeEmb c) then 0 else φ m) a b‖ ≤ 1 := by
    simp only [fockWeight, diagonal_apply]
    split_ifs
    · rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ by split_ifs <;> simp [hφ m]
    · simp
  simp only [linkInsMatrix, fockTensor, of_apply, fockWeight, diagonal_mul, mul_diagonal,
    norm_mul, reorderSign, norm_prod, norm_pow, norm_neg, norm_one, one_pow,
    Finset.prod_const_one, one_mul]
  calc _ ≤ 1 * (∑ a, ∑ b, ‖K a b‖) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul (mul_le_mul ?_ (hF _ _) (norm_nonneg _) zero_le_one) ?_
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)) (hM _ _) (norm_nonneg _)
          (by positivity)
        · exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun m _ ↦ by simpa using hev _
        · exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun m _ ↦ by simpa using hev _
    _ = _ := by ring

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T]
  [DecidableEq s] in
/-- **The entries of the localized kernel matrix are measurable** in the kernel and the
phases. -/
theorem measurable_linkInsMatrix_apply {α : Type*} [MeasurableSpace α] (ev : s → ℝ) {J : Type*}
    [Fintype J] [LinearOrder (J × Fin 2 × s)] (c : J ↪ SlabLabel n Y)
    {K : α → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hK : ∀ a b, Measurable fun x ↦ K x a b) {φ : α → SlabIndex s n Y ×ₗ Fin 2 → ℂ}
    (hφ : ∀ m, Measurable fun x ↦ φ x m) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun x ↦ linkInsMatrix ev c (K x) (φ x) I I' := by
  simp only [linkInsMatrix, fockTensor, of_apply, fockWeight, diagonal_mul, mul_diagonal,
    fockMap, fockWeight, diagonal_apply]
  refine measurable_const.mul (Measurable.mul ?_ ?_)
  · refine (measurable_const.mul (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _
      fun b _ ↦ ?_)).mul measurable_const
    split_ifs
    · exact measurable_const.mul ((hK a b).mul (Finset.measurable_prod _ fun m _ ↦ hφ _))
    · exact measurable_const
    · exact measurable_const
  · split_ifs
    · exact Finset.measurable_prod _ fun m _ ↦ by split_ifs; exacts [measurable_const, hφ m]
    · exact measurable_const

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T]
  [DecidableEq s] in
/-- **Gauge covariance of the localized kernel matrix**: if the kernel intertwines the diagonal
phases `d` of its modes, `K' D_{d ∘ ι} = D_{d ∘ ι} K`, then the phases `d φ` give
`(U K' U⁻¹) ⊗_Λ diag (d φ) = D_d ((U K U⁻¹) ⊗_Λ diag φ)`, `D_d = diag(∏_{m ∈ I} d m)`. -/
theorem linkInsMatrix_mul_eq_fockWeight_mul (ev : s → ℝ) {J : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] (c : J ↪ SlabLabel n Y)
    {K K' : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (d φ : SlabIndex s n Y ×ₗ Fin 2 → ℂ)
    (hK : K' * fockWeight (fun m ↦ d (revLinkModeEmb c m)) =
      fockWeight (fun m ↦ d (revLinkModeEmb c m)) * K) :
    linkInsMatrix ev c K' (d * φ) = fockWeight d * linkInsMatrix ev c K φ := by
  set ι := revLinkModeEmb (s := s) c
  have h1 : K' * fockWeight (fun m ↦ (d * φ) (ι m)) =
      fockWeight (fun m ↦ d (ι m)) * (K * fockWeight fun m ↦ φ (ι m)) := by
    rw [show (fun m ↦ (d * φ) (ι m)) = (fun m ↦ d (ι m)) * fun m ↦ φ (ι m) from rfl,
      ← fockWeight_mul, ← Matrix.mul_assoc, hK, Matrix.mul_assoc]
  have h2 := fockMap_diagonal_mul_mul_diagonal ι (K * fockWeight fun m ↦ φ (ι m)) d 1
  simp only [Pi.one_apply, Finset.prod_const_one, diagonal_one, Matrix.mul_one] at h2
  have h3 : (fockWeight fun m ↦ if m ∈ Finset.univ.map ι then 0 else (d * φ) m) =
      fockWeight d * fockWeight fun m ↦ if m ∈ Finset.univ.map ι then 0 else φ m := by
    rw [fockWeight_mul]
    congr 1
    funext m
    simp only [Pi.mul_apply]
    split_ifs <;> simp
  have h4 (u u' : SlabIndex s n Y ×ₗ Fin 2 → ℂ)
      (X : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ) :
      fockWeight u * (fockWeight d * X) * fockWeight u' =
        fockWeight d * (fockWeight u * X * fockWeight u') := by
    rw [← Matrix.mul_assoc (fockWeight u), fockWeight_mul, mul_comm u, ← fockWeight_mul,
      Matrix.mul_assoc (fockWeight d) (fockWeight u), Matrix.mul_assoc (fockWeight d)]
  unfold linkInsMatrix
  rw [h1, show fockWeight (fun m ↦ d (ι m)) = diagonal fun s ↦ ∏ m ∈ s, d (ι m) from rfl, h2, h3]
  rw [show (diagonal fun S ↦ ∏ m ∈ S, d m) = fockWeight d from rfl, h4]
  exact fockTensor_diagonal_mul _ _ _ d

omit [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] in
/-- **The spectral data of the link-plane crossings** from the lower half-slab sites whose largest
coordinate is the time: `γ_d = γ₀ = diag(ev)`, i.e. `V = 1` and `ε = ev` in
`γ_d = V diag(ε) Vᴴ`, the data of `chamberInsKernel` in `map_chamberInsKernel_lowerChamber_last`. -/
theorem spinMatrix_bondDirection_lowerChamber_last {γ : Fin (n + 1) → Matrix s s ℂ} {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    (t : T) {c : SlabLabel n Y} (hc : c.2.1.right⁻¹ 0 = 0) :
    spinMatrix γ (bondDirection (lowerChamber t c).2 (Fin.last (n + 1))) =
      1 * diagonal (fun σ ↦ ((ε σ : ℤ) : ℂ)) * 1ᴴ := by
  have hε' (σ : s) : ((ε σ : ℤ) : ℂ) = (ev σ : ℂ) := by exact_mod_cast hε σ
  rw [bondDirection_last_of_right_inv (r := (lowerChamber t c).2) hc, left_lowerChamber,
    spinMatrix_single_zero, hγ0,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext σ σ'
  by_cases h : σ = σ' <;> simp [h, hε']

omit [AddCommGroup Y] in
/-- **The reflected crossing modes on the lower half-slab** (`γ_d = γ₀`, `V = 1`, `ε = ev`) go
to `-ev` times the upper generators of the cut `(i, 0)`, in the block `(i, 1)`. -/
theorem relabel_pairMap_loMode_lowerChamber {J : Type*} {ev : s → ℝ} {ε : s → ℤˣ}
    (hε : ∀ σ, ((ε σ : ℤ) : ℂ) = (ev σ : ℂ)) (i : Fin (k + 2)) (c : J ↪ SlabLabel n Y)
    (m : J × Fin 2 × s) :
    relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm
        (pairMap (slabTwist ev) (slabTwist ev)
          (loMode 1 ε (fun j α ↦ fieldPsi (lowerChamber (e i) (c j), α))
            (fun j α ↦ fieldPsiBar (lowerChamber (e i) (c j), α)) m)) =
      (-(ev m.2.2 : ℂ)) • blockEmb (pairIndex k (i, 1)) (upGenerator (revLinkModeEmb c m)) := by
  let : LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hz (j : J) (σ : s) : (lowerChamber (e i) (c j), σ) =
      slabEquiv τ e ((i, 1), slabLabel.symm (c j, σ)) := by
    rw [slabEquiv_apply, Equiv.apply_symm_apply, slabChamber_one]
  have hψ (z : ((T × Y) × SignedPerm (Fin (n + 1))) × s) :
      fieldPsi z = Pi.single (toLex (z, 0)) 1 := by
    unfold fieldPsi
    congr
    exact Subsingleton.elim _ _
  have hψb (z : ((T × Y) × SignedPerm (Fin (n + 1))) × s) :
      fieldPsiBar z = Pi.single (toLex (z, 1)) 1 := by
    unfold fieldPsiBar
    congr
    exact Subsingleton.elim _ _
  obtain ⟨j, g, σ⟩ := m
  rw [loMode_one, hε]
  obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
  · simp only [↓reduceIte, hψb, hz, map_smul]
    rw [relabel_pairMap_single_slabEquiv]
    simp only [one_ne_zero, ↓reduceIte, one_smul, upGenerator, blockEmb_single]
    rfl
  · simp only [one_ne_zero, ↓reduceIte, hψ, hz, map_smul]
    rw [relabel_pairMap_single_slabEquiv]
    simp only [one_ne_zero, ↓reduceIte, one_smul, upGenerator, blockEmb_single]
    rfl

omit [AddCommGroup Y] in
/-- **The crossing modes on the upper half-slab** go to `ev` (the twist `γ₀`) times the lower
generators of the cut `(i, 0)`. -/
theorem relabel_pairMap_upMode_upperChamber {J : Type*} (ev : s → ℝ) (i : Fin (k + 2))
    (c : J ↪ SlabLabel n Y) (m : J × Fin 2 × s) :
    relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm
        (pairMap (slabTwist ev) (slabTwist ev)
          (upMode 1 (fun j α ↦ fieldPsi (upperChamber τ (e i) (c j), α))
            (fun j α ↦ fieldPsiBar (upperChamber τ (e i) (c j), α)) m)) =
      (ev m.2.2 : ℂ) • blockEmb (pairIndex k (i, 0)) (loGenerator (revLinkModeEmb c m)) := by
  let : LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hz (j : J) (σ : s) : (upperChamber τ (e i) (c j), σ) =
      slabEquiv τ e ((i, 0), slabLabel.symm (c j, σ)) := by
    rw [slabEquiv_apply, Equiv.apply_symm_apply, slabChamber_zero]
  have hψ (z : ((T × Y) × SignedPerm (Fin (n + 1))) × s) :
      fieldPsi z = Pi.single (toLex (z, 0)) 1 := by
    unfold fieldPsi
    congr
    exact Subsingleton.elim _ _
  have hψb (z : ((T × Y) × SignedPerm (Fin (n + 1))) × s) :
      fieldPsiBar z = Pi.single (toLex (z, 1)) 1 := by
    unfold fieldPsiBar
    congr
    exact Subsingleton.elim _ _
  obtain ⟨j, g, σ⟩ := m
  rw [upMode_one]
  obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
  · simp only [↓reduceIte, hψ, hz]
    rw [relabel_pairMap_single_slabEquiv]
    simp only [↓reduceIte, Equiv.apply_symm_apply, loGenerator, blockEmb_single]
    rfl
  · simp only [one_ne_zero, ↓reduceIte, hψb, hz]
    rw [relabel_pairMap_single_slabEquiv]
    simp only [↓reduceIte, Equiv.apply_symm_apply, loGenerator, blockEmb_single]
    rfl


omit [DecidableEq T] [DecidableEq Y] [Fintype T] [DecidableEq s] in
/-- **The true-phase condition on the crossing modes, in the orientation of [LP1]**: if the link
phases of the crossings from the lower half-slab sites `cⱼ` of the slab `i` are the gauge phases
`e^{iq t_j(a)}`, the phase of every crossing mode is the link phase of its half-slab mode. -/
theorem modePhase_eq_linkPhase_lowerChamber {J P : Type*} [AddCommGroup P] (i : Fin (k + 2))
    (c : J ↪ SlabLabel n Y) (hc : ∀ j, (c j).2.1.right⁻¹ 0 = 0) (q : ℝ) (t : P →+ (J → ℝ))
    (a : P)
    (hu : ∀ j, ((bondPhase (timeHom τ e') u (lowerChamber (e i) (c j)) (Fin.last (n + 1)) :
      Circle) : ℂ) = Complex.exp (Complex.I * ((q * t a j : ℝ) : ℂ))) (m : J × Fin 2 × s) :
    modePhase q t a m = linkPhase u (e i) (revLinkModeEmb c m) := by
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  obtain ⟨j, g, σ⟩ := m
  have h := hu j
  rw [bondPhase_lowerChamber_last τ e' u (e i) (hc j)] at h
  change _ = linkPhase u (e i) (toLex (slabLabel.symm (c j, σ), Fin.rev g))
  obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
  · rw [hrev0, linkPhase_toLex_one, Equiv.apply_symm_apply, h, modePhase, modeCharge]
    simp
  · rw [hrev1, linkPhase_toLex_zero, Equiv.apply_symm_apply, Circle.coe_inv, h, modePhase,
      modeCharge, ← Complex.exp_neg]
    congr 1
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one]
    push_cast
    ring

/-- **A kernel insertion at a link plane in the orientation of [LP1]** (eq:reg-crossing-modes:
`x = lowerChamber (e i) cⱼ` at the time `j`, the modes `ζ` at `x'` at the time `j + 1`; spectral
data `V = 1`, `ε = ev` of `γ_d = γ₀`): for a parity-preserving kernel and the true-phase condition,
`G[k]` is transported to `g₁⁻¹ • cut_{(i,0)}(ω^{1/2} (U⁻¹ fockMap(k(A', A + d a) u(a))ᵀ U) ω^{1/2})`
times the factor removing the true crossing weights on its modes, `U = diag(∏ i·ev)` unitary. -/
theorem map_chamberInsKernel_lowerChamber_last {J : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] {S P : Type*} [Fintype S] [AddCommGroup P] {ev : s → ℝ}
    {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ) (i : Fin (k + 2)) (c : J ↪ SlabLabel n Y)
    (hc : ∀ j, (c j).2.1.right⁻¹ 0 = 0) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t : P →+ (J → ℝ))
    (d : P →+ (S → ℝ))
    (kr : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (hkr : ∀ A' A I I', kr A' A I I' ≠ 0 → Even (I'.card + I.card)) (A' A : S → ℝ) (a : P)
    (hu : ∀ j, ((bondPhase (timeHom τ e') u (lowerChamber (e i) (c j)) (Fin.last (n + 1)) :
      Circle) : ℂ) = Complex.exp (Complex.I * ((q * t a j : ℝ) : ℂ))) :
    map (relabel ((pairEquiv k (SlabIndex s n Y)).trans (slabEquiv τ e)).symm).toLinearMap
        (map (pairMap (slabTwist ev) (slabTwist ev))
          (chamberInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (c j))
            (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q t d kr A' A a)) =
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ - d a σ))⁻¹ : ℝ) : ℂ) •
        ((∑ I : Finset (SlabIndex s n Y ×ₗ Fin 2), ∑ I' : Finset (SlabIndex s n Y ×ₗ Fin 2),
          (fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
            (fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
              (fockMap (revLinkModeEmb c) (kr A' (A + d a) * fockWeight (modePhase q t a)))ᵀ *
                fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))) *
              fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) :
            Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ) I I' •
            (CliffordAlgebra.reverse ((I'.sort.map fun m ↦
              ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m))).prod) *
              (I.sort.map fun m ↦ ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator m))).prod)) *
          IsNilpotent.exp (-∑ m ∈ Finset.univ.map (revLinkModeEmb c),
            ((linkWeight w ρ ev m : ℂ) * linkPhase u (e i) m) •
              (ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator m)) *
                ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator m))))) := by
  have hN (j : J) : chamberNeighbor (timeHom τ e') (lowerChamber (e i) (c j))
      (Fin.last (n + 1)) = upperChamber τ (e i) (c j) :=
    chamberNeighbor_lowerChamber_last τ e' (e i) (hc j)
  have hε' (σ : s) : ((ε σ : ℤ) : ℂ) = (ev σ : ℂ) := by exact_mod_cast hε σ
  have hlo (m : J × Fin 2 × s) := relabel_pairMap_loMode_lowerChamber τ e hε' i c m
  have hup (m : J × Fin 2 × s) := relabel_pairMap_upMode_upperChamber τ e ev i c m
  set evK : SlabIndex s n Y ×ₗ Fin 2 → ℂ := fun m ↦ (ev (slabLabel (ofLex m).1).2 : ℂ) with hevK
  have hev' (m : J × Fin 2 × s) : (ev m.2.2 : ℂ) = evK (revLinkModeEmb c m) := by
    change _ = (ev (slabLabel (slabLabel.symm (c m.1, m.2.2))).2 : ℂ)
    rw [Equiv.apply_symm_apply]
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  have hω (m : J × Fin 2 × s) : modeWeight (fun _ : J ↦ w (Fin.last (n + 1))) ρ ε m =
      linkWeight w ρ ev (revLinkModeEmb c m) := by
    obtain ⟨j, g, σ⟩ := m
    change _ = linkWeight w ρ ev (toLex (slabLabel.symm (c j, σ), Fin.rev g))
    rw [linkWeight_toLex, Equiv.apply_symm_apply, modeWeight, modeCharge]
    simp only [hc j, ↓reduceIte]
    rw [hε σ]
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · simp only [hrev0, ↓reduceIte, one_ne_zero]
      push_cast
      ring
    · simp only [hrev1, ↓reduceIte, one_ne_zero]
      push_cast
      ring
  have hφ (m : J × Fin 2 × s) := modePhase_eq_linkPhase_lowerChamber τ e e' u i c hc q t a hu m
  set T := fockWeight (fun m ↦ (√(modeWeight (fun _ : J ↦ w (Fin.last (n + 1))) ρ ε m) : ℂ)) *
    kr A' (A + d a) * fockWeight (modePhase q t a) *
      fockWeight (fun m ↦ (√(modeWeight (fun _ : J ↦ w (Fin.last (n + 1))) ρ ε m) : ℂ)) with hT
  have hTe : ∀ I I', T I I' ≠ 0 → Even (I'.card + I.card) := by
    intro I I' h
    refine hkr A' (A + d a) I I' fun h0 ↦ h ?_
    simp only [hT, fockWeight, mul_diagonal, diagonal_mul, h0, mul_zero, zero_mul]
  set f : SlabIndex s n Y ×ₗ Fin 2 → ℂ :=
    fun m ↦ -Complex.I * evK m * (√(linkWeight w ρ ev m) : ℂ) with hf
  set g : SlabIndex s n Y ×ₗ Fin 2 → ℂ :=
    fun m ↦ Complex.I * evK m * (√(linkWeight w ρ ev m) : ℂ) with hg
  have hD : diagonal (fun I ↦ ∏ m ∈ I, -(ev m.2.2 : ℂ)) * cutSwap T *
      diagonal (fun I ↦ ∏ m ∈ I, (ev m.2.2 : ℂ)) =
      diagonal (fun I ↦ ∏ m ∈ I, f (revLinkModeEmb c m)) *
        (kr A' (A + d a) * fockWeight (modePhase q t a))ᵀ *
          diagonal (fun I ↦ ∏ m ∈ I, g (revLinkModeEmb c m)) := by
    rw [cutSwap_eq_fockWeight_mul_transpose_mul_fockWeight hTe]
    ext I I'
    simp only [hT, hf, hg, fockWeight, mul_diagonal, diagonal_mul, transpose_apply,
      Finset.prod_mul_distrib, Finset.prod_neg, Finset.prod_const, ← hev', ← hω, neg_mul]
    ring
  have hM : fockMap (revLinkModeEmb c) (diagonal (fun I ↦ ∏ m ∈ I, -(ev m.2.2 : ℂ)) *
      cutSwap T * diagonal (fun I ↦ ∏ m ∈ I, (ev m.2.2 : ℂ))) =
      fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
        (fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
          (fockMap (revLinkModeEmb c) (kr A' (A + d a) * fockWeight (modePhase q t a)))ᵀ *
            fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))) *
          fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) := by
    rw [hD, fockMap_diagonal_mul_mul_diagonal (revLinkModeEmb c) _ f g, fockMap_transpose]
    ext I I'
    simp only [hf, hg, hevK, fockWeight, mul_diagonal, diagonal_mul, Finset.prod_mul_distrib]
    ring
  rw [chamberInsKernel, crossingInsKernel_eq_sum_reverse_mul]
  simp only [hN, crossingSum, quadratic]
  rw [map_smul, map_smul, map_mul, map_mul, map_cutElement, map_cutElement,
    map_exp_neg_sum_smul_ι_mul_ι, map_exp_neg_sum_smul_ι_mul_ι, map_exp_neg_sum_smul_ι_mul_ι]
  simp only [LinearEquiv.coe_coe, modeEmb_basisFun, ofLex_toLex, Sum.elim_inl, Sum.elim_inr, hlo,
    hup]
  rw [cutElement_swap T
      (fun m ↦ (-(ev m.2.2 : ℂ)) • blockEmb (pairIndex k (i, 1)) (upGenerator (revLinkModeEmb c m)))
      (fun m ↦ (ev m.2.2 : ℂ) •
        blockEmb (pairIndex k (i, 0)) (loGenerator (revLinkModeEmb c m))),
    cutElement_smul (cutSwap T) (fun m ↦ (ev m.2.2 : ℂ)) (fun m ↦ -(ev m.2.2 : ℂ))
      (fun m ↦ blockEmb (pairIndex k (i, 0)) (loGenerator (revLinkModeEmb c m)))
      (fun m ↦ blockEmb (pairIndex k (i, 1)) (upGenerator (revLinkModeEmb c m))),
    cutElement_comp_eq_cutElement_fockMap (revLinkModeEmb c) _
      (fun m ↦ blockEmb (pairIndex k (i, 0)) (loGenerator m))
      (fun m ↦ blockEmb (pairIndex k (i, 1)) (upGenerator m)), Finset.sum_map, hM]
  have hpair (x : J × Fin 2 × s) : (-(ev x.2.2 : ℂ) * (ev x.2.2 : ℂ)) •
      (ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator (R := ℂ) (revLinkModeEmb c x))) *
        ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator (R := ℂ) (revLinkModeEmb c x)))) =
      ι ℂ (blockEmb (pairIndex k (i, 0)) (loGenerator (R := ℂ) (revLinkModeEmb c x))) *
        ι ℂ (blockEmb (pairIndex k (i, 1)) (upGenerator (R := ℂ) (revLinkModeEmb c x))) := by
    rw [neg_mul, ← hε', units_cast_mul_self, neg_smul, one_smul,
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _), neg_neg]
  simp only [map_smul, smul_mul_smul_comm, ← hω, ← hφ, hpair]


/-- **The chamber Berezin integral with kernel insertions at the link planes, in the orientation
of [LP1]** (proof of prop:diag-coordinate-insertions, the Grassmann part of
eq:diag-mixed-trace): at each slab `i` insert `G[kᵢ]` on the crossings from the lower half-slab
sites `cᵢⱼ` (`x` at the time `j`, `ζ` at `x'` at `j + 1`), with parity-preserving kernels and
temporal potentials `tᵢ(aᵢ)` whose gauge phases are the link phases (`bondPhase = e^{iq t(a)}`,
the seam included), and let the time links carry the phases `φ` up to the seam at `i₀`. Then
`∫ e^{G(𝒟)} ∏ᵢ G[kᵢ] = (∏ᵢ g₁ᵢ⁻¹) tr ∏ᵢ (𝔑̂⋆ ((U Kᵢ U⁻¹) ⊗_{Λᵢ} diag φᵢ) 𝔑̂)`,
`Kᵢ = fockMap (kᵢ(A'ᵢ, Aᵢ + d aᵢ) φᵢ)` the relabelled kernel read with the true phases (rows at the
time `j + 1`) and `U = diag(∏ i·ev)` unitary. -/
theorem berezin_exp_gaussianForm_chamberDirac_mul_chamberInsKernel_lowerChamber_eq_trace
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1)
    (φ : Fin (k + 2) → SlabIndex s n Y ×ₗ Fin 2 → ℂ) (i₀ : Fin (k + 2))
    (hφ : ∀ i m, linkPhase u (e i) m = (if i = i₀ then -1 else 1) * φ i m)
    {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {J S P : Fin (k + 2) → Type*} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i × Fin 2 × s)]
    [∀ i, Fintype (S i)] [∀ i, AddCommGroup (P i)]
    (c : ∀ i, J i ↪ SlabLabel n Y) (hc : ∀ i j, (c i j).2.1.right⁻¹ 0 = 0) (q : ℝ)
    (t : ∀ i, P i →+ (J i → ℝ)) (d : ∀ i, P i →+ (S i → ℝ))
    (kr : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × s)) (Finset (J i × Fin 2 × s)) ℂ)
    (hkr : ∀ i A' A I I', kr i A' A I I' ≠ 0 → Even (I'.card + I.card))
    (A' A : ∀ i, S i → ℝ) (a : ∀ i, P i)
    (hu : ∀ i j, ((bondPhase (timeHom τ e') u (lowerChamber (e i) (c i j))
      (Fin.last (n + 1)) : Circle) : ℂ) = Complex.exp (Complex.I * ((q * t i (a i) j : ℝ) : ℂ))) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w ρ M u)) *
          (List.ofFn fun i ↦ chamberInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (c i j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (t i)
              (d i) (kr i) (A' i) (A i) (a i)).prod) =
      (∏ i, (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
          (A' i σ - A i σ - d i (a i) σ))⁻¹ : ℝ) : ℂ)) *
        trace (List.ofFn fun i ↦
          (weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
            (lowerBlock τ e' γ w ρ M u (e ((finRotate (k + 2)).symm i))))ᴴ *
          linkInsMatrix ev (c i) (kr i (A' i) (A i + d i (a i))) (φ i) *
            weightedHalfSlabMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
              (lowerBlock τ e' γ w ρ M u (e i))).prod := by
  unfold linkInsMatrix
  have hK (i : Fin (k + 2)) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2))
      (h : fockMap (revLinkModeEmb (c i)) (kr i (A' i) (A i + d i (a i)) *
        fockWeight fun m ↦ φ i (revLinkModeEmb (c i) m)) I I' ≠ 0) :
      I ⊆ Finset.univ.map (revLinkModeEmb (c i)) ∧ I' ⊆ Finset.univ.map (revLinkModeEmb (c i)) ∧
        Even (I'.card + I.card) := by
    obtain ⟨s', t', rfl, rfl, h'⟩ := exists_of_fockMap_ne_zero h
    simp only [fockWeight, mul_diagonal] at h'
    refine ⟨Finset.map_subset_map.2 (Finset.subset_univ _),
      Finset.map_subset_map.2 (Finset.subset_univ _), ?_⟩
    rw [Finset.card_map, Finset.card_map]
    exact hkr i _ _ s' t' (left_ne_zero_of_mul h')
  refine berezin_exp_gaussianForm_chamberDirac_mul_list_prod_eq_trace τ e e' u γ w ρ M he hγ
    hγγ hγ0 hev hw0 hwl hρ φ i₀ hφ (fun i ↦ Finset.univ.map (revLinkModeEmb (c i))) _
    (fun i I I' h ↦ ?_) _ _ (fun i ↦ ?_)
  · simp only [fockWeight, mul_diagonal, diagonal_mul] at h
    exact hK i I I' (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  · have hσ (x y : ℕ) (hxy : Even (x + y)) :
        (if i = i₀ then -1 else 1 : ℂ) ^ x = (if i = i₀ then -1 else 1 : ℂ) ^ y := by
      by_cases h : i = i₀
      · simp only [h, ↓reduceIte]
        rcases Nat.even_or_odd x with hx | hx
        · rw [hx.neg_one_pow, ((Nat.even_add.1 hxy).1 hx).neg_one_pow]
        · have hy : Odd y := Nat.not_even_iff_odd.1 fun hy ↦
            (Nat.not_even_iff_odd.2 hx) ((Nat.even_add.1 hxy).2 hy)
          rw [hx.neg_one_pow, hy.neg_one_pow]
      · simp only [h, ↓reduceIte, one_pow]
    have hD : fockWeight (modePhase q (t i) (a i)) =
        fockWeight (fun m ↦ φ i (revLinkModeEmb (c i) m)) *
          diagonal (fun I ↦ ∏ _m ∈ I, (if i = i₀ then -1 else 1 : ℂ)) := by
      rw [fockWeight, fockWeight, diagonal_mul_diagonal]
      congr 1
      funext I
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [modePhase_eq_linkPhase_lowerChamber τ e e' u i (c i) (hc i) q (t i) (a i) (hu i) m, hφ,
        mul_comm]
    have hF := fockMap_diagonal_mul_mul_diagonal (revLinkModeEmb (c i))
      (kr i (A' i) (A i + d i (a i)) * fockWeight fun m ↦ φ i (revLinkModeEmb (c i) m))
      (fun _ ↦ 1) (fun _ ↦ if i = i₀ then -1 else 1)
    simp only [Finset.prod_const_one, diagonal_one, Matrix.one_mul] at hF
    rw [map_chamberInsKernel_lowerChamber_last τ e e' u hε i (c i) (hc i) w ρ q (t i) (d i) (kr i)
      (hkr i) (A' i) (A i) (a i) (hu i), hD, ← Matrix.mul_assoc (kr i (A' i) (A i + d i (a i))),
      hF]
    set Xt := fockMap (revLinkModeEmb (c i))
      (kr i (A' i) (A i + d i (a i)) * fockWeight fun m ↦ φ i (revLinkModeEmb (c i) m)) with hXt
    have hmat (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
        (fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
          (fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) *
            (Xt * diagonal (fun I ↦ ∏ _m ∈ I, (if i = i₀ then -1 else 1 : ℂ)))ᵀ *
              fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ))) *
            fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) :
          Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ) I I' =
        (fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
          ((if i = i₀ then fockParity else 1) *
            (fockWeight (fun m ↦ Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)) * Xt *
              fockWeight (fun m ↦ -Complex.I * (ev (slabLabel (ofLex m).1).2 : ℂ)))) *
            fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) :
          Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ)ᵀ
          I I' := by
      rw [ite_fockParity_eq_diagonal]
      simp only [fockWeight, transpose_apply, mul_diagonal, diagonal_mul, Finset.prod_const]
      by_cases h0 : Xt I' I = 0
      · simp [h0]
      · rw [hσ I.card I'.card (hK i I' I h0).2.2]
        ring
    simp only [hmat]

end AffineSignedPerm
