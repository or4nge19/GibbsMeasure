/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CodiffSupport
public import GibbsMeasure.Model.AbelianGauge.BoxPlaneClearing
public import GibbsMeasure.Model.AbelianGauge.BoxRealShiftChain
public import GibbsMeasure.Model.AbelianGauge.BoxShiftChain

/-!
# Moving the link exponent of a curvature character onto the slab of a link plane

The real-exponent half of the proof of [QED3, thm:diag-polynomial-reduction] (QED3.tex
31a47c5:3995–4019) for the curvature characters `φ_β(F) = e^{i⟨β, F⟩}` (`Ψ = 1`, the consumer's
`P`, :4077–4081): the link exponent `d*β` is cleared plane by plane by REAL single-plane shifts
`u₁, …, u_N` (`exists_planeShiftList_codiff`: the lowest planes up to `j₀`, then the highest
planes down to `j₀ + 1`), so that `d*(β + dU)`, `U = ∑ uₗ`, lives on the slab links of the link
plane `c = j₀ + ½`; the iterated contour identity (eq:diag-contour-identity :3804–3870, with
`P^{(u)} = P`) then gives, on every torus injective on the box and for every factor `Φ` entire
and bounded on tubes (`exists_chamberFunctional_char_eq_shift`),
`Z[Φ φ_β] = e^{‖η‖²/2 + ⟨β, η⟩} Z[Φ(F - iη) φ_{β+η} V]`, `η = dU` read on the torus, with
`V = V_{u₁} ⋯ V_{u_N}` a box slab integrand (`isBoxSlab_boxShiftListExp`).

* `AbelianGauge.exists_ne_zero_of_codiff_one_ne_zero_box`: the planes and depth read by `d*β` at a
  link of `ℤ^{n+1}`.
* `AbelianGauge.exists_planeShiftList_codiff`: the clearing of `d*β` onto the slab links.
* `AbelianGauge.isBoxSlab_boxShiftListExp`: the product of the fermion shift factors is a box
  slab integrand.
* `AbelianGauge.exists_chamberFunctional_char_eq_shift`: the identity.
* `AbelianGauge.exists_charShift_witness`: an exponent satisfying the hypothesis whose `d*β` is
  NOT on the slab, so that every admissible `U` is nonzero.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

/-! ### The character in a shifted factor -/

section Factor

variable {Y : Type*} [Fintype Y]

/-- **A character rides through a shift**: `Φ(F - iη) e^{i⟨β, F - iη⟩} e^{i⟨η, F⟩} =
e^{⟨β, η⟩} Φ(F - iη) e^{i⟨β + η, F⟩}`. -/
theorem charFactor_shift (Φ : (Y → ℂ) → ℂ) (β η : Y → ℝ) (F : Y → ℂ) :
    Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, (β y : ℂ) * (F y - (η y : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * ∑ y, (η y : ℂ) * F y) =
      (Real.exp (∑ y, β y * η y) : ℂ) * (Φ (fun y ↦ F y - (η y : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ∑ y, ((β y + η y : ℝ) : ℂ) * F y)) := by
  rw [mul_assoc, ← Complex.exp_add, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  push_cast
  linear_combination (-((β y : ℂ) * (η y : ℂ))) * Complex.I_sq

theorem exp_mul_exp_mul_eq_exp_add_mul (A B : ℝ) (Z : ℂ) :
    (Real.exp A : ℂ) * ((Real.exp B : ℂ) * Z) = (Real.exp (A + B) : ℂ) * Z := by
  rw [Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem list_sum_apply_eq_zero {α M : Type*} [AddMonoid M] {us : List (α → M)} {b : α}
    (h : ∀ u ∈ us, u b = 0) : us.sum b = 0 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.sum_cons, Pi.add_apply, h u (List.mem_cons_self ..),
      ih fun u' hu' ↦ h u' (List.mem_cons_of_mem _ hu'), add_zero]

end Factor

/-! ### Clearing the link exponent of a curvature character -/

section Clearing

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {R : Type*} [CommRing R]

/-- **The plaquettes read by `d*β` at a link of `ℤ^{n+1}`**: if `d*β` does not vanish at the
link `x → x + e ν`, then `β` does not vanish at a plaquette based in the plane of `x` or in the
preceding one along any direction `μ` (in the plane of `x` when the link is along `μ`), and at
depth `d + 1` when `x` is not at depth `d`. -/
theorem exists_ne_zero_of_codiff_one_ne_zero_box
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → R} {x : Fin (n + 1) → ℤ}
    {ν : Fin (n + 1)} (μ : Fin (n + 1))
    (h : codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β
      (linkEquiv (x, ν)) ≠ 0) :
    ∃ σ, β σ ≠ 0 ∧ x μ - 1 ≤ σ.site μ ∧ σ.site μ ≤ x μ ∧ (ν = μ → σ.site μ = x μ) ∧
      ∀ d : ℕ, IsInnerIn B (d + 1) σ.site → IsInnerIn B d x := by
  obtain ⟨σ, hσ, -, hs⟩ := exists_ne_zero_of_codiff_one_apply_ne_zero h
  rcases hs with hs | ⟨j, hj, -, hs⟩
  · refine ⟨σ, hσ, by rw [hs]; omega, by rw [hs], fun _ ↦ by rw [hs], fun d hd ↦ ?_⟩
    rw [← hs]
    exact hd.mono (Nat.le_succ d)
  · have hs' : σ.site = x - Pi.single j 1 := hs
    have h01 : 0 ≤ (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) μ ∧
        (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) μ ≤ 1 := by
      rcases eq_or_ne μ j with rfl | hμ
      · simp
      · simp [Pi.single_eq_of_ne hμ]
    refine ⟨σ, hσ, ?_, ?_, fun hν ↦ ?_, fun d hd ↦ ?_⟩
    · rw [hs', Pi.sub_apply]
      omega
    · rw [hs', Pi.sub_apply]
      omega
    · rw [hs', Pi.sub_apply, Pi.single_eq_of_ne (fun h' : μ = j ↦ hj (h'.symm.trans hν.symm)),
        sub_zero]
    · have := hd.add (d := d) (k := 1) (v := Pi.single j 1) fun μ ↦ abs_single_le j μ
      rwa [hs', sub_add_cancel] at this

/-- **Clearing the link exponent of a curvature character onto the slab of a link plane**
([LP1, thm:diag-polynomial-reduction], the lowest- then highest-plane eliminations on the
exponent, QED3.tex 31a47c5:3995–4005): for a plaquette exponent `β` on the planes
`lo, …, lo + N₁ + N₂ + 1` at depth `E + 2(N₁ + N₂) + 3`, there are single-plane shifts on the
spatial links of the planes `lo + 1, …, lo + N₁ + N₂ + 1` at depth `E + 1`, pairwise disjoint,
with sum `U` such that `d*(β + dU)` lives on the slab links of the planes `j₀ = lo + N₁` and
`j₀ + 1` at depth `E`. -/
theorem exists_planeShiftList_codiff (μ : Fin (n + 1)) (lo : ℤ) (N₁ N₂ E : ℕ)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → R}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + N₁ + N₂ + 1 ∧
      IsInnerIn B (E + 2 * (N₁ + N₂) + 3) σ.site) :
    ∃ us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R),
      (∀ u ∈ us, ∃ m : ℤ, lo + 1 ≤ m ∧ m ≤ lo + N₁ + N₂ + 1 ∧ ∀ b, u b ≠ 0 →
        b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B (E + 1) b.site) ∧
      us.Pairwise (fun u u' ↦ ∀ b, u b = 0 ∨ u' b = 0) ∧
      ∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          us.sum) b ≠ 0 → b ∈ boxSlabLinks B μ (lo + N₁) 1 E := by
  -- the planes and depth of `d*β`
  have h0 : ∀ x ν, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β
      (linkEquiv (x, ν)) ≠ 0 → lo ≤ x μ ∧ x μ ≤ lo + N₁ + N₂ + 2 ∧
        (ν = μ → x μ ≤ lo + N₁ + N₂ + 1) ∧ IsInnerIn B (E + 2 * (N₂ + 1) + 2 * N₁) x := by
    intro x ν hx
    obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_ne_zero_of_codiff_one_ne_zero_box (B := B) μ hx
    obtain ⟨b1, b2, b3⟩ := hβ σ hσ
    exact ⟨by omega, by omega, fun h ↦ by have := h3 h; omega,
      h4 _ (b3.mono (by omega))⟩
  -- the lowest planes `lo, …, lo + N₁ - 1`
  obtain ⟨us₁, hus₁, hpw₁, h1a, h1b, h1c⟩ := exists_planeShiftList_lowest (B := B) μ lo N₁
    (E + 2 * (N₂ + 1)) (codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β)
    (fun x hx ↦ by_contra fun h ↦ by have := (h0 x μ h).1; omega)
    (fun x i _ _ ↦ by rw [codiff_codiff, Pi.zero_apply])
    (fun b hb ↦ by
      obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
      exact (h0 x ν hb).2.2.2)
  -- the highest planes `lo + N₁ + N₂ + 2, …, lo + N₁ + 2`
  obtain ⟨us₂, hus₂, hpw₂, h2a, h2t, h2b, h2c⟩ := exists_planeShiftList_highest (B := B) μ
    (lo + N₁ + N₂ + 2) (N₂ + 1) E
    (codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β +
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 us₁.sum))
    (fun x hx ↦ by
      rw [Pi.add_apply, h1b x μ fun i hi h ↦ by omega, add_zero]
      exact by_contra fun h ↦ by have := (h0 x μ h).2.2.1 rfl; omega)
    (fun x i _ _ ↦ by
      rw [map_add, Pi.add_apply, codiff_codiff, codiff_codiff, Pi.zero_apply, add_zero])
    h1c
  -- the exponent vanishes below `j₀` and above `j₀ + 1`
  have hlow : ∀ x ν, x μ < lo + N₁ →
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β
        (linkEquiv (x, ν)) +
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 us₁.sum)
        (linkEquiv (x, ν)) = 0 := by
    intro x ν hx
    rcases lt_or_ge (x μ) lo with h | h
    · rw [h1b x ν fun i _ h' ↦ by omega, add_zero]
      exact by_contra fun h' ↦ by have := (h0 x ν h').1; omega
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
      exact h1a x ν i (by omega) (by omega)
  have hhigh : ∀ x ν, lo + N₁ + N₂ + 2 < x μ →
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β
        (linkEquiv (x, ν)) +
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 us₁.sum)
        (linkEquiv (x, ν)) = 0 := by
    intro x ν hx
    rw [h1b x ν fun i _ h' ↦ by omega, add_zero]
    exact by_contra fun h' ↦ by have := (h0 x ν h').2.1; omega
  have hout : ∀ x ν, (x μ < lo + N₁ ∨ lo + N₁ + N₂ + 2 < x μ) →
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 us₂.sum)
        (linkEquiv (x, ν)) = 0 :=
    fun x ν hx ↦ h2b x ν fun i _ h' ↦ by omega
  refine ⟨us₁ ++ us₂, fun u hu ↦ ?_, List.pairwise_append.2 ⟨hpw₁, hpw₂,
    fun u hu u' hu' b ↦ ?_⟩, fun b hb ↦ ?_⟩
  · rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨m, hm1, hm2, hm⟩ := hus₁ u hu
      exact ⟨m, hm1, by omega, fun b hb ↦
        ⟨(hm b hb).1, (hm b hb).2.1, (hm b hb).2.2.mono (by omega)⟩⟩
    · obtain ⟨m, hm1, hm2, hm⟩ := hus₂ u hu
      exact ⟨m, by push_cast at hm1; omega, by omega, hm⟩
  · obtain ⟨m, hm1, hm2, hm⟩ := hus₁ u hu
    obtain ⟨m', hm1', hm2', hm'⟩ := hus₂ u' hu'
    by_cases h : u b = 0
    · exact Or.inl h
    · refine Or.inr (by_contra fun h' ↦ ?_)
      have e1 := (hm b h).1
      have e2 := (hm' b h').1
      push_cast at hm1'
      omega
  · obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    have hb' : (codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 β +
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us₁.sum)) (linkEquiv (x, ν)) +
        codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            us₂.sum) (linkEquiv (x, ν)) ≠ 0 := by
      simpa only [List.sum_append, map_add, Pi.add_apply, add_assoc] using hb
    refine ⟨show lo + N₁ ≤ x μ from ?_, show x μ ≤ lo + N₁ + (1 : ℕ) from ?_,
      fun hx ↦ ?_, h2c _ hb'⟩
    · by_contra hx
      refine hb' ?_
      rw [Pi.add_apply, hlow x ν (by omega), hout x ν (Or.inl (by omega)), add_zero]
    · by_contra hx
      refine hb' ?_
      rcases le_or_gt (x μ) (lo + N₁ + N₂ + 2) with h | h
      · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
        exact h2a x ν i (by push_cast at hx; omega) (by omega)
      · rw [Pi.add_apply, hhigh x ν h, hout x ν (Or.inr h), add_zero]
    · change x μ = lo + N₁ + ((1 : ℕ) : ℤ) at hx
      rw [Equiv.symm_apply_apply]
      rintro rfl
      exact hb' (h2t x (by push_cast at hx ⊢; omega))

end Clearing

/-! ### The product of the shift factors is a box slab integrand -/

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The product `V_{u₁} ⋯ V_{u_N}` of the fermion shift factors of shifts on the spatial links
of the planes `lo, …, lo + ℓ` at depth `D + 1` is a box slab integrand** of these planes at depth
`D`: its coefficients read the supports of the shifts and its fields lie over them. -/
theorem isBoxSlab_boxShiftListExp [LinearOrder (BoxSpinor B s)] {μ : Fin (n + 1)} {lo : ℤ}
    {ℓ D : ℕ} (us : List (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ))
    (hus : ∀ u ∈ us, ∀ b, u b ≠ 0 → lo ≤ b.site μ ∧ b.site μ ≤ lo + ℓ ∧
      (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B (D + 1) b.site) :
    IsBoxSlab B s μ lo ℓ D (boxShiftListExp γ w ρ τ₀ r us) := by
  have h1 : (1 : ExteriorAlgebra (BoxLinks n r (∅ : Set (CubicalCell (Fin (n + 1) → ℤ)
      (Fin (n + 1)) 1))) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r ∅)) ∈ boxFields B s ∅ ∅ :=
    one_mem _
  refine (exists_boxShiftListExp_mul_eq γ w ρ τ₀ us (Λ' := boxSlabLinks B μ lo ℓ D)
    (Set.empty_subset _) (fun u hu b hb ↦ ?_) (Q' := boxSlabFields B s μ lo ℓ D)
    (Set.empty_subset _) (fun u hu q hq ↦ ?_) h1).elim fun y hy ↦ ⟨y, hy.1, ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hus u hu b hb
    exact ⟨e1, e2, fun _ ↦ e3, e4.mono (Nat.le_succ D)⟩
  · obtain ⟨e1, e2, e3, e4⟩ := hus u hu _ hq
    have hsite := bondLink_site_apply_of_ne μ (BoxSpinor.incl (ofLex q).1).1 e3
    have hx : (ofLex q).1.1.1.1 μ = (bondLink (AddMonoidHom.id _)
        (BoxSpinor.incl (ofLex q).1).1).site μ := hsite.symm
    have hin' : IsInnerIn B D (ofLex q).1.1.1.1 := by
      have e : (ofLex q).1.1.1.1 = (bondLink (AddMonoidHom.id _)
          (BoxSpinor.incl (ofLex q).1).1).site + ((ofLex q).1.1.1.1 -
            (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1).site) := by abel
      rw [e]
      exact IsInnerIn.add (d := D) (k := 1) e4 fun ν ↦ by
        rw [Pi.sub_apply, abs_sub_comm]
        exact abs_bondLink_site_sub_le (BoxSpinor.incl (ofLex q).1).1 ν
    exact ⟨by omega, by omega, hin'⟩
  · exact (hy.2.trans ((congrArg (_ * ·) (map_one _)).trans (mul_one _))).symm

/-! ### The identity -/

/-- **[QED3, thm:diag-polynomial-reduction] at a curvature character, the real-exponent step**
(QED3.tex 31a47c5:3804–3870 iterated, :3995–4005 on the exponent): for a plaquette exponent `β`
of `ℤ^{n+1}` on the planes `lo, …, lo + N₁ + N₂ + 1` at depth `E + 2(N₁ + N₂) + 4`, there are
a link cochain `U` on the spatial links of the planes `lo + 1, …, lo + N₁ + N₂ + 1` and a box
slab integrand `V` of these planes such that `d*(β + dU)` lives on the slab links of the planes
`j₀ = lo + N₁`, `j₀ + 1` and, on every torus injective on the box (background agreeing with
`τ₀`) and for every factor `Φ` entire and bounded on tubes,
`Z[Φ(F) φ_β(F)] = e^{‖η‖²/2 + ⟨β, η⟩} Z[Φ(F - iη) φ_{β+η}(F) V]`, `η = dU` read on the torus. -/
theorem exists_chamberFunctional_char_eq_shift [LinearOrder (BoxSpinor B s)] (hn : 0 < n)
    (μ : Fin (n + 1)) (lo : ℤ) (N₁ N₂ E : ℕ)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + N₁ + N₂ + 1 ∧
      IsInnerIn B (E + 2 * (N₁ + N₂) + 4) σ.site) :
    ∃ (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
      (V : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)),
      (∀ b, U b ≠ 0 → lo + 1 ≤ b.site μ ∧ b.site μ ≤ lo + N₁ + N₂ + 1 ∧
        (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B (E + 2) b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U) b ≠
          0 → b ∈ boxSlabLinks B μ (lo + N₁) 1 (E + 1)) ∧
      IsBoxSlab B s μ (lo + 1) (N₁ + N₂) (E + 1) V ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
        (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
          τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ, Differentiable ℂ Φ →
        (∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
          ‖Φ F‖ ≤ C) →
        chamberFunctional p γ w ρ M τ r (fun c ↦
            (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) * Complex.exp (Complex.I *
              ∑ σ, ((boxPush B p β σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) • 1) =
          (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ^ 2) / 2 +
            ∑ σ, boxPush B p β σ * coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) :
              ℂ) *
          chamberFunctional p γ w ρ M τ r (fun c ↦
            (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
                ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) *
                  Complex.I) *
              Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ +
                coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ : ℝ) : ℂ) *
                  (fieldStrength _ r 1 c σ : ℂ))) • boxIntegrand p V c) := by
  classical
  obtain ⟨us, hus, hpw, hδ⟩ := exists_planeShiftList_codiff (B := B) μ lo N₁ N₂ (E + 1)
    (β := β) fun σ hσ ↦ (hβ σ hσ).elim fun h1 h ↦ h.elim fun h2 h3 ↦
      ⟨h1, h2, h3.mono (by omega)⟩
  have hU : ∀ b, us.sum b ≠ 0 → ∃ u ∈ us, u b ≠ 0 := fun b hb ↦
    by_contra fun h ↦ hb (list_sum_apply_eq_zero fun u hu ↦ by_contra fun h' ↦ h ⟨u, hu, h'⟩)
  refine ⟨us.sum, boxShiftListExp γ w ρ τ₀ r us, fun b hb ↦ ?_, hδ, ?_, ?_⟩
  · obtain ⟨u, hu, hub⟩ := hU b hb
    obtain ⟨m, hm1, hm2, hm⟩ := hus u hu
    obtain ⟨e1, e2, e3⟩ := hm b hub
    exact ⟨by omega, by omega, e2, e3⟩
  · refine isBoxSlab_boxShiftListExp γ w ρ τ₀ us fun u hu b hb ↦ ?_
    obtain ⟨m, hm1, hm2, hm⟩ := hus u hu
    obtain ⟨e1, e2, e3⟩ := hm b hb
    exact ⟨by omega, by push_cast; omega, e2, e3⟩
  intro X _ _ _ _ p τ hp hτ hr Φ hΦ hΦb
  have hΦ' : Differentiable ℂ fun F : CubicalCell X (Fin (n + 1)) 2 → ℂ ↦ Φ F *
      Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ : ℝ) : ℂ) * F σ) :=
    hΦ.mul (by fun_prop)
  have hΦb' : ∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ,
      (∀ σ, |(F σ).im| ≤ κ) →
        ‖Φ F * Complex.exp (Complex.I * ∑ σ, ((boxPush B p β σ : ℝ) : ℂ) * F σ)‖ ≤ C :=
      fun κ ↦ by
    obtain ⟨C, hC⟩ := hΦb κ
    refine ⟨C * Real.exp (∑ σ, |boxPush B p β σ| * κ), fun F hF ↦ ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hC F hF) (norm_cexp_I_mul_sum_le _ F hF) (norm_nonneg _)
      ((norm_nonneg _).trans (hC F hF))
  have h1 := chamberFunctional_boxIntegrand_realShiftList γ w ρ M τ₀ hn us
    (fun u hu ↦ (hus u hu).elim fun m hm ↦ ⟨μ, m, fun b hb ↦
      ⟨(hm.2.2 b hb).1, (hm.2.2 b hb).2.1, (hm.2.2 b hb).2.2.mono (by omega)⟩⟩) hpw
    (Λ := ∅) (fun b hb ↦ absurd hb (Set.notMem_empty b)) (Q := ∅) (y := 1) (one_mem _)
    (fun u _ b hb ↦ absurd hb (Set.notMem_empty b)) hp hτ hr hΦ' hΦb'
  have hone : ∀ c, boxIntegrand p (mapRingHom (BoxLinks n r ∅).subtype
      (1 : ExteriorAlgebra (BoxLinks n r (∅ : Set (CubicalCell (Fin (n + 1) → ℤ)
        (Fin (n + 1)) 1))) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r ∅))) c = 1 := fun c ↦ by
    simp only [map_one, boxIntegrand]
  have hV : ∀ c, boxIntegrand p (boxShiftListExp γ w ρ τ₀ r us *
      mapRingHom (BoxLinks n r ∅).subtype
        (1 : ExteriorAlgebra (BoxLinks n r (∅ : Set (CubicalCell (Fin (n + 1) → ℤ)
          (Fin (n + 1)) 1))) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r ∅))) c =
        boxIntegrand p (boxShiftListExp γ w ρ τ₀ r us) c := fun c ↦
    (boxIntegrand_mul p _ _ c).trans ((congrArg (_ * ·) (hone c)).trans (mul_one _))
  have hL := congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ congrArg (fun Z ↦
    (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) * Complex.exp (Complex.I *
      ∑ σ, ((boxPush B p β σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) • Z) (hone c))
  have h3 := (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦
    (congrArg₂ (fun z Z ↦ z • Z) (charFactor_shift Φ (boxPush B p β)
      (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum))
        (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ))) (hV c)).trans (mul_smul _ _ _))).trans
    (chamberFunctional_smul p γ w ρ M τ r _ _)
  exact hL.symm.trans (h1.trans ((congrArg (fun Z ↦ (Real.exp ((∑ σ, coboundary
    (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p us.sum) σ ^ 2) / 2) : ℂ) * Z) h3).trans
      (exp_mul_exp_mul_eq_exp_add_mul _ _ _)))

/-! ### The witness -/

/-- **The character shift is not void**: on `ℤ²` (`n = 1`, normal direction `0`), the unit
exponent `β ≠ 0` of the plaquette `(0; 0, 1)` in the box `[-6, 6]²` satisfies the hypothesis of
`exists_chamberFunctional_char_eq_shift` at `lo = 0`, `N₁ = 1`, `N₂ = 0`, `E = 0`, while
`d*β = -1` at the link `0 → e₁` of the plane `0`, outside the slab of the planes `1, 2`: every
`U` with `d*(β + dU)` on that slab, in particular the one of the theorem, is NONZERO (the list
of shifts is nonempty). -/
theorem exists_charShift_witness :
    ∃ (B : Finset (Fin (1 + 1) → ℤ)) (β : CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 2 → ℝ),
      β ≠ 0 ∧ (∀ σ, β σ ≠ 0 → (0 : ℤ) ≤ σ.site 0 ∧ σ.site 0 ≤ 0 + (1 : ℕ) + (0 : ℕ) + 1 ∧
        IsInnerIn B (0 + 2 * (1 + 0) + 4) σ.site) ∧
      ∀ U : CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 1 → ℝ,
        (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
          (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1 U)
            b ≠ 0 → b ∈ boxSlabLinks B 0 ((0 : ℤ) + (1 : ℕ)) 1 (0 + 1)) → U ≠ 0 := by
  classical
  have hd : codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
    change totalCodiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1))
      (extend 2 (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)))
        (0 : Fin (1 + 1) → ℤ) ({1} : Finset (Fin (1 + 1))) = -1
    rw [totalCodiff_apply,
      show (Finset.univ.filter fun j : Fin (1 + 1) ↦ j ∉ ({1} : Finset (Fin (1 + 1)))) = {0}
        from by decide, Finset.sum_singleton,
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      Pi.single_eq_of_ne (by decide), Pi.single_apply, ite_eq_left (by decide)]
    simp
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc (-6) 6,
    Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) 1, fun h ↦ by
      simpa using congrFun h (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)), fun σ hσ ↦ ?_,
    fun U hU hU0 ↦ ?_⟩
  · have hσ' : σ = plaquetteEquiv (0, ⟨(0, 1), by decide⟩) :=
      by_contra fun h ↦ hσ (Pi.single_eq_of_ne h _)
    subst hσ'
    refine ⟨le_rfl, by simp, fun v hv ↦ ?_⟩
    rw [show (plaquetteEquiv (0, ⟨(0, 1), by decide⟩) : CubicalCell (Fin (1 + 1) → ℤ)
      (Fin (1 + 1)) 2).site = 0 from rfl, zero_add]
    exact Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hv i))
  · subst hU0
    simp only [map_zero, add_zero] at hU
    have h1 := (hU (linkEquiv (0, 1)) (by rw [hd]; norm_num)).1
    simp at h1

end AbelianGauge
