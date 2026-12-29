/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionGauge
public import GibbsMeasure.Model.AbelianGauge.AdmissibleReflect
public import GibbsMeasure.Model.AbelianGauge.CoverInsertion

/-!
# The covering insertion is an even local observable

The properties of the insertion `G[k]` listed in `QED3/QED3.tex` (31a47c5):2985–3009 ("The insertion
is local, even and gauge invariant"), on the covering lattice, for a kernel `k` on the original
finite label sets:

* `coverLatticeInsKernel_mem_even`: `G[k]` is even for a parity-preserving kernel.
* `coverLatticeInsKernel_congr`: `G[k]` reads only the links of `S` at the two times and the
  temporal links over the ends of `S` and over the crossing sites.
* `coverCoeff_coverLatticeInsKernel_eq_zero`: its Grassmann coefficients vanish on every monomial
  with a generator away from the crossing sites.
* `coverLatticeInsKernel_sub_coboundary`: the real gauge rule `G[k](Â - dλ) = w_{-λ} G[k](Â)`
  (`w` the charge weights of the generators), when the crossing sites
  lie over the temporal links of the insertion; `coverCoeff_coverLatticeInsKernel_sub_coboundary`
  is the gauge condition of the local observables of a box.
* `measurable_coverCoeff_coverLatticeInsKernel`: Borel coefficients for a Borel kernel.
* `exists_norm_coverCoeff_coverLatticeInsKernel_le` (eq:diag-insertion-growth, :3000–3006): every
  coefficient is at most `C' exp((1/2 - min(ε, 1/2)) ∑_{b ∈ S} F(b)²)` for a kernel with Gaussian
  decay rate `ε`.
* `coverLatticeInsKernel_mem_boxObsEven`: `G[k] ∈ 𝒢^{ev}(B)` for every box `B` containing the
  support data.
* `insBoxSharpCenter`, `insBoxSharpRadius` (:2977–2982): the cube `B^♯(c, S, Λ)`, twice the
  largest half-width of the smallest box (`insBox_minimal`) containing the unit cubes over the
  crossing sites; `insertion_cells_mem_insBoxSharp`, `cube_subset_insBoxSharp`: when `Λ` contains
  the endpoints of `S`, it contains the two copies of `S` and the temporal links over `Λ`.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain

namespace ExteriorAlgebra

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {I : Type*} [Fintype I] [LinearOrder I]

/-- **A diagonal map of the field generators is a block scaling of the mode space** when it
scales every lower mode by `l` and every upper mode by `u`. -/
theorem map_map_modeEmb_of_eq_smul (F : N →ₗ[ℂ] N) {lo up : I → N} {u l : I → ℂ}
    (hlo : ∀ i, F (lo i) = l i • lo i) (hup : ∀ i, F (up i) = u i • up i)
    (z : ExteriorAlgebra ℂ (I ⊕ₗ I → ℂ)) :
    map F (map (modeEmb lo up) z) =
      map (modeEmb lo up) (map (blockScale (Pi.basisFun ℂ (I ⊕ₗ I)) u l) z) := by
  rw [← AlgHom.comp_apply, map_comp_map, ← AlgHom.comp_apply, map_comp_map]
  congr 2
  refine (Pi.basisFun ℂ (I ⊕ₗ I)).ext fun m ↦ ?_
  obtain ⟨m, rfl⟩ := toLex.surjective m
  rcases m with i | i
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, modeEmb_basisFun, blockScale_inl, map_smul,
      modeEmb_basisFun]
    exact hlo i
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, modeEmb_basisFun, blockScale_inr, map_smul,
      modeEmb_basisFun]
    exact hup i

end ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {s J S : Type*} [Fintype s] [Fintype J] [Fintype S]
  [LinearOrder (J × Fin 2 × s)]

/-- **The covering insertion is even** for a parity-preserving kernel (QED3.tex 31a47c5:2985–2988:
an even kernel connects only occupation vectors of the same parity). -/
theorem coverLatticeInsKernel_mem_even
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A I K, k A' A I K ≠ 0 → Even (I.card + K.card))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)) :=
  map_mem_even _ (insKernel_mem_even modeSwap_basisFun_inr _ _ _ hk _ _ _)

/-- **The covering insertion reads only its links** (QED3.tex 31a47c5:2982–2984): the links of
`S` at the times `t₀ + 1` and `t₀`, and the temporal links at `t₀` over the ends of `S` and over
the crossing sites. -/
theorem coverLatticeInsKernel_congr
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    {Â Â' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hS : ∀ σ, Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) =
        Â' (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∧
      Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) =
        Â' (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∧
      Â (linkEquiv (Fin.cons t₀ (L σ).1, 0)) = Â' (linkEquiv (Fin.cons t₀ (L σ).1, 0)) ∧
      Â (linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0)) =
        Â' (linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0)))
    (hJ : ∀ j, Â (linkEquiv (Fin.cons t₀ (yJ j), 0)) = Â' (linkEquiv (Fin.cons t₀ (yJ j), 0))) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â' := by
  classical
  apply map_injective_field (f := Finsupp.lcoeFun) (LinearMap.ker_eq_bot.2
    (fun _ _ h ↦ DFunLike.coe_injective h))
  rw [map_lcoeFun_coverLatticeInsKernel, map_lcoeFun_coverLatticeInsKernel]
  exact latticeInsKernel_congr V ε w ρ q t₀ L yJ k hS hJ

/-- A diagonal map of the generators scaling the lower and upper crossing modes by `l` and `u` acts
on the covering insertion as the block scaling of its mode space. -/
theorem map_coverScale_coverLatticeInsKernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) {c : CoverGen n s → ℂ}
    {u l : J × Fin 2 × s → ℂ}
    (hl : ∀ i, coverScale c (loMode V ε
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) = l i • loMode V ε
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i)
    (hu : ∀ i, coverScale c (upMode V
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1) i) = u i • upMode V
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1) i) :
    map (coverScale c) (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) =
      map (modeEmb
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1))
        (upMode V
          (fun j α ↦ Finsupp.single
            (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
          (fun j α ↦ Finsupp.single
            (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1)))
        (map (blockScale (Pi.basisFun ℂ _) u l)
          (insKernel (Pi.basisFun ℂ _) modeSwap (modeWeight (fun j ↦ w (b j)) ρ ε)
            (modePhase q (siteEval yJ)) (linkGradient L) k
            (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
            (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
            (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))))) :=
  map_map_modeEmb_of_eq_smul _ hl hu _

omit [Fintype J] [LinearOrder (J × Fin 2 × s)] in
/-- A diagonal map of the generators that is `κ₀ j` on the fields `ψ(x_j)` and `κ₁ j` on the
fields `ψ̄(x_j)` scales the lower crossing modes by `κ₁` (charge `+1`) and `κ₀` (charge `-1`). -/
theorem coverScale_loMode {c : CoverGen n s → ℂ}
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) {κ₀ κ₁ : J → ℂ}
    (h₀ : ∀ j α, c (toLex ((x j, α), 0)) = κ₀ j) (h₁ : ∀ j α, c (toLex ((x j, α), 1)) = κ₁ j)
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (i : J × Fin 2 × s) :
    coverScale c (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      (if i.2.1 = 0 then κ₁ i.1 else κ₀ i.1) • loMode V ε
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i := by
  have hs (j : J) (α : s) (t : Fin 2) :
      coverScale c (Finsupp.single (toLex ((x j, α), t)) 1) =
        c (toLex ((x j, α), t)) • Finsupp.single (toLex ((x j, α), t)) (1 : ℂ) := by
    rw [coverScale_single, one_mul, Finsupp.smul_single_one]
  unfold loMode
  split_ifs with hg
  · simp only [map_smul, map_sum, hs, h₁, smul_comm _ (κ₁ i.1), ← Finset.smul_sum]
  · simp only [map_smul, map_sum, hs, h₀, smul_comm _ (κ₀ i.1), ← Finset.smul_sum]

omit [Fintype J] [LinearOrder (J × Fin 2 × s)] in
/-- A diagonal map of the generators that is `κ₀ j` on `ψ(x_j)` and `κ₁ j` on `ψ̄(x_j)` scales the
upper crossing modes by `κ₀` (charge `+1`) and `κ₁` (charge `-1`). -/
theorem coverScale_upMode {c : CoverGen n s → ℂ}
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) {κ₀ κ₁ : J → ℂ}
    (h₀ : ∀ j α, c (toLex ((x j, α), 0)) = κ₀ j) (h₁ : ∀ j α, c (toLex ((x j, α), 1)) = κ₁ j)
    (V : Matrix s s ℂ) (i : J × Fin 2 × s) :
    coverScale c (upMode V (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) =
      (if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) • upMode V
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i := by
  have hs (j : J) (α : s) (t : Fin 2) :
      coverScale c (Finsupp.single (toLex ((x j, α), t)) 1) =
        c (toLex ((x j, α), t)) • Finsupp.single (toLex ((x j, α), t)) (1 : ℂ) := by
    rw [coverScale_single, one_mul, Finsupp.smul_single_one]
  unfold upMode
  split_ifs with hg
  · simp only [map_smul, map_sum, hs, h₀, smul_comm _ (κ₀ i.1), ← Finset.smul_sum]
  · simp only [map_smul, map_sum, hs, h₁, smul_comm _ (κ₁ i.1), ← Finset.smul_sum]

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The Grassmann coefficients of the covering insertion vanish away from its crossing sites**
(QED3.tex 31a47c5:2982–2984): if every lower and upper crossing site satisfies `P`, the coefficient
of a monomial containing a generator outside `P` is zero. -/
theorem coverCoeff_coverLatticeInsKernel_eq_zero
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    {P : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → Prop}
    (hP : ∀ j α, P (x j, α) ∧ P (chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α))
    {Ψ : Finset (CoverGen n s)} (hΨ : ∃ g ∈ Ψ, ¬ P (ofLex g).1) :
    coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) = 0 := by
  classical
  set c : CoverGen n s → ℂ := fun g ↦ if P (ofLex g).1 then 1 else 0 with hc
  have hlo := coverScale_loMode (c := c) x (κ₀ := fun _ ↦ 1) (κ₁ := fun _ ↦ 1)
    (fun j α ↦ by simp [hc, (hP j α).1]) (fun j α ↦ by simp [hc, (hP j α).1]) V ε
  have hup := coverScale_upMode (c := c) (fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))
    (κ₀ := fun _ ↦ 1) (κ₁ := fun _ ↦ 1)
    (fun j α ↦ by simp [hc, (hP j α).2]) (fun j α ↦ by simp [hc, (hP j α).2]) V
  simp only [ite_self] at hlo hup
  have h := map_coverScale_coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â (c := c) hlo hup
  rw [blockScale_one, map_id, AlgHom.id_apply] at h
  have h' : coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) =
      coverCoeff Ψ (map (coverScale c) (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â)) := by
    rw [h]
    rfl
  rw [h', hc, coverCoeff_map_coverScale_ite (fun g ↦ P (ofLex g).1)]
  obtain ⟨g, hg, hgP⟩ := hΨ
  rw [ite_eq_right fun hall ↦ hgP (hall g hg)]

end Coeff

/-- The character `e^{iqt}` of `AddCircle r`, `r q = 2π`. -/
theorem coe_toCircle_eq_exp {r q : ℝ} (hrq : r * q = 2 * Real.pi) (t : ℝ) :
    ((AddCircle.toCircle (t : AddCircle r) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((q * t : ℝ) : ℂ)) := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hrq
    exact Real.pi_pos.ne' (by linarith)
  have hq : 2 * Real.pi / r = q := by
    rw [div_eq_iff hr, ← hrq, mul_comm]
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, hq, mul_comm]

omit [Fintype s] in
/-- The charge weight of a generator at a chamber site over the photon site `z`. -/
theorem chargeWeight_toLex {r q : ℝ} (hrq : r * q = 2 * Real.pi)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    (z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (α : s) (t : Fin 2) :
    chargeWeight r l (toLex ((z, α), t) : CoverGen n s) =
      Complex.exp (Complex.I * ((q * (![1, -1] t * l (vertexEquiv z.1)) : ℝ) : ℂ)) := by
  rw [chargeWeight, ofLex_toLex, coe_toCircle_eq_exp hrq]

/-- **The real gauge rule of the covering insertion** (QED3.tex 31a47c5:2988–2995): when the lower
crossing sites lie over `(t₀, y_j)` and the upper ones over `(t₀ + 1, y_j)`, a real gauge
transformation `Â ↦ Â - dλ` multiplies every generator by its charge weight `e^{-iq𝔮λ}`:
`G[k](Â - dλ) = w_{-λ} G[k](Â)`, for every gauge covariant kernel and `r q = 2π`. -/
theorem coverLatticeInsKernel_sub_coboundary {r q : ℝ} (hrq : r * q = 2 * Real.pi)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) =
        fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (hx : ∀ j, (x j).1 = Fin.cons t₀ (yJ j))
    (hnb : ∀ j, (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).1 = Fin.cons (t₀ + 1) (yJ j))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k
        (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) =
      map (coverScale (chargeWeight r fun v ↦ -l v))
        (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) := by
  set g : (Fin n → ℤ) → ℝ := fun y ↦ -l (vertexEquiv (Fin.cons t₀ y)) with hg
  set g' : (Fin n → ℤ) → ℝ := fun y ↦ -l (vertexEquiv (Fin.cons (t₀ + 1) y)) with hg'
  have hA₁ : (fun σ ↦ (Â - coboundary (fun i ↦ Pi.single i 1) 0 l)
      (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) =
      (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) + linkGradient L g' := by
    funext σ
    simp only [Pi.sub_apply, Pi.add_apply, coboundary_zero_apply, Fin.cons_add_single_succ,
      linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hg']
    ring
  have hA₀ : (fun σ ↦ (Â - coboundary (fun i ↦ Pi.single i 1) 0 l)
      (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) =
      (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) + linkGradient L g := by
    funext σ
    simp only [Pi.sub_apply, Pi.add_apply, coboundary_zero_apply, Fin.cons_add_single_succ,
      linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hg]
    ring
  have ha : (fun y ↦ (Â - coboundary (fun i ↦ Pi.single i 1) 0 l)
      (linkEquiv (Fin.cons t₀ y, 0))) =
      (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) + g' - g := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, coboundary_zero_apply, Fin.cons_add_single_zero, hg,
      hg']
    ring
  have hlo := coverScale_loMode (c := chargeWeight r fun v ↦ -l v) x
    (κ₀ := fun j ↦ Complex.exp (Complex.I *
      ((q * (![1, -1] (0 : Fin 2) * -l (vertexEquiv (Fin.cons t₀ (yJ j)))) : ℝ) : ℂ)))
    (κ₁ := fun j ↦ Complex.exp (Complex.I *
      ((q * (![1, -1] (1 : Fin 2) * -l (vertexEquiv (Fin.cons t₀ (yJ j)))) : ℝ) : ℂ)))
    (fun j α ↦ by simp only [chargeWeight_toLex hrq, hx]) (fun j α ↦ by
      simp only [chargeWeight_toLex hrq, hx]) V ε
  have hup := coverScale_upMode (c := chargeWeight r fun v ↦ -l v)
    (fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))
    (κ₀ := fun j ↦ Complex.exp (Complex.I *
      ((q * (![1, -1] (0 : Fin 2) * -l (vertexEquiv (Fin.cons (t₀ + 1) (yJ j)))) : ℝ) : ℂ)))
    (κ₁ := fun j ↦ Complex.exp (Complex.I *
      ((q * (![1, -1] (1 : Fin 2) * -l (vertexEquiv (Fin.cons (t₀ + 1) (yJ j)))) : ℝ) : ℂ)))
    (fun j α ↦ by simp only [chargeWeight_toLex hrq, hnb]) (fun j α ↦ by
      simp only [chargeWeight_toLex hrq, hnb]) V
  have hφl (i : J × Fin 2 × s) :
      (if i.2.1 = 0 then Complex.exp (Complex.I *
        ((q * (![1, -1] (1 : Fin 2) * -l (vertexEquiv (Fin.cons t₀ (yJ i.1)))) : ℝ) : ℂ))
      else Complex.exp (Complex.I *
        ((q * (![1, -1] (0 : Fin 2) * -l (vertexEquiv (Fin.cons t₀ (yJ i.1)))) : ℝ) : ℂ))) =
        modePhase q (siteEval yJ) (-g) i := by
    simp only [modePhase, modeCharge, siteEval, LinearMap.toAddMonoidHom_coe,
      LinearMap.funLeft_apply, Pi.neg_apply, hg]
    split_ifs <;> simp
  have hφu (i : J × Fin 2 × s) :
      (if i.2.1 = 0 then Complex.exp (Complex.I *
        ((q * (![1, -1] (0 : Fin 2) * -l (vertexEquiv (Fin.cons (t₀ + 1) (yJ i.1)))) : ℝ) : ℂ))
      else Complex.exp (Complex.I *
        ((q * (![1, -1] (1 : Fin 2) * -l (vertexEquiv (Fin.cons (t₀ + 1) (yJ i.1)))) : ℝ) : ℂ))) =
        modePhase q (siteEval yJ) g' i := by
    simp only [modePhase, modeCharge, siteEval, LinearMap.toAddMonoidHom_coe,
      LinearMap.funLeft_apply, hg']
    split_ifs <;> simp
  simp only [hφl] at hlo
  simp only [hφu] at hup
  rw [map_coverScale_coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â hlo hup]
  unfold coverLatticeInsKernel crossingInsKernel
  rw [hA₁, hA₀, ha, insKernel_add_add_sub_eq_map_blockScale modeSwap_basisFun_inr _
    (star_modePhase_mul_modePhase q _) (fun a a' ↦ funext (modePhase_add q _ a a')) _ hk g g']

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The gauge condition of the local observables** for the covering insertion (QED3.tex
31a47c5:2988–2995, `a_Ψ(Â - dλ) e^{iq⟨λ, 𝔮(Ψ)⟩} = a_Ψ(Â)` for every real gauge `λ`), when the
crossing sites lie over the temporal links of the insertion. -/
theorem coverCoeff_coverLatticeInsKernel_sub_coboundary {r q : ℝ} (hrq : r * q = 2 * Real.pi)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) =
        fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (hx : ∀ j, (x j).1 = Fin.cons t₀ (yJ j))
    (hnb : ∀ j, (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).1 = Fin.cons (t₀ + 1) (yJ j))
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (Ψ : Finset (CoverGen n s)) :
    coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k
        (Â - coboundary (fun i ↦ Pi.single i 1) 0 l)) *
      (AddCircle.toCircle (chargePairing l Ψ : AddCircle r) : ℂ) =
      coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) := by
  rw [coverLatticeInsKernel_sub_coboundary hrq x b V ε w ρ t₀ L yJ hk hx hnb Â l,
    coverCoeff_map_coverScale, ← prod_chargeWeight, mul_right_comm, ← Finset.prod_mul_distrib]
  have h1 (g : CoverGen n s) : chargeWeight r (fun v ↦ -l v) g * chargeWeight r l g = 1 := by
    rw [chargeWeight, chargeWeight, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      ← AddCircle.coe_add]
    have h0 : (![1, -1] (ofLex g).2 * -l (vertexEquiv (ofLex g).1.1.1) +
        ![1, -1] (ofLex g).2 * l (vertexEquiv (ofLex g).1.1.1) : ℝ) = 0 := by ring
    rw [h0, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one]
  simp only [h1, Finset.prod_const_one, one_mul]

omit [Fintype s] in
/-- Every element of the Grassmann algebra of the cover has uniformly bounded coefficients. -/
theorem exists_norm_coverCoeff_le (y : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ∃ M, 0 ≤ M ∧ ∀ Ψ, ‖coverCoeff Ψ y‖ ≤ M := by
  set f := (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra.repr y
  have hc (Ψ : Finset (CoverGen n s)) : coverCoeff Ψ y = f Ψ := rfl
  refine ⟨∑ Ψ ∈ f.support, ‖f Ψ‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun Ψ ↦ ?_⟩
  rw [hc]
  by_cases hΨ : Ψ ∈ f.support
  · exact Finset.single_le_sum (f := fun Ψ ↦ ‖f Ψ‖) (fun _ _ ↦ norm_nonneg _) hΨ
  · rw [Finsupp.notMem_support_iff.1 hΨ, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

omit [Fintype s] in
/-- **The coefficients of a product of two inserted matrices** are bilinear in the two matrices:
`a_Ψ(Ins[T] Ins[D]) = ∑ D_{s't'} T_{st} a_Ψ(e_{st} e_{s't'})`, `e_{st} = Θ(ζ_t) ζ_s`. -/
theorem coverCoeff_map_ins_mul_ins {I : Type*} [Fintype I] [LinearOrder I]
    (lo up : I → (CoverGen n s →₀ ℂ)) (T D : Matrix (Finset I) (Finset I) ℂ)
    (Ψ : Finset (CoverGen n s)) :
    coverCoeff Ψ (map (modeEmb lo up) (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap T *
      ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap D)) =
      ∑ s', ∑ t', ∑ s, ∑ t, D s' t' * (T s t * coverCoeff Ψ (map (modeEmb lo up)
        (reflection modeSwap (upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) t) *
          upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) s *
          (reflection modeSwap (upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) t') *
            upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) s')))) := by
  simp only [ins, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]

omit [Fintype s] in
/-- **The coefficients of a product of two inserted matrices are bilinearly bounded**: uniformly in
the monomial, `‖a_Ψ(Ins[T] Ins[D])‖ ≤ K (∑ ‖T‖) (∑ ‖D‖)` after any substitution of the modes. -/
theorem exists_norm_coverCoeff_map_ins_mul_ins_le {I : Type*} [Fintype I] [LinearOrder I]
    (lo up : I → (CoverGen n s →₀ ℂ)) :
    ∃ K, 0 ≤ K ∧ ∀ (T D : Matrix (Finset I) (Finset I) ℂ) (Ψ : Finset (CoverGen n s)),
      ‖coverCoeff Ψ (map (modeEmb lo up) (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap T *
        ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap D))‖ ≤
        K * ((∑ s, ∑ t, ‖T s t‖) * ∑ s, ∑ t, ‖D s t‖) := by
  set e : Finset I → Finset I → ExteriorAlgebra ℂ (I ⊕ₗ I → ℂ) := fun s t ↦
    reflection modeSwap (upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) t) *
      upperMonomial (Pi.basisFun ℂ (I ⊕ₗ I)) s with he
  choose M hM0 hM using fun p : (Finset I × Finset I) × (Finset I × Finset I) ↦
    exists_norm_coverCoeff_le (map (modeEmb lo up) (e p.1.1 p.1.2 * e p.2.1 p.2.2))
  refine ⟨∑ p, M p, Finset.sum_nonneg fun p _ ↦ hM0 p, fun T D Ψ ↦ ?_⟩
  have hK (p : (Finset I × Finset I) × (Finset I × Finset I)) : M p ≤ ∑ p, M p :=
    Finset.single_le_sum (fun p _ ↦ hM0 p) (Finset.mem_univ p)
  rw [coverCoeff_map_ins_mul_ins]
  calc _ ≤ ∑ s', ∑ t', ∑ s, ∑ t, ‖D s' t'‖ * (‖T s t‖ * ∑ p, M p) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((hM ((s, t), (s', t')) Ψ).trans (hK _)) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring

omit [Fintype s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- The Gaussian divisor of `G[k]`: `(∏_b g₁(F_b))⁻¹ = (2π)^{|S|/2} e^{∑_b F_b²/2}`. -/
theorem inv_prod_gaussianPDFReal_zero_one (F : S → ℝ) :
    (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (F σ))⁻¹ =
      √(2 * Real.pi) ^ Fintype.card S * Real.exp ((∑ σ, F σ ^ 2) / 2) := by
  have h (x : ℝ) : (ProbabilityTheory.gaussianPDFReal 0 1 x)⁻¹ =
      √(2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
    rw [ProbabilityTheory.gaussianPDFReal, mul_inv, inv_inv, ← Real.exp_neg]
    congr 2
    · simp
    · simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
  rw [← Finset.prod_inv_distrib]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Finset.sum_div]

omit [Fintype s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- An entry of `diag(∏ w) K diag(∏ p) diag(∏ w)` with unimodular `p` is bounded by
`(∏ᵢ max 1 ‖wᵢ‖)² ‖K_{st}‖`. -/
theorem norm_fockWeight_mul_mul_mul_apply_le {I : Type*} [DecidableEq I] [Fintype I]
    (w p : I → ℂ) (hp : ∀ i, ‖p i‖ = 1) (K : Matrix (Finset I) (Finset I) ℂ)
    (u v : Finset I) :
    ‖(fockWeight w * K * fockWeight p * fockWeight w) u v‖ ≤
      (∏ i, max 1 ‖w i‖) ^ 2 * ‖K u v‖ := by
  have hw (z : Finset I) : ∏ i ∈ z, ‖w i‖ ≤ ∏ i, max 1 ‖w i‖ :=
    (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ le_max_right _ _).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ z)
        (fun i _ ↦ (zero_le_one.trans (le_max_left _ _))) fun i _ _ ↦ le_max_left _ _)
  have hp' : ∏ i ∈ v, ‖p i‖ = 1 := by simp [hp]
  simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, norm_prod, hp',
    mul_one]
  have h0 : 0 ≤ ∏ i, max 1 ‖w i‖ :=
    Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  calc (∏ i ∈ u, ‖w i‖) * ‖K u v‖ * ∏ i ∈ v, ‖w i‖ ≤
        (∏ i, max 1 ‖w i‖) * ‖K u v‖ * ∏ i, max 1 ‖w i‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hw u) (norm_nonneg _)) (hw v)
          (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) (mul_nonneg h0 (norm_nonneg _))
    _ = _ := by ring

omit [Fintype s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- The entries of a Fock weight are bounded by `∏ᵢ max 1 ‖dᵢ‖`. -/
theorem norm_fockWeight_apply_le {I : Type*} [DecidableEq I] [Fintype I] (d : I → ℂ)
    (u v : Finset I) : ‖fockWeight d u v‖ ≤ ∏ i, max 1 ‖d i‖ := by
  have h0 : 0 ≤ ∏ i, max 1 ‖d i‖ :=
    Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  by_cases huv : u = v
  · rw [huv, fockWeight, Matrix.diagonal_apply_eq, norm_prod]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ le_max_right _ _).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ v)
        (fun i _ ↦ (zero_le_one.trans (le_max_left _ _))) fun i _ _ ↦ le_max_left _ _)
  · rw [fockWeight, Matrix.diagonal_apply_ne _ huv, norm_zero]
    exact h0

/-- **eq:diag-insertion-growth for the covering insertion** (QED3.tex 31a47c5:3000–3006): if the
kernel has the Gaussian decay of eq:diag-kernel-conditions (:2972–2975),
`‖k(A', A)_{IK}‖ ≤ C e^{-ε|A' - A|²}`, then every Grassmann coefficient of `G[k]` is bounded by
`C' exp((1/2 - ε') ∑_{b ∈ S} F(b)²)`, `ε' = min(ε, 1/2)`, where
`F(b) = A_{t₀+1}(b) - A_{t₀}(b) - (d a)(b)` is the electric field strength over the link `b`
(the kernel estimate and `g₁(x)⁻¹ = √(2π) e^{x²/2}`). `C'` depends only on the crossing weights
and the kernel constants; the sign `ε > 0` of the source is not needed for this bound (it gives
`ε' > 0` in `coverLatticeInsKernel_mem_boxObsEven`). -/
theorem exists_norm_coverCoeff_coverLatticeInsKernel_le
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    {C εk : ℝ}
    (hdecay : ∀ A' A I K, ‖k A' A I K‖ ≤ C * Real.exp (-(εk * ∑ σ, (A' σ - A σ) ^ 2))) :
    ∃ C', 0 ≤ C' ∧ ∀ (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
      (Ψ : Finset (CoverGen n s)),
      ‖coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â)‖ ≤
        C' * Real.exp ((1 / 2 - min εk (1 / 2)) * ∑ σ,
          (Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) -
            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) -
            linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) σ) ^ 2) := by
  set lo : J × Fin 2 × s → (CoverGen n s →₀ ℂ) :=
    loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) with hlo
  set up : J × Fin 2 × s → (CoverGen n s →₀ ℂ) := upMode V
    (fun j α ↦ Finsupp.single
      (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) (1 : ℂ))
    (fun j α ↦ Finsupp.single
      (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1) with hup
  obtain ⟨K, hK0, hK⟩ := exists_norm_coverCoeff_map_ins_mul_ins_le lo up
  set ω := modeWeight (fun j ↦ w (b j)) ρ ε with hω
  set Wc : ℝ := ∏ i, max 1 ‖((√(ω i) : ℝ) : ℂ)‖ with hWc
  set Dc : ℝ := ∏ i, max 1 |ω i| with hDc
  set N : ℝ := (Fintype.card (Finset (J × Fin 2 × s)) : ℝ) with hN
  have hWc0 : 0 ≤ Wc := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  have hDc0 : 0 ≤ Dc := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_left _ _)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨√(2 * Real.pi) ^ Fintype.card S * K * (N ^ 2 * Wc ^ 2 * max C 0) * (N ^ 2 * Dc),
    by positivity, fun Â Ψ ↦ ?_⟩
  set A₁ : S → ℝ := fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) with hA₁
  set A₀ : S → ℝ := fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) with hA₀
  set a : (Fin n → ℤ) → ℝ := fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)) with ha
  set Q : ℝ := ∑ σ, (A₁ σ - A₀ σ - linkGradient L a σ) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun σ _ ↦ sq_nonneg _
  have hG : coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â = map (modeEmb lo up)
      (insKernel (Pi.basisFun ℂ _) modeSwap ω (modePhase q (siteEval yJ)) (linkGradient L) k
        A₁ A₀ a) := rfl
  have hφ (i : J × Fin 2 × s) : ‖modePhase q (siteEval yJ) a i‖ = 1 := by
    rw [modePhase, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hT (u v : Finset (J × Fin 2 × s)) :
      ‖(fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) * k A₁ (A₀ + linkGradient L a) *
        fockWeight (modePhase q (siteEval yJ) a) *
          fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) :
            Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v‖ ≤
        Wc ^ 2 * (max C 0 * Real.exp (-(εk * Q))) := by
    refine (norm_fockWeight_mul_mul_mul_apply_le _ _ hφ _ u v).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hWc0 2))
    have hsum : ∑ σ, (A₁ σ - (A₀ + linkGradient L a) σ) ^ 2 = Q :=
      Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.add_apply]; ring
    refine (hdecay A₁ (A₀ + linkGradient L a) u v).trans ?_
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le
  have hD (u v : Finset (J × Fin 2 × s)) :
      ‖(fockWeight (-fun i ↦ (ω i : ℂ) * modePhase q (siteEval yJ) a i) :
        Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v‖ ≤ Dc := by
    refine (norm_fockWeight_apply_le _ u v).trans_eq ?_
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.neg_apply, norm_neg, norm_mul, hφ, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsumT : ∑ u, ∑ v, ‖(fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) *
      k A₁ (A₀ + linkGradient L a) * fockWeight (modePhase q (siteEval yJ) a) *
        fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) :
          Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v‖ ≤
      N ^ 2 * (Wc ^ 2 * (max C 0 * Real.exp (-(εk * Q)))) := by
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hT u v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    ring
  have hsumD : ∑ u, ∑ v, ‖(fockWeight (-fun i ↦ (ω i : ℂ) * modePhase q (siteEval yJ) a i) :
      Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v‖ ≤
      N ^ 2 * Dc := by
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hD u v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    ring
  rw [hG, insKernel_eq_smul_ins_mul_ins modeSwap_basisFun_inr, map_smul, map_smul, smul_eq_mul,
    norm_mul, RCLike.norm_ofReal, inv_prod_gaussianPDFReal_zero_one,
    abs_of_nonneg (by positivity), ← hQ]
  have hexp : Real.exp (Q / 2) * Real.exp (-(εk * Q)) ≤
      Real.exp ((1 / 2 - min εk (1 / 2)) * Q) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm : min εk (1 / 2) ≤ εk := min_le_left _ _
    nlinarith
  calc _ ≤ √(2 * Real.pi) ^ Fintype.card S * Real.exp (Q / 2) *
        (K * ((N ^ 2 * (Wc ^ 2 * (max C 0 * Real.exp (-(εk * Q))))) * (N ^ 2 * Dc))) := by
        refine mul_le_mul_of_nonneg_left ((hK _ _ Ψ).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul hsumT hsumD
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (by positivity)) hK0
    _ = √(2 * Real.pi) ^ Fintype.card S * K * (N ^ 2 * Wc ^ 2 * max C 0) * (N ^ 2 * Dc) *
        (Real.exp (Q / 2) * Real.exp (-(εk * Q))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **The Grassmann coefficients of the covering insertion are Borel** in the potential, for a
kernel with Borel entries (the measurability of the local observables, QED3.tex 31a47c5:2985). -/
theorem measurable_coverCoeff_coverLatticeInsKernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hkm : ∀ I K, Measurable fun p : (S → ℝ) × (S → ℝ) ↦ k p.1 p.2 I K)
    (Ψ : Finset (CoverGen n s)) :
    Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      coverCoeff Ψ (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) := by
  set lo : J × Fin 2 × s → (CoverGen n s →₀ ℂ) :=
    loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) with hlo
  set up : J × Fin 2 × s → (CoverGen n s →₀ ℂ) := upMode V
    (fun j α ↦ Finsupp.single
      (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) (1 : ℂ))
    (fun j α ↦ Finsupp.single
      (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1) with hup
  set ω := modeWeight (fun j ↦ w (b j)) ρ ε with hω
  have hA₁ : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) :=
    measurable_pi_iff.2 fun σ ↦ measurable_pi_apply _
  have hA₀ : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) :=
    measurable_pi_iff.2 fun σ ↦ measurable_pi_apply _
  have hd : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) :=
    measurable_pi_iff.2 fun σ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hφ (i : J × Fin 2 × s) : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ)
      (Fin (n + 1)) 1 → ℝ ↦
        modePhase q (siteEval yJ) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) i := by
    simp only [modePhase, siteEval, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply]
    exact Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.mul (measurable_pi_apply _))))
  have hT (u v : Finset (J × Fin 2 × s)) : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ)
      (Fin (n + 1)) 1 → ℝ ↦ (fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) *
        k (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
          ((fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
            linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)))) *
        fockWeight (modePhase q (siteEval yJ) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)))) *
        fockWeight (fun i ↦ ((√(ω i) : ℝ) : ℂ)) :
          Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v := by
    simp only [fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine ((measurable_const.mul ((hkm u v).comp (hA₁.prodMk (hA₀.add hd)))).mul
      (Finset.measurable_prod _ fun i _ ↦ hφ i)).mul measurable_const
  have hD (u v : Finset (J × Fin 2 × s)) : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ)
      (Fin (n + 1)) 1 → ℝ ↦ (fockWeight (-fun i ↦ (ω i : ℂ) * modePhase q (siteEval yJ)
        (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) i) :
          Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ) u v := by
    by_cases huv : u = v
    · subst huv
      simp only [fockWeight, Matrix.diagonal_apply_eq, Pi.neg_apply]
      exact Finset.measurable_prod _ fun i _ ↦ (measurable_const.mul (hφ i)).neg
    · simp only [fockWeight, Matrix.diagonal_apply_ne _ huv]
      exact measurable_const
  have hc : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        ((fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) σ -
          (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) σ -
          linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) σ))⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Measurable.inv (Finset.measurable_prod _ fun σ _ ↦
      (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
        (((measurable_pi_apply σ).comp hA₁).sub ((measurable_pi_apply σ).comp hA₀) |>.sub
          ((measurable_pi_apply σ).comp hd))))
  have hG (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â = map (modeEmb lo up)
        (insKernel (Pi.basisFun ℂ _) modeSwap ω (modePhase q (siteEval yJ)) (linkGradient L) k
          (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
          (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
          (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)))) := rfl
  simp only [hG, insKernel_eq_smul_ins_mul_ins modeSwap_basisFun_inr, map_smul, smul_eq_mul,
    coverCoeff_map_ins_mul_ins]
  refine hc.mul (Finset.measurable_sum _ fun s' _ ↦ Finset.measurable_sum _ fun t' _ ↦
    Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦ ?_)
  exact (hD s' t').mul ((hT u v).mul measurable_const)

end Coeff

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- **The electric field strength over a link** is the curl of the temporal plaquette:
`(dÂ)(t₀, y; 0, i + 1) = A_{t₀+1}(y, i) - A_{t₀}(y, i) - (a(y + eᵢ) - a(y))`. -/
theorem coboundary_electricPlaquette (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (t₀ : ℤ) (y : Fin n → ℤ) (i : Fin n) :
    coboundary (fun μ ↦ Pi.single μ 1) 1 Â
        (plaquetteEquiv (Fin.cons t₀ y, ⟨(0, i.succ), Fin.succ_pos i⟩)) =
      Â (linkEquiv (Fin.cons (t₀ + 1) y, i.succ)) - Â (linkEquiv (Fin.cons t₀ y, i.succ)) -
        (Â (linkEquiv (Fin.cons t₀ (y + Pi.single i 1), 0)) -
          Â (linkEquiv (Fin.cons t₀ y, 0))) := by
  rw [coboundary_one_apply _ _ (Fin.succ_pos i), Fin.cons_add_single_zero,
    Fin.cons_add_single_succ]
  ring

omit [Fintype s] [Fintype J] [LinearOrder (J × Fin 2 × s)] in
/-- **The electric energy of the insertion links is bounded by the energy of a box** containing
their temporal plaquettes, for an injective family of links. -/
theorem sum_sq_electric_le_finsum_cellsIn {L : S → (Fin n → ℤ) × Fin n}
    (hL : Function.Injective L) (t₀ : ℤ) {y : Fin (n + 1) → ℝ} {R : ℝ}
    (hplaq : ∀ σ, plaquetteEquiv (Fin.cons t₀ (L σ).1, ⟨(0, (L σ).2.succ), Fin.succ_pos _⟩) ∈
      cellsIn (cube y R) (1 + 1))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    ∑ σ, (Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) -
        Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) -
        linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) σ) ^ 2 ≤
      ∑ᶠ c ∈ cellsIn (cube y R) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â c ^ 2 := by
  classical
  set plaq : S → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) := fun σ ↦
    plaquetteEquiv (Fin.cons t₀ (L σ).1, ⟨(0, (L σ).2.succ), Fin.succ_pos _⟩) with hplaq'
  have hinj : Function.Injective plaq := by
    intro σ σ' h
    have h1 := plaquetteEquiv.injective h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h1
    obtain ⟨h1, -, h2⟩ := h1
    exact hL (Prod.ext (by simpa using h1) (by simpa using h2))
  have hfin : (cellsIn (cube y R) (1 + 1) :
      Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))).Finite := by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hF (σ : S) : (Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) -
      Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) -
      linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) σ) ^ 2 =
      coboundary (fun i ↦ Pi.single i 1) 1 Â (plaq σ) ^ 2 := by
    rw [hplaq', coboundary_electricPlaquette]
    rfl
  simp only [hF]
  rw [← Finset.sum_image (f := fun c ↦ coboundary (fun i ↦ Pi.single i 1) 1 Â c ^ 2)
    (s := Finset.univ) (g := plaq) fun σ _ σ' _ h ↦ hinj h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc ↦ ?_) fun c _ _ ↦ sq_nonneg _
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hc
  exact hfin.mem_toFinset.2 (hplaq σ)

section Box

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The covering insertion is an even local observable of a box containing its support**
(QED3.tex 31a47c5:2979–3009: "The insertion is local, even and gauge invariant", and
eq:diag-insertion-growth): for a kernel satisfying eq:diag-kernel-conditions (gauge covariance and
Gaussian decay with `ε > 0`) with parity-preserving Borel entries, crossing sites over the temporal
links `(t₀, y_j) → (t₀ + 1, y_j)`, an injective family of links `L`, and a box containing the links
of `S` at both times, the temporal links and temporal plaquettes over `S`, the temporal links over
the crossing sites and the unit cubes of the crossing sites, `G[k] ∈ 𝒢^{ev}(B)`. -/
theorem coverLatticeInsKernel_mem_boxObsEven {r q : ℝ} (hrq : r * q = 2 * Real.pi)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (t₀ : ℤ)
    {L : S → (Fin n → ℤ) × Fin n} (hL : Function.Injective L) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) =
        fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    {C εk : ℝ} (hεk : 0 < εk)
    (hdecay : ∀ A' A I K, ‖k A' A I K‖ ≤ C * Real.exp (-(εk * ∑ σ, (A' σ - A σ) ^ 2)))
    (hkp : ∀ A' A I K, k A' A I K ≠ 0 → Even (I.card + K.card))
    (hkm : ∀ I K, Measurable fun p : (S → ℝ) × (S → ℝ) ↦ k p.1 p.2 I K)
    (hx : ∀ j, (x j).1 = Fin.cons t₀ (yJ j))
    (hnb : ∀ j, (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).1 = Fin.cons (t₀ + 1) (yJ j))
    {y : Fin (n + 1) → ℝ} {R : ℝ}
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ cellsIn (cube y R) 1 ∧
      plaquetteEquiv (Fin.cons t₀ (L σ).1, ⟨(0, (L σ).2.succ), Fin.succ_pos _⟩) ∈
        cellsIn (cube y R) (1 + 1))
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ cellsIn (cube y R) 1)
    (hsite : ∀ j (α : s), (x j, α) ∈ boxSites (cube y R) ∧
      (chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α) ∈ boxSites (cube y R)) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k ∈ boxObsEven s r y R := by
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_coverCoeff_coverLatticeInsKernel_le x b V ε w ρ q t₀ L yJ
    hdecay
  refine ⟨⟨fun Â Â' h ↦ ?_, fun Â Ψ hΨ ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_,
    C', min εk (1 / 2), hC'0, lt_min hεk one_half_pos, fun Â Ψ ↦ ?_⟩,
    Submodule.mem_pi.2 fun Â _ ↦ coverLatticeInsKernel_mem_even x b V ε w ρ q t₀ L yJ hkp Â⟩
  · exact coverLatticeInsKernel_congr x b V ε w ρ q t₀ L yJ k
      (fun σ ↦ ⟨h _ (hS σ).1, h _ (hS σ).2.1, h _ (hS σ).2.2.1, h _ (hS σ).2.2.2.1⟩)
      fun j ↦ h _ (hJ j)
  · obtain ⟨g, hg, hgB⟩ := hΨ
    exact coverCoeff_coverLatticeInsKernel_eq_zero x b V ε w ρ q t₀ L yJ k Â
      (P := fun z ↦ z ∈ boxSites (cube y R)) hsite ⟨g, hg, hgB⟩
  · exact measurable_coverCoeff_coverLatticeInsKernel x b V ε w ρ q t₀ L yJ hkm Ψ
  · exact coverCoeff_coverLatticeInsKernel_sub_coboundary hrq x b V ε w ρ t₀ L yJ hk hx hnb l Â Ψ
  · refine (hC' Â Ψ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'0)
    exact mul_le_mul_of_nonneg_left (sum_sq_electric_le_finsum_cellsIn hL t₀
      (fun σ ↦ (hS σ).2.2.2.2) Â) (sub_nonneg.2 (min_le_right _ _))

end Box

section Sharp

variable {J' : Type*} [Fintype J'] [Nonempty J']

/-- The lower corner of the smallest rectangular box containing the unit cubes centred at the
crossing sites `(t₀, y_j)` and `(t₀ + 1, y_j)` (QED3.tex 31a47c5:2977–2980). -/
def insBoxLo (t₀ : ℤ) (yJ : J' → Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Fin.cons ((t₀ : ℝ) - 1 / 2) fun i ↦
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) - 1 / 2

/-- The upper corner of the smallest rectangular box containing the unit cubes centred at the
crossing sites `(t₀, y_j)` and `(t₀ + 1, y_j)`. -/
def insBoxHi (t₀ : ℤ) (yJ : J' → Fin n → ℤ) : Fin (n + 1) → ℝ :=
  Fin.cons ((t₀ : ℝ) + 3 / 2) fun i ↦
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) + 1 / 2

/-- **The centre of the box `B^♯(c, S, Λ)`** (QED3.tex 31a47c5:2977–2982): the centre of the
smallest rectangular box containing the data of the insertion. -/
def insBoxSharpCenter (t₀ : ℤ) (yJ : J' → Fin n → ℤ) : Fin (n + 1) → ℝ :=
  fun μ ↦ (insBoxLo t₀ yJ μ + insBoxHi t₀ yJ μ) / 2

/-- **The half-width of the cube `B^♯(c, S, Λ)`** (QED3.tex 31a47c5:2977–2982): twice the largest
half-width of the smallest rectangular box containing the data of the insertion. -/
def insBoxSharpRadius (t₀ : ℤ) (yJ : J' → Fin n → ℤ) : ℝ :=
  2 * Finset.univ.sup' Finset.univ_nonempty fun μ : Fin (n + 1) ↦
    (insBoxHi t₀ yJ μ - insBoxLo t₀ yJ μ) / 2

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
theorem insBoxLo_le_insBoxHi (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (μ : Fin (n + 1)) :
    insBoxLo t₀ yJ μ ≤ insBoxHi t₀ yJ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxLo, insBoxHi, Fin.cons_zero]
    linarith
  · simp only [insBoxLo, insBoxHi, Fin.cons_succ]
    obtain ⟨j⟩ := (inferInstance : Nonempty J')
    have h1 := Finset.inf'_le (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j)
    have h2 := Finset.le_sup' (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j)
    linarith

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- The smallest box lies in the cube `B^♯`. -/
theorem mem_cube_insBoxSharp {t₀ : ℤ} {yJ : J' → Fin n → ℤ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ μ, insBoxLo t₀ yJ μ ≤ x μ ∧ x μ ≤ insBoxHi t₀ yJ μ) :
    x ∈ cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) := by
  intro μ
  have hle := Finset.le_sup' (fun μ : Fin (n + 1) ↦ (insBoxHi t₀ yJ μ - insBoxLo t₀ yJ μ) / 2)
    (Finset.mem_univ μ)
  have h0 : 0 ≤ (insBoxHi t₀ yJ μ - insBoxLo t₀ yJ μ) / 2 := by
    have := insBoxLo_le_insBoxHi t₀ yJ μ
    linarith
  simp only [insBoxSharpCenter, insBoxSharpRadius]
  rw [abs_le]
  constructor <;> linarith [(hx μ).1, (hx μ).2]

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- A cell whose coordinates lie in the smallest box is a cell of `B^♯`. -/
theorem mem_cellsIn_insBoxSharp {t₀ : ℤ} {yJ : J' → Fin n → ℤ} {k : ℕ}
    {c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k}
    (hc : ∀ μ, insBoxLo t₀ yJ μ ≤ c.site μ ∧
      (c.site μ : ℝ) + (if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤
        insBoxHi t₀ yJ μ) :
    c ∈ cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) k := by
  intro x hx
  refine mem_cube_insBoxSharp fun μ ↦ ?_
  have h := hc μ
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin (n + 1)))
  · rw [ite_eq_left hμ] at h
    have hb := (hx μ).1 hμ
    constructor <;> linarith [hb.1, hb.2]
  · rw [ite_eq_right hμ] at h
    rw [(hx μ).2 hμ]
    constructor <;> linarith

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- The unit cubes of the crossing sites lie in `B^♯`. -/
theorem cube_subset_insBoxSharp (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (j : J') {t : ℤ}
    (ht : t = t₀ ∨ t = t₀ + 1) :
    cube (intVec (Fin.cons t (yJ j) : Fin (n + 1) → ℤ)) (1 / 2) ⊆
      cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) := by
  intro x hx
  refine mem_cube_insBoxSharp fun μ ↦ ?_
  have h := abs_le.1 (hx μ)
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · have h0 := abs_le.1 (hx 0)
    simp only [intVec, Fin.cons_zero] at h0
    simp only [insBoxLo, insBoxHi, Fin.cons_zero]
    rcases ht with rfl | rfl <;> push_cast at h0 ⊢ <;> constructor <;> linarith [h0.1, h0.2]
  · have hi := abs_le.1 (hx i.succ)
    simp only [intVec, Fin.cons_succ] at hi
    simp only [insBoxLo, insBoxHi, Fin.cons_succ]
    have h1 := Finset.inf'_le (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j)
    have h2 := Finset.le_sup' (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j)
    constructor <;> linarith [hi.1, hi.2]

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- **`[insBoxLo, insBoxHi]` is the smallest box containing the unit cubes of the crossing
sites**: every box `{x | a ≤ x ≤ b}` containing the unit cubes centred at `(t₀, y_j)` and
`(t₀ + 1, y_j)` contains it. -/
theorem insBox_minimal {t₀ : ℤ} {yJ : J' → Fin n → ℤ} {a b : Fin (n + 1) → ℝ}
    (h : ∀ j t, (t = t₀ ∨ t = t₀ + 1) →
      ∀ x ∈ cube (intVec (Fin.cons t (yJ j) : Fin (n + 1) → ℤ)) (1 / 2), ∀ μ,
        a μ ≤ x μ ∧ x μ ≤ b μ) (μ : Fin (n + 1)) :
    a μ ≤ insBoxLo t₀ yJ μ ∧ insBoxHi t₀ yJ μ ≤ b μ := by
  have key (j : J') (t : ℤ) (ht : t = t₀ ∨ t = t₀ + 1) (ν : Fin (n + 1)) (c : ℝ)
      (hc : |c| ≤ 1 / 2) :
      a ν ≤ ((Fin.cons t (yJ j) : Fin (n + 1) → ℤ) ν : ℝ) + c ∧
        ((Fin.cons t (yJ j) : Fin (n + 1) → ℤ) ν : ℝ) + c ≤ b ν := by
    have hx : (fun ν' ↦ intVec (Fin.cons t (yJ j) : Fin (n + 1) → ℤ) ν' +
        if ν' = ν then c else 0) ∈ cube (intVec (Fin.cons t (yJ j) : Fin (n + 1) → ℤ)) (1 / 2) := by
      intro ν'
      by_cases hν : ν' = ν
      · simpa [hν] using hc
      · simp [hν]
    have h' := h j t ht _ hx ν
    simpa [intVec] using h'
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · obtain ⟨j⟩ := (inferInstance : Nonempty J')
    have h1 := (key j t₀ (Or.inl rfl) 0 (-1 / 2) (by norm_num [abs_of_neg])).1
    have h2 := (key j (t₀ + 1) (Or.inr rfl) 0 (1 / 2) (by norm_num)).2
    simp only [insBoxLo, insBoxHi, Fin.cons_zero] at h1 h2 ⊢
    push_cast at h1 h2
    constructor <;> linarith
  · obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ (yJ j i : ℝ))
    obtain ⟨j₂, -, hj₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ (yJ j i : ℝ))
    have h1 := (key j₁ t₀ (Or.inl rfl) i.succ (-1 / 2) (by norm_num [abs_of_neg])).1
    have h2 := (key j₂ t₀ (Or.inl rfl) i.succ (1 / 2) (by norm_num)).2
    simp only [Fin.cons_succ] at h1 h2
    simp only [insBoxLo, insBoxHi, Fin.cons_succ, hj₁, hj₂]
    constructor <;> linarith

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- A cell `(t, v; D)` in the time slab `[t₀, t₀ + 1]` whose spatial coordinates lie between the
extreme crossing sites is a cell of `B^♯`. -/
theorem mem_cellsIn_insBoxSharp_cons {t₀ t : ℤ} {yJ : J' → Fin n → ℤ} {k : ℕ} {v : Fin n → ℤ}
    {D : Set.powersetCard (Fin (n + 1)) k}
    (h0 : t₀ ≤ t ∧ (t : ℝ) + (if (0 : Fin (n + 1)) ∈ (D : Finset (Fin (n + 1))) then 1 else 0) ≤
      (t₀ : ℝ) + 1)
    (hs : ∀ i, Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) ≤ v i ∧
      (v i : ℝ) + (if i.succ ∈ (D : Finset (Fin (n + 1))) then 1 else 0) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ))) :
    (⟨Fin.cons t v, D⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈
      cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) k := by
  refine mem_cellsIn_insBoxSharp fun μ ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxLo, insBoxHi, Fin.cons_zero]
    have ht : (t₀ : ℝ) ≤ t := by exact_mod_cast h0.1
    constructor <;> linarith [h0.2]
  · simp only [insBoxLo, insBoxHi, Fin.cons_succ]
    constructor <;> linarith [(hs i).1, (hs i).2]

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- The coordinates of a crossing site lie between the extreme crossing sites. -/
theorem inf'_le_le_sup' (yJ : J' → Fin n → ℤ) (j : J') (i : Fin n) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) ≤ yJ j i ∧
      (yJ j i : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) :=
  ⟨Finset.inf'_le (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j),
    Finset.le_sup' (fun j ↦ (yJ j i : ℝ)) (Finset.mem_univ j)⟩

omit [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)] in
/-- **The data of the insertion are cells of `B^♯(c, S, Λ)`** (QED3.tex 31a47c5:2977–2984): when
`Λ = {y_j}` contains the endpoints of the links of `S`, the links of `S` at the times `t₀ + 1` and
`t₀`, the temporal links and plaquettes over `S`, and the temporal links over `Λ` are cells of the
cube `B^♯`. -/
theorem insertion_cells_mem_insBoxSharp (t₀ : ℤ) (yJ : J' → Fin n → ℤ)
    (L : S → (Fin n → ℤ) × Fin n)
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) :
    (∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 ∧
      plaquetteEquiv (Fin.cons t₀ (L σ).1, ⟨(0, (L σ).2.succ), Fin.succ_pos _⟩) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) (1 + 1)) ∧
    ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈
      cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 := by
  have hv (v : Fin n → ℤ) (hv : ∃ j, yJ j = v) (i : Fin n) :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) ≤ v i ∧
        (v i : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) := by
    obtain ⟨j, rfl⟩ := hv
    exact inf'_le_le_sup' yJ j i
  have hlink (σ : S) (i : Fin n) :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) ≤ (L σ).1 i ∧
        ((L σ).1 i : ℝ) + (if i = (L σ).2 then 1 else 0) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (yJ j i : ℝ)) := by
    refine ⟨(hv _ (hΛ σ).1 i).1, ?_⟩
    by_cases hi : i = (L σ).2
    · have h := (hv _ (hΛ σ).2 i).2
      subst hi
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one] at h
      simpa using h
    · simpa [hi] using (hv _ (hΛ σ).1 i).2
  have hsp (σ : S) {t : ℤ} (ht : t = t₀ ∨ t = t₀ + 1) :
      linkEquiv (Fin.cons t (L σ).1, (L σ).2.succ) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 := by
    rw [linkEquiv_apply]
    refine mem_cellsIn_insBoxSharp_cons ?_ fun i ↦ ?_
    · simp only [Set.powersetCard.val_ofCard, Finset.mem_singleton,
        (Fin.succ_ne_zero _).symm, ite_false, add_zero]
      rcases ht with rfl | rfl <;> push_cast <;> constructor <;> linarith
    · simp only [Set.powersetCard.val_ofCard, Finset.mem_singleton, Fin.succ_inj]
      exact hlink σ i
  have htm (v : Fin n → ℤ) (hv' : ∃ j, yJ j = v) :
      linkEquiv (Fin.cons t₀ v, (0 : Fin (n + 1))) ∈
        cellsIn (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)) 1 := by
    rw [linkEquiv_apply]
    refine mem_cellsIn_insBoxSharp_cons ?_ fun i ↦ ?_
    · simp only [Set.powersetCard.val_ofCard, Finset.mem_singleton, ite_true]
      constructor <;> simp
    · simp only [Set.powersetCard.val_ofCard, Finset.mem_singleton, Fin.succ_ne_zero, ite_false,
        add_zero]
      exact hv v hv' i
  refine ⟨fun σ ↦ ⟨hsp σ (Or.inr rfl), hsp σ (Or.inl rfl), htm _ (hΛ σ).1, htm _ (hΛ σ).2, ?_⟩,
    fun j ↦ htm _ ⟨j, rfl⟩⟩
  rw [plaquetteEquiv_apply]
  refine mem_cellsIn_insBoxSharp_cons ?_ fun i ↦ ?_
  · simp only [Set.powersetCard.val_ofCard, Finset.mem_insert, Finset.mem_singleton, true_or,
      ite_true]
    constructor <;> simp
  · simp only [Set.powersetCard.val_ofCard, Finset.mem_insert, Finset.mem_singleton,
      Fin.succ_ne_zero, false_or, Fin.succ_inj]
    exact hlink σ i

end Sharp

end AbelianGauge
