/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorInverse

/-!
# The free eigenvalue of the tower's coarse operator and the zero modes of the fine operator

The coarse operator `𝒟(ζ) = b_k - b_k² 𝓡 B⁻¹ 𝓡^*` of the photon tower acts on a block vector `v`
as `d = (b_k⁻¹ + μ⁻¹)⁻¹`, `μ = L^k m`, exactly when the lift `𝓡^* v` is annihilated by the
massless fine operator `D_{A_0}` at the fine field `A_0 = A_0^↓(A, ζ)` of the tower: one
direction is the computation of QED3_supplement.tex l.4577–4580 (`D_Ω f = 0`,
`D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`), the other is the case of equality in the accretivity bound of
l.4517–4531. So the coarse operator at a fluctuation `ζ` keeps the free eigenvalue on `v` only
if the fine field at `ζ` keeps the zero mode `𝓡^* v`. This file owns:

* `ChamberDirac.mulVec_eq_smul_of_terminalCoarseMaps_mulVec_eq_smul`: for a strictly accretive
  fine operator `R` with constant `μ` and an average `Q` with `Q♯ = c Qᴴ`, `Q Q♯ = 1`: if the
  coarse operator acts on `v` as `b μ / (μ + b)`, then `R (Q♯ v) = μ Q♯ v`;
* `AffineSignedPerm.sum_bondDifferenceC_mulVec_const_apply`: on a vector constant in the chamber
  site the massless fine operator is `(1 - z) w u` of the photon bond of the site;
* `AbelianGauge.sum_bondDifferenceC_mulVec_eq_zero_of_towerCoarseOperator_mulVec_eq_smul`,
  `AbelianGauge.towerCoarseOperator_mulVec_eq_smul_of_sum_bondDifferenceC_mulVec_eq_zero`: the
  two directions at the tower, at every depth `k ≥ 1`, terminal field and fluctuation, for a
  positive lattice mass.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 3 and 7 (l.4517–4531, l.4577–4580).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace ChamberDirac

/-! ### The converse of the eigen-relation of a coarse operator -/

section Converse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The free eigenvalue of a coarse operator forces an eigenvector of the fine operator**
(the case of equality in QED3_supplement.tex l.4517–4531): let the fine operator `R` be strictly
accretive with the constant `μ > 0`, `Re ⟨g, R g⟩ ≥ μ ‖g‖²`, let the reverse block map be
`Q♯ = c Qᴴ` with `c ≥ 0` and `Q Q♯ = 1`, and let `b > 0`. If the coarse operator
`b - b² Q (R + b Q♯ Q)⁻¹ Q♯` acts on `v` as `b μ / (μ + b)`, then `R (Q♯ v) = μ Q♯ v`. -/
theorem mulVec_eq_smul_of_terminalCoarseMaps_mulVec_eq_smul {R : Matrix ι ι ℂ}
    (Q : Matrix κ ι ℂ) {b c μ : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hμ : 0 < μ)
    (hR : ∀ g, μ * (star g ⬝ᵥ g).re ≤ (star g ⬝ᵥ (R *ᵥ g)).re)
    (hQQ : Q * ((c : ℂ) • Qᴴ) = 1) {v : κ → ℂ}
    (hv : terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v = ((b * μ / (μ + b) : ℝ) : ℂ) • v) :
    R *ᵥ (((c : ℂ) • Qᴴ) *ᵥ v) = (μ : ℂ) • (((c : ℂ) • Qᴴ) *ᵥ v) := by
  have hF := isUnit_det_terminalFineMaps_of_accretive Q hμ (mul_nonneg hb.le hc) hR
  have hpos : 0 < μ + b := add_pos hμ hb
  have hμb : (μ : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hb2 : (b : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hb.ne')
  have ha : (((μ + b)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hpos.ne')
  have hstarι : ∀ (r : ℝ) (x : ι → ℂ), star ((r : ℂ) • x) = (r : ℂ) • star x := fun r x ↦ by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hstarκ : ∀ (r : ℝ) (x : κ → ℂ), star ((r : ℂ) • x) = (r : ℂ) • star x := fun r x ↦ by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨g, hg⟩ : ∃ g : ι → ℂ, g = ((c : ℂ) • Qᴴ) *ᵥ v := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ι → ℂ,
      f = (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b)⁻¹ *ᵥ g := ⟨_, rfl⟩
  rw [← hg]
  have hQg : Q *ᵥ g = v := by rw [hg, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hQf : Q *ᵥ f = (((μ + b)⁻¹ : ℝ) : ℂ) • v := by
    have h1 : terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v =
        (b : ℂ) • v - (b : ℂ) ^ 2 • (Q *ᵥ f) := by
      rw [terminalCoarseMaps_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hg, ← hf]
    rw [hv] at h1
    have h3 : (b : ℂ) ^ 2 • (Q *ᵥ f) = ((b : ℂ) ^ 2 * (((μ + b)⁻¹ : ℝ) : ℂ)) • v := by
      have h4 : (b : ℂ) ^ 2 • (Q *ᵥ f) =
          (b : ℂ) • v - ((b * μ / (μ + b) : ℝ) : ℂ) • v := by
        rw [h1, sub_sub_cancel]
      rw [h4, ← sub_smul]
      congr 1
      push_cast
      rw [div_eq_mul_inv]
      linear_combination (-(b : ℂ)) * mul_inv_cancel₀ hμb
    calc Q *ᵥ f = ((b : ℂ) ^ 2)⁻¹ • ((b : ℂ) ^ 2 • (Q *ᵥ f)) := by
          rw [smul_smul, inv_mul_cancel₀ hb2, one_smul]
      _ = (((μ + b)⁻¹ : ℝ) : ℂ) • v := by rw [h3, smul_smul, inv_mul_cancel_left₀ hb2]
  have hFf : terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ f = g := by
    rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hRf : R *ᵥ f = ((μ * (μ + b)⁻¹ : ℝ) : ℂ) • g := by
    have h1 : terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ f =
        R *ᵥ f + ((b * (μ + b)⁻¹ : ℝ) : ℂ) • g := by
      rw [terminalFineMaps, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hQf,
        Matrix.mulVec_smul, ← hg, smul_smul, Complex.ofReal_mul]
    rw [hFf] at h1
    have h2 : ((μ * (μ + b)⁻¹ : ℝ) : ℂ) = 1 - ((b * (μ + b)⁻¹ : ℝ) : ℂ) := by
      push_cast
      linear_combination mul_inv_cancel₀ hμb
    rw [h2, sub_smul, one_smul]
    exact eq_sub_of_add_eq h1.symm
  have hxg : ∀ x : ι → ℂ, star x ⬝ᵥ g = (c : ℂ) * (star (Q *ᵥ x) ⬝ᵥ v) := fun x ↦ by
    rw [hg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
  have hfg : (star f ⬝ᵥ g).re = c * (μ + b)⁻¹ * (star v ⬝ᵥ v).re := by
    rw [hxg, hQf, hstarκ, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul]
  have hgg : (star g ⬝ᵥ g).re = c * (star v ⬝ᵥ v).re := by
    rw [hxg, hQg, Complex.re_ofReal_mul]
  have hgf : (star g ⬝ᵥ f).re = (star f ⬝ᵥ g).re := by
    rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]
  have hacc : (star f ⬝ᵥ f).re ≤ (μ + b)⁻¹ * (c * (μ + b)⁻¹ * (star v ⬝ᵥ v).re) := by
    have h1 := hR f
    rw [hRf, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hfg] at h1
    have h2 : μ * ((μ + b)⁻¹ * (c * (μ + b)⁻¹ * (star v ⬝ᵥ v).re)) =
        μ * (μ + b)⁻¹ * (c * (μ + b)⁻¹ * (star v ⬝ᵥ v).re) := by ring
    exact le_of_mul_le_mul_left (h1.trans_eq h2.symm) hμ
  obtain ⟨h, hh⟩ : ∃ h : ι → ℂ, h = f - (((μ + b)⁻¹ : ℝ) : ℂ) • g := ⟨_, rfl⟩
  have hexp : star h ⬝ᵥ h = star f ⬝ᵥ f - (((μ + b)⁻¹ : ℝ) : ℂ) * (star f ⬝ᵥ g) -
      (((μ + b)⁻¹ : ℝ) : ℂ) * (star g ⬝ᵥ f) +
        (((μ + b)⁻¹ : ℝ) : ℂ) * ((((μ + b)⁻¹ : ℝ) : ℂ) * (star g ⬝ᵥ g)) := by
    rw [hh, star_sub, hstarι]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hle : (star h ⬝ᵥ h).re ≤ 0 := by
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, hgf, hfg, hgg]
    linarith [hacc]
  have hn : (star h ⬝ᵥ h).re = ∑ a, ‖h a‖ ^ 2 := Matrix.re_star_dotProduct_self h
  have hh0 : h = 0 := by
    funext a
    have h1 : ∑ a, ‖h a‖ ^ 2 = 0 :=
      le_antisymm (hn.symm.trans_le hle) (Finset.sum_nonneg fun a _ ↦ sq_nonneg ‖h a‖)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg ‖h a‖).1 h1 a
      (Finset.mem_univ a)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  have hfeq : f = (((μ + b)⁻¹ : ℝ) : ℂ) • g := sub_eq_zero.1 (hh.symm.trans hh0)
  rw [hfeq, Matrix.mulVec_smul] at hRf
  calc R *ᵥ g = ((((μ + b)⁻¹ : ℝ) : ℂ))⁻¹ • ((((μ + b)⁻¹ : ℝ) : ℂ) • (R *ᵥ g)) := by
        rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = (μ : ℂ) • g := by
        rw [hRf, smul_smul, Complex.ofReal_mul, mul_comm (μ : ℂ), inv_mul_cancel_left₀ ha]

end Converse

end ChamberDirac

namespace AffineSignedPerm

/-! ### The chamber differences on a vector constant in the chamber site -/

section ConstantVector

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The chamber differences on a vector constant in the chamber site see only the photon
bond**: at a chamber site `x`, `(∑ᵢ Δᵢ(z) (1 ⊗ u))(x) = (1 - z(x, x^{(n+1)})) w(x, x^{(n+1)}) u`,
with the bond phase and the hopping block of the bond of the last type; the bonds of the other
types carry the phase `1`. -/
theorem sum_bondDifferenceC_mulVec_const_apply (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (u : s → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (α : s) :
    ((∑ i, bondDifferenceC p γ w ρ z i) *ᵥ
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2)) (x, α) =
      (1 - bondPhaseC p z x (Fin.last (n + 1))) *
        (bondHopping γ w ρ x.2 (Fin.last (n + 1)) *ᵥ u) α := by
  have hterm : ∀ i, (bondDifferenceC p γ w ρ z i *ᵥ
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2)) (x, α) =
      (1 - bondPhaseC p z x i) * (bondHopping γ w ρ x.2 i *ᵥ u) α := fun i ↦ by
    rw [bondDifferenceC, Matrix.sub_mulVec, Pi.sub_apply, hoppingMatrix_mulVec_apply,
      hoppingMatrix_mulVec_apply]
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
  rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_eq_single (Fin.last (n + 1))]
  · intro i _ hi
    simp only [bondPhaseC, hi, ↓reduceIte, sub_self, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ConstantVector

end AffineSignedPerm

namespace AbelianGauge

/-! ### The tower: the free eigenvalue and the zero modes of the massless fine operator -/

section ZeroMode

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The free eigenvalue of the tower's coarse operator forces a zero mode of the massless
fine operator** (the case of equality in QED3_supplement.tex l.4517–4531): for a Hermitian spin
family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`, at every terminal
field and every fluctuation: if `𝒟(ζ) v = (b_k μ / (μ + b_k)) v`, `μ = L^k m`, then the lift
`𝓡^* v` of `v` with the tower's site phases is annihilated by `∑ᵢ Δᵢ` at the fine link field of
the tower. -/
theorem sum_bondDifferenceC_mulVec_eq_zero_of_towerCoarseOperator_mulVec_eq_smul
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) {v : (Fin 3 → ZMod N) × s → ℂ}
    (hv : towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) • v) :
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i) *ᵥ
      (blockLiftUnits (s := s)
        (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
          towerBlockMap L k N x.1)
        (fun x ↦ towerSitePhase L k N q αχ A ζ x.1) *ᵥ v) = 0 := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hR : ∀ g : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s → ℂ,
      (L : ℝ) ^ k * m * (star g ⬝ᵥ g).re ≤
        (star g ⬝ᵥ ((((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ •
          ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
            (fun l ↦ (u l : ℂ)) i + (((L : ℝ) ^ k * m : ℝ) : ℂ) • 1) *ᵥ g)).re := fun g ↦ by
    have h := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec
      (ZMod.torusCast (towerSize L N k)) γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ ((L : ℝ) ^ k * m) hγ hρ hw0
      hwb hη u g
    rw [RCLike.re_to_complex] at h
    have h2 : (star g ⬝ᵥ g).re = ∑ a, ‖g a‖ ^ 2 := Matrix.re_star_dotProduct_self g
    rw [h2]
    exact h
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N x.1)
    (fun x ↦ towerSitePhase L k N q αχ A ζ x.1)
    (fun x ↦ norm_towerSitePhase L q αχ k N A ζ x.1)
    (Nat.mul_ne_zero (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L))) Fintype.card_ne_zero)
    (card_filter_chamber_eq (towerBlockMap L k N)
      (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e))
  have hsurj : Function.Surjective
      (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
        towerBlockMap L k N x.1) :=
    fun e ↦ (towerBlockMap_surjective L k N e).elim fun x hx ↦ ⟨(x, 1), hx⟩
  have hQQ := blockAverageUnits_mul_blockLiftUnits (s := s) _
    (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
      towerSitePhase L k N q αχ A ζ x.1) hsurj
  rw [hQ] at hQQ
  rw [towerCoarseOperator, coarseOperatorC, hu, hQ] at hv
  have key := ChamberDirac.mulVec_eq_smul_of_terminalCoarseMaps_mulVec_eq_smul _ hb
    (Nat.cast_nonneg _) hμ hR hQQ hv
  rw [hu, hQ]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at key ⊢
  have h0 := add_right_cancel (key.trans (zero_add _).symm)
  exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.2 hη.ne'))

/-- **A zero mode of the massless fine operator gives the free eigenvalue of the tower's coarse
operator** (QED3_supplement.tex l.4577–4580, `D_Ω f = 0`, `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`, at the
data of the tower): for a Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`,
`L > 1`, `k ≥ 1` and `m > 0`, at every terminal field and every fluctuation: if the lift
`𝓡^* v` is annihilated by `∑ᵢ Δᵢ` at the fine link field of the tower, then
`𝒟(ζ) v = (b_k μ / (μ + b_k)) v`, `μ = L^k m`. -/
theorem towerCoarseOperator_mulVec_eq_smul_of_sum_bondDifferenceC_mulVec_eq_zero
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ}
    (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N k) {v : (Fin 3 → ZMod N) × s → ℂ}
    (h0 : (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i) *ᵥ
      (blockLiftUnits (s := s)
        (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
          towerBlockMap L k N x.1)
        (fun x ↦ towerSitePhase L k N q αχ A ζ x.1) *ᵥ v) = 0) :
    towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) • v := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hB := (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL
    hk N q αχ hm A ζ).1
  have hsurj : Function.Surjective
      (fun x : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
        towerBlockMap L k N x.1) :=
    fun e ↦ (towerBlockMap_surjective L k N e).elim fun x hx ↦ ⟨(x, 1), hx⟩
  rw [towerBlockedOperator, blockedOperatorC] at hB
  rw [towerCoarseOperator, coarseOperatorC]
  refine ChamberDirac.terminalCoarseMaps_mulVec_eq_smul hB (add_pos hμ hb).ne' ?_ rfl ?_
  · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h0, smul_zero,
      zero_add]
  · rw [Matrix.mulVec_mulVec, blockAverageUnits_mul_blockLiftUnits _ _ hsurj,
      Matrix.one_mulVec]

end ZeroMode

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'ChamberDirac.mulVec_eq_smul_of_terminalCoarseMaps_mulVec_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.mulVec_eq_smul_of_terminalCoarseMaps_mulVec_eq_smul

/-- info:
'AbelianGauge.sum_bondDifferenceC_mulVec_eq_zero_of_towerCoarseOperator_mulVec_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.sum_bondDifferenceC_mulVec_eq_zero_of_towerCoarseOperator_mulVec_eq_smul
