/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Mirror
public import GibbsMeasure.Model.AbelianGauge.AntidiagonalReflection

/-!
# Chamber mirrors of the split tori

The diagonal and antidiagonal mirrors of the split torus `ℤⁿ⁺¹ ⧸ diagSplitLattice τ σ m` as
height data of chamber mirrors (`AffineSignedPerm.MirrorHeight`) over the quotient map, in every
dimension and for every `m ≥ 1`:

* `MirrorHeight.diagonalOf hτσ m hmem hdvd k`: the mirror `x_τ - x_σ = k` of any lattice `Γ`
  split along `e_τ - e_σ` with half period `m` (`m (e_τ - e_σ) ∈ Γ`, `2m ∣ γ_τ - γ_σ` on `Γ`;
  `SplitReflection.diagonal`), with normal `e_τ - e_σ`, half period `m` and height
  `x_τ - x_σ - k mod 2m` (`diagCoord`); `MirrorHeight.diagonal hτσ m k` is the case
  `Γ = diagSplitLattice τ σ m` (`SplitReflection.diagonalSplit`);
* `MirrorHeight.antidiagonal hτσ m k`: the mirror `x_τ + x_σ = k`
  (`SplitReflection.antidiagonalSplit`), with normal `e_τ + e_σ`, half period `m` and height
  `x_τ + x_σ - k mod 2m` (`antidiagCoord`).

A link moves either height by at most one, so no link is cut by these mirrors.

## Main definitions

* `LatticeGauge.antidiagCoord`: the antidiagonal coordinate `x_τ + x_σ - k mod 2m` of `ℤᵈ ⧸ Γ`.

## Main statements

* `SignedPerm.reflection_single_add_single`: the reflection in `(e_i + e_j)^⊥` is the transposition
  of `i` and `j` with the signs of `i` and `j` reversed.
* `LatticeGauge.diagRefl_eq_sub`: the diagonal reflection moves `x` by `-c (e_τ - e_σ)`,
  `c = x_τ - x_σ - k mod 2m`.
* `SplitReflection.mem_antidiagonalSplit_upper_union_boundary_iff`: the closed upper half of the
  antidiagonal mirror is that of the diagonal mirror, read through the sign change of `x_σ`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell LatticeGauge

/-! ### The reflection in `(e i + e j)^⊥` -/

namespace SignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reflection in `(e i + e j)^⊥` is the transposition of `i` and `j` with the signs of `i`
and `j` reversed. -/
theorem reflection_single_add_single {i j : ι} (hij : i ≠ j)
    (h : (Pi.single i 1 + Pi.single j 1 : ι → ℤ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) ∣ 2) :
    reflection (Pi.single i 1 + Pi.single j 1 : ι → ℤ) h =
      ⟨fun k ↦ if k = i ∨ k = j then -1 else 1, Equiv.swap i j⟩ := by
  have hnn : (Pi.single i 1 + Pi.single j 1 : ι → ℤ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) =
      2 := by
    simp [dotProduct_add, hij, hij.symm]
  refine smul_injective fun x ↦ funext fun k ↦ ?_
  have hdot : (Pi.single i 1 + Pi.single j 1 : ι → ℤ) ⬝ᵥ x = x i + x j := by
    rw [add_dotProduct, single_dotProduct, single_dotProduct]
    ring
  rw [reflection_smul (R := ℤ), smul_apply, hnn]
  simp only [Int.cast_id, show (2 : ℤ) / 2 = 1 from rfl, one_mul, hdot]
  rcases eq_or_ne k i with rfl | hki
  · simp [Pi.single_apply, hij, Equiv.swap_apply_left]
  rcases eq_or_ne k j with rfl | hkj
  · simp [Pi.single_apply, hki, Equiv.swap_apply_right]
  · simp [Pi.single_apply, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

end SignedPerm

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {k : ℤ} {m : ℕ}

/-! ### The diagonal coordinate -/

section Diagonal

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ} {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

/-- **The diagonal reflection moves `x` along the normal by its coordinate**:
`R x = x - c (e_τ - e_σ)`, `c ∈ {0, …, 2m - 1}` the representative of `x_τ - x_σ - k mod 2m`. -/
theorem diagRefl_eq_sub [NeZero m] (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ) (x : (Fin d → ℤ) ⧸ Γ) :
    diagRefl τ σ k hswap x =
      x - ((diagCoord τ σ k hdvd x).val : ℤ) •
        ((Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨q, hq⟩ : ∃ q : ℤ, y τ - y σ - k =
        2 * m * q + (((y τ - y σ - k : ℤ) : ZMod (2 * m)).val : ℤ) := by
      refine ⟨(y τ - y σ - k) / (2 * m), ?_⟩
      rw [ZMod.val_intCast]
      push_cast
      exact (Int.mul_ediv_add_emod _ _).symm
    rw [diagRefl_mk, diagCoord_mk, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub,
      QuotientAddGroup.eq]
    generalize (((y τ - y σ - k : ℤ) : ZMod (2 * m)).val : ℤ) = c at hq ⊢
    convert Γ.zsmul_mem hmem (2 * q) using 1
    ext i
    rcases eq_or_ne i τ with rfl | hiτ
    · simp [hτσ]
      linear_combination hq
    rcases eq_or_ne i σ with rfl | hiσ
    · simp [hiτ]
      linear_combination -hq
    · simp [hiτ, hiσ, Equiv.swap_apply_of_ne_of_ne hiτ hiσ]

end Diagonal

/-! ### The antidiagonal coordinate -/

section Antidiagonal

/-- The antidiagonal coordinate `x_τ + x_σ - k` of `ℤᵈ ⧸ Γ` modulo `2m`, defined when `2m`
divides `γ_τ + γ_σ` on `Γ`. A step `y` moves it by `y_τ + y_σ` (`antidiagCoord_add_mk`). -/
def antidiagCoord (τ σ : Fin d) (k : ℤ) {m : ℕ} (hΓ : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) : ZMod (2 * m) :=
  QuotientAddGroup.lift Γ ((Int.castAddHom (ZMod (2 * m))).comp
    (Pi.evalAddMonoidHom (fun _ ↦ ℤ) τ + Pi.evalAddMonoidHom (fun _ ↦ ℤ) σ)) (fun γ hγ ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Int.coe_castAddHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hΓ γ hγ) x - k

variable {hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ}

theorem antidiagCoord_mk (y : Fin d → ℤ) :
    antidiagCoord τ σ k hadd y = ((y τ + y σ - k : ℤ) : ZMod (2 * m)) := by
  simp [antidiagCoord]

theorem antidiagCoord_add_mk (x : (Fin d → ℤ) ⧸ Γ) (y : Fin d → ℤ) :
    antidiagCoord τ σ k hadd (x + y) =
      antidiagCoord τ σ k hadd x + ((y τ + y σ : ℤ) : ZMod (2 * m)) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_add, antidiagCoord_mk, antidiagCoord_mk, Pi.add_apply,
      Pi.add_apply]
    push_cast
    ring

end Antidiagonal

/-! ### The split lattice -/

/-- The split lattice is stable under `x ↦ x ∘ swap τ σ`. -/
theorem comp_swap_mem_diagSplitLattice (L : ℕ) :
    ∀ γ ∈ diagSplitLattice τ σ L, γ ∘ Equiv.swap τ σ ∈ diagSplitLattice τ σ L := fun γ h ↦ by
  obtain ⟨hL, hd⟩ := mem_diagSplitLattice.1 h
  refine mem_diagSplitLattice.2 ⟨fun i ↦ hL _, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← neg_sub]
  exact hd.neg_right

theorem dvd_add_of_mem_diagSplitLattice (L : ℕ) :
    ∀ γ ∈ diagSplitLattice τ σ L, (2 * L : ℤ) ∣ γ τ + γ σ := fun γ h ↦ by
  obtain ⟨hL, hd⟩ := mem_diagSplitLattice.1 h
  obtain ⟨a, ha⟩ := hL σ
  have h2 : γ τ + γ σ = (γ τ - γ σ) + 2 * L * a := by
    rw [mul_assoc, ← ha]
    ring
  rw [h2]
  exact dvd_add hd (dvd_mul_right _ _)

theorem smul_single_add_single_mem_diagSplitLattice (hτσ : τ ≠ σ) (L : ℕ) :
    (L : ℤ) • (Pi.single τ 1 + Pi.single σ 1 : Fin d → ℤ) ∈ diagSplitLattice τ σ L := by
  refine mem_diagSplitLattice.2 ⟨fun i ↦ ⟨_, smul_eq_mul _ _⟩, ?_⟩
  simp [hτσ, hτσ.symm]

/-- The diagonal coordinate of the sign change of `x_σ` is the antidiagonal coordinate of `x`. -/
theorem diagCoord_signChangeSplitTorus_symm (hτσ : τ ≠ σ)
    (x : (Fin d → ℤ) ⧸ diagSplitLattice τ σ m) :
    diagCoord τ σ k (dvd_sub_of_mem_diagSplitLattice m)
        ((signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1))).symm x) =
      antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [signChangeSplitTorus_symm_mk, diagCoord_mk, antidiagCoord_mk]
    simp [signedPerm_apply, hτσ]

end LatticeGauge

namespace CubicalCochain.SplitReflection

variable {d : ℕ} {τ σ : Fin d}

open Classical in
/-- **The closed upper half of the antidiagonal mirror** is that of the diagonal mirror, read
through the sign change of `x_σ` and the reorientation of the steps `e_σ`. -/
theorem mem_antidiagonalSplit_upper_union_boundary_iff (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ)
    {j : ℕ} (c : CubicalCell ((Fin d → ℤ) ⧸ diagSplitLattice τ σ m) (Fin d) j) :
    c ∈ (antidiagonalSplit hτσ m k).upper j ∪
        (antidiagonalSplit hτσ m k).toLatticeReflection.boundary j ↔
      CubicalCell.reorient (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ))
          (Pi.mulSingle σ (-1)) j
          (CubicalCell.mapEquiv (signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1))).symm.toEquiv
            c) ∈
        (diagonalSplit hτσ m k).upper j ∪ (diagonalSplit hτσ m k).toLatticeReflection.boundary j :=
  or_congr Iff.rfl <|
    (LatticeReflection.map_mem_boundary_iff (signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1)))
      (signChangeSplitTorus_signed_step τ σ m (Pi.mulSingle σ (-1)))
      ((diagonalSplit hτσ m k).toLatticeReflection.reorient (Pi.mulSingle σ (-1))) c).trans
    ((diagonalSplit hτσ m k).toLatticeReflection.reorient_mem_boundary_iff _ _)

end CubicalCochain.SplitReflection

namespace AffineSignedPerm

/-! ### Diagonal and antidiagonal normals -/

section Normal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

theorem dotProduct_single_one_add_single_neg_one_self (hij : i ≠ j) :
    (Pi.single i 1 + Pi.single j (-1) : ι → ℤ) ⬝ᵥ (Pi.single i 1 + Pi.single j (-1)) = 2 := by
  simp [dotProduct_add, hij, hij.symm]

theorem dotProduct_single_one_add_single_one_self (hij : i ≠ j) :
    (Pi.single i 1 + Pi.single j 1 : ι → ℤ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = 2 := by
  simp [dotProduct_add, hij, hij.symm]

end Normal

namespace MirrorHeight

variable {n : ℕ} {τ σ : Fin (n + 1)}

/-! ### The diagonal mirror -/

variable {Γ : AddSubgroup (Fin (n + 1) → ℤ)}

open Classical in
/-- **The diagonal mirror `x_τ - x_σ = k` of a lattice split along `e_τ - e_σ`** as height data:
normal `e_τ - e_σ`, half period `m` and height `x_τ - x_σ - k mod 2m`. -/
noncomputable def diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) :
    MirrorHeight (QuotientAddGroup.mk' Γ) where
  photon := SplitReflection.diagonal hτσ hmem hdvd k
  normal := Pi.single τ 1 + Pi.single σ (-1)
  normal_dvd := by rw [dotProduct_single_one_add_single_neg_one_self hτσ]
  signedPerm_eq := by
    rw [SignedPerm.reflection_single_add_single_neg_one hτσ]
    rfl
  period := m
  period_pos := NeZero.pos m
  height := diagCoord τ σ k hdvd
  height_add x v := by
    rw [dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul,
      add_dotProduct, single_dotProduct, single_dotProduct, QuotientAddGroup.mk'_apply,
      diagCoord_add_mk]
    congr 2
    ring
  toFun_eq x := by
    rw [QuotientAddGroup.mk'_apply, Pi.single_neg, ← sub_eq_add_neg]
    exact diagRefl_eq_sub hτσ hmem x
  period_smul := by
    rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      Pi.single_neg, ← sub_eq_add_neg]
    exact hmem
  two_div_le := by
    rw [dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero]
    exact_mod_cast NeZero.one_le
  link_mem_upper x ν h0 h1 h2 := by
    rw [dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul]
      at h1 h2
    refine (mem_diagonal_upper_union_boundary_iff hτσ hmem _).2
      ⟨?_, fun hν ↦ ?_, fun hν ↦ ?_⟩
    · change (diagCoord τ σ k _ x).val ≤ m
      omega
    · have hν' : ν = σ := by simpa [eq_comm] using hν
      subst hν'
      rw [Pi.add_apply, Pi.single_eq_of_ne hτσ.symm, Pi.single_eq_same, zero_add] at h1
      change 0 < (diagCoord τ ν k _ x).val
      omega
    · have hν' : ν = τ := by simpa [eq_comm] using hν
      subst hν'
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ, add_zero] at h2
      change (diagCoord ν σ k _ x).val < m
      omega
  link_mem_cut x ν h := by
    rw [dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul]
      at h
    have := (diagCoord τ σ k hdvd x).val_lt
    have hs : (Pi.single τ 1 + Pi.single σ (-1) : Fin (n + 1) → ℤ) ν = 1 ∨
        (Pi.single τ 1 + Pi.single σ (-1) : Fin (n + 1) → ℤ) ν = -1 ∨
          (Pi.single τ 1 + Pi.single σ (-1) : Fin (n + 1) → ℤ) ν = 0 := by
      rcases eq_or_ne ν τ with rfl | hντ
      · simp [hτσ]
      rcases eq_or_ne ν σ with rfl | hνσ
      · simp [hντ]
      · simp [hντ, hνσ]
    rcases hs with hs | hs | hs <;> rw [hs] at h <;> omega

open Classical in
/-- **The diagonal mirror `x_τ - x_σ = k` of the split torus** as height data: normal `e_τ - e_σ`,
half period `m` and height `x_τ - x_σ - k mod 2m`; the case `Γ = diagSplitLattice τ σ m` of
`diagonalOf`. -/
noncomputable def diagonal (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    MirrorHeight (QuotientAddGroup.mk' (diagSplitLattice τ σ m)) :=
  diagonalOf hτσ m (smul_single_sub_single_mem_diagSplitLattice hτσ m)
    (dvd_sub_of_mem_diagSplitLattice m) k

/-! ### The antidiagonal mirror -/

open Classical in
/-- **The antidiagonal mirror `x_τ + x_σ = k` of the split torus** as height data: normal
`e_τ + e_σ`, half period `m` and height `x_τ + x_σ - k mod 2m`. -/
noncomputable def antidiagonal (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    MirrorHeight (QuotientAddGroup.mk' (diagSplitLattice τ σ m)) where
  photon := SplitReflection.antidiagonalSplit hτσ m k
  normal := Pi.single τ 1 + Pi.single σ 1
  normal_dvd := by rw [dotProduct_single_one_add_single_one_self hτσ]
  signedPerm_eq := by
    rw [SignedPerm.reflection_single_add_single hτσ]
    refine SemidirectProduct.ext (funext fun i ↦ ?_) ?_
    · rw [LatticeReflection.signedPerm_left, SplitReflection.antidiagonalSplit_sign]
    · rw [LatticeReflection.signedPerm_right, SplitReflection.antidiagonalSplit_dirs]
  period := m
  period_pos := NeZero.pos m
  height := antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m)
  height_add x v := by
    rw [dotProduct_single_one_add_single_one_self hτσ, Int.ediv_self two_ne_zero, one_mul,
      add_dotProduct, single_dotProduct, single_dotProduct, QuotientAddGroup.mk'_apply,
      antidiagCoord_add_mk]
    congr 2
    ring
  toFun_eq x := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨q, hq⟩ : ∃ q : ℤ, y τ + y σ - k =
          2 * m * q + (((y τ + y σ - k : ℤ) : ZMod (2 * m)).val : ℤ) := by
        refine ⟨(y τ + y σ - k) / (2 * m), ?_⟩
        rw [ZMod.val_intCast]
        push_cast
        exact (Int.mul_ediv_add_emod _ _).symm
      rw [SplitReflection.antidiagonalSplit_toFun_mk, antidiagCoord_mk, QuotientAddGroup.mk'_apply,
        ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
      generalize (((y τ + y σ - k : ℤ) : ZMod (2 * m)).val : ℤ) = c at hq ⊢
      convert (diagSplitLattice τ σ m).zsmul_mem
        (smul_single_add_single_mem_diagSplitLattice hτσ m) (2 * q) using 1
      ext i
      rcases eq_or_ne i τ with rfl | hiτ
      · simp [hτσ]
        linear_combination hq
      rcases eq_or_ne i σ with rfl | hiσ
      · simp [hiτ]
        linear_combination hq
      · simp [hiτ, hiσ]
  period_smul := by
    rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    exact smul_single_add_single_mem_diagSplitLattice hτσ m
  two_div_le := by
    rw [dotProduct_single_one_add_single_one_self hτσ, Int.ediv_self two_ne_zero]
    exact_mod_cast NeZero.one_le
  link_mem_upper x ν h0 h1 h2 := by
    rw [dotProduct_single_one_add_single_one_self hτσ, Int.ediv_self two_ne_zero, one_mul]
      at h1 h2
    refine (SplitReflection.mem_antidiagonalSplit_upper_union_boundary_iff hτσ m k _).2 ?_
    -- the link `(x, ν)` is read as the diagonal link `(f⁻¹ x - [ν = σ] e_σ, ν)`
    have hsite : diagCoord τ σ k (dvd_sub_of_mem_diagSplitLattice m)
        (CubicalCell.reorient (QuotientAddGroup.mk ∘ (Pi.single · 1 : _ → Fin (n + 1) → ℤ))
          (Pi.mulSingle σ (-1)) 1 (CubicalCell.mapEquiv
            (signChangeSplitTorus τ σ m (Pi.mulSingle σ (-1))).symm.toEquiv
              (linkEquiv (x, ν)))).site =
        antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m) x + if ν = σ then 1 else 0 := by
      simp only [CubicalCell.reorient_site, CubicalCell.mapEquiv_site,
        CubicalCell.mapEquiv_dirs, linkEquiv_apply, Set.powersetCard.val_ofCard,
        Finset.sum_filter, Finset.sum_singleton, Function.comp_apply, AddEquiv.toEquiv_eq_coe,
        AddEquiv.coe_toEquiv]
      rcases eq_or_ne ν σ with rfl | hνσ
      · rw [Pi.mulSingle_eq_same, ite_eq_left rfl, ite_eq_left rfl, sub_eq_add_neg,
          ← QuotientAddGroup.mk_neg, diagCoord_add_mk, diagCoord_signChangeSplitTorus_symm hτσ]
        simp [hτσ]
      · rw [Pi.mulSingle_eq_of_ne hνσ, ite_eq_right (by decide), ite_eq_right hνσ, sub_zero,
          add_zero, diagCoord_signChangeSplitTorus_symm hτσ]
    have hlt := (antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m) x).val_lt
    refine (mem_diagonal_upper_union_boundary_iff hτσ
      (smul_single_sub_single_mem_diagSplitLattice hτσ m) _).2 ⟨?_, fun hν ↦ ?_, fun hν ↦ ?_⟩
      <;> rw [hsite]
    · rcases eq_or_ne ν σ with rfl | hνσ
      · rw [Pi.add_apply, Pi.single_eq_of_ne hτσ.symm, Pi.single_eq_same, zero_add] at h2
        rw [ite_eq_left rfl, ZMod.val_add_one_eq_ite]
        split_ifs <;> omega
      · rw [ite_eq_right hνσ, add_zero]
        omega
    · have hν' : ν = σ := by simpa [eq_comm] using hν
      subst hν'
      rw [Pi.add_apply, Pi.single_eq_of_ne hτσ.symm, Pi.single_eq_same, zero_add] at h2
      rw [ite_eq_left rfl, ZMod.val_add_one_eq_ite]
      split_ifs <;> omega
    · have hν' : ν = τ := by simpa [eq_comm] using hν
      subst hν'
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ, add_zero] at h2
      rw [ite_eq_right hτσ, add_zero]
      omega
  link_mem_cut x ν h := by
    rw [dotProduct_single_one_add_single_one_self hτσ, Int.ediv_self two_ne_zero, one_mul] at h
    have := (antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m) x).val_lt
    have hs : (Pi.single τ 1 + Pi.single σ 1 : Fin (n + 1) → ℤ) ν = 1 ∨
        (Pi.single τ 1 + Pi.single σ 1 : Fin (n + 1) → ℤ) ν = 0 := by
      rcases eq_or_ne ν τ with rfl | hντ
      · simp [hτσ]
      rcases eq_or_ne ν σ with rfl | hνσ
      · simp [hντ]
      · simp [hντ, hνσ]
    rcases hs with hs | hs <;> rw [hs] at h <;> omega

/-! ### The data of the diagonal and antidiagonal mirrors -/

section Data

variable (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ)

open Classical in
@[simp]
theorem diagonal_photon :
    (diagonal hτσ m k).photon = SplitReflection.diagonalSplit hτσ m k :=
  rfl

open Classical in
@[simp]
theorem diagonal_normal : (diagonal hτσ m k).normal = Pi.single τ 1 + Pi.single σ (-1) :=
  rfl

open Classical in
@[simp]
theorem diagonal_period : (diagonal hτσ m k).period = m :=
  rfl

open Classical in
@[simp]
theorem diagonal_height (x : (Fin (n + 1) → ℤ) ⧸ diagSplitLattice τ σ m) :
    (diagonal hτσ m k).height x =
      (diagCoord τ σ k (dvd_sub_of_mem_diagSplitLattice m) x : ZMod (2 * m)) :=
  rfl

open Classical in
@[simp]
theorem antidiagonal_photon :
    (antidiagonal hτσ m k).photon = SplitReflection.antidiagonalSplit hτσ m k :=
  rfl

open Classical in
@[simp]
theorem antidiagonal_normal :
    (antidiagonal hτσ m k).normal = Pi.single τ 1 + Pi.single σ 1 :=
  rfl

open Classical in
@[simp]
theorem antidiagonal_period : (antidiagonal hτσ m k).period = m :=
  rfl

open Classical in
@[simp]
theorem antidiagonal_height (x : (Fin (n + 1) → ℤ) ⧸ diagSplitLattice τ σ m) :
    (antidiagonal hτσ m k).height x =
      (antidiagCoord τ σ k (dvd_add_of_mem_diagSplitLattice m) x : ZMod (2 * m)) :=
  rfl

end Data

end MirrorHeight

end AffineSignedPerm
