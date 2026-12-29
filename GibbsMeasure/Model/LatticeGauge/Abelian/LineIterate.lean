/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock

/-!
# Relabelling the torus side; averages of side `1` and the scalar `k`-step recursion

Tools for comparing the `k`-step straight-line averages with one-step averages of side `L^k`
(`GibbsMeasure.Model.LatticeGauge.Abelian.LineCompose`).

* Relabelling along `M = M'`: the fields on the links are relabelled by `linkTransport`
  (`GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock`); here `siteTransport` and
  `plaquetteTransport` are its analogues for potentials and plaquette fields, with
  `gradient_siteTransport`, `curl_linkTransport`, `divergence_linkTransport` and the pointwise
  forms `linkTransport_apply`, `siteTransport_apply` (`ZMod.ringEquivCongr`).
* The concatenation of consecutive segments (`sum_range_sum_range_mul_add`); the odd block as
  the symmetric box (`mem_blockOffsets_of_odd`).
* Sites with integer coordinates and their block centres (`torusBlockCenter_intCast`).
* The averages along an equality of sides (`torusLineAverage_congr_left`,
  `torusSiteAverage_congr_left`), the averages of side `1` (`torusLineAverage_one`,
  `torusSiteAverage_one`), and `Q_{k+1} = Q Q_k` for potentials (`iterSiteAverage_succ_eq`).
-/
@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Relabelling potentials and plaquette fields -/

section Transport

variable {M M' M'' : ℕ}

/-- **Relabelling the side of the torus for potentials**: a function on `(ℤ/M)^ι` as a function
on `(ℤ/M')^ι`, for `M = M'`. -/
def siteTransport (h : M = M') : ((ι → ZMod M) → ℝ) ≃ₗ[ℝ] ((ι → ZMod M') → ℝ) := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- **Relabelling the side of the torus for plaquette fields.** -/
def plaquetteTransport (h : M = M') :
    (LatticePlaquette (ι → ZMod M) ι → ℝ) ≃ₗ[ℝ] (LatticePlaquette (ι → ZMod M') ι → ℝ) := by
  subst h
  exact LinearEquiv.refl ℝ _

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_self (h : M = M) (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    linkTransport h A = A :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem siteTransport_self (h : M = M) (χ : (ι → ZMod M) → ℝ) : siteTransport h χ = χ :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_linkTransport (h₁ : M = M') (h₂ : M' = M'')
    (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    linkTransport h₂ (linkTransport h₁ A) = linkTransport (h₁.trans h₂) A := by
  subst h₁ h₂
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem siteTransport_siteTransport (h₁ : M = M') (h₂ : M' = M'') (χ : (ι → ZMod M) → ℝ) :
    siteTransport h₂ (siteTransport h₁ χ) = siteTransport (h₁.trans h₂) χ := by
  subst h₁ h₂
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- `linkTransport` in coordinates: the relabelled field at `(x, μ)` is the field at the site
`x` read in `ZMod M` (`ZMod.ringEquivCongr`). -/
theorem linkTransport_apply (h : M = M') (A : LatticeLink (ι → ZMod M) ι → ℝ) (x : ι → ZMod M')
    (μ : ι) : linkTransport h A ⟨x, μ⟩ = A ⟨fun σ ↦ ZMod.ringEquivCongr h.symm (x σ), μ⟩ := by
  subst h
  simp only [linkTransport_self, ZMod.ringEquivCongr_refl_apply]

omit [Fintype ι] [LinearOrder ι] in
theorem siteTransport_apply (h : M = M') (χ : (ι → ZMod M) → ℝ) (x : ι → ZMod M') :
    siteTransport h χ x = χ fun σ ↦ ZMod.ringEquivCongr h.symm (x σ) := by
  subst h
  simp only [siteTransport_self, ZMod.ringEquivCongr_refl_apply]

omit [Fintype ι] in
/-- **The relabelling commutes with the gradient.** -/
theorem gradient_siteTransport (h : M = M') (χ : (ι → ZMod M) → ℝ) :
    gradient (Pi.single · 1) (siteTransport h χ) =
      linkTransport h (gradient (Pi.single · 1) χ) := by
  subst h
  rfl

omit [Fintype ι] in
/-- **The relabelling commutes with the curl.** -/
theorem curl_linkTransport (h : M = M') (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    curl (Pi.single · 1) (linkTransport h A) = plaquetteTransport h (curl (Pi.single · 1) A) := by
  subst h
  rfl

/-- **The relabelling commutes with the divergence.** -/
theorem divergence_linkTransport (h : M = M') (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    divergence (Pi.single · 1) (linkTransport h A) =
      siteTransport h (divergence (Pi.single · 1) A) := by
  subst h
  rfl

/-- The curl pairing is invariant under the relabelling. -/
theorem sum_curl_mul_curl_linkTransport [NeZero M] [NeZero M'] (h : M = M')
    (A A' : LatticeLink (ι → ZMod M) ι → ℝ) :
    ∑ p, curl (Pi.single · 1) (linkTransport h A) p * curl (Pi.single · 1) (linkTransport h A') p =
      ∑ p, curl (Pi.single · 1) A p * curl (Pi.single · 1) A' p := by
  subst h
  rfl

/-- The divergence pairing of the Landau gauge under the relabelling. -/
theorem sum_divergence_mul_linkTransport [NeZero M] [NeZero M'] (h : M = M')
    (A : LatticeLink (ι → ZMod M) ι → ℝ) (χ : (ι → ZMod M') → ℝ) :
    ∑ x, divergence (Pi.single · 1) (linkTransport h A) x *
        divergence (Pi.single · 1) (gradient (Pi.single · 1) χ) x =
      ∑ x, divergence (Pi.single · 1) A x *
        divergence (Pi.single · 1) (gradient (Pi.single · 1) (siteTransport h.symm χ)) x := by
  subst h
  rfl

theorem torusSiteAverage_siteTransport {L : ℕ} (h : M = M') (χ : (ι → ZMod (L * M)) → ℝ) :
    torusSiteAverage L M' (siteTransport (congrArg (L * ·) h) χ) =
      siteTransport h (torusSiteAverage L M χ) := by
  subst h
  rfl

end Transport

/-! ### Combinatorics of the blocks -/

section Combinatorics

omit [LinearOrder ι] in
theorem mem_blockOffsets_of_odd [DecidableEq ι] {L : ℕ} (hL : Odd L) {n : ι → ℤ} :
    n ∈ blockOffsets L ↔ ∀ σ, -((L / 2 : ℕ) : ℤ) ≤ n σ ∧ n σ ≤ (L / 2 : ℕ) := by
  rw [mem_blockOffsets]
  obtain ⟨h, rfl⟩ := hL
  have e : (2 * h + 1) / 2 = h := by omega
  rw [e]
  push_cast
  exact forall_congr' fun σ ↦ and_congr_right fun _ ↦ by constructor <;> intro <;> omega

/-- The `b`-step segments from the `a` consecutive multiples of `b` concatenate:
`∑_{j < a} ∑_{i < b} f (b j + i) = ∑_{t < a b} f t`. -/
theorem sum_range_sum_range_mul_add {R : Type*} [AddCommMonoid R] (f : ℕ → R) (a b : ℕ) :
    ∑ j ∈ range a, ∑ i ∈ range b, f (b * j + i) = ∑ t ∈ range (a * b), f t := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, add_mul, one_mul, sum_range_add, mul_comm b a]

end Combinatorics

/-! ### Sites with integer coordinates -/

section IntSites

variable {M : ℕ}

omit [LinearOrder ι] in
theorem intCast_add_sum_zsmul [DecidableEq ι] (Y n : ι → ℤ) :
    (fun σ ↦ (Y σ : ZMod M)) + ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod M) =
      fun σ ↦ ((Y σ + n σ : ℤ) : ZMod M) := by
  rw [sum_zsmul_single_one]
  funext σ
  simp

omit [Fintype ι] [LinearOrder ι] in
theorem intCast_add_nsmul_single [DecidableEq ι] (Y : ι → ℤ) (i : ℕ) (μ : ι) :
    (fun σ ↦ (Y σ : ZMod M)) + i • (Pi.single μ 1 : ι → ZMod M) =
      fun σ ↦ ((Y σ + i * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod M) := by
  funext σ
  by_cases hσ : σ = μ
  · subst hσ; simp
  · simp [hσ]

omit [Fintype ι] [LinearOrder ι] in
theorem torusBlockCenter_eq_intCast (L N : ℕ) (z : ι → ZMod N) :
    torusBlockCenter L N z = fun σ ↦ (((L * (z σ).val + L / 2 : ℕ) : ℤ) : ZMod (L * N)) := by
  funext σ
  simp only [torusBlockCenter, Int.cast_natCast]

omit [Fintype ι] [LinearOrder ι] in
/-- The block centre of a site with integer coordinates `Y` has integer coordinates
`L Y + ⌊L/2⌋`. -/
theorem torusBlockCenter_intCast [NeZero M] (L : ℕ) (Y : ι → ℤ) :
    torusBlockCenter L M (fun σ ↦ (Y σ : ZMod M)) =
      fun σ ↦ (((L : ℤ) * Y σ + (L / 2 : ℕ) : ℤ) : ZMod (L * M)) := by
  funext σ
  have hd : ((M : ℕ) : ℤ) ∣ Y σ - ((Y σ : ZMod M).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp
  have hd' : ((L * M : ℕ) : ℤ) ∣ (L : ℤ) * Y σ - (L : ℤ) * ((Y σ : ZMod M).val : ℤ) := by
    rw [← mul_sub]
    push_cast
    exact mul_dvd_mul_left _ hd
  have key := (ZMod.intCast_eq_intCast_iff_dvd_sub ((L : ℤ) * ((Y σ : ZMod M).val : ℤ))
    ((L : ℤ) * Y σ) (L * M)).2 hd'
  simp only [Int.cast_mul, Int.cast_natCast] at key
  simp only [torusBlockCenter, Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, key]

end IntSites

/-! ### Averages along an equality of sides, and of side `1` -/

section Sides

variable {a N : ℕ}

/-- The straight-line average along an equality of block sides. -/
theorem torusLineAverage_congr_left {a' : ℕ} (h : a = a')
    (A : LatticeLink (ι → ZMod (a * N)) ι → ℝ) :
    torusLineAverage a N A = torusLineAverage a' N (linkTransport (congrArg (· * N) h) A) := by
  subst h
  rfl

/-- The scalar average along an equality of block sides. -/
theorem torusSiteAverage_congr_left {a' : ℕ} (h : a = a') (χ : (ι → ZMod (a * N)) → ℝ) :
    torusSiteAverage a N χ = torusSiteAverage a' N (siteTransport (congrArg (· * N) h) χ) := by
  subst h
  rfl

omit [LinearOrder ι] in
theorem blockOffsets_one [DecidableEq ι] : blockOffsets (ι := ι) 1 = {0} := by
  ext n
  rw [mem_blockOffsets, mem_singleton]
  constructor
  · intro hn
    funext σ
    have := hn σ
    simp only [Nat.reduceDiv, CharP.cast_eq_zero, neg_zero, Nat.cast_one, sub_zero] at this
    simp only [Pi.zero_apply]
    omega
  · rintro rfl σ
    simp

omit [Fintype ι] [LinearOrder ι] in
/-- The block centre of side `1` is the relabelling. -/
theorem torusBlockCenter_one [NeZero N] (z : ι → ZMod N) :
    torusBlockCenter 1 N z = fun σ ↦ ZMod.ringEquivCongr (one_mul N).symm (z σ) := by
  funext σ
  conv_rhs => rw [← ZMod.natCast_zmod_val (z σ)]
  rw [map_natCast]
  simp only [torusBlockCenter, one_mul, Nat.reduceDiv, add_zero]

/-- The straight-line average of side `1` is the relabelling. -/
theorem torusLineAverage_one [NeZero N] (A : LatticeLink (ι → ZMod (1 * N)) ι → ℝ) :
    torusLineAverage 1 N A = linkTransport (one_mul N) A := by
  ext ⟨z, μ⟩
  rw [torusLineAverage_apply, blockOffsets_one, sum_singleton, pathSum_replicate,
    linkTransport_apply, ← torusBlockCenter_one]
  simp only [Nat.cast_one, one_pow, inv_one, one_mul, sum_range_one, zero_smul, Pi.zero_apply,
    sum_const_zero, add_zero]

/-- The scalar average of side `1` is the relabelling. -/
theorem torusSiteAverage_one [NeZero N] (χ : (ι → ZMod (1 * N)) → ℝ) :
    torusSiteAverage 1 N χ = siteTransport (one_mul N) χ := by
  funext z
  rw [torusSiteAverage_apply, blockOffsets_one, sum_singleton, siteTransport_apply,
    ← torusBlockCenter_one]
  simp only [Nat.cast_one, one_pow, inv_one, one_mul, Pi.zero_apply, zero_smul, sum_const_zero,
    add_zero]

end Sides

/-! ### The `k`-step scalar averages -/

section Iterate

variable {L : ℕ}

/-- **`Q_{k+1} = Q Q_k` for potentials**, via `L^{k+1} N = L^k (L N)`. -/
theorem iterSiteAverage_succ_eq {N : ℕ} [NeZero N] (k : ℕ)
    (χ : (ι → ZMod (towerSize L N (k + 1))) → ℝ) :
    iterSiteAverage L N (k + 1) χ =
      torusSiteAverage L N (iterSiteAverage L (L * N) k (siteTransport (towerSize_succ' k) χ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := torusSiteAverage_siteTransport (L := L) (towerSize_succ' (L := L) (N := N) k)
      (χ : (ι → ZMod (L * towerSize L N (k + 1))) → ℝ)
    change iterSiteAverage L N (k + 1) (torusSiteAverage L (towerSize L N (k + 1)) χ) = _
    rw [ih, ← e]
    rfl

end Iterate

end LatticeGauge.Abelian
