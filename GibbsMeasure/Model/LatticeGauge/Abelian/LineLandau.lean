/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AveragedComplex
public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive

/-!
# Straight-line averages and their Landau minimiser

On the torus `(ℤ/L^k N)^ι` blocked `k` times down to `(ℤ/N)^ι` (`torusSize`), the straight-line
averages are one object at three degrees:

* `torusSiteAverage L N`: the block mean of a potential, `L^{-d} ∑_{x ∈ block z} χ(x)`;
* `torusLineAverage L N` (`LatticeGauge.Abelian.LineAverage`): the block mean of the sums of a
  field along the straight paths of `L` steps;
* `torusPlaquetteAverage L N`: the block mean of the sums of a plaquette field over the `L × L`
  squares;

and `iterSiteAverage`, `iterLineAverage`, `iterPlaquetteAverage` are their `k`-fold composites.
They satisfy `Q ∇ = ∇ Q` (`iterLineAverage_gradient`), `d Q = Q^{(2)} d`
(`curl_iterLineAverage`), preserve constants (`iterSiteAverage_const`,
`iterLineAverage_dirConst`), are onto (`iterLineAverage_surjective`,
`iterSiteAverage_surjective`), and a closed field with `Q_k A = 0` is `∇ φ` with `Q_k φ = 0`
(`exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero`). With the divergence
`divergence`, the adjoint of the gradient (`sum_gradient_mul`), these make the straight-line
averages an averaged complex (`isAveragedComplex_iterLineAverage`), so the Landau gauge of
`GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AveragedComplex` applies.

## Main definitions

* `IsLineLandauGauge L N k A`: `δ A ⊥ Δ (ker Q_k)`, `Δ = δ ∇`.
* `lineLandauMinimizer L N k`: the linear map `H_k` from the coarse fields to the fine fields.

## Main statements

* `iterLineAverage_lineLandauMinimizer`: `Q_k H_k = 1`; `lineLandauMinimizer_zero`: `H_0 = 1`.
* `isLeast_lineLandauMinimizer`: `H_k B` minimises `‖curl A‖²` on `{Q_k A = B}`;
  `minimizers_eq_lineLandauMinimizer`: the minimisers are `H_k B + ∇ χ`, `Q_k χ = 0`.
* `eq_lineLandauMinimizer_iff`: `H_k B` is the unique minimiser in the Landau gauge.
* `eq_lineLandauMinimizer_iff_forall`, `eq_lineLandauMinimizer_iff_euler`: the Euler system,
  weak and in range form.
* `lineLandauMinimizer_dirConst`, `curl_lineLandauMinimizer_eq_zero`: `H_k` preserves constant
  and closed fields.
* `pow_mul_sum_sq_curl_lineLandauMinimizer_le`:
  `L ^ (4 k) ‖curl H_k B‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`, uniformly in `k`; hence
  the coarse form `Δ_k = (curl H_k)ᵀ curl H_k` is bounded, `L ^ (4 k) ⟨B, Δ_k B⟩ ≤
  16 d (π / 2) ^ (2 d + 4) L ^ (d k) ‖B‖²` (`pow_mul_sum_sq_curl_lineLandauMinimizer_le_sum_sq`).
* `pow_mul_sum_sq_torusPlaquetteAverage_le`, `pow_mul_sum_sq_iterPlaquetteAverage_le`: the
  plaquette averages contract, `L ^ (d k) ‖Q_k^{(2)} F‖² ≤ L ^ (4 k) ‖F‖²`.
* **One Landau object** (`exists_lineLandauMinimizer_one_eq_add`): for one block step the
  straight-line minimiser `H_1 B` is the Landau minimiser of the double-contour block average
  (the averaged complex `isAveragedComplex_blockAverageMatrix`, equal to CMP 95's
  `G Q* (Q G Q*)⁻¹` by `constrainedMinimizer_landauForm_eq_landauMinimizer`) plus a gradient, via
  `torusBlockAverage = torusLineAverage - ∇ contourPotential`; the two effective forms agree
  (`sum_sq_curl_lineLandauMinimizer_one_eq`).
-/

@[expose] public section

open Finset Function Matrix ZMod

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **A field with zero gradient on the torus is constant.** -/
theorem eq_of_gradient_eq_zero [Finite ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {χ : (ι → ZMod M) → ℝ} (h : gradient (Pi.single · 1) χ = 0) (x : ι → ZMod M) :
    χ x = χ 0 := by
  have := Fintype.ofFinite ι
  have hstep : ∀ (y : ι → ZMod M) (μ : ι) (t : ℕ), χ (y + t • Pi.single μ 1) = χ y := by
    intro y μ t
    induction t with
    | zero => simp
    | succ t ih =>
      have := congrFun h ⟨y + t • Pi.single μ 1, μ⟩
      rw [gradient_apply, Pi.zero_apply, sub_eq_zero] at this
      rw [succ_nsmul, ← add_assoc]
      simp only [LatticeLink.target] at this
      rw [this, ih]
  have hsum : ∀ s : Finset ι, χ (∑ ν ∈ s, (x ν).val • (Pi.single ν 1 : ι → ZMod M)) = χ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert ν s hν ih => rw [sum_insert hν, add_comm, hstep, ih]
  have hx : x = ∑ ν, (x ν).val • (Pi.single ν 1 : ι → ZMod M) := by
    ext μ
    rw [Finset.sum_apply, Fintype.sum_eq_single μ fun ν hν ↦ by
      simp [Pi.single_eq_of_ne' hν]]
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact hsum univ

section OneStep

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The scalar block average** `Q λ (z) = L^{-d} ∑_{x ∈ block z} λ(x)`. -/
noncomputable def torusSiteAverage : ((ι → ZMod (L * N)) → ℝ) →ₗ[ℝ] (ι → ZMod N) → ℝ where
  toFun χ z := ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
    χ (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1)
  map_add' χ χ' := by
    ext z
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r χ := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring

omit [NeZero L] [NeZero N] in
theorem torusSiteAverage_apply (χ : (ι → ZMod (L * N)) → ℝ) (z : ι → ZMod N) :
    torusSiteAverage L N χ z = ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      χ (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1) := rfl

omit [NeZero N] in
theorem sum_blockOffsets_inv_pow (c : ℝ) :
    ∑ _n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ * c = c := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [sum_const, card_blockOffsets, nsmul_eq_mul]
  push_cast
  field_simp

omit [NeZero N] in
/-- The scalar average preserves constants. -/
theorem torusSiteAverage_const (c : ℝ) :
    torusSiteAverage (ι := ι) L N (fun _ ↦ c) = fun _ ↦ c := by
  funext z
  exact sum_blockOffsets_inv_pow c

/-- The scalar average inverts the lift `λ ∘ ⌊· / L⌋` of a coarse field. -/
theorem torusSiteAverage_comp_torusBlockIndex (χ : (ι → ZMod N) → ℝ) :
    torusSiteAverage (ι := ι) L N (χ ∘ torusBlockIndex L N) = χ := by
  funext z
  rw [torusSiteAverage_apply]
  calc ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (χ ∘ torusBlockIndex L N) (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1)
      = ∑ _n ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ * χ z :=
        sum_congr rfl fun n hn ↦ by
          rw [Function.comp_apply, sum_zsmul_single_one,
            (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hn)).1]
    _ = χ z := sum_blockOffsets_inv_pow _

/-- **The straight-line average of a gradient is the gradient of the scalar average**:
`Q (∇ χ) = ∇ (Q χ)`. -/
theorem torusLineAverage_gradient (χ : (ι → ZMod (L * N)) → ℝ) :
    torusLineAverage L N (gradient (Pi.single · 1) χ) =
      gradient (Pi.single · 1) (torusSiteAverage L N χ) := by
  ext ⟨z, μ⟩
  rw [torusLineAverage_apply, gradient_apply, torusSiteAverage_apply, torusSiteAverage_apply]
  simp only [LatticeLink.target_mk, pathSum_gradient, pathEnd_replicate,
    torusBlockCenter_add_single, mul_sub, sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [add_right_comm]

/-- **The straight-line average is onto**: the face field is a right inverse. -/
theorem torusLineAverage_faceField (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    torusLineAverage L N (faceField L N B) = B := by
  have h := torusBlockAverage_eq_torusLineAverage_sub_gradient (faceField L N B)
  have h0 : contourPotential L N (faceField L N B) = 0 := by
    funext z
    simp only [contourPotential, Pi.zero_apply]
    refine sum_eq_zero fun n hn ↦ ?_
    rw [sum_eq_zero fun Γ hΓ ↦ by rw [pathSum_faceField_of_mem_contourFamily B z hn hΓ, mul_zero],
      mul_zero]
  rw [h0, map_zero, sub_zero, torusBlockAverage_faceField] at h
  exact h.symm

variable (L N) in
/-- **The plaquette average**: on the coarse plaquette `(z; μν)`, the block average of the sums
over the `L × L` squares. -/
noncomputable def torusPlaquetteAverage :
    (LatticePlaquette (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ] LatticePlaquette (ι → ZMod N) ι → ℝ where
  toFun F p := ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ s ∈ range L, ∑ t ∈ range L,
      F ⟨torusBlockCenter L N p.site + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single p.dir1 1 +
        t • Pi.single p.dir2 1, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  map_add' F F' := by
    ext p
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' r F := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun n _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ by ring

/-- **`d Q = Q^{(2)} d`**: the curl of the straight-line average is the plaquette average of the
curl. -/
theorem curl_torusLineAverage_eq (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    curl (Pi.single · 1) (torusLineAverage L N A) =
      torusPlaquetteAverage L N (curl (Pi.single · 1) A) := by
  ext ⟨z, μ, ν, h⟩
  rw [curl_torusLineAverage A z h]
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem gradient_const {X : Type*} [AddCommGroup X] (e : ι → X) (c : ℝ) :
    gradient e (fun _ : X ↦ c) = 0 := by
  ext l
  simp [gradient_apply]

/-- **A closed field with zero straight-line average is a gradient** of a potential with zero
scalar average. -/
theorem exists_eq_gradient_of_curl_eq_zero_of_torusLineAverage_eq_zero
    {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hA : curl (Pi.single · 1) A = 0)
    (hQ : torusLineAverage L N A = 0) :
    ∃ φ : (ι → ZMod (L * N)) → ℝ, torusSiteAverage L N φ = 0 ∧
      A = gradient (Pi.single · 1) φ := by
  set Φ := contourPotential L N A
  set A' := A + gradient (Pi.single · 1) (Φ ∘ torusBlockIndex L N)
  have hidx : Φ ∘ torusBlockIndex L N ∘ torusBlockCenter L N = Φ :=
    funext fun z ↦ by simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter]
  have hQ' : torusBlockAverage L N A' = 0 := by
    rw [map_add, torusBlockAverage_gradient, comp_assoc, hidx,
      torusBlockAverage_eq_torusLineAverage_sub_gradient, hQ, zero_sub, neg_add_cancel]
  have hA' : curl (Pi.single · 1) A' = 0 := by rw [map_add, hA, curl_gradient, add_zero]
  obtain ⟨φ, -, hφ⟩ := exists_eq_gradient_of_curl_eq_zero hA' hQ'
  set φ' := φ - Φ ∘ torusBlockIndex L N
  have hAφ : A = gradient (Pi.single · 1) φ' := by
    rw [map_sub, ← hφ]
    simp only [A']
    abel
  have hc : gradient (Pi.single · 1) (torusSiteAverage L N φ') = 0 := by
    rw [← torusLineAverage_gradient, ← hAφ, hQ]
  have hconst := eq_of_gradient_eq_zero hc
  refine ⟨φ' - fun _ ↦ torusSiteAverage L N φ' 0, ?_, ?_⟩
  · rw [map_sub, torusSiteAverage_const]
    funext z
    simp [hconst z]
  · rw [map_sub, gradient_const, sub_zero, hAφ]

omit [NeZero N] in
/-- The straight-line average of a field constant along each direction multiplies it by `L`. -/
theorem torusLineAverage_dirConst (f : ι → ℝ) :
    torusLineAverage L N (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ f l.dir) =
      fun c ↦ L * f c.dir := by
  funext c
  rw [torusLineAverage_apply]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  simp only [pathSum_replicate, sum_const, card_range, nsmul_eq_mul, card_blockOffsets]
  push_cast
  field_simp

end OneStep

/-! ### `k` steps -/

section Iterate

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The straight-line average after `k` steps** `Q_k`, from `(ℤ/L^k N)^ι` to `(ℤ/N)^ι`. -/
noncomputable def iterLineAverage : (k : ℕ) →
    (LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod N) ι → ℝ
  | 0 => LinearMap.id
  | k + 1 => (iterLineAverage k).comp (torusLineAverage L (torusSize L N k))

variable (L N) in
/-- **The scalar average after `k` steps**. -/
noncomputable def iterSiteAverage : (k : ℕ) →
    ((ι → ZMod (torusSize L N k)) → ℝ) →ₗ[ℝ] (ι → ZMod N) → ℝ
  | 0 => LinearMap.id
  | k + 1 => (iterSiteAverage k).comp (torusSiteAverage L (torusSize L N k))

variable (L N) in
/-- **The plaquette average after `k` steps**. -/
noncomputable def iterPlaquetteAverage : (k : ℕ) →
    (LatticePlaquette (ι → ZMod (torusSize L N k)) ι → ℝ) →ₗ[ℝ]
      LatticePlaquette (ι → ZMod N) ι → ℝ
  | 0 => LinearMap.id
  | k + 1 => (iterPlaquetteAverage k).comp (torusPlaquetteAverage L (torusSize L N k))

/-- `Q_k ∇ = ∇ Q_k`. -/
theorem iterLineAverage_gradient (k : ℕ) (χ : (ι → ZMod (torusSize L N k)) → ℝ) :
    iterLineAverage L N k (gradient (Pi.single · 1) χ) =
      gradient (Pi.single · 1) (iterSiteAverage L N k χ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := torusLineAverage_gradient (ι := ι) (L := L) (N := torusSize L N k) χ
    exact (congrArg (iterLineAverage L N k) h).trans (ih _)

/-- `d Q_k = Q_k^{(2)} d`. -/
theorem curl_iterLineAverage (k : ℕ) (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    curl (Pi.single · 1) (iterLineAverage L N k A) =
      iterPlaquetteAverage L N k (curl (Pi.single · 1) A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := curl_torusLineAverage_eq (ι := ι) (L := L) (N := torusSize L N k) A
    exact (ih _).trans (congrArg (iterPlaquetteAverage L N k) h)

omit [NeZero N] in
/-- The scalar average after `k` steps preserves constants. -/
theorem iterSiteAverage_const (k : ℕ) (c : ℝ) :
    iterSiteAverage (ι := ι) L N k (fun _ ↦ c) = fun _ ↦ c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := torusSiteAverage_const (ι := ι) (L := L) (N := torusSize L N k) c
    exact (congrArg (iterSiteAverage L N k) h).trans ih

/-- **`Q_k` is onto**. -/
theorem iterLineAverage_surjective (k : ℕ) :
    Surjective (iterLineAverage (ι := ι) L N k) := by
  induction k with
  | zero => exact fun B ↦ ⟨B, rfl⟩
  | succ k ih =>
    intro B
    obtain ⟨A, hA⟩ := ih B
    exact ⟨faceField L (torusSize L N k) A, (congrArg (iterLineAverage L N k)
      (torusLineAverage_faceField (ι := ι) (L := L) (N := torusSize L N k) A)).trans hA⟩

omit [NeZero N] in
/-- `Q_k` of the field `L^{-k} f(μ)` is `f(μ)`. -/
theorem iterLineAverage_dirConst (k : ℕ) (f : ι → ℝ) :
    iterLineAverage L N k
        (fun l : LatticeLink (ι → ZMod (torusSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * f l.dir) =
      fun c ↦ f c.dir := by
  induction k generalizing f with
  | zero =>
    funext c
    change ((L : ℝ) ^ 0)⁻¹ * f c.dir = f c.dir
    simp
  | succ k ih =>
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have h := torusLineAverage_dirConst (ι := ι) (L := L) (N := torusSize L N k)
      (fun μ ↦ ((L : ℝ) ^ (k + 1))⁻¹ * f μ)
    have h' : (fun c : LatticeLink (ι → ZMod (torusSize L N k)) ι ↦
        (L : ℝ) * (((L : ℝ) ^ (k + 1))⁻¹ * f c.dir)) =
        fun c ↦ ((L : ℝ) ^ k)⁻¹ * f c.dir := by
      funext c
      field_simp
      ring
    exact (congrArg (iterLineAverage L N k) (h.trans h')).trans (ih f)

/-- **A closed field with zero `k`-step average is a gradient** of a potential with zero
`k`-step scalar average. -/
theorem exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero (k : ℕ)
    {A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ} (hA : curl (Pi.single · 1) A = 0)
    (hQ : iterLineAverage L N k A = 0) :
    ∃ φ : (ι → ZMod (torusSize L N k)) → ℝ, iterSiteAverage L N k φ = 0 ∧
      A = gradient (Pi.single · 1) φ := by
  induction k with
  | zero => exact ⟨0, rfl, by rw [map_zero]; exact hQ⟩
  | succ k ih =>
    revert A
    change ∀ {A : LatticeLink (ι → ZMod (L * torusSize L N k)) ι → ℝ},
      curl (Pi.single · 1) A = 0 → iterLineAverage L N k (torusLineAverage L _ A) = 0 →
      ∃ φ : (ι → ZMod (L * torusSize L N k)) → ℝ,
        iterSiteAverage L N k (torusSiteAverage L _ φ) = 0 ∧ A = gradient (Pi.single · 1) φ
    intro A hA hQ
    set A₁ := torusLineAverage L (torusSize L N k) A
    have hA₁ : curl (Pi.single · 1) A₁ = 0 := by
      rw [curl_torusLineAverage_eq, hA, map_zero]
    obtain ⟨φ₁, hφ₁, hA₁φ⟩ := ih hA₁ hQ
    set ψ : (ι → ZMod (L * torusSize L N k)) → ℝ := φ₁ ∘ torusBlockIndex L (torusSize L N k)
    have hψ : torusSiteAverage L (torusSize L N k) ψ = φ₁ :=
      torusSiteAverage_comp_torusBlockIndex φ₁
    set A₂ : LatticeLink (ι → ZMod (L * torusSize L N k)) ι → ℝ := A - gradient (Pi.single · 1) ψ
    have hA₂ : curl (Pi.single · 1) A₂ = 0 := by
      rw [map_sub, curl_gradient, sub_zero]
      exact hA
    have hQ₂ : torusLineAverage L (torusSize L N k) A₂ = 0 := by
      rw [map_sub, torusLineAverage_gradient, hψ, ← hA₁φ, sub_self]
    obtain ⟨φ₂, hφ₂, hA₂φ⟩ := exists_eq_gradient_of_curl_eq_zero_of_torusLineAverage_eq_zero hA₂ hQ₂
    refine ⟨φ₂ + ψ, ?_, ?_⟩
    · rw [map_add, hφ₂, hψ, zero_add, hφ₁]
    · rw [map_add, ← hA₂φ]
      simp only [A₂]
      abel

/-- **The scalar average after `k` steps is onto**: `χ ↦ χ ∘ ⌊· / L^k⌋` is a right inverse. -/
theorem iterSiteAverage_surjective (k : ℕ) :
    Surjective (iterSiteAverage (ι := ι) L N k) := by
  induction k with
  | zero => exact fun χ ↦ ⟨χ, rfl⟩
  | succ k ih =>
    intro χ
    obtain ⟨φ, hφ⟩ := ih χ
    exact ⟨φ ∘ torusBlockIndex L (torusSize L N k), (congrArg (iterSiteAverage L N k)
      (torusSiteAverage_comp_torusBlockIndex (ι := ι) (L := L) (N := torusSize L N k) φ)).trans
        hφ⟩

/-- **`k` straight-line averages of a plane-wave field**: the coarse plane-wave field with the
coefficients multiplied by the symbol `σ_k = iterLineSymbol k`. -/
theorem iterLineAverage_planeWaveField (k : ℕ) (c : (ι → ZMod N) → ι → ℂ) :
    iterLineAverage L N k (planeWaveField L N k c) =
      fun l ↦ (∑ q, c q l.dir * iterLineSymbol L N k q l.dir * torusChar N q l.site).re := by
  induction k generalizing c with
  | zero =>
    ext l
    simp only [iterLineSymbol, range_zero, prod_empty, mul_one]
    change planeWaveField L N 0 c l = _
    simp only [planeWaveField, torusChar_iterMinimalLift_zero]
  | succ k ih =>
    change iterLineAverage L N k (torusLineAverage L (torusSize L N k)
      (planeWaveField L N (k + 1) c)) = _
    rw [torusLineAverage_planeWaveField, ih]
    funext l
    congr 1
    refine sum_congr rfl fun q _ ↦ ?_
    rw [iterLineSymbol, iterLineSymbol, prod_range_succ]
    ring

/-- **`k` straight-line averages of the plane-wave extension give back `B`.** -/
theorem iterLineAverage_planeWaveExtension (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    iterLineAverage L N k (planeWaveExtension L N k B) = B := by
  rw [planeWaveExtension, iterLineAverage_planeWaveField]
  funext ⟨z, μ⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← Complex.ofReal_re (B ⟨z, μ⟩)]
  congr 1
  calc _ = ∑ q, ((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ((∑ y, star (torusChar N q y) * (B ⟨y, μ⟩ : ℂ)) * torusChar N q z) :=
        sum_congr rfl fun q _ ↦ by
          have := iterLineSymbol_ne_zero (L := L) (N := N) k q μ
          field_simp
    _ = (B ⟨z, μ⟩ : ℂ) := by
        rw [← mul_sum, sum_fourierCoeff_mul_torusChar (fun y ↦ (B ⟨y, μ⟩ : ℂ)) z]
        field_simp

end Iterate

/-! ### The divergence -/

section Divergence

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The divergence** `(δ A)(x) = ∑_μ (A(x - e_μ, μ) - A(x, μ))`, the adjoint of the gradient
(`sum_gradient_mul`). -/
def divergence : (LatticeLink X ι → ℝ) →ₗ[ℝ] X → ℝ where
  toFun A x := ∑ μ, (A ⟨x - e μ, μ⟩ - A ⟨x, μ⟩)
  map_add' A A' := by
    ext x
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun μ _ ↦ by ring
  map_smul' r A := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun μ _ ↦ by ring

omit [LinearOrder ι] in
theorem divergence_apply (A : LatticeLink X ι → ℝ) (x : X) :
    divergence e A x = ∑ μ, (A ⟨x - e μ, μ⟩ - A ⟨x, μ⟩) :=
  rfl

omit [LinearOrder ι] in
/-- **The divergence is the adjoint of the gradient**: `⟨∇ χ, A⟩ = ⟨χ, δ A⟩`. -/
theorem sum_gradient_mul [Fintype X] (χ : X → ℝ) (A : LatticeLink X ι → ℝ) :
    ∑ l, gradient e χ l * A l = ∑ x, χ x * divergence e A x := by
  have h₁ (μ : ι) : ∑ x, χ (x + e μ) * A ⟨x, μ⟩ = ∑ x, χ x * A ⟨x - e μ, μ⟩ :=
    Fintype.sum_equiv (Equiv.addRight (e μ)) _ _ fun x ↦ by simp
  calc ∑ l, gradient e χ l * A l = ∑ μ, ∑ x, (χ (x + e μ) * A ⟨x, μ⟩ - χ x * A ⟨x, μ⟩) := by
        rw [sum_latticeLink_eq]
        simp only [gradient_apply, LatticeLink.target_mk, sub_mul]
    _ = ∑ μ, ∑ x, (χ x * A ⟨x - e μ, μ⟩ - χ x * A ⟨x, μ⟩) :=
        sum_congr rfl fun μ _ ↦ by rw [sum_sub_distrib, sum_sub_distrib, h₁]
    _ = ∑ x, χ x * divergence e A x := by
        rw [sum_comm]
        simp only [divergence_apply, mul_sum, mul_sub]

omit [LinearOrder ι] in
/-- The transpose of the gradient matrix is the divergence. -/
theorem transpose_toMatrix'_gradient_mulVec [Fintype X] [DecidableEq X]
    (A : LatticeLink X ι → ℝ) :
    (LinearMap.toMatrix' (gradient e))ᵀ *ᵥ A = divergence e A := by
  ext x
  simp only [mulVec, dotProduct, transpose_apply, LinearMap.toMatrix'_apply]
  rw [sum_gradient_mul, Fintype.sum_eq_single x fun y hy ↦ by
    rw [Pi.single_eq_of_ne hy, zero_mul], Pi.single_eq_same, one_mul]

omit [LinearOrder ι] in
/-- The divergence of a field constant along each direction vanishes. -/
theorem divergence_dirConst (f : ι → ℝ) :
    divergence e (fun l : LatticeLink X ι ↦ f l.dir) = 0 := by
  ext x
  simp [divergence_apply]

end Divergence

omit [Fintype ι] in
/-- The curl of a field constant along each direction vanishes. -/
theorem curl_dirConst {X : Type*} [AddCommGroup X] (e : ι → X) (f : ι → ℝ) :
    curl e (fun l : LatticeLink X ι ↦ f l.dir) = 0 := by
  ext p
  simp only [curl_apply, Pi.zero_apply]
  ring

/-! ### The Landau minimiser of the straight-line average -/

section Minimizer

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem injective_vecMul_toMatrix' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {f : (n → ℝ) →ₗ[ℝ] m → ℝ} (hf : Surjective f) :
    Injective (LinearMap.toMatrix' f).vecMul := fun v w hvw ↦ by
  classical
  have hs : Surjective (LinearMap.toMatrix' f).mulVec := fun b ↦
    (hf b).imp fun x hx ↦ by rw [LinearMap.toMatrix'_mulVec, hx]
  obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1 hs
  have := congrArg (· ᵥ* R) hvw
  simpa [vecMul_vecMul, hR] using this

/-- **The straight-line averages form an averaged complex** with the gradient and the curl:
`d ∇ = 0`, `Q_k ∇ = ∇ Q_k`, a closed field with `Q_k A = 0` is `∇ χ` with `Q_k χ = 0`, a potential
with `∇ χ = 0` and `Q_k χ = 0` vanishes, and `Q_k` is onto. -/
theorem isAveragedComplex_iterLineAverage (k : ℕ) :
    IsAveragedComplex (curlMatrix ι (torusSize L N k))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (Pi.single · 1)))
      (LinearMap.toMatrix' (iterLineAverage L N k)) (LinearMap.toMatrix' (iterSiteAverage L N k))
    where
  mul_eq_zero := by
    rw [curlMatrix, ← LinearMap.toMatrix'_comp]
    exact (congrArg LinearMap.toMatrix' (LinearMap.ext fun χ ↦ curl_gradient χ)).trans
      (map_zero _)
  mulVec_mulVec_eq_zero χ hχ := by
    rw [LinearMap.toMatrix'_mulVec] at hχ
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, iterLineAverage_gradient, hχ,
      map_zero]
  exists_eq A hA hQ := by
    rw [curlMatrix_mulVec] at hA
    rw [LinearMap.toMatrix'_mulVec] at hQ
    obtain ⟨φ, hφ, rfl⟩ := exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero k hA hQ
    exact ⟨φ, by rw [LinearMap.toMatrix'_mulVec, hφ], LinearMap.toMatrix'_mulVec _ _⟩
  eq_zero χ hG hQ := by
    rw [LinearMap.toMatrix'_mulVec] at hG hQ
    have hc : χ = fun _ ↦ χ 0 := funext (eq_of_gradient_eq_zero hG)
    rw [hc, iterSiteAverage_const] at hQ
    rw [hc, congrFun hQ 0]
    rfl
  injective_vecMul := injective_vecMul_toMatrix' (iterLineAverage_surjective k)

variable (L N) in
/-- **The Landau minimiser of the `k`-step straight-line average** `H_k`: the minimiser of
`‖curl A‖²` on `{Q_k A = B}` in the Landau gauge `δ A ⊥ Δ (ker Q_k)`
(`eq_lineLandauMinimizer_iff`). -/
noncomputable def lineLandauMinimizer (k : ℕ) :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ :=
  Matrix.toLin' (landauMinimizer (curlMatrix ι (torusSize L N k))
    (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (Pi.single · 1)))
    (LinearMap.toMatrix' (iterLineAverage L N k)) (LinearMap.toMatrix' (iterSiteAverage L N k)))

variable (L N) in
/-- **The Landau gauge of the `k`-step straight-line average**: `δ A ⊥ Δ χ` for every `χ` with
`Q_k χ = 0`, `Δ = δ ∇`; i.e. the orthogonal projection of `δ A` onto `Δ (ker Q_k)` vanishes. -/
def IsLineLandauGauge (k : ℕ) (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) : Prop :=
  ∀ χ, iterSiteAverage L N k χ = 0 →
    ∑ x, divergence (Pi.single · 1) A x *
      divergence (Pi.single · 1) (gradient (Pi.single · 1) χ) x = 0

theorem isLineLandauGauge_iff (k : ℕ) (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    IsLineLandauGauge L N k A ↔
      ∀ χ, LinearMap.toMatrix' (iterSiteAverage L N k) *ᵥ χ = 0 →
        ((LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (Pi.single · 1)))ᵀ *ᵥ A)
          ⬝ᵥ ((LinearMap.toMatrix' (gradient (Pi.single · 1)))ᵀ *ᵥ
            (LinearMap.toMatrix' (gradient (Pi.single · 1)) *ᵥ χ)) = 0 := by
  simp only [LinearMap.toMatrix'_mulVec, transpose_toMatrix'_gradient_mulVec]
  rfl

theorem lineLandauMinimizer_apply (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L N k B = landauMinimizer (curlMatrix ι (torusSize L N k))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (torusSize L N k)) (Pi.single · 1)))
      (LinearMap.toMatrix' (iterLineAverage L N k))
      (LinearMap.toMatrix' (iterSiteAverage L N k)) *ᵥ B :=
  Matrix.toLin'_apply _ _

/-- **`Q_k H_k = 1`.** -/
theorem iterLineAverage_lineLandauMinimizer (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    iterLineAverage L N k (lineLandauMinimizer L N k B) = B := by
  rw [lineLandauMinimizer_apply, ← LinearMap.toMatrix'_mulVec]
  exact (isAveragedComplex_iterLineAverage k).mulVec_landauMinimizer_mulVec B

/-- **The minimiser is in the Landau gauge.** -/
theorem isLineLandauGauge_lineLandauMinimizer (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLineLandauGauge L N k (lineLandauMinimizer L N k B) := by
  rw [isLineLandauGauge_iff, lineLandauMinimizer_apply]
  exact fun χ hχ ↦ (isAveragedComplex_iterLineAverage k).landau B hχ

theorem dotProduct_curlMatrix_mulVec {M : ℕ} [NeZero M] (A A' : LatticeLink (ι → ZMod M) ι → ℝ) :
    (curlMatrix ι M *ᵥ A) ⬝ᵥ (curlMatrix ι M *ᵥ A') =
      ∑ p, curl (Pi.single · 1) A p * curl (Pi.single · 1) A' p := by
  rw [curlMatrix_mulVec, curlMatrix_mulVec]
  rfl

/-- **The minimiser minimises**: `‖curl H_k B‖²` is the least value of `‖curl A‖²` on
`{Q_k A = B}`. -/
theorem isLeast_lineLandauMinimizer (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun A ↦ ∑ p, curl (Pi.single · 1) A p ^ 2) '' {A | iterLineAverage L N k A = B})
      (∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p ^ 2) := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) k).isLeast B
  refine ⟨⟨_, iterLineAverage_lineLandauMinimizer k B, rfl⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have := h.2 ⟨A, show _ = B by rw [LinearMap.toMatrix'_mulVec]; exact hA, rfl⟩
  simp only [dotProduct_curlMatrix_mulVec, ← lineLandauMinimizer_apply] at this
  simpa only [sq] using this

/-- **The minimisers of `‖curl A‖²` on `{Q_k A = B}`** are `H_k B + ∇ χ`, `Q_k χ = 0`. -/
theorem minimizers_eq_lineLandauMinimizer (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    (iterLineAverage L N k A = B ∧ ∀ A', iterLineAverage L N k A' = B →
        ∑ p, curl (Pi.single · 1) A p ^ 2 ≤ ∑ p, curl (Pi.single · 1) A' p ^ 2) ↔
      ∃ χ, iterSiteAverage L N k χ = 0 ∧
        A = lineLandauMinimizer L N k B + gradient (Pi.single · 1) χ := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) k).minimizers_eq B A
  simp only [LinearMap.toMatrix'_mulVec, dotProduct_curlMatrix_mulVec,
    ← lineLandauMinimizer_apply] at h
  simpa only [sq, Pi.add_def] using h

/-- **`H_k B` is the unique minimiser of `‖curl A‖²` on `{Q_k A = B}` in the Landau gauge.** -/
theorem eq_lineLandauMinimizer_iff (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    A = lineLandauMinimizer L N k B ↔
      iterLineAverage L N k A = B ∧ IsLineLandauGauge L N k A ∧
        ∀ A', iterLineAverage L N k A' = B → IsLineLandauGauge L N k A' →
          ∑ p, curl (Pi.single · 1) A p ^ 2 ≤ ∑ p, curl (Pi.single · 1) A' p ^ 2 := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) k).eq_landauMinimizer_iff B A
  simp only [LinearMap.toMatrix'_mulVec, transpose_toMatrix'_gradient_mulVec, curlMatrix_mulVec,
    ← lineLandauMinimizer_apply, dotProduct] at h
  simpa only [sq, IsLineLandauGauge] using h

/-- **The Euler system**: `A = H_k B` iff `Q_k A = B`, `curl A ⊥ curl (ker Q_k)` and `A` is in
the Landau gauge. -/
theorem eq_lineLandauMinimizer_iff_forall (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    A = lineLandauMinimizer L N k B ↔
      iterLineAverage L N k A = B ∧
        (∀ A', iterLineAverage L N k A' = 0 →
          ∑ p, curl (Pi.single · 1) A p * curl (Pi.single · 1) A' p = 0) ∧
        IsLineLandauGauge L N k A := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) k).eq_landauMinimizer_iff_forall
    B A
  simp only [LinearMap.toMatrix'_mulVec, transpose_toMatrix'_gradient_mulVec, curlMatrix_mulVec,
    ← lineLandauMinimizer_apply, dotProduct] at h
  simpa only [IsLineLandauGauge] using h

/-- **The Euler system in range form**: `A = H_k B` iff `Q_k A = B`, `dᵀ d A ∈ ran Q_kᵀ` and
`δ ∇ δ A ∈ ran Q_kᵀ` on the potentials. -/
theorem eq_lineLandauMinimizer_iff_euler (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    A = lineLandauMinimizer L N k B ↔
      iterLineAverage L N k A = B ∧
        (∃ c, (curlMatrix ι (torusSize L N k))ᵀ *ᵥ curl (Pi.single · 1) A =
          (LinearMap.toMatrix' (iterLineAverage L N k))ᵀ *ᵥ c) ∧
        ∃ μ, divergence (Pi.single · 1)
            (gradient (Pi.single · 1) (divergence (Pi.single · 1) A)) =
          (LinearMap.toMatrix' (iterSiteAverage L N k))ᵀ *ᵥ μ := by
  have h := (isAveragedComplex_iterLineAverage (L := L) (N := N) k).eq_landauMinimizer_iff_euler
    (injective_vecMul_toMatrix' (iterSiteAverage_surjective k)) B A
  simp only [LinearMap.toMatrix'_mulVec, transpose_toMatrix'_gradient_mulVec, curlMatrix_mulVec,
    ← lineLandauMinimizer_apply] at h
  exact h

/-- **`H_0 = 1`.** -/
theorem lineLandauMinimizer_zero : lineLandauMinimizer (ι := ι) L N 0 = LinearMap.id := by
  refine LinearMap.ext fun B ↦ ((eq_lineLandauMinimizer_iff_forall 0 B B).2 ⟨rfl, ?_, ?_⟩).symm
  · intro A' hA'
    change A' = 0 at hA'
    simp [hA']
  · intro χ hχ
    change χ = 0 at hχ
    simp [hχ]

/-- **`H_k` preserves constant fields**: `H_k (f ∘ dir) = L^{-k} f ∘ dir`. -/
theorem lineLandauMinimizer_dirConst (k : ℕ) (f : ι → ℝ) :
    lineLandauMinimizer L N k (fun c ↦ f c.dir) = fun l ↦ ((L : ℝ) ^ k)⁻¹ * f l.dir := by
  refine ((eq_lineLandauMinimizer_iff_forall k _ _).2 ⟨iterLineAverage_dirConst k f, ?_, ?_⟩).symm
  · intro A' _
    rw [curl_dirConst (Pi.single · 1) fun μ ↦ ((L : ℝ) ^ k)⁻¹ * f μ]
    simp
  · intro χ _
    rw [divergence_dirConst (Pi.single · 1) fun μ ↦ ((L : ℝ) ^ k)⁻¹ * f μ]
    simp

/-- **The curvature of the minimiser is bounded by the coarse curvature, uniformly in `k`**:
`L ^ (4 k) ‖curl H_k B‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`. -/
theorem pow_mul_sum_sq_curl_lineLandauMinimizer_le (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p ^ 2 ≤
      (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
        ∑ p, curl (Pi.single · 1) B p ^ 2 := by
  have h := (isLeast_lineLandauMinimizer (L := L) k B).2
    ⟨planeWaveExtension L N k B, iterLineAverage_planeWaveExtension k B, rfl⟩
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (pow_mul_sum_sq_curl_planeWaveExtension_le k B)

/-- **`H_k` preserves closed fields.** -/
theorem curl_lineLandauMinimizer_eq_zero (k : ℕ) {B : LatticeLink (ι → ZMod N) ι → ℝ}
    (hB : curl (Pi.single · 1) B = 0) :
    curl (Pi.single · 1) (lineLandauMinimizer L N k B) = 0 := by
  have h := pow_mul_sum_sq_curl_lineLandauMinimizer_le (L := L) k B
  simp only [hB, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, mul_zero] at h
  have hL : 0 < (L : ℝ) ^ (4 * k) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hS : ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hL) (sum_nonneg fun p _ ↦ sq_nonneg _)
  ext p
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).1 hS p (mem_univ p))

end Minimizer

/-! ### Contraction of the plaquette averages and the bound on the coarse form -/

section CoarseForm

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The plaquette average contracts, in lattice units**:
`L ^ d ‖Q^{(2)} F‖² ≤ L ^ 4 ‖F‖²`. -/
theorem pow_mul_sum_sq_torusPlaquetteAverage_le
    (F : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ∑ p, torusPlaquetteAverage L N F p ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ p, F p ^ 2 := by
  set d := Fintype.card ι
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set c : ℝ := ((L : ℝ) ^ d)⁻¹
  have hcL : c * (L : ℝ) ^ d = 1 := inv_mul_cancel₀ (by positivity)
  set x : LatticePlaquette (ι → ZMod N) ι → (ι → ℤ) → ℕ → ℕ →
      LatticePlaquette (ι → ZMod (L * N)) ι := fun p n s t ↦
    ⟨torusBlockCenter L N p.site + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single p.dir1 1 +
      t • Pi.single p.dir2 1, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  set T : LatticePlaquette (ι → ZMod N) ι → ℝ :=
    fun p ↦ ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) ^ 2
  -- pointwise
  have hpt : ∀ p, (L : ℝ) ^ d * torusPlaquetteAverage L N F p ^ 2 ≤ (L : ℝ) ^ 2 * T p := by
    intro p
    have hQ : torusPlaquetteAverage L N F p =
        c * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) := by
      rw [mul_sum]
      rfl
    have hS : ∀ n, (∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t)) ^ 2 ≤
        (L : ℝ) ^ 2 * ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) ^ 2 := by
      intro n
      calc (∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t)) ^ 2
          ≤ #(range L) * ∑ s ∈ range L, (∑ t ∈ range L, F (x p n s t)) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ #(range L) * ∑ s ∈ range L, (#(range L) * ∑ t ∈ range L, F (x p n s t) ^ 2) := by
            gcongr with s
            exact sq_sum_le_card_mul_sum_sq
        _ = (L : ℝ) ^ 2 * ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) ^ 2 := by
            rw [card_range, ← mul_sum]
            ring
    have hB : (∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t)) ^ 2 ≤
        (L : ℝ) ^ d * ∑ n ∈ blockOffsets L, (L : ℝ) ^ 2 *
          ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) ^ 2 := by
      calc _ ≤ #(blockOffsets L : Finset (ι → ℤ)) *
            ∑ n ∈ blockOffsets L, (∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t)) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ _ := by
            rw [card_blockOffsets]
            push_cast
            gcongr with n
            exact hS n
    rw [hQ, mul_pow]
    calc (L : ℝ) ^ d * (c ^ 2 * (∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
          F (x p n s t)) ^ 2)
        ≤ (L : ℝ) ^ d * (c ^ 2 * ((L : ℝ) ^ d * ∑ n ∈ blockOffsets L, (L : ℝ) ^ 2 *
          ∑ s ∈ range L, ∑ t ∈ range L, F (x p n s t) ^ 2)) := by gcongr
      _ = (c * (L : ℝ) ^ d) ^ 2 * ((L : ℝ) ^ 2 * T p) := by
          simp only [T, ← Finset.mul_sum]
          ring
      _ = (L : ℝ) ^ 2 * T p := by rw [hcL, one_pow, one_mul]
  -- summation
  have hT : ∑ p, T p = (L : ℝ) ^ 2 * ∑ p, F p ^ 2 := by
    rw [sum_latticePlaquette_eq, sum_latticePlaquette_eq, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    set f : (ι → ZMod N) → (ι → ℤ) → ℕ → ℕ → ℝ := fun z n s t ↦
      F ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single q.1.1 1 +
        t • Pi.single q.1.2 1, q.1.1, q.1.2, q.2⟩ ^ 2
    have hshift : ∀ s t : ℕ, ∑ z, ∑ n ∈ blockOffsets L, f z n s t =
        ∑ y, F ⟨y, q.1.1, q.1.2, q.2⟩ ^ 2 := fun s t ↦ by
      have e := sum_eq_sum_sum_torusBlockSite (L := L) (N := N)
        (fun y ↦ F ⟨y + s • Pi.single q.1.1 1 + t • Pi.single q.1.2 1, q.1.1, q.1.2, q.2⟩ ^ 2)
      have e2 : ∀ z, ∑ n ∈ blockOffsets L, f z n s t = ∑ i, F ⟨torusBlockSite L N z i +
          s • Pi.single q.1.1 1 + t • Pi.single q.1.2 1, q.1.1, q.1.2, q.2⟩ ^ 2 := fun z ↦
        sum_blockOffsets_torusBlockCenter_add (L := L) z
          (fun y ↦ F ⟨y + s • Pi.single q.1.1 1 + t • Pi.single q.1.2 1, q.1.1, q.1.2, q.2⟩ ^ 2)
      rw [sum_congr rfl fun z _ ↦ e2 z, ← e]
      exact Fintype.sum_equiv (Equiv.addRight (s • Pi.single q.1.1 1 + t • Pi.single q.1.2 1))
        _ _ fun y ↦ by simp [add_assoc]
    calc ∑ z, T ⟨z, q.1.1, q.1.2, q.2⟩ = ∑ z, ∑ n ∈ blockOffsets L, ∑ s ∈ range L,
          ∑ t ∈ range L, f z n s t := rfl
      _ = ∑ z, ∑ s ∈ range L, ∑ t ∈ range L, ∑ n ∈ blockOffsets L, f z n s t :=
          sum_congr rfl fun z _ ↦ by
            rw [sum_comm]
            exact sum_congr rfl fun s _ ↦ sum_comm
      _ = ∑ s ∈ range L, ∑ t ∈ range L, ∑ z, ∑ n ∈ blockOffsets L, f z n s t := by
          rw [sum_comm]
          exact sum_congr rfl fun s _ ↦ sum_comm
      _ = ∑ _s ∈ range L, ∑ _t ∈ range L, ∑ y, F ⟨y, q.1.1, q.1.2, q.2⟩ ^ 2 :=
          sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ hshift s t
      _ = (L : ℝ) ^ 2 * ∑ y, F ⟨y, q.1.1, q.1.2, q.2⟩ ^ 2 := by
          rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  calc (L : ℝ) ^ d * ∑ p, torusPlaquetteAverage L N F p ^ 2
      = ∑ p, (L : ℝ) ^ d * torusPlaquetteAverage L N F p ^ 2 := by rw [mul_sum]
    _ ≤ ∑ p, (L : ℝ) ^ 2 * T p := sum_le_sum fun p _ ↦ hpt p
    _ = (L : ℝ) ^ 4 * ∑ p, F p ^ 2 := by rw [← mul_sum, hT]; ring

/-- **`k` plaquette averages contract, in lattice units**:
`L ^ (d k) ‖Q_k^{(2)} F‖² ≤ L ^ (4 k) ‖F‖²`. -/
theorem pow_mul_sum_sq_iterPlaquetteAverage_le (k : ℕ)
    (F : LatticePlaquette (ι → ZMod (torusSize L N k)) ι → ℝ) :
    (L : ℝ) ^ (Fintype.card ι * k) * ∑ p, iterPlaquetteAverage L N k F p ^ 2 ≤
      (L : ℝ) ^ (4 * k) * ∑ p, F p ^ 2 := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    have h1 := ih (torusPlaquetteAverage L (torusSize L N k) F)
    have h2 := pow_mul_sum_sq_torusPlaquetteAverage_le (L := L) (N := torusSize L N k) F
    have hL : (0 : ℝ) ≤ (L : ℝ) ^ (4 * k) := by positivity
    have hd : (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι := by positivity
    change (L : ℝ) ^ (Fintype.card ι * (k + 1)) *
        ∑ p, iterPlaquetteAverage L N k (torusPlaquetteAverage L (torusSize L N k) F) p ^ 2 ≤ _
    calc (L : ℝ) ^ (Fintype.card ι * (k + 1)) *
          ∑ p, iterPlaquetteAverage L N k (torusPlaquetteAverage L (torusSize L N k) F) p ^ 2
        = (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι * k) *
          ∑ p, iterPlaquetteAverage L N k (torusPlaquetteAverage L (torusSize L N k) F) p ^ 2) := by
          ring
      _ ≤ (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ (4 * k) *
          ∑ p, torusPlaquetteAverage L (torusSize L N k) F p ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hd
      _ = (L : ℝ) ^ (4 * k) * ((L : ℝ) ^ Fintype.card ι *
          ∑ p, torusPlaquetteAverage L (torusSize L N k) F p ^ 2) := by ring
      _ ≤ (L : ℝ) ^ (4 * k) * ((L : ℝ) ^ 4 * ∑ p, F p ^ 2) := mul_le_mul_of_nonneg_left h2 hL
      _ = (L : ℝ) ^ (4 * (k + 1)) * ∑ p, F p ^ 2 := by ring

/-- **The coarse form is bounded, uniformly in `k`** (in lattice units):
`L ^ (4 k) ⟨B, Δ_k B⟩ = L ^ (4 k) ‖curl H_k B‖² ≤ 16 d (π / 2) ^ (2 d + 4) L ^ (d k) ‖B‖²`. -/
theorem pow_mul_sum_sq_curl_lineLandauMinimizer_le_sum_sq (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p ^ 2 ≤
      16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
        (L : ℝ) ^ (Fintype.card ι * k) * ∑ c, B c ^ 2 := by
  have h := pow_mul_sum_sq_curl_lineLandauMinimizer_le (L := L) k B
  have hc := sum_sq_curl_le B
  have hpos : (0 : ℝ) ≤ (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) :=
    by positivity
  calc (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p ^ 2
      ≤ (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
          ∑ p, curl (Pi.single · 1) B p ^ 2 := h
    _ ≤ (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
          (16 * Fintype.card ι * ∑ c, B c ^ 2) := mul_le_mul_of_nonneg_left hc hpos
    _ = _ := by ring

end CoarseForm

/-! ### One Landau object: the straight-line and the block-average minimisers -/

section Bridge

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straight-line and the double-contour Landau minimisers agree up to a gauge**: one block
step, `torusBlockAverage = torusLineAverage - ∇ contourPotential` makes the two constrained
problems have the same minimum, and `H_1 B = H_B B + ∇ λ` with `H_B` the Landau minimiser of the
block average (CMP 95, `isAveragedComplex_blockAverageMatrix`). -/
theorem exists_lineLandauMinimizer_one_eq_add (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ χ : (ι → ZMod (L * N)) → ℝ,
      (lineLandauMinimizer L N 1 B : LatticeLink (ι → ZMod (L * N)) ι → ℝ) =
        landauMinimizer (curlMatrix ι (L * N)) (gradientMatrix ι L N)
          (blockAverageMatrix ι L N) (centreRestriction ι L N) *ᵥ B +
            gradient (Pi.single · 1) χ := by
  have h := isAveragedComplex_blockAverageMatrix (ι := ι) (L := L) (N := N)
  set x : LatticeLink (ι → ZMod (L * N)) ι → ℝ := lineLandauMinimizer L N 1 B
  set y := landauMinimizer (curlMatrix ι (L * N)) (gradientMatrix ι L N)
    (blockAverageMatrix ι L N) (centreRestriction ι L N) *ᵥ B
  have hx : torusLineAverage L N x = B := iterLineAverage_lineLandauMinimizer (L := L) 1 B
  have hy : torusBlockAverage L N y = B := by
    rw [← blockAverageMatrix_mulVec]
    exact h.mulVec_landauMinimizer_mulVec B
  -- the double-contour minimum is at most the straight-line one
  set ψ' := contourPotential L N x ∘ torusBlockIndex L N
  have hψ'c : ψ' ∘ torusBlockCenter L N = contourPotential L N x :=
    funext fun z ↦ by simp [ψ', torusBlockIndex_torusBlockCenter]
  have hle₁ : ∑ p, curl (Pi.single · 1) y p ^ 2 ≤ ∑ p, curl (Pi.single · 1) x p ^ 2 := by
    have hQ : blockAverageMatrix ι L N *ᵥ (x + gradient (Pi.single · 1) ψ') = B := by
      rw [blockAverageMatrix_mulVec, map_add, torusBlockAverage_gradient, hψ'c,
        torusBlockAverage_eq_torusLineAverage_sub_gradient, hx, sub_add_cancel]
    have := (h.isLeast B).2 ⟨_, hQ, rfl⟩
    simp only [curlMatrix_mulVec, map_add, curl_gradient, add_zero] at this
    simpa only [dotProduct, sq] using this
  -- the straight-line competitor `y - ∇ψ`
  set ψ := contourPotential L N y ∘ torusBlockIndex L N
  have hyψ : torusLineAverage L N (y - gradient (Pi.single · 1) ψ) = B := by
    rw [map_sub, torusLineAverage_gradient, torusSiteAverage_comp_torusBlockIndex]
    have := torusBlockAverage_eq_torusLineAverage_sub_gradient (L := L) (N := N) y
    rw [hy] at this
    rw [this]
  have hmin : ∀ A', iterLineAverage L N 1 A' = B →
      ∑ p, curl (Pi.single · 1) (y - gradient (Pi.single · 1) ψ) p ^ 2 ≤
        ∑ p, curl (Pi.single · 1) A' p ^ 2 := fun A' hA' ↦ by
    rw [map_sub, curl_gradient, sub_zero]
    exact hle₁.trans ((isLeast_lineLandauMinimizer (L := L) 1 B).2 ⟨A', hA', rfl⟩)
  obtain ⟨χ, -, hχ⟩ := (minimizers_eq_lineLandauMinimizer (L := L) 1 B
    (y - gradient (Pi.single · 1) ψ)).1 ⟨hyψ, hmin⟩
  set χ' : (ι → ZMod (L * N)) → ℝ := χ
  refine ⟨-(ψ + χ'), ?_⟩
  have e : x = y - gradient (Pi.single · 1) ψ - gradient (Pi.single · 1) χ' := by
    have hχ' : y - gradient (Pi.single · 1) ψ = x + gradient (Pi.single · 1) χ' := hχ
    rw [hχ']; abel
  rw [e, map_neg, map_add]
  abel

/-- The two Landau minimisers of one block step have the same curvature energy: the effective
forms of the straight-line and the double-contour averages agree. -/
theorem sum_sq_curl_lineLandauMinimizer_one_eq (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N 1 B) p ^ 2 =
      ∑ p, curl (Pi.single · 1) (landauMinimizer (curlMatrix ι (L * N)) (gradientMatrix ι L N)
        (blockAverageMatrix ι L N) (centreRestriction ι L N) *ᵥ B) p ^ 2 := by
  obtain ⟨χ, hχ⟩ := exists_lineLandauMinimizer_one_eq_add (L := L) B
  have h2 : curl (X := ι → ZMod (L * N)) (Pi.single · 1)
      (lineLandauMinimizer L N 1 B : LatticeLink (ι → ZMod (L * N)) ι → ℝ) =
        curl (Pi.single · 1) (landauMinimizer (curlMatrix ι (L * N)) (gradientMatrix ι L N)
          (blockAverageMatrix ι L N) (centreRestriction ι L N) *ᵥ B) := by
    rw [hχ, map_add, curl_gradient, add_zero]
  exact congrArg (fun F : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ ↦ ∑ p, F p ^ 2) h2

end Bridge

end LatticeGauge.Abelian
