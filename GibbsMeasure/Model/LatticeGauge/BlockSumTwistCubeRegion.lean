/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistCubeGauge
public import GibbsMeasure.Model.LatticeGauge.LevelFieldLogFamily

/-!
# The bound on `B_n` per cube, the fields of the cube asked on a region only

Said first: the objects are the carrier's averaged fields `levelFieldN` (the block average (0.4)
of T. Bałaban, CMP 109 (1987), iterated: a READING of the print's `Ūⁿ`), on HERMITIAN fields;
the gradient is the plain lattice curl (the print's `∇^η`, `∇^η_U` are covariant); BOTH
inequalities of CMP 99b (3.37) (extract A.md:303) are asked of the perturbation, where the print's
bound on `B_n` (extract B.md:317, PDF p. 406) asks the first only; that the read-closed family of a
link lies in a cube of (3.35) (extract A.md:289, PDF p. 396) is not proved in this file. What is
NEW against `exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge`: the background `Z₀` and the
perturbation `Y''` in the gauge of the cube are asked to be small ON A REGION `Rg K` only (links
based in it or one step above it, curls based in it), as the print's (3.35) bounds the field of
the cube on the cube only; their values elsewhere are arbitrary.

* `exists_twistField_apply_eq_exp_mulChart`: Bałaban's chart of two small self-adjoint values is
  Hermitian and its exponential is `exp (i Y) exp (i Z₀)`, value by value;
* `exists_mulChart_regionBall`: the chart of two fields of the curl-aware ball of a region is in
  the curl-aware ball of radius `3 ρ` of the region;
* `exists_norm_expUnitary_sub_le_neg_I_smul_localLog`: the move `‖exp (i a) - exp (i b)‖` of two
  small self-adjoint values is at most the norm of their relative chart `-i log (e^{ia} e^{-ib})`;
* `exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge_region`: **the bound on `B_n` per
  cube with the fields of the cube asked on the region only**.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Charts

variable (A) in
/-- Said first: a fact of Bałaban's chart `mulChart` at self-adjoint values, with the radius of
`exists_neg_I_smul_localLog_eq_argSelfAdjoint` and `exists_norm_mulChart_sub_sub_le` (of the colour
algebra only).

**Bałaban's chart value by value**: there is `ρ > 0` such that for self-adjoint fields `Z₀`, `Y`
on any type and a point `l` with `‖Z₀ l‖ ≤ ρ`, `‖Y l‖ ≤ ρ`, the chart `mulChart Z₀ Y l` is
Hermitian and `exp (i mulChart Z₀ Y l) = exp (i Y l) exp (i Z₀ l)`. Nothing is asked at the
other points. -/
theorem exists_twistField_apply_eq_exp_mulChart :
    ∃ ρ > 0, ∀ {X : Type*} (Z₀ Y : X → selfAdjoint A) (l : X), ‖(Z₀ l : A)‖ ≤ ρ →
      ‖(Y l : A)‖ ≤ ρ →
      star (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l) =
          mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l ∧
        ((selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Z₀ l) : unitary A) : A) =
          NormedSpace.exp (I • mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l) := by
  obtain ⟨ρa, hρa, harg⟩ := exists_neg_I_smul_localLog_eq_argSelfAdjoint A
  obtain ⟨ρB, hρB, CB, -, ρ₁, -, -, hB⟩ := exists_norm_mulChart_sub_sub_le A
  refine ⟨min ρa ρB, lt_min hρa hρB, fun {X} Z₀ Y l hZ hY ↦ ⟨?_, ?_⟩⟩
  · have e : mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l =
        (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Z₀ l)) :
          A) :=
      (harg (Y l) (Z₀ l) (hY.trans (min_le_left _ _)) (hZ.trans (min_le_left _ _))).2
    rw [e]
    exact (Unitary.argSelfAdjoint _).2
  · have h := (hB (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l (hZ.trans (min_le_right _ _))
      (hY.trans (min_le_right _ _))).2.1
    rw [h]
    simp only [Submonoid.coe_mul, selfAdjoint.expUnitary_coe]

omit [Fintype ι] in
variable (A) in
/-- Said first: a fact of Bałaban's chart `mulChart` on the curl-aware ball of a region of sites
(links based in the region or one step above it at most `η ρ`, curls based in it at most
`η² ρ`; the plain lattice curl), with the radius `ρ₀` of `exists_norm_mulChart_sub_sub_le` (of the
colour algebra only).

**The chart of two fields of the curl-aware ball of a region**: there is `ρ₀ > 0` such that for
`0 < ρ ≤ ρ₀`, `0 < η ≤ 1`, a background `Z₀` of the ball of radius `ρ` of the region and a field
`Y` of the ball of radius `t ≤ ρ`, the chart `mulChart Z₀ Y` has its links based in the region or
one step above it at most `η (3 ρ)` and its curls based in the region at most `η² (3 ρ)`. -/
theorem exists_mulChart_regionBall [Finite ι] :
    ∃ ρ₀ > 0, ∀ {M : ℕ} [NeZero M] (R : Set (ι → ZMod M)) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ (Z₀ Y : LatticeLink (ι → ZMod M) ι → A) (t : ℝ), 0 ≤ t →
      t ≤ ρ → (∀ l ∈ regionLinks M R, ‖Z₀ l‖ ≤ η * ρ) →
      (∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * ρ) →
      (∀ l ∈ regionLinks M R, ‖Y l‖ ≤ η * t) →
      (∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
        ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * t) →
      (∀ l ∈ regionLinks M R, ‖mulChart Z₀ Y l‖ ≤ η * (3 * ρ)) ∧
      ∀ p : LatticePlaquette (ι → ZMod M) ι, p.site ∈ R →
        ‖curlC (Pi.single · 1) (mulChart Z₀ Y) p‖ ≤ η ^ 2 * (3 * ρ) := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, hlogan, hBf⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min ρB (Real.log (1 + ρ₁ / 2) / 2) := ⟨_, rfl⟩
  have hlog : 0 < Real.log (1 + ρ₁ / 2) := Real.log_pos (by linarith)
  have hτ0 : 0 < τ := hτ ▸ lt_min hρB (by positivity)
  have hτB : τ ≤ ρB := hτ ▸ min_le_left _ _
  have hτl : τ ≤ Real.log (1 + ρ₁ / 2) / 2 := hτ ▸ min_le_right _ _
  refine ⟨min τ (1 / (4 * CB + 1)), lt_min hτ0 (by positivity),
    fun {M} _ R η hη hη1 ρ hρ0 hρ Z₀ Y t ht0 htρ hZl hZc hYl hYc ↦ ?_⟩
  have hρB' : ρ ≤ τ := hρ.trans (min_le_left _ _)
  have hρC : 4 * CB * ρ ≤ 1 := by
    have h := hρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hI (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have he (x : A) : ‖NormedSpace.exp (I • x) - 1‖ ≤ Real.exp ‖x‖ - 1 := by
    simpa only [hI] using NormedSpace.norm_exp_sub_one_le (I • x)
  have hB₁ (a b : A) (ha : ‖a‖ ≤ τ) (hb : ‖b‖ ≤ τ) :
      ‖NormedSpace.exp (I • b) * NormedSpace.exp (I • a) - 1‖ < ρ₁ := by
    refine (NormedSpace.norm_mul_sub_one_le _ _).trans_lt ?_
    have h1 := he b
    have h2 := he a
    have h3 : Real.exp ‖b‖ * Real.exp ‖a‖ ≤ 1 + ρ₁ / 2 := by
      rw [← Real.exp_add]
      calc Real.exp (‖b‖ + ‖a‖) ≤ Real.exp (Real.log (1 + ρ₁ / 2)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 1 + ρ₁ / 2 := Real.exp_log (by linarith)
    have h4 : (1 + ‖NormedSpace.exp (I • b) - 1‖) * (1 + ‖NormedSpace.exp (I • a) - 1‖) ≤
        Real.exp ‖b‖ * Real.exp ‖a‖ :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  obtain ⟨-, hl, hc⟩ := norm_indicator_mulChart_le hlogan hB₁
    (fun Z₀' B l hz hb ↦ (hBf Z₀' B l (hz.trans hτB) (hb.trans hτB)).2.2.1) hCB hρ0 hρB' hρC
    hη hη1 Z₀ Y hZl hZc ht0 htρ hYl hYc
  refine ⟨fun l hlR ↦ ?_, fun p hp ↦ ?_⟩
  · have h := hl l
    rwa [Set.indicator_of_mem hlR] at h
  · have h := hc p hp
    rwa [(curlC_indicator_of_mem (mulChart Z₀ Y) p
      fun l hl ↦ mem_regionLinks_of_mem_pathLinks hp hl).1] at h

variable (A) in
/-- Said first: a fact of the unitary exponentials of self-adjoint values, with the radius of
`exists_neg_I_smul_localLog_eq_argSelfAdjoint` (of the colour algebra only).

**The move of two small unitaries is at most their relative chart**: there is `ρ > 0` such that
for self-adjoint `a`, `b` of norm at most `ρ`,
`‖exp (i a) - exp (i b)‖ ≤ ‖-i log (exp (i a) exp (-i b))‖`. -/
theorem exists_norm_expUnitary_sub_le_neg_I_smul_localLog :
    ∃ ρ > 0, ∀ a b : selfAdjoint A, ‖(a : A)‖ ≤ ρ → ‖(b : A)‖ ≤ ρ →
      ‖((selfAdjoint.expUnitary a : unitary A) : A) - selfAdjoint.expUnitary b‖ ≤
        ‖-(I • NormedSpace.localLog ℂ A
          (NormedSpace.exp (I • (a : A)) * NormedSpace.exp (I • -(b : A))))‖ := by
  obtain ⟨ρ, hρ, harg⟩ := exists_neg_I_smul_localLog_eq_argSelfAdjoint A
  refine ⟨ρ, hρ, fun a b ha hb ↦ ?_⟩
  have hb' : ‖((-b : selfAdjoint A) : A)‖ ≤ ρ := by
    rw [NegMemClass.coe_neg, norm_neg]
    exact hb
  obtain ⟨h1, h2⟩ := harg a (-b) ha hb'
  rw [NegMemClass.coe_neg] at h2
  have he : selfAdjoint.expUnitary (Unitary.argSelfAdjoint
      (selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b))) =
        selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b) :=
    expUnitary_argSelfAdjoint h1
  have hwa : selfAdjoint.expUnitary a =
      selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b) * selfAdjoint.expUnitary b := by
    rw [mul_assoc, ← expUnitary_inv, inv_mul_cancel, mul_one]
  rw [h2]
  calc ‖((selfAdjoint.expUnitary a : unitary A) : A) - selfAdjoint.expUnitary b‖
      = ‖(((selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b) : unitary A) : A) - 1) *
          selfAdjoint.expUnitary b‖ := by
        rw [sub_one_mul]
        nth_rewrite 1 [hwa]
        rw [Submonoid.coe_mul]
    _ = ‖((selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b) : unitary A) : A) - 1‖ :=
        CStarRing.norm_mul_coe_unitary _ _
    _ = ‖((selfAdjoint.expUnitary (Unitary.argSelfAdjoint
          (selfAdjoint.expUnitary a * selfAdjoint.expUnitary (-b))) : unitary A) : A) - 1‖ := by
        rw [he]
    _ ≤ _ := Unitary.norm_expUnitary_sub_one_le _

end Charts

section Cube

variable {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: the carrier's `levelFieldN` (the block average (0.4) of CMP 109 iterated, a
READING of the print's `Ūⁿ`), HERMITIAN fields, the plain lattice curl (the print's gradients are
covariant), BOTH inequalities of CMP 99b (3.37) (extract A.md:303; the print's bound asks the
first only, B.md:317, PDF p. 406); that a cube of (3.35) (A.md:289, PDF p. 396) contains the family
`S` is not proved here. THE CUBE: a read-closed family `S` of links based in a region `Rg`
closed under one reading step, a gauge `u` with `u · U₀ = exp (i Z₀)` and `Y' = Ad(u⁻¹) Y''` on
`S K`; `Z₀` and `Y''` are asked to be small ON THE REGION `Rg K` only (links based in it or one
step above it, curls based in it); their values elsewhere are arbitrary.

**The bound on `B_n` per cube, the fields of the cube on the region only** (CMP 99b, B.md:317,
`|B_n| < O(1) α₁ Lⁿ ξ`): for `L ≥ 2` there are `r > 0` and `C_B ≥ 0` (of `d`, `L` and the colour
algebra), chosen before the volume, the depth, the spacing, the region, the family, the
background, the gauge, the fields and `s`, such that on every link `l ∈ S m`, `m ≤ K`,
`‖Ū^m(exp (i Y') U₀)(l) - Ū^m(U₀)(l)‖ ≤ C_B s L^{K-m} η`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge_region (hL : 2 ≤ L) :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      (∀ j < K, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)),
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      (∀ j ≤ K, ∀ l ∈ S j, l.site ∈ Rg j) →
      ∀ (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K) (s : ℝ),
      0 < s → s ≤ r →
      (∀ l ∈ regionLinks (towerSize L N K) (Rg K), ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Rg K →
        ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l ∈ regionLinks (towerSize L N K) (Rg K), ‖(Y'' l : A)‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Rg K →
        ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
        selfAdjoint.expUnitary (Z₀ l)) →
      (∀ l ∈ S K, Y' l = frameConjInv u Y'' l) →
      ∀ m ≤ K, ∀ l ∈ S m,
        ‖((levelFieldN A L N K (twistField U₀ Y') m l : unitary A) : A) -
            levelFieldN A L N K U₀ m l‖ ≤ CB * s * ((L : ℝ) ^ (K - m) * η) := by
  obtain ⟨r₁, hr₁, C₁, hC₁, HI⟩ := exists_levelFieldN_apply_eq_exp_levelLogCN_of_region
    (ι := ι) A L hL
  obtain ⟨ρc, hρc, Hch⟩ := exists_twistField_apply_eq_exp_mulChart A
  obtain ⟨ρ₀, hρ₀, Hrb⟩ := exists_mulChart_regionBall (ι := ι) A
  obtain ⟨rR, hrR, CR, hCR, HR⟩ := exists_relativeLevelLogC_region (ι := ι) A L hL
  obtain ⟨ρm, hρm, Hmv⟩ := exists_norm_expUnitary_sub_le_neg_I_smul_localLog A
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min (min rR ρc) (min ρ₀ (r₁ / 3)))
      (min (ρm / (3 * C₁ + 1)) 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min (lt_min (lt_min hrR hρc) (lt_min hρ₀ (by positivity)))
    (lt_min (by positivity) one_pos)
  have hrR' : r ≤ rR := hr ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrc : r ≤ ρc := hr ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀ : r ≤ ρ₀ := hr ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁' : r ≤ r₁ / 3 :=
    hr ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrm : r ≤ ρm / (3 * C₁ + 1) :=
    hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨r, hr0, CR, hCR, fun N _ hN K η hη hσ Rg hRg S hS hSR U₀ Y' u Z₀ Y'' s hs hsr hZl hZc
    hYl hYc hU₀ hY' m hm l hl ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hσm : (L : ℝ) ^ (K - m) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K m)) hη.le).trans hσ
  -- the gauge of the cube
  rw [norm_levelFieldN_sub_eq_of_eqOn hS u hU₀ (fun l' hl' ↦
    gaugeTransform_twistField_apply_eq_of_eq (V := fun l ↦ selfAdjoint.expUnitary (Z₀ l)) u l'
      (hU₀ l' hl') (hY' l' hl')) hm l hl]
  -- the background tower on the family
  obtain ⟨hb0, hs0, he0⟩ := HI N hN K η hη hσ Rg hRg S hS hSR
    (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (fun l ↦ (Z₀ l : A)) r hr0
    (by linarith) (fun l _ ↦ (Z₀ l).2) (fun l _ ↦ selfAdjoint.expUnitary_coe _) hZl hZc m hm l hl
  -- the twisted tower on the family, through Bałaban's chart
  have hsρ : s ≤ r := hsr
  have hlS (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl' : l' ∈ S K) :
      l' ∈ regionLinks (towerSize L N K) (Rg K) := Or.inl (hSR K le_rfl l' hl')
  have hZρ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl' : l' ∈ S K) :
      ‖(Z₀ l' : A)‖ ≤ ρc :=
    (hZl l' (hlS l' hl')).trans ((mul_le_of_le_one_left hr0.le hη1).trans hrc)
  have hYρ (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hl' : l' ∈ S K) :
      ‖(Y'' l' : A)‖ ≤ ρc :=
    (hYl l' (hlS l' hl')).trans ((mul_le_of_le_one_left hs.le hη1).trans (hsρ.trans hrc))
  obtain ⟨hWl, hWc⟩ := Hrb (Rg K) η hη hη1 r hr0 hr₀ (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A)) s
    hs.le hsρ hZl hZc hYl hYc
  obtain ⟨hb1, hs1, he1⟩ := HI N hN K η hη hσ Rg hRg S hS hSR
    (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y'')
    (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A))) (3 * r) (by linarith) (by linarith)
    (fun l' hl' ↦ (Hch Z₀ Y'' l' (hZρ l' hl') (hYρ l' hl')).1)
    (fun l' hl' ↦ (Hch Z₀ Y'' l' (hZρ l' hl') (hYρ l' hl')).2) hWl hWc m hm l hl
  -- the relative average on the region
  have hrel := (HR N Rg hN K ⟨m, Nat.lt_succ_of_le hm⟩ ⟨l.site, hSR m hm l hl⟩
    (fun j _ hjK ↦ hRg j hjK) η hη hσm (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A)) s hs
    (hsρ.trans hrR') (fun l' hl' ↦ (hZl l' hl').trans (mul_le_mul_of_nonneg_left hrR' hη.le))
    (fun p hp ↦ (hZc p hp).trans (mul_le_mul_of_nonneg_left hrR' (sq_nonneg η)))
    hYl hYc l (hSR m hm l hl)).2.2.1
  -- the move
  have hC3 : C₁ * (3 * r) ≤ ρm := by
    have h := mul_le_mul_of_nonneg_left hrm (show (0 : ℝ) ≤ 3 * C₁ by positivity)
    have h2 : 3 * C₁ * (ρm / (3 * C₁ + 1)) ≤ ρm := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hρm.le]
    have e : C₁ * (3 * r) = 3 * C₁ * r := by ring
    linarith
  have hb1' : ‖levelLogCN A L N K (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A))) m l‖ ≤
      ρm := by
    have h2 : C₁ * (3 * r) * ((L : ℝ) ^ (K - m) * η) ≤ C₁ * (3 * r) :=
      mul_le_of_le_one_right (by positivity) hσm
    linarith
  have hb0' : ‖levelLogCN A L N K (fun l ↦ (Z₀ l : A)) m l‖ ≤ ρm := by
    have h2 : C₁ * r * ((L : ℝ) ^ (K - m) * η) ≤ C₁ * r :=
      mul_le_of_le_one_right (by positivity) hσm
    have h3 : C₁ * r ≤ C₁ * (3 * r) := mul_le_mul_of_nonneg_left (by linarith) hC₁
    linarith
  have hmv := Hmv ⟨_, selfAdjoint.mem_iff.2 hs1⟩ ⟨_, selfAdjoint.mem_iff.2 hs0⟩ hb1' hb0'
  have eW : levelLogCN A L N K (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A))) m =
      levelLogC A L N K (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A)))
        ⟨m, Nat.lt_succ_of_le hm⟩ := by
    rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hm)]
  have eZ : levelLogCN A L N K (fun l ↦ (Z₀ l : A)) m =
      levelLogC A L N K (fun l ↦ (Z₀ l : A)) ⟨m, Nat.lt_succ_of_le hm⟩ := by
    rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hm)]
  have hR' : ‖-(I • NormedSpace.localLog ℂ A
      (NormedSpace.exp (I • levelLogCN A L N K
        (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A))) m l) *
        NormedSpace.exp (I • -levelLogCN A L N K (fun l ↦ (Z₀ l : A)) m l)))‖ =
      ‖relativeLevelLogC A L N K (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y'' l : A))
        ⟨m, Nat.lt_succ_of_le hm⟩ l‖ := by
    rw [eW, eZ]
    rfl
  rw [he1, he0]
  exact (hmv.trans_eq hR').trans hrel

end Cube

end LatticeGauge
