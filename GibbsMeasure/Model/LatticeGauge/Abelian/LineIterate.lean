/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock

/-!
# The `k`-step straight-line minimiser is a one-step minimiser

For odd block sides, straight-line averages compose: averaging over blocks of side `b` and then
over blocks of side `a` is averaging over blocks of side `a b`, after relabelling the torus
`(ℤ/(a b) N)^ι` as `(ℤ/b (a N))^ι`. Hence the `k`-step straight-line average and its Landau
minimiser `H_k` are the one-step ones of side `L^k`, uniformly in `k`.

* Relabelling along `M = M'`: the fields on the links are relabelled by `linkTransport`
  (`GibbsMeasure.Model.LatticeGauge.Abelian.LineBlock`); here `siteTransport` and
  `plaquetteTransport` are its analogues for potentials and plaquette fields, with
  `gradient_siteTransport`, `curl_linkTransport`, `divergence_linkTransport` and the pointwise
  forms `linkTransport_apply`, `siteTransport_apply` (`ZMod.ringEquivCongr`).
* **Composition for odd sides** (`torusLineAverage_torusLineAverage`,
  `torusSiteAverage_torusSiteAverage`): `Q_a Q_b = Q_{ab}` after the relabelling. The centres
  compose, `b (a z + ⌊a/2⌋) + ⌊b/2⌋ = a b z + ⌊ab/2⌋` (`mul_div_two_of_odd`); the offsets
  `b r + r'` run once over the box of side `ab` (`sum_blockOffsets_mul_add`); the `b`-step paths
  from the `a` consecutive sites concatenate (`sum_range_sum_range_mul_add`).
* `iterLineAverage_eq_torusLineAverage`, `iterSiteAverage_eq_torusSiteAverage`: for odd `L`,
  `Q_k` is the one-step average of side `L^k` (`torusSize_eq`: `torusSize L N k = L^k N`).
* **`lineLandauMinimizer_eq_linkTransport`**: for odd `L`, `H_k B` is the one-step minimiser of
  side `L^k`, relabelled; pointwise `lineLandauMinimizer_apply_eq`.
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

/-! ### Combinatorics of the composed blocks -/

section Combinatorics

/-- `⌊ab/2⌋ = b ⌊a/2⌋ + ⌊b/2⌋` for odd `a, b`. -/
theorem mul_div_two_of_odd {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    a * b / 2 = b * (a / 2) + b / 2 := by
  obtain ⟨h, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  have e1 : (2 * h + 1) / 2 = h := by omega
  have e2 : (2 * g + 1) / 2 = g := by omega
  rw [e1, e2, show (2 * h + 1) * (2 * g + 1) = 2 * ((2 * g + 1) * h + g) + 1 by ring]
  generalize (2 * g + 1) * h + g = X
  omega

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

omit [LinearOrder ι] in
/-- **The composed offsets** `b r + r'`, `r` in the box of side `a` and `r'` in that of side `b`,
run once over the box of side `a b`, for odd `a, b`. -/
theorem sum_blockOffsets_mul_add [DecidableEq ι] {R : Type*} [AddCommMonoid R] {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (G : (ι → ℤ) → R) :
    ∑ n ∈ blockOffsets (ι := ι) a, ∑ n' ∈ blockOffsets (ι := ι) b, G ((b : ℤ) • n + n') =
      ∑ m ∈ blockOffsets (ι := ι) (a * b), G m := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb.pos
  have hbb : 2 * ((b / 2 : ℕ) : ℤ) + 1 = b := by
    obtain ⟨g, hg⟩ := hb
    have : 2 * (b / 2) + 1 = b := by omega
    exact_mod_cast this
  have hdiv : ((a * b / 2 : ℕ) : ℤ) = b * ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ) := by
    rw [mul_div_two_of_odd ha hb]; push_cast; ring
  set φ : (ι → ℤ) × (ι → ℤ) → ι → ℤ := fun x ↦ (b : ℤ) • x.1 + x.2 with hφ
  have hinj : Set.InjOn φ ↑(blockOffsets (ι := ι) a ×ˢ blockOffsets (ι := ι) b) := by
    rintro ⟨n₁, n₁'⟩ h₁ ⟨n₂, n₂'⟩ h₂ heq
    simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
    have hb1 := (mem_blockOffsets_of_odd hb).1 h₁.2
    have hb2 := (mem_blockOffsets_of_odd hb).1 h₂.2
    have key : ∀ σ, n₁' σ = n₂' σ ∧ n₁ σ = n₂ σ := by
      intro σ
      have hσ := congr_fun heq σ
      simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hσ
      have hd : (b : ℤ) ∣ n₂' σ - n₁' σ := ⟨n₁ σ - n₂ σ, by linarith⟩
      have hlt : |n₂' σ - n₁' σ| < b := by
        rw [abs_lt]
        constructor <;> linarith [hb1 σ, hb2 σ]
      have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
      refine ⟨by linarith, ?_⟩
      have : (b : ℤ) * n₁ σ = b * n₂ σ := by linarith
      exact mul_left_cancel₀ hb0.ne' this
    exact Prod.ext (funext fun σ ↦ (key σ).2) (funext fun σ ↦ (key σ).1)
  have hsub : (blockOffsets (ι := ι) a ×ˢ blockOffsets (ι := ι) b).image φ ⊆
      blockOffsets (ι := ι) (a * b) := by
    intro m hm
    obtain ⟨⟨n, n'⟩, hnn, rfl⟩ := mem_image.1 hm
    obtain ⟨hn, hn'⟩ := mem_product.1 hnn
    have ha1 := (mem_blockOffsets_of_odd ha).1 hn
    have hb1 := (mem_blockOffsets_of_odd hb).1 hn'
    rw [mem_blockOffsets_of_odd (ha.mul hb)]
    intro σ
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdiv]
    have h1 := mul_le_mul_of_nonneg_left (ha1 σ).2 hb0.le
    have h2 := mul_le_mul_of_nonneg_left (ha1 σ).1 hb0.le
    constructor <;> nlinarith [hb1 σ]
  have himage : (blockOffsets (ι := ι) a ×ˢ blockOffsets (ι := ι) b).image φ =
      blockOffsets (ι := ι) (a * b) := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injOn hinj, card_product, card_blockOffsets, card_blockOffsets,
      card_blockOffsets, mul_pow]
  rw [← himage, sum_image hinj, ← sum_product']

omit [LinearOrder ι] in
theorem sum_blockOffsets_range_mul_add [DecidableEq ι] {R : Type*} [AddCommMonoid R] {a b : ℕ}
    (ha : Odd a) (hb : Odd b) (F : (ι → ℤ) → ℕ → R) :
    ∑ n ∈ blockOffsets (ι := ι) a, ∑ j ∈ range a, ∑ n' ∈ blockOffsets (ι := ι) b,
        ∑ i ∈ range b, F ((b : ℤ) • n + n') (b * j + i) =
      ∑ m ∈ blockOffsets (ι := ι) (a * b), ∑ t ∈ range (a * b), F m t := by
  rw [← sum_blockOffsets_mul_add ha hb (fun m ↦ ∑ t ∈ range (a * b), F m t)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun n' _ ↦ sum_range_sum_range_mul_add (F ((b : ℤ) • n + n')) a b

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

/-! ### Composition of the straight-line averages -/

section Compose

variable {a b N : ℕ}

/-- **The straight-line averages compose for odd sides**: `Q_a Q_b = Q_{ab}` after relabelling
`(ℤ/(a b) N)^ι` as `(ℤ/b (a N))^ι`. -/
theorem torusLineAverage_torusLineAverage [NeZero N] (ha : Odd a) (hb : Odd b)
    (A : LatticeLink (ι → ZMod (a * b * N)) ι → ℝ) :
    torusLineAverage a N (torusLineAverage b (a * N)
        (linkTransport (by ring : a * b * N = b * (a * N)) A)) =
      torusLineAverage (a * b) N A := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have hdiv : ((a * b / 2 : ℕ) : ℤ) = b * ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ) := by
    rw [mul_div_two_of_odd ha hb]; push_cast; ring
  ext ⟨z, μ⟩
  set c : ℝ := (((a * b : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ with hc
  set F : (ι → ℤ) → ℕ → ℝ := fun m t ↦ A ⟨fun σ ↦
    ((((a * b * (z σ).val + a * b / 2 : ℕ) : ℤ) + m σ +
      t * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N)), μ⟩ with hF
  have hL : torusLineAverage a N (torusLineAverage b (a * N)
      (linkTransport (by ring : a * b * N = b * (a * N)) A)) ⟨z, μ⟩ =
      ∑ n ∈ blockOffsets a, ∑ j ∈ range a, ∑ n' ∈ blockOffsets b, ∑ i ∈ range b,
        c * F ((b : ℤ) • n + n') (b * j + i) := by
    simp only [torusLineAverage_apply, pathSum_replicate, mul_sum]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun n' _ ↦
      sum_congr rfl fun i _ ↦ ?_
    rw [linkTransport_apply, torusBlockCenter_eq_intCast a N z, intCast_add_sum_zsmul,
      intCast_add_nsmul_single, torusBlockCenter_intCast, intCast_add_sum_zsmul,
      intCast_add_nsmul_single, hc, hF]
    simp only [map_intCast]
    have hpt : (fun σ ↦ (((b : ℤ) * (((a * (z σ).val + a / 2 : ℕ) : ℤ) + n σ +
          j * (Pi.single μ (1 : ℤ) : ι → ℤ) σ) + (b / 2 : ℕ) + n' σ +
            i * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N))) =
        fun σ ↦ ((((a * b * (z σ).val + a * b / 2 : ℕ) : ℤ) + ((b : ℤ) • n + n') σ +
          ((b * j + i : ℕ) : ℤ) * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N)) := by
      funext σ
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hdiv]
      ring
    rw [hpt, Nat.cast_mul, mul_pow, mul_inv]
    ring
  have hR : torusLineAverage (a * b) N A ⟨z, μ⟩ =
      ∑ m ∈ blockOffsets (a * b), ∑ t ∈ range (a * b), c * F m t := by
    simp only [torusLineAverage_apply, pathSum_replicate, mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [torusBlockCenter_eq_intCast, intCast_add_sum_zsmul, intCast_add_nsmul_single, hc, hF]
  rw [hL, hR]
  exact sum_blockOffsets_range_mul_add ha hb (fun m t ↦ c * F m t)

/-- **The scalar block averages compose for odd sides**: `Q_a Q_b = Q_{ab}` after relabelling. -/
theorem torusSiteAverage_torusSiteAverage [NeZero N] (ha : Odd a) (hb : Odd b)
    (χ : (ι → ZMod (a * b * N)) → ℝ) :
    torusSiteAverage a N (torusSiteAverage b (a * N)
        (siteTransport (by ring : a * b * N = b * (a * N)) χ)) =
      torusSiteAverage (a * b) N χ := by
  have : NeZero a := ⟨ha.pos.ne'⟩
  have hdiv : ((a * b / 2 : ℕ) : ℤ) = b * ((a / 2 : ℕ) : ℤ) + ((b / 2 : ℕ) : ℤ) := by
    rw [mul_div_two_of_odd ha hb]; push_cast; ring
  funext z
  set c : ℝ := (((a * b : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ with hc
  set G : (ι → ℤ) → ℝ := fun m ↦ χ fun σ ↦
    ((((a * b * (z σ).val + a * b / 2 : ℕ) : ℤ) + m σ : ℤ) : ZMod (a * b * N)) with hG
  have hL : torusSiteAverage a N (torusSiteAverage b (a * N)
      (siteTransport (by ring : a * b * N = b * (a * N)) χ)) z =
      ∑ n ∈ blockOffsets a, ∑ n' ∈ blockOffsets b, c * G ((b : ℤ) • n + n') := by
    simp only [torusSiteAverage_apply, mul_sum]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun n' _ ↦ ?_
    rw [siteTransport_apply, torusBlockCenter_eq_intCast a N z, intCast_add_sum_zsmul,
      torusBlockCenter_intCast, intCast_add_sum_zsmul, hc, hG]
    simp only [map_intCast]
    have hpt : (fun σ ↦ (((b : ℤ) * (((a * (z σ).val + a / 2 : ℕ) : ℤ) + n σ) +
          (b / 2 : ℕ) + n' σ : ℤ) : ZMod (a * b * N))) =
        fun σ ↦ ((((a * b * (z σ).val + a * b / 2 : ℕ) : ℤ) + ((b : ℤ) • n + n') σ : ℤ) :
          ZMod (a * b * N)) := by
      funext σ
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul, hdiv]
      ring
    rw [hpt, Nat.cast_mul, mul_pow, mul_inv]
    ring
  have hR : torusSiteAverage (a * b) N χ z = ∑ m ∈ blockOffsets (a * b), c * G m := by
    simp only [torusSiteAverage_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [torusBlockCenter_eq_intCast, intCast_add_sum_zsmul, hc, hG]
  rw [hL, hR]
  exact sum_blockOffsets_mul_add ha hb (fun m ↦ c * G m)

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

end Compose

/-! ### The `k`-step averages and the minimiser -/

section Iterate

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- **`Q_{k+1} = Q Q_k` for potentials**, via `L^{k+1} N = L^k (L N)`. -/
theorem iterSiteAverage_succ_eq {N : ℕ} [NeZero N] (k : ℕ)
    (χ : (ι → ZMod (torusSize L N (k + 1))) → ℝ) :
    iterSiteAverage L N (k + 1) χ =
      torusSiteAverage L N (iterSiteAverage L (L * N) k (siteTransport (torusSize_succ k) χ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := torusSiteAverage_siteTransport (L := L) (torusSize_succ (L := L) (N := N) k)
      (χ : (ι → ZMod (L * torusSize L N (k + 1))) → ℝ)
    change iterSiteAverage L N (k + 1) (torusSiteAverage L (torusSize L N (k + 1)) χ) = _
    rw [ih, ← e]
    rfl

/-- **The `k`-step straight-line average is the one-step average of side `L^k`**, for odd `L`. -/
theorem iterLineAverage_eq_torusLineAverage (hL : Odd L) (k : ℕ) {N : ℕ} [NeZero N]
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    iterLineAverage L N k A = torusLineAverage (L ^ k) N (linkTransport (torusSize_eq k) A) := by
  induction k generalizing N with
  | zero =>
    rw [torusLineAverage_congr_left (pow_zero L), torusLineAverage_one,
      linkTransport_linkTransport, linkTransport_linkTransport]
    exact (linkTransport_self _ A).symm
  | succ k ih =>
    have h4 : torusSize L N (k + 1) = L * L ^ k * N := by rw [torusSize_eq, pow_succ']
    have e1 := iterLineAverage_succ_eq k A
    have e2 := ih (N := L * N) (linkTransport (torusSize_succ k) A)
    have e3 : linkTransport (torusSize_eq k) (linkTransport (torusSize_succ k) A) =
        linkTransport (by ring : L * L ^ k * N = L ^ k * (L * N)) (linkTransport h4 A) := by
      rw [linkTransport_linkTransport, linkTransport_linkTransport]
    have e4 := torusLineAverage_torusLineAverage (N := N) hL hL.pow (linkTransport h4 A)
    have e5 := torusLineAverage_congr_left (N := N) (pow_succ' L k)
      (linkTransport (torusSize_eq (k + 1)) A)
    rw [linkTransport_linkTransport] at e5
    rw [e1, e2, e3, e4, e5]

/-- **The `k`-step scalar average is the one-step average of side `L^k`**, for odd `L`. -/
theorem iterSiteAverage_eq_torusSiteAverage (hL : Odd L) (k : ℕ) {N : ℕ} [NeZero N]
    (χ : (ι → ZMod (torusSize L N k)) → ℝ) :
    iterSiteAverage L N k χ = torusSiteAverage (L ^ k) N (siteTransport (torusSize_eq k) χ) := by
  induction k generalizing N with
  | zero =>
    rw [torusSiteAverage_congr_left (pow_zero L), torusSiteAverage_one,
      siteTransport_siteTransport, siteTransport_siteTransport]
    exact (siteTransport_self _ χ).symm
  | succ k ih =>
    have h4 : torusSize L N (k + 1) = L * L ^ k * N := by rw [torusSize_eq, pow_succ']
    have e1 := iterSiteAverage_succ_eq k χ
    have e2 := ih (N := L * N) (siteTransport (torusSize_succ k) χ)
    have e3 : siteTransport (torusSize_eq k) (siteTransport (torusSize_succ k) χ) =
        siteTransport (by ring : L * L ^ k * N = L ^ k * (L * N)) (siteTransport h4 χ) := by
      rw [siteTransport_siteTransport, siteTransport_siteTransport]
    have e4 := torusSiteAverage_torusSiteAverage (N := N) hL hL.pow (siteTransport h4 χ)
    have e5 := torusSiteAverage_congr_left (N := N) (pow_succ' L k)
      (siteTransport (torusSize_eq (k + 1)) χ)
    rw [siteTransport_siteTransport] at e5
    rw [e1, e2, e3, e4, e5]

omit [NeZero L] in
/-- `torusSize L N k = torusSize (L^k) N 1`. -/
theorem torusSize_eq_torusSize_pow {N : ℕ} (k : ℕ) : torusSize L N k = torusSize (L ^ k) N 1 :=
  torusSize_eq k

/-- **The `k`-step straight-line minimiser is the one-step minimiser of side `L^k`**, for odd
`L`: `H_k B` is `H_1 B` for blocks of side `L^k`, relabelled from `(ℤ/L^k N)^ι` to
`(ℤ/torusSize L N k)^ι`. The three Euler conditions (`eq_lineLandauMinimizer_iff_forall`) are
carried by the relabelling. -/
theorem lineLandauMinimizer_eq_linkTransport {N : ℕ} [NeZero N] (hL : Odd L) (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L N k B =
      linkTransport (torusSize_eq_torusSize_pow k).symm (lineLandauMinimizer (L ^ k) N 1 B) := by
  set A₁ := lineLandauMinimizer (L ^ k) N 1 B with hA₁
  have hQ : ∀ A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ,
      iterLineAverage L N k A =
        iterLineAverage (L ^ k) N 1 (linkTransport (torusSize_eq_torusSize_pow k) A) :=
    fun A ↦ iterLineAverage_eq_torusLineAverage hL k A
  have hS : ∀ χ : (ι → ZMod (torusSize L N k)) → ℝ,
      iterSiteAverage L N k χ =
        iterSiteAverage (L ^ k) N 1 (siteTransport (torusSize_eq_torusSize_pow k) χ) :=
    fun χ ↦ iterSiteAverage_eq_torusSiteAverage hL k χ
  obtain ⟨h1, h2, h3⟩ := (eq_lineLandauMinimizer_iff_forall 1 B A₁).1 rfl
  refine ((eq_lineLandauMinimizer_iff_forall k B _).2
    ⟨?_, fun A' hA' ↦ ?_, fun χ hχ ↦ ?_⟩).symm
  · rw [hQ, linkTransport_linkTransport, linkTransport_self]
    exact h1
  · have key := sum_curl_mul_curl_linkTransport
      (torusSize_eq_torusSize_pow (L := L) (N := N) k).symm A₁
      (linkTransport (torusSize_eq_torusSize_pow k) A')
    rw [linkTransport_linkTransport, linkTransport_self] at key
    rw [key]
    exact h2 _ (by rw [← hQ]; exact hA')
  · rw [sum_divergence_mul_linkTransport]
    exact h3 _ (by rw [← hS]; exact hχ)

/-- **`H_k` in coordinates**: for odd `L`, `H_k B (x, μ) = H_1 B (x, μ)` for blocks of side `L^k`,
the site `x` of `(ℤ/torusSize L N k)^ι` read in `(ℤ/L^k N)^ι`. -/
theorem lineLandauMinimizer_apply_eq {N : ℕ} [NeZero N] (hL : Odd L) (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) (x : ι → ZMod (torusSize L N k)) (μ : ι) :
    lineLandauMinimizer L N k B ⟨x, μ⟩ = lineLandauMinimizer (L ^ k) N 1 B
      ⟨fun σ ↦ ZMod.ringEquivCongr (torusSize_eq_torusSize_pow k) (x σ), μ⟩ := by
  rw [lineLandauMinimizer_eq_linkTransport hL, linkTransport_apply]

end Iterate

end LatticeGauge.Abelian
