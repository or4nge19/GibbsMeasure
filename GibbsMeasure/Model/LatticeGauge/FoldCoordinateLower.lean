/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldCoordinateSource
public import GibbsMeasure.Model.LatticeGauge.MirrorFoldClasses
public import GibbsMeasure.Model.LatticeGauge.MirrorFoldLower

/-!
# The lower side of the fold comparison at the coordinate faces of the cubic tori

YM4/LP (lp:eq-fold-pressure) in the proof of `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex`
L1065–1079, upstream `58f1e2e`) at a coordinate normal `e_μ`, with the Van Hove counting of
`lem:lp-lower-tangent` (L602–604) made explicit on the cubes `Λ(m) = [−(m+1), m+1)ᵈ`
(`Potential.latticeBox`), the fundamental domains of the cubic tori `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh`
(LP's `Γ_{M,J}` at `J = Mh`, `w = h e_μ`).

* `Potential.add_mem_latticeBox_add`, `Potential.card_latticeBox_add_sdiff_le`: a site within
  distance `R` of `Λ(m)` lies in `Λ(m + R)`, and `|Λ(m + R) ∖ Λ(m)| ≤ d (2R) (2(m + R + 1))^{d−1}`.
* `tail_plaquettePotential_bondsOver_latticeBox_le`: the plaquette tail of `Λ(m + R)`, `R ≥ 1`, is
  at most `c_Φ d |Λ(m + R) ∖ Λ(m)|`.
* `pow_le_card_mirrorTangentFinset_single`: the tangential classes of `2Nℤᵈ` at `e_μ` number at
  least `N^{d−1}` (L1009: the doubled other coordinate vectors).
* `integral_sub_le_integral_map_tilted_faceFoldSum_latticeBox` (**the lower side with an `O(1/M)`
  error**): for a `2ℤᵈ`-invariant Wilson Gibbs measure `ξ` at `β > 0`, a test `B` of the closed slab
  `m₀ ≤ 2x_μ ≤ m₀ + 2h` (`h` even) bounded by `C` whose bonds have sites in `[−R, R]ᵈ`, the torus
  `2Nℤᵈ`, `N = Mh = m + R + 1`, and `t > 0`:
  `ξ(B) − (2CdR 2^{d−1} + 4c_Φ d² R 2^{d−1}/t)/M ≤ L(B)`, `L` the lifted folded law tilted by
  `βt S_f`. Its diagonal twin is `integral_sub_le_integral_diagFoldLaw`
  (`FoldDominationDiagonal`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain Potential

namespace Potential

variable {d : ℕ}

/-- **A site within distance `R` of the cube `Λ(m)` lies in `Λ(m + R)`** (in every coordinate). -/
theorem add_mem_latticeBox_add {m R : ℕ} {x y : Fin d → ℤ} (hx : x ∈ latticeBox d m)
    (hy : ∀ i, |y i| ≤ R) : x + y ∈ latticeBox d (m + R) := by
  refine mem_latticeBox.2 fun k ↦ ?_
  have hxk := mem_latticeBox.1 hx k
  have hyk := abs_le.1 (hy k)
  simp only [Finset.mem_Ico, intBoxLeft, intBoxLen, Pi.add_apply] at hxk ⊢
  push_cast at hxk ⊢
  omega

/-- The cube `Λ(m)` lies in `Λ(m + R)`. -/
theorem latticeBox_subset_latticeBox_add (m R : ℕ) : latticeBox d m ⊆ latticeBox d (m + R) :=
  fun x hx ↦ by simpa using add_mem_latticeBox_add (R := R) (y := 0) hx fun i ↦ by simp

/-- **The boundary layer of the cube**: `|Λ(m + R) ∖ Λ(m)| ≤ d (2R) (2(m + R + 1))^{d−1}`. -/
theorem card_latticeBox_add_sdiff_le (m R : ℕ) :
    (latticeBox d (m + R) \ latticeBox d m).card ≤ d * (2 * R) * (2 * (m + R + 1)) ^ (d - 1) := by
  classical
  refine (Fintype.card_piFinset_sdiff_le _ _).trans ?_
  have hs : ∀ _i : Fin d, (Finset.Ico (intBoxLeft (m + R))
      (intBoxLeft (m + R) + intBoxLen (m + R))).card ≤ 2 * (m + R + 1) := fun _ ↦ by
    rw [Int.card_Ico, intBoxLeft, intBoxLen]
    push_cast
    omega
  have hst : ∀ _i : Fin d, (Finset.Ico (intBoxLeft (m + R))
      (intBoxLeft (m + R) + intBoxLen (m + R)) \
        Finset.Ico (intBoxLeft m) (intBoxLeft m + intBoxLen m)).card ≤ 2 * R := fun _ ↦ by
    have h := LatticeGauge.card_Ico_sdiff_Ico_le (intBoxLeft (m + R))
      (intBoxLeft (m + R) + intBoxLen (m + R)) R
    have e1 : intBoxLeft (m + R) + R = intBoxLeft m := by
      simp only [intBoxLeft]
      push_cast
      ring
    have e2 : intBoxLeft (m + R) + intBoxLen (m + R) - R = intBoxLeft m + intBoxLen m := by
      simp only [intBoxLeft, intBoxLen]
      push_cast
      ring
    rwa [e1, e2] at h
  have hcard : ∀ i : Fin d, (Finset.univ \ {i}).card = d - 1 := fun i ↦ by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
      Finset.card_singleton]
  calc ∑ i, _ ≤ ∑ _i : Fin d, 2 * R * (2 * (m + R + 1)) ^ (d - 1) := Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul (hst i) ((Finset.prod_le_pow_card _ _ _ fun j _ ↦ hs j).trans
          (le_of_eq (by rw [hcard])))
    _ = d * (2 * R) * (2 * (m + R + 1)) ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end Potential

namespace LatticeGauge

section CubeCounts

variable {d : ℕ}

/-- **The boundary term of a plaquette potential on the cubes** (Van Hove for the plaquettes):
for `R ≥ 1`, `tail(Λ(m + R), Λ(m + R)) ≤ c_Φ d |Λ(m + R) ∖ Λ(m)|` for the bonds of the cubes,
`c_Φ` the sum of the norms of the potential at the bonds from the origin. -/
theorem tail_plaquettePotential_bondsOver_latticeBox_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] {f : G → ℝ} {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf) (m : ℕ) {R : ℕ}
    (hR1 : 1 ≤ R) :
    (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail
        (bondsOver (Potential.latticeBox d (m + R))) (bondsOver (Potential.latticeBox d (m + R))) ≤
      (∑ i : Fin d, ((plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).normAt
        ⟨0, i⟩).toReal) *
          (((Potential.latticeBox d (m + R) \ Potential.latticeBox d m).card * d : ℕ) : ℝ) := by
  classical
  have hsubD := Potential.latticeBox_subset_latticeBox_add (d := d) m R
  have hsub : bondsOver (Potential.latticeBox d m) ⊆ bondsOver (Potential.latticeBox d (m + R)) :=
    fun l hl ↦ mem_bondsOver.2 (hsubD (mem_bondsOver.1 hl))
  have hcl : ∀ l ∈ bondsOver (Potential.latticeBox d m),
      ∀ p : LatticePlaquette (Fin d → ℤ) (Fin d), l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)) →
        p.links (fun i ↦ Pi.single i (1 : ℤ)) ⊆ bondsOver (Potential.latticeBox d (m + R)) := by
    intro l hl p hlp l' hl'
    refine mem_bondsOver.2 ?_
    have h := Potential.add_mem_latticeBox_add (R := R) (mem_bondsOver.1 hl)
      (y := l'.site - l.site) fun k ↦ by
        have h1 := site_le_site_add_one_of_mem_links hlp hl' k
        have h2 := site_le_site_add_one_of_mem_links hl' hlp k
        rw [abs_le, Pi.sub_apply]
        omega
    rwa [add_sub_cancel] at h
  refine (tail_plaquettePotential_le hcf hsub hcl).trans
    (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  rw [card_bondsOver, card_bondsOver, ← Nat.cast_sub
    (Nat.mul_le_mul_right _ (Finset.card_le_card hsubD)), ← Nat.sub_mul,
    ← Finset.card_sdiff_of_subset hsubD]

variable {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The tangential translations of the cubic torus `2Nℤᵈ` at a coordinate normal are at least
`N^{d−1}`**: the classes of `p` with `p_i ∈ {0, 2, …, 2N − 2}` for `i ≠ μ` and `p_μ = 0` are
distinct (YM4/LP L1009: `P_∥` is spanned by the doubled other coordinate vectors). -/
theorem pow_le_card_mirrorTangentFinset_single {N : ℕ}
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (μ : Fin d) :
    N ^ (d - 1) ≤ (mirrorTangentFinset Γ (Pi.single μ 1)).card := by
  classical
  set f : ({i // i ≠ μ} → Fin N) → Fin d → ℤ := fun x i ↦
    if h : i = μ then 0 else 2 * ((x ⟨i, h⟩ : ℕ) : ℤ) with hfdef
  have hf : ∀ x, f x ∈ mirrorTangent (Pi.single μ 1) := fun x ↦ by
    refine mem_mirrorTangent.2 ⟨fun i ↦ ?_, ?_⟩
    · simp only [hfdef]
      split_ifs
      · exact dvd_zero 2
      · exact dvd_mul_right 2 _
    · rw [single_dotProduct, one_mul]
      simp only [hfdef, dite_true]
  have hcard : Fintype.card ({i // i ≠ μ} → Fin N) = N ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x ↦ ((f x : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
    (fun x _ ↦ mk_mem_mirrorTangentFinset (hf x)) fun x _ x' _ h ↦ ?_
  have hm := QuotientAddGroup.eq.1 h
  funext ⟨i, hi⟩
  have hi' := dvd_apply_of_ker_cubicProjHom hΓ hm i
  simp only [hfdef, dite_eq_right hi, Pi.add_apply, Pi.neg_apply] at hi'
  apply Fin.ext
  have h1 := (x ⟨i, hi⟩).isLt
  have h2 := (x' ⟨i, hi⟩).isLt
  obtain ⟨c, hc⟩ := hi'
  push_cast at hc
  have hc0 : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with hlt | hlt <;> nlinarith
  rw [hc0, mul_zero] at hc
  omega

end CubeCounts

/-! ### The lower side on the cubes -/

section CubeLower

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n]
  [DecidableEq n] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {N : ℕ} [NeZero N]

/-- **The lower bound of the lifted folded law at the coordinate faces of the cubic tori, with an
`O(1/M)` error** (YM4/LP (lp:eq-fold-pressure), L1065–1079, with the Van Hove counting of
L602–604 made explicit on the cubes): for a `2ℤᵈ`-invariant Wilson Gibbs measure `ξ` at `β > 0`
with a left- and inversion-invariant probability prior, a test `B` of the closed slab
`m₀ ≤ 2x_μ ≤ m₀ + 2h`, `h` even, bounded by `C` whose bonds have sites in `[−R, R]ᵈ`, `R ≥ 1`, the
cubic torus `2Nℤᵈ`, `N = Mh = m + R + 1`, with the fundamental domain `Λ(m + R)`, and `t > 0`:
`ξ(B) − (2CdR 2^{d−1} + 4c_Φ d² R 2^{d−1}/t)/M ≤ L(B)`, `L` the law of the periodic continuation of
the torus Wilson law tilted by `βt S_f` (`S_f` the folded sum of the tangential source of `B` by
the faces `2x_μ = m₀`, `m₀ + 2h`) and `c_Φ` the sum of the norms of the Wilson potential at the
bonds from the origin. -/
theorem integral_sub_le_integral_map_tilted_faceFoldSum_latticeBox [Inhabited (Fin d)]
    {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (h2 : 2 ∣ h) (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 < β)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      m₀ ≤ 2 * y μ ∧ 2 * y μ ≤ m₀ + 2 * h) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    {m R : ℕ} (hR1 : 1 ≤ R) (hR : ∀ l ∈ ΛB, ∀ i, |l.site i| ≤ R) (hmR : m + R + 1 = N)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    {ξ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hξ : ξ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β))
    (hξP : ∀ v ∈ Potential.piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) ξ)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, B ω ∂(ξ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) -
        (2 * C * d * R * 2 ^ (d - 1) + 4 * (∑ i : Fin d, ((plaquettePotential
          (fun i : Fin d ↦ Pi.single i (1 : ℤ)) fun g ↦ Fintype.card n -
            RCLike.re (trace (ρ g : Matrix n n ℂ))).normAt ⟨0, i⟩).toReal) * d ^ 2 * R *
              2 ^ (d - 1) / t) / M ≤
      ∫ ω, B ω ∂(((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ β * t * RandomField.faceFoldSum
            (quotientIsometry Γ G (faceReflection μ hsplit m₀))
            (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M
            (mirrorTangentSum Γ (Pi.single μ 1) B) U).map (linkQuotientPullback Γ)) := by
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hf : Measurable fun g : G ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))
  have hcf : ∀ g : G, |Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))| ≤
      2 * Fintype.card n := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hh : (0 : ℤ) < h := by
    have : h ≠ 0 := fun h0 ↦ NeZero.ne N (by rw [hN, h0, mul_zero])
    exact_mod_cast Nat.pos_of_ne_zero this
  have h2Z : (2 : ℤ) ∣ h := by exact_mod_cast h2
  have h2N : (2 : ℤ) ∣ ((2 * N : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
  have hΓ2 : Γ ≤ Potential.piPeriods fun _ : Fin d ↦ (2 : ℤ) := fun γ hγ ↦
    Potential.mem_piPeriods.2 fun i ↦ Int.mem_zmultiples_iff.2
      (h2N.trans (dvd_apply_of_ker_cubicProjHom hΓ hγ i))
  have hΓbox : Γ = Potential.piPeriods fun _ : Fin d ↦ Potential.intBoxLen (m + R) := by
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods, Potential.intBoxLen, ← hmR]
    congr 1
  have hπ : IsTorusReduction Γ (Potential.latticeBox d (m + R))
      (Potential.latticeTorus d (m + R)) := by
    rw [hΓbox]
    exact Potential.isTorusReduction_latticeTorus d (m + R)
  have hDin : ∀ x ∈ Potential.latticeBox d m, ∀ l ∈ ΛB,
      l.site + x ∈ Potential.latticeBox d (m + R) := fun x hx l hl ↦ by
    rw [add_comm l.site x]
    exact Potential.add_mem_latticeBox_add hx (hR l hl)
  have hup := log_integral_exp_mirrorUnfoldSum_le_faceReflection (ν := ν) (hsplit := hsplit) hΓ
    hN m₀ ρ hρ hβ.le hBm hslab hBC (β * t)
  have key := integral_sub_le_of_log_integral_exp_mirrorUnfoldSum_le
    (dotProduct_single_self_dvd_two μ) hh h2Z
    (dvd_two_div_mul_single_dotProduct_of_ker_cubicProjHom hΓ hN μ) hΓ2 hπ ν β hf hcf hξ hξP hB
    hBm.dependsOn_of_cylinderEvents hBC hDin (mul_pos hβ ht) hup
  refine le_trans (sub_le_sub_left ?_ _) key
  have hT := pow_le_card_mirrorTangentFinset_single hΓ μ
  have hA := Potential.card_latticeBox_add_sdiff_le (d := d) m R
  have hTail := tail_plaquettePotential_bondsOver_latticeBox_le (d := d) hcf m hR1
  rw [hmR] at hA
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBC fun _ ↦ 1)
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hk : (0 : ℝ) < (mirrorTangentFinset Γ (Pi.single μ 1)).card := by
    exact_mod_cast Finset.card_pos.2
      ⟨0, mk_mem_mirrorTangentFinset (p := 0) (AddSubgroup.zero_mem _)⟩
  have hA' : ((Potential.latticeBox d (m + R) \ Potential.latticeBox d m).card : ℝ) ≤
      d * (2 * 1) * ((R * 2 ^ (d - 1)) * (N : ℝ) ^ (d - 1)) := by
    have h : ((Potential.latticeBox d (m + R) \ Potential.latticeBox d m).card : ℝ) ≤
        ((d * (2 * R) * (2 * N) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hA
    push_cast at h
    rw [mul_pow] at h
    exact h.trans (le_of_eq (by ring))
  refine (foldError_le hC0 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hβ ht hM hk
    (P := (N : ℝ) ^ (d - 1)) (by exact_mod_cast hT) (Nat.cast_nonneg _) zero_le_one
    (by positivity) hA' ?_).trans (le_of_eq (by ring))
  refine hTail.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  push_cast
  nlinarith [hA', (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

end CubeLower

end LatticeGauge
